import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 9445624779629170049080) (lf 57349)) (node (lf 103364630315148) (lf 6715299469142098378768) (lf 103364630315148) (lf 103364630315148)) (node (lf 499741) (lf 7527091332868290822190) (lf 499741) (lf 499741)) (node (lf 17114603743) (lf 7674512142180183867400) (lf 17114603743) (lf 17114603743))) (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 9371954874934276915216) (lf 31339370061861) (lf 31339370061861)) (node (lf 127008023060679) (lf 138551887888456) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 7674512144379207122956) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448974183116652550) (lf 774698305241579536) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155279) (lf 9371900836136794882072) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 1130485979371716622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 127553281785876) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 918829986596020270) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 819750793317302312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317907527) (lf 1130533260654116912) (lf 65427317907527) (lf 65427317907527)) (node (lf 114852675792889672658419772) (lf 8560081975002093977638) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1204363) (lf 3408175) (lf 8560181070686570725444) (lf 1204363)) (node (lf 6509797393) (lf 9297861653864642740240) (lf 6509797393) (lf 6509797393)) (node (lf 516143) (lf 116559910174766) (lf 516143) (lf 516143)) (node (lf 843877) (lf 9445471630853560107016) (lf 843877) (lf 843877))) (node (node (lf 110511187370117) (lf 3375457) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772016811) (lf 963853888912687128) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 9298122900026426048596) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 7674674273965792755724) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898505) (lf 89620398538776) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288703017) (lf 1008892084880736284) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 1130494775867523092) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 8781541974282720559126) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230220957885309074) (lf 954863182198366262) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 963880277192015912) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 16845930564) (lf 778333) (lf 778333)) (node (lf 115457138711704186097745982) (lf 127554489745446) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 8707800060372300988486) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 94567664025616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1056817) (lf 8265060178308352278580) (lf 1056817) (lf 1056817)) (node (lf 1990851) (lf 9445525674049088651272) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 3244397) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577771) (lf 7527055291976643887128) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044945627757707400) (lf 1130480481410842632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478797) (lf 9445777877827245113356) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114908697059469) (lf 1134996726496591896) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308936883) (lf 98966515908636) (lf 16308936883) (lf 16308936883)) (node (lf 1008921229187940496) (lf 1130537656955863062) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783959) (lf 9445480653445977653284) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879239) (lf 13691805772) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 7822203208151649861676) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 1130533262801600592) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 8781478938181588418608) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 129757942218856) (lf 4764803079)) (node (lf 127005875364007) (lf 9371756716550672252944) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 7896161326730020814902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 8781587002582412951560) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 7896026202248525037592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 1130537656016338952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 6789140490831622602772) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12013707411) (lf 98966985670696) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 9298122869240100470812) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879316) (lf 1130511269750145062) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753999134952) (lf 8707755005684329529380) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 31337759285257) (lf 15033172035) (lf 31337759285257) (lf 31337759285257)) (node (lf 352283) (lf 8265060173910305767468) (lf 352283) (lf 352283)) (node (lf 16980386013) (lf 1130537662861443182) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 130853695766576) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 9445669815625443835960) (lf 155655)) (node (lf 990895282651824268) (lf 83572547584016) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8389107765) (lf 100067235512366) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 8781316786604770230280) (lf 2089183) (lf 2089183))) (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 702645107438092312) (lf 57728185999397) (lf 57728185999397)) (node (lf 963880284776317062) (lf 116561923440716) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 7305649320498383061004) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 918813493921603600) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 123155503644696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 1130504671069667342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 140747421515796) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 11677491246) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 11677319208) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 1153059505128341552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719085) (lf 7231952430489609371686) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3178801) (lf 8707800059272789360708) (lf 1597587)) (node (lf 794649) (lf 819734300642836496) (lf 794649) (lf 794649)) (node (lf 8523341871) (lf 9298122879135705120814) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581))) (node (node (lf 900799099506311300) (lf 3514795) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 6420241640352802766872) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 9372081013107238862932) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 108861046964236) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140957193) (lf 783709902542848024) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 7895981168451274506268) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510223433) (lf 16845537300) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 129752439291926) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 13690830888) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 1130537660042870852) (lf 778267) (lf 778267)) (node (lf 9445881521099734106334) (lf 135251071254566) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 134153707094086) (lf 13221568645)) (node (lf 125906229502117) (lf 6715398548333900709904) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 123157382692916) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 101164197019656) (lf 7315726437) (lf 7315726437))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 95667712540696) (lf 97318390243469) (lf 97318390243469)) (node (lf 630859) (lf 1130493675550572552) (lf 630859) (lf 630859)) (node (lf 13429788191944845393964) (lf 91268994875406) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 97316510998665) (lf 783715955829489692) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 100066027552796) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 1130500274499485732) (lf 16309199059) (lf 16309199059)) (node (lf 16577650871) (lf 8560081973902582349860) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 1008922871206674499) (lf 12282159239) (lf 12282159239)) (node (lf 11511025036863824265240) (lf 8264952087519248678956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510321749) (lf 16846225512) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 107763951239216) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 140753058660456) (lf 4764917767)) (node (lf 1035927981061849222) (lf 9371765723749927010320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 117659958689846) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 130851011411976) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026184060967) (lf 9371765728147973521432) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082885) (lf 1130493675819008012) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735147) (lf 96766955749396) (lf 8523735147) (lf 8523735147))) (node (node (lf 14161436819) (lf 1335336) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447573) (lf 138548935098396) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319253) (lf 1130531060959739942) (lf 134704470319253) (lf 134704470319253)) (node (lf 140753999036600) (lf 134151425392676) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 101715094462601) (lf 1144037459110920259) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 7896161321232462676012) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 5239505895649074839560) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 8707908134668730171440) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 134152767569976) (lf 1138821)) (node (lf 14899396750) (lf 6346382602065745772560) (lf 14899396750) (lf 14899396750)) (node (lf 12685058205) (lf 7822338317239982850094) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 6125057697579801018376) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 7822122132363240767512) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 9371909871923351961676) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 91268860657676) (lf 16577781959) (lf 16577781959))) (node (node (lf 783705509597364358) (lf 1008895936393117712) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 9372080980121890029592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747471) (lf 16845488142) (lf 7449747471) (lf 7449747471)) (node (lf 64329148440629) (lf 90170020102166) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 99516071190661) (lf 819754099167117364) (lf 99516071190661) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 1008905279020367912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 1130531062167699512) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 8560118003799113007142) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 134153572876356) (lf 1409359877)) (node (lf 417827) (lf 9664004112) (lf 417827) (lf 417827)) (node (lf 1564847) (lf 9371954891426951331886) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 9002758780282980319240) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 7527046284777389129752) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 9372081014206750490710) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261412394) (lf 8560226075896518934540) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957261) (lf 918817891968114712) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 6715398554930970476572) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750395921) (lf 1130537656821645332) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975260759) (lf 9445795897723312766998) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84023517546404981246148614) (lf 13422362691) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 15033172008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 1130531063107223622) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 9445777892120896274470) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 9445804931310846591046) (lf 11074183301)) (node (lf 1026919682161262724) (lf 9297942718657935556624) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 139650057355316) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743115) (lf 3309941) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 7527082313574408159256) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053954476615417994) (lf 1130511267736879112) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 108861181181966) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 792713258540826760) (lf 954852741669879836) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864357) (lf 7822338307344378200092) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 1130531060825522212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896633) (lf 101166076067876) (lf 16577896633) (lf 16577896633))) (node (node (lf 1253401) (lf 1135023662652096579) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 7822239236948668891180) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 16846340214) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 114361021104176) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3440973) (lf 140753327095916) (lf 11208302727)) (node (lf 22542605918217) (lf 112159850332176) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 9298167919530025418806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 8707908112678497615880) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 7822338305145354944536) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 1130511268005314572) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663206) (lf 101165002326036) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46731190542357) (lf 810742495423397932) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 810742494416699432) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 1130538757541249062) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1040507) (lf 9003056033251550101540) (lf 1040507) (lf 1040507))) (node (node (lf 101165338640532) (lf 17046986878) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056383) (lf 9371909854331165917228) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 7674476113383164837896) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 9445804919216218685488) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 9445795916415010439224) (lf 1138823)) (node (lf 1946361873) (lf 7526974222785304559632) (lf 1946361873) (lf 1946361873)) (node (lf 16980091037) (lf 9298077843139431333934) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668572) (lf 8560027915313891016712) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110510650499207) (lf 3473755) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745468587) (lf 9371648634557661675544) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 138552156323916) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 1134996725959720976) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 900805692213231644) (lf 26941189365777) (lf 26941189365777)) (node (lf 12322920488879407054918) (lf 1130537656418992142) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13724904574675183108148) (lf 8781478923887937257494) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670533) (lf 12080930868) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 1008906378532012072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 1130538758749208632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70927023792239) (lf 108862791794726) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 9003074065242245660740) (lf 2483134469)) (node (lf 1466531) (lf 6641602564839673528336) (lf 1466531) (lf 1466531)) (node (lf 499761) (lf 7822239241346715402292) (lf 499761) (lf 499761)) (node (lf 1892515) (lf 7674638242969750470664) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 9297933715856727310360) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035209) (lf 139654889193596) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 1008895936929988632) (lf 44533509398537) (lf 44533509398537)) (node (lf 3691421747) (lf 95667980976156) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 1130512368188047382) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783987) (lf 7305658340891777351716) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268893319) (lf 963882476215304259) (lf 10268893319) (lf 10268893319)) (node (lf 3825655861) (lf 17046683688) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1130538759688732742) (lf 1827027) (lf 1827027)) (node (lf 8658083937) (lf 7674674293757002055728) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1105927) (lf 3522881) (lf 134154378182736) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 7822230214356251344912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 108860778528776) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 98966247473176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 16845438984) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 130851414065166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 9371864809538799108124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 1130538757407031332) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248985321) (lf 9445561718239270469668) (lf 17248985321) (lf 17248985321))) (node (node (lf 3825410071) (lf 14362001475) (lf 3825410071) (lf 3825410071)) (node (lf 516139) (lf 9297978762848117375020) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 1130537662458789992) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 9002947953457562779696) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 9445804952201567518828) (lf 13355835527)) (node (lf 57727649128487) (lf 9371900831738748370960) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 112163608428616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 9445804897225986129928) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582788) (lf 1597475) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91277957943850287122169870) (lf 9371864807339775852568) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1130533258238197772) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017630382) (lf 8781541973183208931348) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 83418980840616371656237074) (lf 11544059948) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857885867424759972) (lf 954857684640038952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1130512369932877872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 6789194543922755797030) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 5756068777307456864272) (lf 1286173) (lf 1286173)) (node (lf 1126004373065187498) (lf 138550008840236) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778327) (lf 7674485120582419595272) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 7674737348549831868472) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 114361557975096) (lf 155653)) (node (lf 120956816359564) (lf 7526956208386795044880) (lf 120956816359564) (lf 120956816359564)) (node (lf 1024061) (lf 7822239238048180518958) (lf 1024061) (lf 1024061)) (node (lf 1843423) (lf 81372987424776) (lf 1843423) (lf 1843423))) (node (node (lf 40133852209159) (lf 3424597) (lf 40133852209159) (lf 40133852209159)) (node (lf 26940786647049) (lf 138548129792016) (lf 26940786647049) (lf 26940786647049)) (node (lf 118210990497927) (lf 139651399532616) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 81373255860236) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956875) (lf 783705504496336912) (lf 9731956875) (lf 9731956875)) (node (lf 131403519221903) (lf 117657945423896) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 1130493675953225742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 129752305074196) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108257235091) (lf 1008901984982138926) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 900815587817930792) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1130534360165761072) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658288700) (lf 8707655927592038826022) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335435) (lf 3440943) (lf 9002902928456405270596) (lf 1335435)) (node (lf 794653) (lf 9371648630159615164432) (lf 794653) (lf 794653)) (node (lf 1040447) (lf 9298113871936450363438) (lf 1040447) (lf 1040447)) (node (lf 876645) (lf 6494001586253917896712) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633859947400709554314) (lf 1008889885857480728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 123159530176596) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059530792) (lf 101164465455116) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 3288473615) (lf 774708756306296856) (lf 3288473615) (lf 3288473615)) (node (lf 26941055115281) (lf 10469310492) (lf 26941055115281) (lf 26941055115281)) (node (lf 5436448841) (lf 1130500273425743892) (lf 5436448841) (lf 5436448841)) (node (lf 16980549845) (lf 114359276273686) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230218758660702340) (lf 1008906383028650038) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 13422362664) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 1130531062973005892) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 129753513033766) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 127556637229126) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 9297933711458680799248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806492702015303909424) (lf 112162266251316) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 1990819) (lf 7231952413996934955016) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3260781) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 7822203197156533583896) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747592) (lf 1130481580922486792) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792233005) (lf 8781713105571002810380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015049) (lf 1144003925751349272) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282388627) (lf 7379517370382741323804) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1130538756467507222) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 6789194542823244169252) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782161559) (lf 1135019264605519939) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639465) (lf 8264925065921484406828) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 1130534362313244752) (lf 2056395) (lf 2056395)) (node (lf 17249050849) (lf 9002839867066505691184) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 130857453863016) (lf 1543626759)) (node (lf 819750800901554310) (lf 7527091316375616405520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 116560447045686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 9002947931467330224136) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 8264961083723387158552) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 1130538755527983112) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 90169885884436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 109964249595944) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 9371909845535072895004) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726246480931749908) (lf 1130512369261789222) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153056760913526968) (lf 114360215797796) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 3825410057) (lf 15033983072) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558540946620442) (lf 112161729380396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 1130538762373087342) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 134152230699056) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 127555697705016) (lf 155659)) (node (lf 12819030159) (lf 9297843639466133225488) (lf 12819030159) (lf 12819030159)) (node (lf 8389107757) (lf 9297978763947629002798) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 9076464691784659927048) (lf 1843297) (lf 1843297))) (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 6346382606463792283672) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 9298113888429124780108) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 90169349013516) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745239183) (lf 918841536031588368) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 9298167903037351002136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436432455) (lf 1130511268139532302) (lf 5436432455) (lf 5436432455)) (node (lf 9224480056519836713138) (lf 8781695095570539806740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 13087653934) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 819754091852234792) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 1130511270958104632) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653533) (lf 7305739406784581795878) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 127556503011396) (lf 7158066364012550996100)) (node (lf 794641) (lf 900799095143464976) (lf 794641) (lf 794641)) (node (lf 12819292335) (lf 9371909855430677545006) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349))) (node (node (lf 900803497552822404) (lf 3539297) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416805) (lf 6641602569237720039448) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 123159664394326) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 8707754992490189996044) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175837705) (lf 810737553325326360) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524526737) (lf 94568469331996) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436416017) (lf 1130531059751780372) (lf 5436416017) (lf 5436416017)) (node (lf 16443416757) (lf 130851950936086) (lf 16443416757) (lf 16443416757))) (node (node (lf 30238247673875) (lf 13087719478) (lf 30238247673875) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 1144026463994478632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1130538759554515012) (lf 680011) (lf 680011)) (node (lf 9445881521099734106302) (lf 140748629475366) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 135253218738246) (lf 10000375941)) (node (lf 810742502000967812) (lf 7527055287578597376016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 9298167918430513791028) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 8560117987306438590472) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 9297942723055982067736) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 1130494775062216712) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944442740780) (lf 7674638246268285353998) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 114908697043081) (lf 810737553593761820) (lf 114908697043081) (lf 114908697043081)) (node (lf 29140480991253) (lf 9297978754052024352796) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 1130504672546062372) (lf 14295916691) (lf 14295916691)) (node (lf 9372058511608756486326) (lf 8707655926492527198244) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14429642887) (lf 14228414548) (lf 14429642887) (lf 14429642887)) (node (lf 101717107974297) (lf 98967589650476) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 16846258284) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 7674737344151785357360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 130857722298476) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 109960827043856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 9298122883533751631926) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 134149546344456) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3359103) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060943) (lf 7527172385566955733016) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323595) (lf 1130494775330652172) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735087) (lf 9002803822876323872788) (lf 8523735087) (lf 8523735087))) (node (node (lf 945853788350218387) (lf 548904) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973625493) (lf 139648446742556) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 1130533259983028262) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753864818872) (lf 135250937036836) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 101715094446217) (lf 16912769148) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056381) (lf 116559775957036) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 5460866824533992112136) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 9445777897618454413360) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 135252279214136) (lf 1204357)) (node (lf 14899724438) (lf 6420169578360718196752) (lf 14899724438) (lf 14899724438)) (node (lf 16980091061) (lf 7896125293534955274286) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474257) (lf 6493992579054663139336) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 79791760605869320014209030) (lf 3359067) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 8264843990133075312664) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 123158993305676) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 6789194529629104635916) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 10939924496) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 774704900767809564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449698375) (lf 1130531059349127182) (lf 7449698375) (lf 7449698375)) (node (lf 68727329169461) (lf 6789194535126662774806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235077) (lf 918833285130903604) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 12080021544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1130533261190987832) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 8781478932684030279718) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 135253084520516) (lf 2483101701)) (node (lf 1351843) (lf 1134986279256391696) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 138550143057966) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 9445480638052814864392) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 7822194189957278826520) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 138553498501216) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 8707800028486463782924) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398541) (lf 954852741401444376) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879694480) (lf 7379481341585722294300) (lf 11879694480) (lf 11879694480)) (node (lf 123709085556937) (lf 1130538756333289492) (lf 123709085556937) (lf 123709085556937)) (node (lf 65428660084791) (lf 6494001601647080685604) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10268893331) (lf 13423370312) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 1135030259721961512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 1130533262130511942) (lf 1810643) (lf 1810643)) (node (lf 2105473) (lf 9445795906519405789222) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 127557308317776) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 9371729694952907980816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 109963377180726) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 107761266884616) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884133) (lf 7822230218754297856024) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 1130512367248523272) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 114358739402766) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 936828446616682632) (lf 963859940924637212) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 7896125283639350624284) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1130533259848810532) (lf 1744981) (lf 1744981)) (node (lf 17249001705) (lf 8560118002699601379364) (lf 17249001705) (lf 17249001705))) (node (node (lf 1677910037) (lf 1135023667417153620) (lf 1677910037) (lf 1677910037)) (node (lf 101717040857240) (lf 7896026213243641315372) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389369941) (lf 17181925504) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 8560226095687728234544) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 135255903092846) (lf 13355786375)) (node (lf 57727112241189) (lf 9298077826646756917264) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 138550679928886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 9003056017858387312648) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91276186993368266130636814) (lf 7896125281440327368728) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301381) (lf 1130512367516958732) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 8781478922788425629716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801155093) (lf 918828887084392492) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 819749693805658152) (lf 134702859460757) (lf 134702859460757)) (node (lf 990909030104334484) (lf 1153059504457252902) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007723) (lf 9445777891021384646692) (lf 1007723) (lf 1007723))) (node (node (lf 101165338640520) (lf 17046683715) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466539) (lf 123156845821996) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 8781280757807751200776) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 7305793459875714990136) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 9445804923614265196600) (lf 1204359)) (node (lf 237593) (lf 7822122127965194256400) (lf 237593) (lf 237593)) (node (lf 1135011022027194524) (lf 9371864819434403758126) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1153045214564942032) (lf 8707601867903835865096) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370119) (lf 3490139) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 810731499300388888) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 139651667968076) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 8560081960708442816524) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361898509) (lf 1134986279256612880) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719401) (lf 918820090991149084) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588385046542) (lf 1130538755930636302) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16980549875) (lf 107762206408726) (lf 16980549875) (lf 16980549875))) (node (node (lf 117110136348821) (lf 12080144436) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 12214255656) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 1130512371275055172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 115457138711704186634747998) (lf 8781541983078813581350) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 9445795923012080205892) (lf 4630618117)) (node (lf 1351717) (lf 6715389541134645952528) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 100067638165556) (lf 466993) (lf 466993)) (node (lf 1990891) (lf 96766150443016) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 9371720692151699734552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249747652) (lf 137997836312584) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 134149814779916) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436219409) (lf 10939990040) (lf 5436219409) (lf 5436219409)) (node (lf 92487031301390908245950482) (lf 9297942725255005323292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123159329734856) (lf 16845553686) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880279) (lf 91270471270436) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 1008918473160097859) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813353) (lf 1144052852273938472) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 1153059506604736582) (lf 1827019) (lf 1827019)) (node (lf 8658067553) (lf 101166881374256) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 135253889826896) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 8264952072126085890064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734143692805) (lf 112162400469046) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906709733) (lf 114358336749576) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707655931444491223180) (lf 9297969744653746339864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 1130531058946473992) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 135249460641806) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 116558702215196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 792724797103849499) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985273) (lf 107763145932836) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759301641) (lf 14362894422) (lf 31337759301641) (lf 31337759301641)) (node (lf 516123) (lf 9371765739143089799212) (lf 516123) (lf 516123)) (node (lf 8389369885) (lf 1130538761970434152) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 9076734929752535203888) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 9445831974898843418734) (lf 11208417415)) (node (lf 31338833174537) (lf 117657408552976) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 116561655005256) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 6493893502061884063756) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 734170311808974864) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 7896161310237346398232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 1130534357749841932) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 114359142055956) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840614172431630340) (lf 11543273516) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 963864884028997672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653250196) (lf 1130517867491098672) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056427) (lf 7231916401692590342182) (lf 2056427) (lf 2056427))) (node (node (lf 1946329101) (lf 6346364587667236257808) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 139649520484396) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 78074452492296) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 108863999754296) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 8560226100085774745656) (lf 286725)) (node (lf 120958896808084) (lf 7822104113566684741648) (lf 120958896808084) (lf 120958896808084)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 8559955857719852957704) (lf 17114587351) (lf 17114587351))) (node (node (lf 40133852209157) (lf 3473749) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727649128485) (lf 139647641436176) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023044231) (lf 9372081006510169096264) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 6493992581253686394892) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 810727102260609040) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 9298122867041077215256) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132620) (lf 1130494775464869902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 130851816718356) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 1008901980485607470) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796967) (lf 954858784151683112) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672326) (lf 1130537658700693552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852675792889672121417788) (lf 8781442903887011250214) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597579) (lf 3457327) (lf 114362363281476) (lf 1597579)) (node (lf 204817) (lf 774698303698042896) (lf 204817) (lf 204817)) (node (lf 4228309039) (lf 9371900848231422787630) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 6789149491433807593480) (lf 942183) (lf 942183))) (node (node (lf 684626317392527492) (lf 3473761) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1417261) (lf 10200875032) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 138552693194836) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353596925313064) (lf 8781478918390379118604) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 5435957263) (lf 774702703288090648) (lf 5435957263) (lf 5435957263)) (node (lf 3288702993) (lf 6715389547731715719196) (lf 3288702993) (lf 3288702993)) (node (lf 6510223437) (lf 1130504671472320532) (lf 6510223437) (lf 6510223437)) (node (lf 16980549813) (lf 8781587010278994346006) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957683957892) (lf 1008906378532118582) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 1135017065582231592) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007709) (lf 1130533261996294212) (lf 1007709) (lf 1007709)) (node (lf 141304358953199) (lf 130853024677926) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 129755660517446) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 9371720687753653223440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 116560312827956) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 7305739390291907379208) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3309933) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 7895990173451506008088) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249731208) (lf 1130484879457419272) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429788191944845590604) (lf 9445804899425009385484) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114908697059465) (lf 89620666974236) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308953267) (lf 7527091322972686172188) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 1130494776941264932) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 7305703376888051138596) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 1144026463994478659) (lf 12282159251) (lf 12282159251)) (node (lf 3825639449) (lf 95669054717996) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967398977738) (lf 1130537660848177232) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304291885280) (lf 9445561724836340236336) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 134155988795496) (lf 2617368583)) (node (lf 1035927981531652258) (lf 100065222246416) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747322053) (lf 9298113876334496874550) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 127552476479496) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349415) (lf 100065759117336) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947084) (lf 1130481581190922252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 91269397528596) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013723795) (lf 112163272884264) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 123155772080156) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 1130517866820010022) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753999134904) (lf 127554355527716) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 84122774184073) (lf 1135030259721961539) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 9298077842039919706156) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1153052355081388059) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 135251742343216) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 129754720993336) (lf 77978150488493595035746308)) (node (lf 14966841487) (lf 9371630615761105649680) (lf 14966841487) (lf 14966841487)) (node (lf 8389107741) (lf 9371765740242601426990) (lf 8389107741) (lf 8389107741)) (node (lf 8657838161) (lf 82472499068936) (lf 8657838161) (lf 8657838161))) (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 6420169582758764707864) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466154191170060422) (lf 9371900864724097204300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 9445471633052583362572) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 954842291477438480) (lf 11745222795) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 138548666662936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449747527) (lf 1130512367651176462) (lf 7449747527) (lf 7449747527)) (node (lf 2007157) (lf 9003056024455457079316) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 1135002771931029550) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258023) (lf 900818886352863272) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 1130512370469748792) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 7674674288259443916838) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3162419) (lf 129755526299716) (lf 1089541)) (node (lf 303139) (lf 918813493921382416) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 123156980039726) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885))) (node (node (lf 900803498022609030) (lf 3162467) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926672416781) (lf 6715389545532692463640) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 138552827412566) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 9445624755439914237964) (lf 1925227) (lf 1925227))) (node (node (lf 44531361882121) (lf 819744752580083736) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318457409680) (lf 9297933718055750565916) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510223377) (lf 1130533258775068692) (lf 6510223377) (lf 6510223377)) (node (lf 9298262528114529304756) (lf 140747555733526) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447000599) (lf 1135007169977540662) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 14227767336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679963) (lf 1130517868967493702) (lf 679963) (lf 679963)) (node (lf 9445881521099733975230) (lf 8707908129171172032550) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 140750776959046) (lf 11074117765)) (node (lf 1026919682631049378) (lf 8264925050528321617936) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 9371954894725486215220) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 8707691939896383438856) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915728511117) (lf 9371729699350954491928) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 1130500272620437512) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 96766553096206) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114910844559501) (lf 819744752848519196) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987412517) (lf 9371765730346996776988) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 1130512369127571492) (lf 16309215443) (lf 16309215443)) (node (lf 17249001717) (lf 9445525689442251440164) (lf 17249001717) (lf 17249001717))) (node (node (lf 14429905047) (lf 14227767363) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 9297969755648862617644) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 16846274670) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 108863462883376) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 134156257230956) (lf 9597689991)) (node (lf 26940786663461) (lf 7822338300747308433424) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 9371909859828724056118) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 135249057988616) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841409253391) (lf 109961363914776) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 1130500272888872972) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485231) (lf 7305739396888977145876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 1597480) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 9372080982320913285148) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 1130534359494672422) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 140748495257636) (lf 2056315) (lf 2056315))) (node (node (lf 828746454143238280) (lf 16912449603) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 9371900847131911159852) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 6493884492663606050824) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 8781713125362212110384) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 140749837434936) (lf 1335429)) (node (lf 14899724430) (lf 6641530507245635469328) (lf 14899724430) (lf 14899724430)) (node (lf 12684992669) (lf 8265060175009817395246) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 6789140484234552836104) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760605869320014209028) (lf 3391835) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 85772107743256) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 9298167931624653324364) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 7305703363693911605260) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 9664225296) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 810733698323644444) (lf 1450033) (lf 1450033)) (node (lf 5033746447) (lf 1130533258372415502) (lf 5033746447) (lf 5033746447)) (node (lf 13724936101522781798484) (lf 96767089967126) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117110136316053) (lf 1008905283517022260) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 900819985864507432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 1130534360702631992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9335178535360133824700) (lf 107763280150566) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 140750642741316) (lf 4630585349)) (node (lf 1368227) (lf 1143993478645350416) (lf 1368227) (lf 1368227)) (node (lf 2089151) (lf 139649654702126) (lf 2089151) (lf 2089151)) (node (lf 1990887) (lf 6789194527430081380360) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 7895981166252251250712) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455598217) (lf 139653010145376) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 9002947933666353479692) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473609) (lf 954846689523949592) (lf 3288473609) (lf 3288473609)) (node (lf 11879678096) (lf 7527055294175667142684) (lf 11879678096) (lf 11879678096)) (node (lf 114912724066449) (lf 1130493676490096662) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826975031351) (lf 6789149506826970382372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615582834835) (lf 954875276826345539) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1144037459110920232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1130534361642156102) (lf 1810635) (lf 1810635)) (node (lf 70927023841377) (lf 9445804913718660546598) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 129756331606096) (lf 13221798021)) (node (lf 1368103) (lf 6715425569931664982032) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 7822338321638029361206) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 8707745983091911983112) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 3342711) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 7896017195049270280216) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9127026696) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 127552879132686) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936845489248256136) (lf 963856087936163868) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 112160655638556) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 1130534359360454692) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249001657) (lf 8707691955289546227748) (lf 17249001657) (lf 17249001657))) (node (node (lf 13745439023113) (lf 1144030862041055299) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 8264961094718503436332) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 1130533264412213352) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 8707800048277673082928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 140753863966836) (lf 10134610055)) (node (lf 31339370061863) (lf 9371864802941729341456) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 139650191573046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 9445777875628221857800) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943850287122169894) (lf 112160387203096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323589) (lf 16845471756) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 107762072190996) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 954857684640227372) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 900814488306286632) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 1130504673351368752) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072827) (lf 9445795905419894161444) (lf 2072827) (lf 2072827))) (node (node (lf 101165338624136) (lf 17047249022) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056371) (lf 9298167914032467279916) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 9002641686692668473352) (lf 794719) (lf 794719)) (node (lf 3277079) (lf 107764488110136) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 7674737355146901635140) (lf 1335431)) (node (lf 6509797401) (lf 8264843985735028801552) (lf 6509797401) (lf 6509797401)) (node (lf 1564735) (lf 7896161322331974303790) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 8781388844198808289288) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 84122371432581) (lf 3539291) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 819738698689347608) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 9372081008709192351820) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760168) (lf 8707655913298387664908) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1140973577) (lf 1144003925214478352) (lf 1140973577) (lf 1140973577)) (node (lf 26941189333009) (lf 954848888546983964) (lf 26941189333009) (lf 26941189333009)) (node (lf 12322920488879407054862) (lf 1130485979774369812) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662549) (lf 8707745990788493377558) (lf 16443662549) (lf 16443662549))) (node (node (lf 6641530511650192507012) (lf 13087703092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 918844280247222312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 1130517868833275972) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138711704186634747966) (lf 114360350015526) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 114362497499206) (lf 2483200005)) (node (lf 29140078370853) (lf 7527046280379342618640) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657510449) (lf 9371765743541136310324) (lf 8657510449) (lf 8657510449)) (node (lf 1925315) (lf 8560081958509419560968) (lf 1925315) (lf 1925315))) (node (node (lf 909820592747806859) (lf 3457387) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318390292645) (lf 6641611576436974796824) (lf 97318390292645) (lf 97318390292645)) (node (lf 936859236700815496) (lf 2056219) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224444023324234301610) (lf 135249326424076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 10201096216) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282405043) (lf 9371729701549977747484) (lf 12282405043) (lf 12282405043)) (node (lf 114912656949392) (lf 1130533258909286422) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577880247) (lf 8560036937906308562980) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 13691543628) (lf 14429659287) (lf 14429659287)) (node (lf 31339772813337) (lf 6715398563727063498796) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 16846028880) (lf 2056415) (lf 2056415)) (node (lf 17249067261) (lf 8560118009296671146032) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 140751448047696) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 98965710602256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 9298077847537477845046) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486540) (lf 9371756720948718764056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 1130533257969762312) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 9445804900524521013262) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570453523) (lf 13087506460) (lf 5570453523) (lf 5570453523)) (node (lf 101716973740197) (lf 9298113862040845713436) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879364) (lf 1130500274633703462) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443580601) (lf 8707745998485074772004) (lf 16443580601) (lf 16443580601))) (node (node (lf 1677893641) (lf 1135024762163740739) (lf 1677893641) (lf 1677893641)) (node (lf 417835) (lf 109962706092076) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 1130534364192292972) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 127555160834096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 123154966773776) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839069255) (lf 117661166649416) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 7674485122781442850828) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154255887) (lf 684626312694005776) (lf 3154255887) (lf 3154255887)) (node (lf 97318524477583) (lf 116558433779736) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 1130537656284774412) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 8560226080294565445652) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840616371656237060) (lf 13087637548) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 11543085096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 16845766704) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 7674638259462424887334) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 6420151563962208682000) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499765) (lf 9372080991117006307372) (lf 499765) (lf 499765)) (node (lf 1040479) (lf 8781289765007005958152) (lf 1040479) (lf 1040479)) (node (lf 3178789) (lf 8560181064089500958776) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 8781587028970692018232) (lf 90119)) (node (lf 120958896808076) (lf 8264825971336519286800) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094074909) (lf 8264961095818015064110) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 8707529810309797806088) (lf 1827031) (lf 1827031))) (node (node (lf 40133852274697) (lf 3539285) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833158153) (lf 9372080975723843518480) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 7896161338824648720460) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 6789140486433576091660) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956871) (lf 900827137522073616) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 9371909843336049639448) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1130500273023090702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 135249863294996) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 11678277678) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 1008901980485435432) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996332616565440534) (lf 1130538758212337712) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852565098911132447113276) (lf 9445525690541763067942) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3522863) (lf 8560226106682844512324) (lf 1335443)) (node (lf 6509764625) (lf 810727101253877776) (lf 6509764625) (lf 6509764625)) (node (lf 8523341879) (lf 117659421818926) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 7231871349203642138632) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 1143997876691861528) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 139652204838996) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 107761535320076) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 783715955561054232) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288670225) (lf 7527046286976412385308) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 1130512368053829652) (lf 5436448785) (lf 5436448785)) (node (lf 16443547861) (lf 127553416003606) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309060) (lf 12215148598) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 1144024264971190312) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 1130534361507938372) (lf 761883) (lf 761883)) (node (lf 141304358887615) (lf 134151559610406) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 130855172161606) (lf 11074084997)) (node (lf 99517413499013) (lf 6641611572038928285712) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 117659824472116) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 7674674271766769500168) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3342701) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 8264925054926368129048) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1130485978969063432) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 6494001589552452780046) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844559503) (lf 774708756574732316) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929043885775664726162) (lf 7896026204447548293148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 792723697592205339) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 96768029491236) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 963886874261880899) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 9371729710346070769708) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 1153035862406725659) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 7305793455477668479024) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 135255500439656) (lf 2617434119)) (node (lf 1035923583015338118) (lf 9297978747454954586128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342661) (lf 9371900852629469298742) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 129751499767816) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189316623) (lf 9297978751853001097240) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 1130484879725854732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 9002758786880050085908) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 327715) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 9298167905236374257692) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 16845684774) (lf 117112149942421) (lf 117112149942421)) (node (lf 135256306679992) (lf 129753378816036) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 101715094462613) (lf 1144037461594194016) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 9371864818334892130348) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 1153059509289091182) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 140749300564016) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 130854232637496) (lf 1106053)) (node (lf 12751913102) (lf 702640709391581200) (lf 12751913102) (lf 12751913102)) (node (lf 12685058221) (lf 109962840309806) (lf 12685058221) (lf 12685058221)) (node (lf 12987084341976450695248) (lf 8781325793804024987656) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 7526974227183351070744) (lf 57728186064937) (lf 57728186064937)) (node (lf 1035945575395639430) (lf 117661435084876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 6494001588452941152268) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 963849490866397200) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 139648178307096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436399631) (lf 1130517865209397262) (lf 5436399631) (lf 5436399631)) (node (lf 68727329415253) (lf 9445795896623801139220) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108525703317) (lf 1144009973803499566) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633159703) (lf 954862082686615592) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 16845832248) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131196) (lf 101166210285606) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 872488965) (lf 3375413) (lf 130855037943876) (lf 872488965)) (node (lf 319523) (lf 954842291477217296) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 9298167915131978907694) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 8781397851398063046664) (lf 1876163) (lf 1876163))) (node (node (lf 900803498022609028) (lf 3195235) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926403915789) (lf 7379472332187444281368) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 139652339056726) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 114358605185036) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473613) (lf 918823944382414872) (lf 3288473613) (lf 3288473613)) (node (lf 11879694508) (lf 9371720694350722990108) (lf 11879694508) (lf 11879694508)) (node (lf 44535388905489) (lf 1130534358286712852) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023543) (lf 8781695096670051434518) (lf 2023543) (lf 2023543))) (node (node (lf 10256632912558071889926) (lf 1008916278633300040) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 14362001448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 16845946950) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099197104318) (lf 9003056034351061729318) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 9003056051943247773766) (lf 13221601413)) (node (lf 1026915284114751620) (lf 95667175669776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 138550545711156) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 8781478916191355863048) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720907) (lf 3277173) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812916909) (lf 6715425574329711493144) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772246155) (lf 1130504670667014152) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 107761669537806) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559497) (lf 900809546141335580) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638464533) (lf 109961632350236) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 16845668388) (lf 14430134419) (lf 14430134419)) (node (lf 16577896681) (lf 7305739405685070168100) (lf 16577896681) (lf 16577896681))) (node (node (lf 7896026202252887867526) (lf 14228676692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 7527091331768779194412) (lf 12416639129) (lf 12416639129)) (node (lf 6510321693) (lf 16846323828) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 8707755012281399296048) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 135255768875116) (lf 10134560903)) (node (lf 31338833174565) (lf 8265060158517142978576) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 123157516910646) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 140746616209416) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049810447) (lf 9298059816646293913624) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713566560397) (lf 1130504670935449612) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452463) (lf 7674674278363839266836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 783720897659125804) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 783720896249823272) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 1130537658029604902) (lf 134704470204565) (lf 134704470204565)) (node (lf 1024123) (lf 8707908128071660404772) (lf 1024123) (lf 1024123))) (node (node (lf 84122707067016) (lf 16913031292) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564843) (lf 117659287601196) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 6789032397843495747592) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 9445795912016963928112) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 8781695115361749106744) (lf 1597573)) (node (lf 122058542596238) (lf 6715317483540607893520) (lf 122058542596238) (lf 122058542596238)) (node (lf 16980091053) (lf 112161863598126) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095056) (lf 90169080578056) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 84122371432583) (lf 3440987) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154485291) (lf 9297861658262689251352) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 9371954907919625748556) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 7674638245168773726220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973581) (lf 13087408144) (lf 1140973581) (lf 1140973581)) (node (lf 3288719405) (lf 819740897712603164) (lf 3288719405) (lf 3288719405)) (node (lf 7449665551) (lf 1130534357884059662) (lf 7449665551) (lf 7449665551)) (node (lf 13724936101522781798452) (lf 101165136543766) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99516339626117) (lf 1008905279020490804) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 963870381587218472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999917328870719638) (lf 1130537659237564472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089087) (lf 8707745999584586399782) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3522869) (lf 8707908145663846449220) (lf 1409392645)) (node (lf 1400995) (lf 6420241635954756255760) (lf 1400995) (lf 1400995)) (node (lf 1056831) (lf 9372080992216517935150) (lf 1056831) (lf 1056831)) (node (lf 1892547) (lf 7231916385199915925512) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3228009) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 94568200896536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 9372081019704308629600) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957257) (lf 963859940656201752) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 7895990175650529263644) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 1130500273559961622) (lf 123709085556881) (lf 123709085556881)) (node (lf 13798700558169410289718) (lf 7231871364596804927524) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118207768879251) (lf 954875284275494988) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 16912449576) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1130537660177088582) (lf 2056413) (lf 2056413)) (node (lf 8658083965) (lf 7231952435987167510576) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 130855843250256) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 7527082309176361648144) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 7896125297933001785398) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 7674737322161552801800) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093899) (lf 3449251) (lf 112710479093899) (lf 112710479093899)) (node (lf 6936768500368374268044) (lf 8264952076524132401176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710733) (lf 9127813128) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 129751902421006) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936845489248239752) (lf 1008895937198424092) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93089501971846011145191444) (lf 9298077833243826683932) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158293) (lf 1130537657895387172) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577798329) (lf 8781478931584518651940) (lf 16577798329) (lf 16577798329))) (node (node (lf 1677910025) (lf 14362632278) (lf 1677910025) (lf 1677910025)) (node (lf 516147) (lf 100067101294636) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 1130534363923857512) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 8781587024572645507120) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 9445795942803289505896) (lf 11208351879)) (node (lf 26940786663433) (lf 116557896908816) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 9372080996614564446262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 9445795890026731372552) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957880799342247591950) (lf 9298077831044803428376) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724033677) (lf 1130531059214909452) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663150) (lf 108861583835156) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 83417800140907063963435012) (lf 1008900880973979692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 918828887084204072) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098995421161226388) (lf 1130511270421233712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089211) (lf 9445804912619148918820) (lf 2089211) (lf 2089211))) (node (node (lf 237595) (lf 1144052852273938499) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 9371954890327439704108) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 6493893499862860808200) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 8560172056890246201400) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 108864805060676) (lf 1597575)) (node (lf 237585) (lf 85771570872336) (lf 237585) (lf 237585)) (node (lf 516151) (lf 8265096203806836424750) (lf 516151) (lf 516151)) (node (lf 140752589652176) (lf 9002749773083725561864) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110510650499205) (lf 3318163) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452171) (lf 918817891967893528) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 117661971955796) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 9445525676248111906828) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175854089) (lf 734172511369134104) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 963856087935942684) (lf 3288719377) (lf 3288719377)) (node (lf 12322920488879004368910) (lf 1130493676355878932) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662517) (lf 108861718052886) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822122132367603810436) (lf 918834384642531382) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 954873077803057192) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 13153894427) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634616894) (lf 8560226090190170095654) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630683653) (lf 3473719) (lf 8560226107782356140102) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 8264916043329066860560) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1056825) (lf 109963242962996) (lf 1056825) (lf 1056825)) (node (lf 1925283) (lf 8707655911099364409352) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 6715398552731947221016) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 138004682096667) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 140746884644876) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015053) (lf 13087473688) (lf 97316511015053) (lf 97316511015053)) (node (lf 12148170899) (lf 7896017197248293535772) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734800) (lf 1130534358420930582) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783975) (lf 9002758795676143108132) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615582834823) (lf 13690830915) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655849) (lf 7527055302971760164908) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 1130531063778312272) (lf 1728715) (lf 1728715)) (node (lf 141304359002337) (lf 8707691961886615994416) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 9445795929609149972560) (lf 2617319431)) (node (lf 100617059360903) (lf 9297969740255699828752) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 9371864823832450269238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 8707800026287440527368) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 3391869) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 7527091320773662916632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 1130534357481406472) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 82473304375316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 117658213859356) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200348022960848916) (lf 1130504672680280102) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17248886969) (lf 108862657576996) (lf 17248886969) (lf 17248886969))) (node (node (lf 3825410069) (lf 15033720928) (lf 3825410069) (lf 3825410069)) (node (lf 417819) (lf 7822338316140471222316) (lf 417819) (lf 417819)) (node (lf 15101305037) (lf 1130537662727225452) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 129754184122416) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 9298167898639304491024) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 123158724870216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 8781289767206029213708) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154239495) (lf 734172510832263184) (lf 3154239495) (lf 3154239495)) (node (lf 131403519221927) (lf 9298113859841822457880) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 1130538755796418572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679219) (lf 8781587009179482718228) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657363) (lf 1144008871808360492) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 1144008871808172072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 1130531061630828592) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926889558125) (lf 96768163708966) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914386137229) (lf 6641512492847125954576) (lf 103914386137229) (lf 103914386137229)) (node (lf 499757) (lf 98967723868206) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 6051198663690790535176) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 8781541992974418231352) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p34535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4606117805f012b19fc8c040938126000404a439f873e09a28f0c447006a11828b7c6b30de944460f3911090bf45bc42f51df83fe06928eec22f0cfe0e3c12d51db845e1a0412d51d98d1244a28ebc4351177182410942cd9176204a15fc2cd057e0fe2434d0d510d1232611781d9070e09f40d788c904b5475644f8810a3a721ac8e7d1cf0d3547462dd84fea39f227c45c515f85d209622cec4510956457a2cdc59b0b721672877c07f21dd47362a38598a11f113c84751c3871e470a45dc85111761a728e5c67d0b0611fa8e4d1ad00c222e404887e3913e1f8a1d9c69100e612321d8c3b107da0eca8e3c043027a465a8a4c22d2291470e11791c2a38b0b8c37b48d3845e0e2413e825b22ce1a8a406c22f05ce09643f7c101101a234c3f751c38cf2019c12d448788a2121a464c80f0feb23243fa438180f2122a1bec38107ce0df28e0c5dd237f17fc30b50d380fe434a8dec1bd0c0e16628ddc18f0bd215d25e6c40307fa0ffc5e64bb5976a1eec3dc8bba976b2ecc3db8bb4a37316dc2d8842f0f5946de02180a5003203ca893c743224d46d6119804d049546ce2ee86168dcb008406b909a8dc31b9431586e0a3631dbc2eb80c5227e1b0c15b91af91ca206e465881aa35b19dc35051ab852e0be28d4c66d04a5469e2b385c4a34b0f948d1c603042946863ad861c84d710b4218826aa33f10ac1d5508b85f21dc4845519d90a222ea8cdc527192509061168039055e09028c3c15f0345049609291871cfa04bc7655199816604428cbc0b301e542b685685c4a32b1a4c135519382220a6c05982dea323113c2ee85df08f1187e1128b088c3b187c2d8861c909f23dc1f1885b109d463e1ca918d91e220f646b883ca3170ea43b34a9384562a4a8c4c6030c2d461e09181171d2d461605980f0919b236c4664125824a04c409d8e7aa30708dc14d802aa3030e2412d517f803a19128b9c03322e545f6224806b08fd233e46488cea2f70cf41fc517980a6067a8bbc2350d1e19128bac6f90fbd45ce116849b04e2017c1209171811e1ffe3ff916f91b61f828b6c8b71057234c415516b8d3e45a612c91678df222ca8b2c8d9105134c66cb834f1a61458e2ae916191c6220e46b8882a2bf012423b515d8c8a1de438385c4a2b708b44028244a2b31084221515788061e0222fc44708bd455646c8866a2a70e245ca5151845a09023c0c76f0f01453e0948137026a3a5a381c7790e054536223864d093e117a8a5c7e910011c0e38185c4a2930d3c327803d0485210e1e4880911b2210a8a3c15f033d4516109843508621bda8a1c4c90b96138a07cc609086a1eba07ac0f5002203e2848c42d212145062f284650a0144fe20586c30f0944f62e4860ea2771dd42f387230f2944e665a87b719652a4e112821f15251e4e2f58792834f1dd43c887930e02198c32241a18342004c0d340af8466011c335836d04a102b6057800f015944de03780ac8f9b014c23947cb801a1f343e551358d721342899c0b709da03ca247c07d091d44c647588a0891f11442c98691091d44be32f8470a25b1984355512b8c9e0902894c235073a09a2893c42f0f5544962b2856b0b89448e3448268a24308d43448266a23f19cc351511d8bca141288dc72b0ecd446619e83aca22f014c0d14845a20a211288ac8d91165444e1528330a223057c0e747b18eee1ec2423c8c9108d443e227823300aa00aa886c5470b8913ee33284fb08f1234627a853c8fa71f4c468510ba20a22d2884c66d00aa11d2883c89f10c5441646d87fea2070ee454d5101895a43fe34390f8900f05841fc47d58faa201a87ec0bd005543ee06180c5165512262288488a1f3114424550f78d1a1a5418550ef88a243ba1b1c3630cd61c1439650898cce1b7a43dd08910f543d635986f0a1e721dc46e50f18eee09ac34786930f6143be34a848aa1db1a4c13450eb846a09aa874c5330c2d439e2f187f8a1cb105483e50e38332061c01550e18306064c015507d8bd241f286fc5e50ae54376228848ea1b7114434a848ea1b308d434a826a8fd3234c3f4487791da21da3f8c8c90fe1230646988c0906f177c28047dd8fba20da86bc7750f25435646d885ea1a71a54134488991da22223ecc7d910f5205e4708816a1a3222447688dc912322a444847d78fae2232402c863113e201283fc5ed20fd433e0de81f2a19317bc86447ab8eee1eaa866c6a12197217c46d88b4a193106410350c78d661b72862c83311ae238a861c2990615430631a863b0de142fe314862b0de142f647588dca1770fcc18950b981d2081a85bc23704720fe285ac29905b942ce3ba84170db21e5284ac76f2129425e20f90968fef23843fb50b1a142110a857c10f042942b60b382129063238441850ab88a611542e250a98a8a1622853c0eb048e0b7a852c33d21470a6420783f8a143237c42a509f882242760c68204a137081c10184110345426617c83dd0729425e19c8394a12b176c3c15093832a07d2848c1bb0425423e3348476a11b1ff437cc8d910111bde37b86330df122b647b844310b31f7442c48278fba209a3e4c7c9115a189a845d0850f41422646588f2a10f0be4842c8f3104b232c412481f91da207a841c15f005542062a3857491bf238446f48eb91da23aa83fc0ed0ff3105410347db8fb61fe283ec18f0409) (ReplayFast.packedGroup 6 0x4ab6860874aa55717843c651d38c92474a954c3e9040d4a9e324869aa54b0e6c0e751f180ce47c2951c8b50d354a8634690dca53f17742b9529d886a4a6e3048214a533177c27f52979172188294ac383039d4a4e32586a0a4b700ec92d52918caa1182947c2e704b14a36024928b8cbe11d2944c07101554a1e218820ea50b083c216843104c54a0e2c18f6aa5030cfc0b5527f868605aa8e4d1c91ea63cd413c8f42a4fb17b4101527b8ae616fc28052798b76185a93bc071236143f61e783b08d4b08442dc90fc8d4711d423986690ae9188635286210d4549d63018210a4e722cc34d527180e202a2937c56f211d49b60398488a4d701cc89552698d121aaa87ec20f04220fb41f785bb02d643f2933c609042d499626680bca4c735342e247d18fa22042930c65b0d5513be05b84ef2269497e03282e70cf2096292ec64d0d3d496e26d914c8e031dac3808768a4b3192c35252578cca11d2927c6830d561f0485f523da17e483a917c0cf005548b621691a2a44f178c2088206a4171f0430e51ff8bc6080a8e7cf5f09323d928e5c5b90ae947268e48f4904ea3cf28e4c27d051e3cca8d8c2ff22d71a3c13351698c921a72006c7f10019450e1118a94a27f1a54246512b8d0e1232878d0ab244d232633c88c8901b019440648d38cf2234a85cc49d239142be33c916aa12f192491748ed8cf245a2470c679239d236e33c922c91b3017c90548d7881646c2465c23521e122f6227924e916301b491e48138712204a435c06b10d522a622491ca914f01ac8ff489f845a44aa44ec76f227d226e2929142913317b485c47878ede1e1a11fc22d047d09161168244848708b412141fd83ee07f222ec44708b9118e2238462912f0ee484b425d845e097223fc44908fd0966117825890b710c4857479d8ee21e723d1c7710f451e7e3b8879e8f371dc43cd47838ede1e0a3c2c76f0f091e863b887a08ff7216c3fd484b9152212a43ac8a9114d214645488748fcb21443f247d1913e1f42358c8cb0d6121ce46588729067235c419482d91c220b23e7c8e10f9d21be470886e909b23b4426483991da20e23f3c8db0fcd0cee46c833a8f8f23643e346b1917a1ac2313c8b10c4d16be44e85ae912b225c2d74893913216ba426c8930b5d212e44d85ae905b22542d743e3909a0f8a3e7c84b07c50cee416833a801b1f3c00647c78f8e00323e8c7d1001949563468486a4a7178c8c451db80d6476a1d9c45107650e06228838084d708d413551a9846646a2120c653048144d622991348f271dd43c95149851245223e6c44f0f9913ee22784faa25f113c897512980f644a2928c68922591c2e3bc870a854708dc15147a98eee1ea23d6c7770f591ebe3bb87ae84cf08d41334265846a0992268c45309a1094e119825284a308cc128424d84660932127c233049d098e11a826288e7113c2394479889e11e235ec77b0d791e463ba87908f1f1dd43c7478d8eea1e32246c45109190d1e11c83468aa311542a8424b8466092a3cac7750f294256206909488eb113c23a4471889e11c21d4c07b0751484e3489212a3b301ec8ec51ed80ee47b207cc77701f1436603f90d8a213113c88450b38bd642ca927c4f708e949361f983ef0759492e015863704cd49262a38594a48f06cc0155245820600aa921c049015544de0f4913684b719e4117916704b549061b283f885c301c411a82fd04cd0b6e16d83e905c148fe3a48766a47b050c052523b80e6437291cc69121f145ae13c916aa46f1a3487c51158d661b6a404c677101244548d651eb8cca47aa91ac33321460cd2852c42b214948ce34786f0a46301c41cf522f851e1a7a8f8c27d23e1219e2d98594901308bc224880910ce096c23f83830afa073a8b4c279045e447c1749168a39f09e4351516b845e0ba48b54863a39e218a446c5af111a1622916c27d012a459e8b386a0a4570294876c01102210ea611a83a921d948a611a826b041d1b962f686e4873f08d41cf488191c22202913c7030b8a059c2a8522580fe436a8d3c1630b8915b62b691a688c3111c2305223845e096a8f8c22f0cf247c2910c115011d465603d823507524652869c23521a5457e117915e911b223446b8896a1a70e74869521f816e171290ec07921b9486e32692198ce61a7a90bc12b011d0e7e349839ea42b1ad42e2519d8fca467434f5205a33a1f922c8c1eb2409162e2c8858aa427114403e8593091948462f2857489171144039848a902709ec02f867f1025483e34186aa917f236c45f520d8caa156c38c520b84f648261c4884301291fae46c87eaa40f0ab432884df23dd45968b28328a40b01140555203801606ba424c8ed10920f8a900c63b0de947fe1c391daa3fb114434384b10915235611a90d29027025437e87378e6e235440951fb8e920ec28fcc1e50155448e11a91228af7011405245778aee16cc2bd51f78e92166a23bc44f08ed47d62f48202a3e718ac37a5165a2ca20223f9c8d90fe547c61c3825aa3d7113c02791ea86d30da41af83f8812b08bc04a51ef8d5e1b1a0d8c15b036147b617e9120a3ab0b8c088486b88920e3c8e591db23aa21aa8f5c4fd08e9162e2c585c4a3d3070c0f951e78e721912254c4a90d55235642888d4915f236c457862684d308d413447d38fa6218a8f2c0b3027e04428f1c02101ed)) (q (ReplayFast.packedGroup 6 0x1712a2ec5e9017602cc2e283eb040d516e864804b283d5166111822913f1515e0e381cb00555156227845309fd514e2e584e4a88b0a5c07e9444a8a310b430381cd0425513e26284bd0d0e4372a26c42d0376083aa25c607037a0842a24c51b0fb2223aa23c607037a084aa22c319288710a4375908aa07f10b40e4820e87ab03a410442bb8b7e16ec2cc42b585760f5415a5027a04e397424b903ea88317a43e18723287950fe35a84d0a87b10643c853f78bde4fdaa0fc5ef283d50ee0c6837ca86b0ffc18b9434a87301e42cf54258bde5092188c7410c0a1eb2186c31107de0c32a1bc18f23e950262089408913b172c9ca889ca86b0a5c15b54338f661872a18c545109950be0c78572a85b07040f9542b8c021f0421987aea853178c84f542791e21e7aa12c18d283d508e07190c8a8431f0c30e541f88320812a0ec419219213e43c9541b8dd60be2a0cc0e30405421e37590870f45505e3498264a82b02fc1005413852e0c6446b54118e260d6aa07c0450151503603b8262a33f467c471540b8c021862a04c18d0401501e333824e904f0be4413851ca80b01ec1314819880a0ce41dd823d06ae206415d54038cce0932a00c7430f590d2e1a581fca7ff17749b153fd82da08029fdc66b0cce1e529fcc6c30bae1e1a9fbc41921ad4fd630087c10c314fce2eb889ca7e3106483e4819906620629f7c7550b354fb638990c4a7d705b42af44e5899213929f4c5ff0c354f9e3e19378a33f220c2b0425f84be467a9f2c4230f3d4f8e1e19158a7c323d49efc87527bb149430753db88121c4c3c153d9a6ae16229ebc41501c208040bf818b269e16d404b802b23064eac0a180bca7ab14dc2ef8616a7a70374068802aa7a30cf41bd53cf8a024f3633284769097212c47353cba1621e0a9e4c44321421e129e3c4170f8617843c8518d872a46343cf53c5899213829e1c1950ae94efe2f193bea78318043df8618a77f439c102804b01aa05fc01550c5881243143c153bd8cd211d29ddc5e304094ec620a93b0a77314dc30b53b78c02185a9dac54b02d54ece1388f80a763178c9a753ab81c2080416e82d703164eaa9d7c2dd275b0b5c9d5c66704a14ea60c6837aa74f151c2cb53a581c243229d1c0e104014e862f09362a73f132428e539da4f214129cdc19506f54e6603b802aa68f18b49a35397904a20fa9cac8e710ea183a9c9c2e707214ab634592aca723180c84843e38672095c1f1882505e9213e3b887350672213a9aec43126b94e3e3488486a71b4d8c634538b90f614629c4c5fd09924e0a9c3c6eb0f414316862835aa70b1bac5c453838f4221ec28e538187e60b629bfc5470ae14df605f81fc8337066c102537b90a223d29bcc7250f214dde2a1882ca6eb212c47a5373910615729b8c5e126d94dbe3918790909f213c3d1536d8c0618629b5c7350f3d4da6301935aa6cf17749ad85b90ae14d9619c8848a6c717fc30c5361880a1744063935f82ea07f29aec10b23454d6e2ee861890fb042c1874827904e21f29acc04701554d5e44888f4a6ab1a44245535390a2239a9a8c4d10b894d3e0708206a69b0b5c14e86daa697014c92b534983f63bd29a3c63b0db54d16028824aa6871cbc1d753418cc2093299fc5e3040d4cf603e8488a677198499cc047049d49ae258926a908b4c041a88844a073197432f90388ad316cc2b490f0a10701d484153378d02096299ac161068d4cce0948092a6630be441283e2a65f18043d6532d80f248da948c6832259229e2ad92909087229c1c38842860f01dc183532b8fc622e4994c6790d41480631a9200a64f01341275325894a1882254c65f09514c463369310a613014498447058e0a0d1a8efc04b23bd0dd6028866b06ea0942991c52516114c864458584a63f013c239531d8c9e4bc298dc66d00aa11e298cc0b722694c5e04792978fc64a5a151c6bb05454c5601a8090a44300bc02d9220a6270db4128531180aa11da8cec02f0ce604b48ce808ea61f0bc4284530d894e22f2985c65f096622f2937c05324dd22f602788bca2bf19ec8af53098cc24c1e1b58250a6030d44980530580fa43fa981c65908bd4be634392f8a603195c12146bd89961af297fc33d075d211642283c8a5fb1d742bb52fba2ea096297cc4ad07014bde34386aaa5eb1a5413352f3857a0fe2866d0cd08bd4bc601c82a922a14bbe2b092ed91062252975c66b04a11fce02084950fe6090a8b6c32922da1882974c5b10b314b9e31490f8a5cb103c85a52e3836e05aa970c06f03d202aa96fc661049d480e1e887668fe7441445a91ac8fd7018c3f587f32406040296ec1e501494b6e03780a8a5b309a41338251214a093a96bc66d04a14b561f782dca5a7213c3ce52d1809212d405452cf8cda093a966c2c9049d4b2e03781e901494b26023824aa58f4524962d105116a1a72961c073096202a28fec07323f94b0602484b701512e5e1db83b1070e2e5a94ac18d08224a0e2f682048a1319e413f82588a07140c2da8508a48b1be48ea91db00424a528eac68100d61be48ea8258a2d7057c9224307860e45aa788d2831e214afe21683ae858b1c6c32240b5858a1adc05a52bd90360f8a95dc82d11454ae63498266a56f0a84322456f8ade11e295ac6330db502d605a82a2a5671a0c8b752b189b24532957c60d1ed9) (q (ReplayFast.packedGroup 6 0x428aabcc47d1f9955de42988eb270d505e2eb84dd0f0949ce3e492729ceb505c86c826300f6166a1eece2104e639d2130c33d049242943bc82608723072c10842f385e60f741c84b99aaee0f1c1e08b98aaef2b8c1df8aa2aa77182421a953a97672ecc63850998c1203e4a688213042a1b9c39781a901f64262365c4030f051b2620987b326f1188e36586230d9155d61f6954684c30cf4852842b0ef60982ab9c1bd03e155c6395819506f955be345874aaadb1afc15b556ba156069aab4c3ef05bd2ece5d98257185d559e373872f29ed55962d98596a70f17f49c35563809e15caaa5c4350c12552aab0c06d00ea07ba0bec1c10906166a0bcc17d000605e2aafc5b30b7e141aaaec2392a51427620784312812427406a80e70b6216dc42d954f0055556e3bd829d07f1092620782490e520de201bc03705e9491e0dc9246aab301b4054552781da549a94dc43501f64a6aaabc1b327695556295847d0a35554e0fa92dba5b607c28ddc5472375554646f8784aa9f0cfc8515533821e54caaa6c24703220df27c2c2571f0953c69f9935329e10f560cb83d4aa97551ca045549848e4612aa3c2150166543aaa2c07b04cd550e3049090aa8302e4a87553f830a065c01554f18bae1b0ca78553d84d20c4aa9dc8cb00ee4a6a8f9c62923e554e612b83bf1ef154de1f983e9256d54d61f983e906f154ce086802aaa630604015552f842642b40e747d38fa6229aa96c37906f60144127552b93c6277c3225529867e00aaa5cc26f297153962f2846529ca15c2a93c5ed0411066e2f6841103362264102885b0dca06140155525a476003c02490dd0985548e14f8312aa43013c262551b840a546c10352b7a16e4adc1fc551f809a4b7aa8ec07704d1546e02580f2aa33081c102804b232d545e1a083f8a9c353841bf551591822002a89c3f9216e0a74322551180f6232aa87c213042a543603a8110a5e7103c1ae92f2aa17013c23c55098042073a5c3c327063e2e1aa83c7070c89541627c853ea477131491d84baaa0701c41315501992603b45b254ff864a2fcaa7ed4d1293a03e2a7dc24705b553e61ae83f8a9ef182421a87b0a9eb1bbc32254f3864e2ec2a6cc5e929b153c606284e58a4e1392428c6c310a11af614e86bca9df03ec10a54ed885a0fe2a75c81b286953a62188312a59b013496654e78822066aa72c5bf09fd538e0ca857684c31914a6e8261075953861f982de8e1f1c3c45754df85b60b7c14c8332a9bb1cf43a3864490a3031415b481d90a2207295fc33d257d532620882048ad316fc2b453d78f3a4f5a8cec4a5233949a625c9268a91f19e4a4747f38cb21fca464c06711911b9600886e4a98717cc85454778ce64a9aa38c64b28ed518e32b94c2a8b3151ca1754538a4a514aa22c5fd28894ea61159458a61f00c4a3852a588224ea2947c05f261d1dce0b292a486770194947423184620cea358c7730d614dae213936aa893104ca2453f980e65322906c14d24194c0e0209302a66f01ac99b53db8cd6518a81cc65b20714f062e993da914f00fc453534f88164fe292fc415269d066e2f4819a915317849e0436584f2497a034c069115105861b281608adf19a42b752cf80aa4b3aa1ec5ef28794a3625b928ca27f01fc89f51a980aa46a2a6dc20728b603caa6cc205040e02cc87154d7833208229b5c5fb26d55356300842f0f59534e3958574a77f10549df479d81c250222d4c0e3286d0e3667a85c4806f23ac3d0879d0b520e34424400d816200dc00654d18c1210d43d654cf899217442d754cd8b6216e49e1c72b2785532e0dd842d07555126392878ea7330c2c18780b32731499e2f68206a3cf1b643c943d78e7e479a1ccc43524cd0e5e1cc83d7072d09ae1358212a3c717e42a294490b0d477e019864f21711c1602581ff23c6477a0b0c1610e09142602f8508a99312bca4b456f80a615ba921c4b52485531e037815f03ca073aa62c68d0de1530e1aa8242a983003c87c54bf89ea1b828b3d16704b152e632c94b8a97b039436d54b9808252e2a5dc0410cb245428bfc01f22fd52e622f880522a152dea5b89ff02e22852a5bc17502e627e2a5ac4d32967193422f54b1894e52be27a9108a9570134a55549b80aa526aa56c8cf0e31483616884f901e91f4e3e9920ca957199c16a824ea95312ec05454a7879e09a2a52c0472935528e2588594a943196c36f549f8cb64bdaa4ec68b0de9526e1659406a62719ac9895499a11a4542a4bc14b008602a28b8d17122a15256138808ea9270e741315491a62609441b58574a91f192413f869ea91b176c2068784a5eb01fc97a50db80fe436a8b2c39f0b3105ee174916522bd0036006817aa91718c401554758cca012425a9474a9131a249305487808a07c2a42c7bd0f2128965078a2d018e2892a41c71b0f211c2e38d870a89531a1c2545481949e0c5c52040cba296032aa3fc6830de14c76142931ca217442ca3b447f80c211faa3ec6b322ed51ee2278451098151e631986dea8ef19d4350547589ea11d2046c129011951ce1c48b8aa8e301740ea808aa8df02c408c80caa8db22d42488620a8d7117c42f808ea1b7434c1cf859921b551a6462910708bd519e02f915e836301740ea81b0a8cb0bac08c8328a49708d4925546386da0932a30c6650cc615c2a2fc77b0d72) (ReplayFast.packedGroup 6 0xa5c21282f92662208441185a50fee205c41e81fd05620d3c1ca44e5996a212c10f861f2bc24fdc35f941b23ce432406a80bf283e05fc20c907d28b6277c4f195011946491c2e884e510da21dca7f8c2d2caa4a1aa7fc5fd01fa58aaa0dc84b2bc2187c9fb86bf287a53fc86480bf283e05fca2d84190eea277c4f18bf3283630b49af84312caa058410783f9053e491aa0dc297283650d2af0c21f16c9175620385d4a6bf507c0bf9655289917562ea935e970f098ca81807b03d9212e659884b22722e1aabbc0fb28992e1e1db82250846100c5848b870862511cabb88f710b253cc2215577ac420f3c6374b878806108c1db8c2d170e55dc221509d8e2605b486250098bda062cb2b48d7915a4daa425d1390226277c4f1821f044a108c5b28b09109631bc46b907f2bc242748cd853f2c224022af0d0e519461054659913902262e1c61690a118920634a04909f01aa16c4b32837705922ec41df95e0accb0fb4a8750a188060ee49e08dc7a142456246bcc6f1966100c89c94ff17e6235c21894472c4253c447b8c9310b24a54b08844291af2fcca7f8cb32272044c1988c2d2bc20a5cb0888d7252a324a425c2251612087c5b28cb322721dc40899451212232ac2d885f1213e3124b32907f21ca324c8cd853f1946175c2648dc7278215144255665a12216c484f8c49289a32cc4f189df227253fc5f9944529e230b46499665299657841e18bb0accb0f9c1a188992a65421684282f6a7371cac9cd5663838201b40f95661808607b2a93c4152a4d597e83f8c40a9af17a420a80e729ad39761398e5cabab109caea565d90620d5ab2dcbb1047a2fcab2cc0bf2191532ea6582fd28990d6e1fe835aacaf03a41015655a8b654cab29c1bb03e159461688330ac235844624564f88061e128aec69122b959364448586ac970a5c18c95c0ac930a5c20287ceac571bacb15478788121e1a1a6d41f28b6068a159c8170f9e0d341595647a17e4452932ccb324ca2fca8f3c41723cd520e20b9482ac8b105c1fc56438cce1b6ab20c02100360442b1fc46f00ad58f63a187b0ac770ef41ca5365884a4d920cec04b03390d6619c8358ac7310ac86156378ae615d43938474ac6b10c431c863f0de25762b19c6390c7e1bc2b18c021002603c2272c4e5192558be38985d302e64312aeac5fb2ba958b6adb86c6a6df179c9b7562b8992149c28e5629996a1bac6164385870a0bd2b13c04301e158960d6918eac470d0c1d747d188921f42b10ccb526d632aab0fc3d70f2717ac3c9561d81f20c0c94e47938da61c843c642c58bd61e4c3c886cd0da60b12b0dc6870c8958661f383aeac2f1c8c3c656158f7a55f23e8c06b0fa24cdab09c54b0a920d1ab08c3b918dd0c161fc82a3860a0a8a8c7c4270e6a463c9b5560f867231baac7d44d0376563ca65560d85ae199c17d43d98cc2094217dc04704a10bde17d83d905ed582e3a481c323f64bd42cd56098cc20b6aa08c17528215476344951cac0f176c0ba93ecac0b01140ce560383660d1ab00c05525ad57fe0368110abfb004c00d80a4abf71c9c32252eb809a4baaafcc023002a03c2afbc5bb0a0157d622a844f0ae14de62099378abe701448a355f1809a012c1bb54f58dda53d215ac6bf056957be007819eab7f104cadf8794abdb0dec0288378abd7006400780f2abd3010c93855e78b6208548e381f4a35f46bc0238376abcb06349939408abc718dc3459523005549963618c928f030a7c06b9264854f0a9c3c055e1a2721f147e255df8cc61b72aeec07b0619576e23e8ffaabb308dc11a830aa35f0ddcae3824e857346bc15c55d78cce1b72aeac7350f45574e31986dcaba307240e2802aab9f573403d8308aa2f1de4a8b55cd861e0c243478268a90b104c3929484a21b179488655cb886a551a6fbc00f02210a8e05c82a28237046c6fb811502423a5aadac5ef27ee56d435980f8ab931c943de943c87ab17b420883d4a64f571c9938376a80310bca0055c786ee19ac1bd55c5885a0eb2ae1c07d039d570621480fd0dd617f429384c9104d102e20582b7235e1e1aa76c33d29d9506ea0d8814ab7f0de4333952ca10f17f484355bd852e2142addc045033d00de214881f006d506e40f941a8b5714742d58588a83710a407e941aab73179427f485188164d3c8d78850ab270a247c0558fab1e0eba708ce251c220a2471653b38b8216dc2b94f498d06564a799c54f0b2d384e7098f49276638f2709ce1304fe0a2c79953838bfa4e0aadbc8c1116d097e0df825eab6b1dd4a6880f90c121a2cab555b39c823e1c1388f4c9c27384c1398e22ab6311e498d804f05ad560e20782472b0556be30381cb042d56b62dd80d5017956ae146829104ee3e42713c2751c4d56a607c95a78eaa53da72bc4951cad569619e83aaab47084c03a8214ab43103c0cb80e70401567e0528e7b008a0802acec8dd2b3723ac9b54e7b808602926fbcdf71cf604b47655599ab2e333c1478cdaab2f33346ba82931afd046e6fb8ded023638e2acacd751aba09ec66655938d0a1ec2969c38525a5564602180a687bb0f74719558f8d2601dc133558d86c20fe2969c42507120bb4969522b80da48aaac5c33d0e860eb2ac4c55128bd561e03781ceab0b20f41cb558380860b5aac0c07104d155fe24886a0aafb1d0ca68557b8862)))) (q (q (ReplayFast.packedGroup 6 0x14bc22c9003194a4d9c2a04245854a01042698623118a231c88387d508c609142a9855b06923bc483f96e2891b40548068ff519025bbc04b8c9923a232cc3dc8cb90e8232b424695daade332045db8b0d01120f1c7248ff5201a02b4b778c9923a208a465956ef89b2137c801814b1d45521e1d4948703e54abe9578f62addb484c0f956eb8b7e16d42b856e997d61b0c64456e798a21c4c65356e58b721852b71d0eb281d5b8621b8a7cadbf0a341438f4aa3a314dc8e8515ba2b6118ab6ed6db2dba0a1cb6656dd9ed21dfc7b656dba02a1dfc80856d99f561dfc7d35487a90e49c2b6bd571029e140ab6acf6d050e4052af7c01b2bdd5b3eb678ba2ada7125c0ed904d24263cb2402cf6d20ea40540209301100a118ab68d031206a1dfc81656cf954a021c51856cd9cce39bc3bf8e6aa6ff17749bf51d18bbe474430a56958bba4202a30c011001e02844365215a8c21b6c3bd9214ac4b0ce4b12568f8862182494e8213036654ca7ecc7251fb11c263de8d5b0e125342b42c3b908851eae21987aaaccf1a1c24355e98b9e287a8cfd3c10e26467aaecc077224156d620c95b4ab170f34ac5542f8bd250ba8efc28b23bd212e20b884aaae30524af455578306555a9c3c429270d518e01e9462901301ac40443e3884a0f8a922c07524894e66aec9398909f109c42753ab882a4eaa5cbc1a9172d45ae03a916aaaa35a3cb4a548b8e5611a4b428574981b108c210841f181951eeb57967d25c7394c24f8e649d934b8c7648ed905d23b32971cfa52cce3dfa8fbc1c323ed3e26a3d948b0989390e12396749c6f100caa84e2787a255c26f8c18125c5049e0938f8904ee390a093c28d1c4d047e71b8f7b04f63eda08cc11b023e04640938df09bd304e40998de8ad831a54322550bad823f4227ec4fd2a155b2e1d48594ad930a2c1388f9eacd359a4b6081391bf5391672184951c893fde7fb84971ff95b1e7c08472ad8b1e1446f84232d87215422156c1acd23b4ab58d6af1ca65ac473256a1ad42399413c8e2aad7f18a42464fdb8b7e16d42ba4fd988261e52409cfb91c723df47ed88131fb15af61f683e506f15aee02f88d2ad6b008400980f2abe308ccb5a5549881e0b64aa482dcab3317bc3ca55979c263cf46bf8ccd04fe357277ed5992b2d02e605c83f89d633bf40fd8eb0a70303c412393812be15ae62519024ab33566414682911b215adea9f82049c4756ac71156afad5e40ac24b9042ad6b08dc16c56b3ad5e394cb58c4951cb15abe24e84a3203d5ab67dd8e3b050e3d1ab55c6670dc54b8e2a792e294db172c2e48a6c9d670aac1548eb2ad53442423887cd0cd20df2a6dc5ef219202cca6d56a79c7209ec7be56a58cba19841bc56a38bee2272b50c27705223e82b0fd61f08e55a7e32f8476ad3b291418b8a52ad37173c2e585c916a13e0602a8f80ad3337bc71a81331c8d26de2e585c9136d5a5ea9a82deac3f10440cb804f0401453eb0f914f026204ec6f656959e8e3dfc1388e3aab5756acb4a8279051e3892b4ad5ab1c5a09d472556938eb60dfab48c3d103e95a3eb478e2b04da385ab47c28304ee3cea205c6c3052e102ab46c0df00555a2e3339338a5c70cfc971566f86d659bab44c5cd0b9e172c5ab56878b9a172c5395685831200aab41c22b0446283ab40d4f7086a484c1095513881e544ab3fc5cd0b9e17245ae548ba91611e2a98c04b2a6159f681e9053093a396ab3dc31b1c2559e63328470aa171994a855677808a54c405556758322015ab39c40107fe100c59654f980e6011c0544f53808e556279ec36729f138660f282129c2338647a98f3d04e60a2c7084f539c320a4c13e8e109e7b385413f8f349c33386479e826f050e384279ecf9104e2392a70ccf531e7a09ec70c54e1a9c259cc139828b1c5559ce70b827f1e7553867b28e6504e23e827c0c40f009e014ca704e23ace63de47c082931c4559ceb398e3d04fa38d2b39c27f04f63ef2b38c1bd0b2d28f65258317147959be884836d0aed59b62089529a16e54a41fc566b80e60552b34c11f024e396a7d2c2eb05ce3e925b7cb6f2901599e1788fe0a4cf038c93356559d320abc7a3561784f24cda645c5cd0b96172464555fb8b6605aaa84cfbb1c7607847744b6f864a0c7c1938b6e94870ffc2018a42a9e717cc2c25459803254228cdc5e924bd43ae00d800f03491c7638e95fa9ab7179cb0b486da1c207d21c9c83d0725208e19c96488ec7196c33187628c3f17a4a2c44e580f643aa21bc4e50eee578430489e3086a084c94e861f086e10440c6940907a242dc0599247008607d221bc86d29e63f9caf084e50eee534407c8435253a1824373965710da53cc4f1861f042606cc1d29655082a0fecabe8307086e1bb46ad900913be208a6adc1130dc2324c8cd853f19662fcc3618fd4886f31bca798cb318922fcc6168bb1086e1dbc14b82571ab60f8ab2ad0b707f21aecb2a82a2accb17a42b95657886a1ddc20c90b72b6921b6272811310d95956411962b81ce58860c582008b4b10d4abe8311039d0e961d285a4ac3f453c6f8812f1c71398e0948e62aa0f087c4ab4df7802237daa80c1e90425506eafe9586a50f011c05250aba156541c2e2486dac3a0cca425c6d50e421e3a411d53329391c26366961e8b4b0594203c709068d0be619c840703ee) (ReplayFast.packedGroup 6 0x3714a588db69a6f1dec3bb96d69a4719e402f8d77006a19348658d850d42193445a88b921aa1f8c8f088a7262a154c69181d100a20dac0d1815f03ae34da865c64d0ef21dd41b6866b0e5a154c23090cb2651481634f92051d0d36fe15296d50cda017c6bf868d1bae5c3467b930d1b7e04e40bd570dadaa1a346eb82a500be35fc095817aac371dec3bc84512c355c2e2699709809a0b2409f9196a173078c85c570783c64c52b82c77b0b8616f42db8dab1b3611448ae5221805e127499490b9117207443f18809244201d468841e183c234a2b81c64921715c06017803119cd5bfe1748c0eadfb137c22f56fb9aca35846b194b11ad55bce3bd87752de55be63bd96f78eee5312b7acdaf1b42373434696d4ade70b2caeb56f18c9a1a7298ac4a3262936666e4849d19b1350e39a8d991ae20e1c6a156ed99b236bc24b8da0adcf368424f8dbcadb3357c6ca96d922bd5b8e325869cadbb36bc24a8da090530ca4414882b0df222dc99b869d0c9635bab6dc4af07015b666c6806b1abd5b5e34686faadab1dec3bc8233089e19b4322511f85c61bea84bc77b0eee425c6c5921b298a365284bc4510ef61de411990970c8a19c4346925d223e369a92ccddd2436369284bc6670cd6425c33c92591add425e84b92931bbd5b4e33b86791ac55b466e594751b795b3e6b38d7d06ca3442b2dd3110a664c6a19dc68104da0cec84694baabb709e40359166ab4b3aa424a8ea6aaf3019413c82e722cd532e1558e8aa92b19a4b4a5487a8b2543aa34c7b927c950ee54186c314e11b1e35782af0d8d4f9e520832114614bae1b591b4a2cf19e48b352b9882617849f3515b8cb2456a938c36d25d5428e20790a32ab61bd28fcc06f008a47e28e8d1d12099485e3ff9300a40f1244402c2451009417682e904ca3a339bc24b9034a0bb40d4249905ca2fb132c282400d82b60032883c26f1f0d41c60178277242d3eae01994949e5b0b24967408d805e0232743c05f04ee023a462c2c92a3d201634286aa8e0b1a048be454189be00eca349206891b11f472c446386aa3bba22dd35d0de9091633086a90eae1d3c46294cb048a2e8c1e383bf15da314ca1d8b4f04464e4463f42458ea61d3c3ab86a90cc2196c32f8705048a5b4422d8805299623143a9874f0eae1aa4330865b0cbe1c1412286850aa65af424687490e860cf41bc83eb08c63a1c3dd87b7087a44e4657854123a248d4abc4e8786f20facb5e90711eda4134b6e828109263f9c82e814f246912361df8553091a3a1c8388f6d2dba09bcac096d89d0f1eec3db8c6f18ea231e2ef93f488b7201422d845929961d3c3ab86610ea61aa432d865f0e0a09145d488c72d9a125c74381d1220e2e6c21f904d2426235479683871f55441e1c1874325722ee442287b71ed93a1e7708e87154a5b3c3a196d323a22ed2463d4cb0eae1d3c33088c52d7a0df43548045220e3b844638e86a20f1d3c3ab8661118a0df4a1d81e51646441c1118bb0a20f1d5c3a786612d7a197c32d86a90c5a1a143a985df23a24fd49b194872b4a1d2a402c7530e9e1d5c35486610cb6197c3828245118a532c201837d02da1cbc402943b1c4e2d6c5d685db077e318c3a48743067a327c65382490f6e17ec5f5965b20e24f9415788ef0fee07f2402c7530e9e1d5c35486610cb6197c3828245118a532cb5e86471dc23a1c3a1833d04920de41f58805078e2c3c55b87b70642596c8388fe7055e5b7491a81491d7d20165dc8b7d0f6e41c436188049dc30efc1e08aa49d0f2e6c1e38ae4918f02ac03780712b4923163a9874f0cbe3a1c5c988c5299615dc1e38ad9031e2d041119367189123167438b930ea61d3c3ab86a90cc2196c32f8705048a3b844638c45187e0efc61d87432dce1edcb688f6d2daa41c4462855b050209bcb668f091fce5b6402296d724e13b863548e8717261d4c3a787570cc2196c32f8705048a532c1df8c3b0e86441c6284e879dc21d4c3a787570cb61aa4330865f0e0a0914743874f0cbe1d4c3ab86a90cc2196c38282452bb65b6c5cd83b9118d5b6e3a9874f0eae1aa4330865b0cbe1c14122874317721edcb2d8351118d596e3308f6cabb7197c3a785770ea61d5c35486610cb61c14122872f29960ee41e28b9b154a1d243a1818f175e2ee459185fb0f6e425485e93e49dc31d4c3a787570d52198432d865f0e0a09147708bad0e264ae45cd83b929971d4c3a787570cb61aa4330865f0e0a231c12252b98e862ee4883c7b720e93b863a9874f0eae196c32f86a90cc21c141228e878786231eb6d900c8e0b4fdca248d5b10961e3c3c9878d0bc2231c5d18b4f187e31ec5ee8c79078605d411e80c71dc21c1474348c7918e2c8c5c98bad16fa2ea40ba80c708b23bd43828ea6918f231c1e183bf189230ec4628743206a40563dc8c50918f3fd47a888c5047a2fac22c8be2918b311422c8c428c47596c624454199361164653448d98c6116462d446387ca0f9c909913f075509163a9874f0eae1aa432d865f2de22edc33086310c5e191c342824507860efc6278c7306fa5af419e824908c60794ad2948700e24ae4b3b8105041d118e5db8bf906420efc63983c3189e0cf4b5694cb065d0916b788c811fea3d441228e49092e5bb47fd4245a01a40447fa96f119022edc2468a83064e3eec19a82451932)) (q (ReplayFast.packedGroup 6 0x3722398cd690e5e0fc41fa8d91075a09ec1c48b9a8cfb1cc46e6867d0fa21dec3bb86f70de20b8c34788db116623846b0864d0d35238633e87d111c2433434d511199ba5bcc66650cd8c9a1924b8c48db91b635ce3268da091b71f448aa80690df2359c035961711b6142466c80471a7635f46c7814f25951cc623d83b50e6235ca838c051260d35ce39787d10eee374c3cc8c8309821d8405787688e63241c39786e7076a11ec39886970cfa1f442de85c11b4216543268d730d3622d445990d522aa01a469d807b073a444469488a70eb6373a6b9c9071b42193439886290cfa1f443bd85c30b7a16dc3ba85c11b1e35cca5596f30db60e346be84d300760a3c8664d738e5e0ed43b387d1120e372ca3b85171a2222d486a8da10c9a1cc4314877907d616dc3ba83f506ea34a49d9803f0e5a117c26984df19ea4c9c0598141059208149c04907876a372247cc14f01591cc633e872f076a11ec22487d10b7a17046e48da10b2a193439886670cd6372c6e786af0dfa1a6c45a88b3115e455411780691ace1d9c8948d3a8e6319343e8877b0b861de42de85b70eea1ddc2e082330c8a1cc46e594ab0db60e34269803b10c6117a398c6af11f227d44ed873124e50ed648383b51ae641c4330877b0ef208cc35386451afa16f423d85c10e5e16544ed85831a7625b413b828d1ace47646c750719ae6241c1da86610ef61de411986a70c8a37443ab8d8f1afa0a344b64d8984f646026b9c8c52de6241c330877b0ef208cc3538645002e093c16485c30b7a16dc2e089c11b963684697c4df0719241e1da8d2f120e41c4330920f0fa20fdc1f8880524a20c2c5d18c0f0eee320c0408a6b063a56546c3875f0f3235cc13b8d88920f0ed4330920f1a5e1f4411989071b0641c6462853c920f1dec3bc81351456241c13b86450d1235b2697c661241e0ed4030847b0fa20fac2db93c3028e0504103912d0d121a14a588d831ada378c67d827720e22c643ef81fb0df234bc04a93092db152c69e187d10eee52c4a69c6eb190552c60858c0ea78716f41f88214876b16f41f88cd9076a3e960a28214876b336402383d909720ed22cfc30b2dfd0ed67a980ad015201bc2de847b0cc2483c1fb83f10b822014928831307a214f42cf88c50769345e1fb83eb1a2d2a4e353864491871dec3ba86da8fa32a4c46196d50d0a1a24b00834909224c443e88d3f2612374466c8d8f1ace078c46c48c38fa2230cb7648c58b8616dcb7988c50a0d13fe2e185b70a0252ac27f4d3f8b6e1704a694a9395261f444618d991b612a4e46187d119b2287624e8dae940f2a4c9d48a070436287268bc14b029e0b72602cd0f22112e5e2868d168fa30fc43e8806d0b7a2e1e0378216876b0ed46c185171a0d0ed61f883f5076a2e1c69f85171a012e1e5cb8d051a122e1c68d4b97972e357c6b88d6d0b060e2c1758c04972f145c6ca8de3170f09d42c18b968fa3230c24887d1089e18bc31b96dd0d5637223e8c491008e02a41fb85c30fa24f0ca4b814501791f460238491015602a4461877b07ee170c3bc83eb0b7a0fc42db83f50b8208cc01581592dea4f0ca4b81452c5a59dc0b581e9036a46bcae395cd05ba19145c394752dba36bc6e48d7d071a36846888d8f1ace1a0c7d2803b016209d411787d0a787124402380ab118616dc2e094b12c024f0c98856fb9b5e372424c96d0adeb230c24885c30b6e52940a781490a0a4424a58cda11b5e124c6de48c38922170c2db971711863364a7c8d2b296252940a781490a0a4424b7354b18922230c66c804700e602aca7c845107ee170c11994b127f2051405e802b2c5a37c4936562d87ee0fac12582510cce0b72a58c4912e2e230c66c8d2b2dce1244b8b88c319b234ac23d83f104664b3c33696d52d821a348618d7d2dea359c6e294ad85d22e226e2c2791af934ae0238073015653e4b8883f707e208cc6d192cf0cda5804b6a859d22121e74b60868d032a03946b48dd71a5633dc6e28d7f06160ba40fd8b389b8b053c6874dbfae2208cc33696c11ad24b3c6bf82771b7d343e2e185b729363cb428248c3ae265c5c24884a51b8a343c149827f118643bc6b048c388a211ec3bd85c30b7a16dc1198055259e19b4b0096d522124c4415296c122ba0d2434684d30aa65bec6af8d711ada4c4c8f78d6f11861bf4a564d0f88f608cc6d092cf0cda5b5488482a52d8219c434684d32c5a3734b6a86710d3a017c88484d3259e0a9445a88b3117e1be48f7847b29623704a4d8d0ea96352c46e5562dadf635b4357962d22d15c666d296f31aed3716b8b847b09223684b0093110e563712b8bd71309465c5c248849f2e323362b87ccdf19960fdc1f8830b199a09e4b87571984661de43bd84510c8a1a34b60804729f2093c15281131b7a37340a2814f1a2235f46b3827900ca05eab8bd71309461244973807319b15c5622883f70b860fac11994f927f202ac0a780bd05ba00ac6f8824aae273724b88c2330cc2586ab87c2e917015c3602e81db26292bbe34a807f15d7131487c4aaf95de2bac3618aaeadaf00d495856c18ef61de422896c08d8b22fc38786c4abaf1dec3ba95d70db60b542698cc1007652ca992c6c1000a22ba6efc495114d370e34e93251b8936b632684a323c1343e6bd836522be370c6d6932d1a1d3716324864b1bbe) (q (ReplayFast.packedGroup 6 0x366c6bc8cd31186218c3e88cbd19e60b2493891b51b6e0dac4538d26918700d433986490fa23634149925d116a22e486a87e3197a52cc67984d32e12343402d97069163096c42f8dae911b011c2de83f12ab22e1c054485f8b7a0fc444642e19b7a001c35f803b05c2011c03984af29f2051468b97152d7e093a170c2e11b4119f617485088b3f16f42e090da85c336f401d80070cfa33643e886490a820c5437386bf0eea1ddc01a8291243622d445b88b921aa20ac3f194b310be0b8409a859e90bf1f441fb83eb05ba4f6c67e88a719ce0dac9a2467d862a1a6477e867c8fa70b8c17492f5199519f63bb8bb9007619f434a88d500fe514486e467d862a1b9c1fb83f106164e122cfca33146a1b0c375832885c30c541fb83f102260504743808f061e016c97a8d048077096c6d7400784b61f441708d9b1b6652ac33396f319e635e401d859f1b62001c669804704a20d243e9828f1b1a02bc1b58db70cfa349a3e9d4ab19e600ec2cf8db110be36d43e8921b116a43543e9485f800e334cb4582a5295633cc01d859f1b621934b798d790fa22e9426994b310c243543f488b528de34341838d6304f24ca2003d4ab19e600ec2cf8db12de635e43e8877b0eee0a440958007243636d45d2923309a6358ca5987e790be3a1a003c64d295633cc01d87d1116a22e486a87e70fc622c42309333011e0a942a981d1000e01740648d3903f205c4af98d268b3f5bcc6bc94ab19e6199c3e8877b0ef208cc461859f19a604ac5c18d630d1249443228535122d2e0e095877b0eee09dc02f8e870fbe1be48af947f1b69167e6bc87d107ee0fc425c9269241e358c2cf8db485c35c441708dc892cb09dc095805f25f63a1a170c77b0eee53141708733ade6372a170c2330e662594b60866721de12bc17049658b7a0fc44b28d5d04fe223488849658b7a0fc413c8291199622362578fa529f11cce399888c91631f44a03870f005a52d2446c7d107ee0fc41198da51b4e35dc33396c11ac20c2c17488ed1706017c2578cd08e6711443e8877b0b8616f42db82330e66223492c921b2956199c67d96c122ba00ec6b690971bc6432ca388de0911b19343e892191b051f4ea5984d317491cce45a90d50c9a1f445d184af1b96199c5d295d709a600d422f470f8ef61dd4b55467d8c9a229c3e990d50c4a4a8a12dcce50ef61ddc4b2947f0e6622c426c84db04b63754a558cf684b7096c4b287331162136c6ce870f295619f2387c96504b61ccc45884db1119096e39988b109b2136c12d84ff0dc633e4b84870e9163096c27f847b0fa222c2680c77b07ee0fc43bb86f10dee1a3c184488d911a367428786770fa234546c58d070d1e0a441478cc31a1248c48948d1b1a02474c0344d9d911a096c23d83071b3a01348f08d5d0522476466551e1809a223412d847b04fe09e466691d980da04f4a544d9d99da09e46754d8b9a26341c13c8d04952701b402385b7027a461484f928692cb143412d873309fe1f443bd877904662e946ee84d912ca375c33089c1152631e24b2c7330a1a096c27f8ba51bba136423d87d10d3222c625d8c788e67096c27f877b0eea22c46d1866112ca096c6ce91e10e661afc4588da30cc2096c6ce84ff0ef61de411986830c8a362c67884dd1381362e4588da30cc208cc3bc877b0d06191400b8251049e0c1c6b0917f111a096c27f83f70b6e4b346bb827719a204f4943909f2a911cce12d87331b391b8e3bd87750cce0b2c37148b184b6367444685bd07e214342878da71a160c1c6b0827d04fe09e46c58cd11aee011ca8088b097571bec6d349658db63692446c7d11746259444647338a1e342a360d1550df2112411791db0e0a1ccc39a87c917761b045d5496592ca096c3e882330cc247646ce877b0ef2258c322868323c314346d351d98cc21dec3bc82331bbf25b4549496584b613fc3e8877b0ef208cc6ef91d90cc2339426c89651739476612d847b0fa2460625d8ba2a2a7372ca55838c9bbf096c27f8ba51b9525964b28a929ae70fac2db836b03d6454c0d08149040d339612d8dbc997b00ecb7e4ba58ef61dd4b2149678a1a3772483c50d19f5223612d847b09751c3e2878d148cfb143c672447f8dd62ee21dac66b06ea0db49d9872c85c333741488d8084b71f442db85c10cfa2e941da870d120e36846c78dd10ae2096c149827d051e33646b38d7d0d2649dc1708dcd0a2e344212dcd8f1ba232f432586770eda1dd494988b5116622e486a86f922aa1f8c6ef847f1a52336412d8d670d262edc325867708921dec3bb86f11b9a2ee4374843d92ce1c3c5d6425b80d647c412d87051a760e0c2be94c6876b0ed46e48d73174a19f48c088b521aa10f223fc677006a4784b86847f08be15142fc84c90ba2223221ec7d11b42363c6e88dcf0cd60dd4694874d007e374c22f8d2f087a35f2697c5c30b7a16dc2e096f31a5d460633b8dac974b19f41da847b1b92374433b87511b9e17042db85711b42372432687d10eaa374c5d28d2910c6229a5d2c7d10eea41c41b593450cce372c3bf8c810982345c8a94b9f974a2e7c3898b8ca2a7011c1b581eb2bfa068a866c013001e0e740e74dad8fa21a6a38ac64d0dfa1a6c45a90d5119a36b4230845d0e2a4c9466e4d2f9b964b3469748e18a26213246dc3ad04f6454a33ec3b50cfa) (ReplayFast.packedGroup 6 0x14346b1454184ee05ea27fc0050a42343c98d839f180a10f4b6a866d089e08cc35380810ef6170c2de85b709865b048ae87311bb510f604086bf0a4216f42db869908be185c21e445f800a19b43e885c30b6e17048849311180a2e8c2828efd24e211768389210887b1a640408521000a580433692cf0466130cb60843d1e5a096c5d885250a5a2ea40728a30887b16f4002844f046619b42db877b0b86020429086990986457435f96010a0a4c6c1dad11b073f001433680550b6e1704a4842eba0e215d212dc08107ee0fc477e82912b2d00ee6bc80078a1a360a002c0070a420014040803b2e222bbc12d803b2e22001400387d1073e0ed432482eb1aee358402f843d215e0b8c69b8da685d7001c12d87d1000a00ecb88839f05d60ed66d18d7f1ad200d432884d902721f9c22f439f84b600ecb8880050102001c3e88233073e368c6b480350ca21364117805f08be217443287e508ba023c13d8d91076a37642bc8dd70a8219ec27f457988a21dec3bc87770d1a42fc32245419a2614446eb44ff9b461944223852100f213fc6eb86af0f921bf46ed869115d513fe1818d3688bb00ecb888005000e148427f8121025a344cb848cf6873f096c00280070a4213fc3e8877b0eee19241cf8d6104fe523c21e88b305c61be422e84dd19e24b34b8486291a164a3c5d5445d80765c440028081000e148427f87d1098a2e721cfc00704b600143e882ebadae435445a948f1acd0b8613f86790272481212dc2e11b9500961748964800b001c29084ff04b60fdc1f58233000a1984b888d9b19a6011c99d83d9073e0b846d982dd09b20bac6da8a9300490bae3bd877905d50e7e002825b2e22334c99d82a51b361984003852109fe1f4411986e3259a36cc679865109b232f443088c10ef61de48f78db505d71a0c4e08644800b096c0028dae804b14446864005800a372401282e10ef65bdc6ee42e1800e148427f8ba4804b001c29084ff0fa208cc0128da52956199c371870f19e25b046bb82a51ac209e409982e922d9009633980070fa2193434d88b521aa496c2e185bd0b6e17048a94005800a33646e48da1004a01cc11996c10cd6235434a90dd247e16f42e090d322c9009600384d90a4213fc3e8802505c2359c6e286790d1a19243bd87770d3e22d486a92b10002447c8b342e19ada360c13c8ba8804b001c26c86491ace001c29084ff0cf2009413e8ba8804b001c3e8802510c64532012c7d1007e218c3e8845d0aa6363c6b98d28800b001c3e8800519b6334433982e1199a0bac660802524b50bae003852109fe5c242888cc285c3001c0028cd109b2111c66d86730c921b9c35f84510a4213fc3e883f707e21dd41fa85c1062a1f4c2a08c1719822ea464c82eb0616013477e807921a60e7c9cc83b502d6338c670836b0e2a1c4c6214005800e114429084ff0fa20fac2db8233008e01cc6e48649000a0b8426c854105d615e467a42eb97520c5437383f707e20c3c97a8c1705d6362a170c3150c9201cc373845107ee0fac1f885b705c215e41878d0b25ea55e46b04579827a02cc8c280a5005605fc10242e1862a1afc1fb83eb05ba33c426e82ad17c500166d082e10cd6372400384d90ce619243e88dcf000a1174012d0d50049001626c84470ce6192435787d128ee22d486a86c5000a4ac2170cdc9008e001c373852109fe0fc43bb82332d82093c17082c91aee430c26c8c9b0dd6305a170c047049e0a9432480070fa20b8467884dd28ee56dc8f742e1808e093c15286730c92001c3e884d923de22fc012c8b5254d001e12d8dbd000e1afc17080250af236c442f8cda8af35c4466984b92676345c446402585c236f4003825b0fa21dec3bc85b70eea170411988b11b3636c422386510cc2009498483b51a4e15e46db88a70ab62174461864513a61dfc3af8dba918719c434186850d1236d46dc8d630d5e1bf411787c8804b096c46186a704b6363433080070ef61de4119864512da08cc3bc877b0cc2191400b92df005200948bf825b1b360a3413d8d791ac623148f692cd24963434679832b09be045448548c38fa244b46c683f107ea1a143448db911b6358a458c2e12e25167e03792dc85c3096c1708dae887b09fc02f916685c30b84b7c8dcc85c30b846be8dbd05c2167c46188b10ce6001c66c8b8321aa10f44b54b8785262e8a4b5c0070c92096c3e882331b1e0a4c34f88b30df225ac6d4866b2d825c146c48d6092d71f4401a94b31b9e19ac697443d9b7a001c170859f0ce622c466c8b830d5e363c324877505262edc38685c10b6e15c44b5843c970719cc32487d12545167e46188b10ce6001c32487d1170622d445990d50df22e1c1da859f177633446708cbd114e33046728cc497770ed486a80070c921f445dd928f1ac235bc65e88a719d63484672c2c925d52eee00386e721aa339c1da86490fa2339467e822f04fe2eec2844cfd9ac2341465e807923ca33aa673c6490fa20fdc1f882e3062614246b08cbd006a33acb8594b299cb19246b78ce505c614221dac7790eea0ed2672cda91a3232f403c91e519f92eee17186730d5e1dd43bb8ce50eaa374c3bf86eb1775339686a864919ca1bf44b588ae99cb36ac68d8cbd00f2479467f4b878fa233342cf8d5d04fe348a5c1c0070c9236b2461c8b10ce6001c324825b0fa2))))) (q (q (q (ReplayFast.packedGroup 6 0x58041f583f506f6065496794af07ee19b445e82dd11f25b543e88d8f19b22e8c344827b1acd009613f8ba2800f009404080052daa001c0bd86930076023ca4d8030807700ec002817b2daa1a2c34880810fa2096c5d284651745096e4b38db282f7001c01d80250d32117c00240318062357413e8d74811f35ac13e8d92800f00ec00380050cda16dc2e080af05d500ee002866d000e167401d877b089e1de48bb808e8267185c3e2408f9b9a14346d7403b8a42001498d8d0f0cda001c2ce80250d325b541fb83f1011e0c2c34b813302f600ea099c72f0e8a04ca0bdc005004a023c33680070b3a09e42a08d6282671db43ba8777175a2ee45db8b89175e174c2fe86eb085215146da8cbf0f46142c9ba408f8a42001498d8d0f0cda001c2ce80252daa58043e885bd0eee170434585951b5e35f46b38dd100d609e45d788d317721cd46c783cd173500c613c828f1abd00960038005004a12dc6e44025800e009429080052daa580402a87d107e20fd49888c050062023c6d88d8d0d0a1a246dc83ad1ac60e24629408f811e0654055806d1a0215e2047c3eb07ea1cac1bd4031800a4c4488480070cda1704057845c804b001422b84ab1a55001e04080050cda001c0bd90710266023c01297111b7e526c6ea4025800a5b5433887d11b6636c469394ab29361a0c344803119e635e46da80251ac5023e09980050cda05ec838960106da001c04096d50ce24b3c152844f0fa21dec3bc808f1b6636dc69394ab2936192c0188cf30c9235e414882e10d3a358c45b88b922ee20ac3f18db50652519498782e31a1a34e41ce940c811f05ec2908005011e343c1cf931a811f08cc002866d2d82359c00296d52c0204cc119866d2d821a6412d86490b7a113c2db877b0b8645740bd836d000e020433887d100be160404787e31172370a099c005000e020496782a52daa19b43e8823319ba334ca55949b2e225b043468cc1199a336c6658cdf026609e43e9916c82f7001c00296d50cda113c3bd85c30b7a0fc42db83f504660b940bd8cd3199e5c44b60915d0d1a336c66583ad19c60e24b87417b85ca001c00296d502f61a546bc843b1b1905ee1728649000e001496782a52daa0ed46df8db11af236346b18683051a017c0bd8db4876b0b94324800701020014b6a86710fa21a6477e84ff29560ed46798d791b1a358c017896500be234c1748db90d1636d21dac6990c920014b6a8671259e0a94336844f0fa21dec2e185bd0b6e08cc8ae868d087a0ed43288d751b2a00946af46519ace017c4698d8702f6378a27fc005259e0a94b6a8db31b0235ac346805f02f63772172c0810e65001e0408521000a5b5423d8007180a526c4b386830985001e23d8521000a5b54b00866d0b6e1704003868909864c441728efd06da0baa172c7d11745001e00296d505ca13fc6bf8683000d13fe3e880052daa0b9427f80810ce21ddc32886830d1637546b494ab076a33dc8e289648ca31504002866d0fa21dec3bc823304ee14346eb8ddf174513fe66d868309fd0b9617284ff0d32001404096010fa2018412d92970c92023c01789072956259a324c081027204b46c094ab19d915062868d6c85cb1a6404080052daa58043e8868b05ca018412d85411ad63574a558139076a4c5a2a0c0052c021a6412d80612daa1a2c04085811afa1f4409c85411d0d160634c80050cda1f4401883b5295641bc69688d320e2364a2a0c7d1252d0ed6002866d0fa200bcb80907108790b9600296d50d161b9c22480810ce258041a492cf054a19b43e8876d19ba32ec6668ccb19c652ac117827900d633044698133199e0db48388ce1198a1bf4a38864b105222d445982e5119a22bc8aa87170e321c142e985570b02142c358889281030014b6a866d046602041da86510cf619242a08cd28c93333466d83f707e25b043468ccb19be0c2c13c94ac8a83001496786bf07ee0fac1da82dd0fa2113c33696d50102194433d8cdb0c921a6c0598ccd0ce21dd43bb847b0d8a332c2a082792bb61a2c34f82e319c622cc43586c1198e0394a8646c5810219ec002866d089e1dec3bc917709fd1a6e6668cdb0ef61de4661957919961a548bb857919a519ee00292cf0d7e0fdc1f583b505ba19ec34d8d008cf7001496786bf07ee0fac1da82dd0cf615e434dc0052c02015422783f50b8208cc34d467b800a4b3c35f83f707d60ed416e86c50cf636d2362c005259e12aca7c80e5221119ee1da86bf000a4b3c1fb83eb05ba001433d84ab2c02015422783f50b8208cc2888d0d0d3701b409e80b3014a443c923953102d519ee00292cf221203944464651800a4b3c35f83f707d60ed416e80812daa5804b8886830a8212dc946931101ca02b40ca8d3e8af3143c5cb43b58102148400296d5180a0ed425b97110d06150666984ff8a1a337a1dac0050a42343c98d8f2d180a580422783f70b8616dc2e08233076a13fc2618143013202f4a4544ff876a0014b0085211a1e4c6c60296d507d616f41f883f5073e130c9cd911b0e8e1d14943941b00da085a22fd11b2c010ed600285211a1e4c6cb00866d089e1dec2e185bd0b6e08cc8ae83b4887b33dc6758cff2d7633ba040c0810d7e148400292cf054a5b5421e84ff1b7e1504261845e8a831a0c3448dcd0af215042868d788a83017c09c85408af3) (ReplayFast.packedGroup 6 0x1ae089800d136601ac25c855508be15622bcd25312b915ae4fa87b713dd117e31e862f08be41fc36e44458bfe1652035c00d13661114228844f097614cc0358555922e27044f785550f6e27d42b2d3f50bc6156610f895c8aab175c227845529e225f4112821f127e25749c8942f2852178c20a89ab139e26744b68205077e0ce484e406b88a611543ba85e100d51116228844f088a14e425d45138e5a1daa222c00d136510f6142826d1f410b861708fcc867717fc2cb41e19f9e3d141578e9482b3180c064c5e30c31025621e8094815f0aac19d406b8c061712014c431288d007e2d88204802f0e24422400d892218dc31786ab0aaa03240028017003e124401480a90c6e18bc22792d90ab200348158f9504f20562006c029002e007c24880a9089e15642898145292e0324002862f0c6e4b642aa80ab04a20d240e88113088a12547d08eb71daa08bc035868103c209d480581e9015e0dac79390651e02156c00641e183c23b522acc0170192001400f862f0c6e113c22892d90aaa00a424880a90226407c8218f99093e09e433c903d292e051475481e11da1155600b801f092200a40548451089e15ac2aa901f1f9a410c0a7849f2079150676685171fc1032624886370c5e11442a080c90d56410a064c4510a823d7c227901f0082005c00f8029092202ac0e880a9022618dc24f903d292e053c0a28ea91f9a3b44154931d01621ff440086f90fd20d940648f9903f609a41338ef707060b8c0f287eb1e3d150600b801f092200a4054844f0a8215ac2aac513029e3f7424a8fc88a83124431b862f0d56005c00f8029092202ac0e880a9022618dc228844f0a26525c0a28541092a56947ad8ecf007202c4154931d0ffa200437c87e906ca03247ca934904d2099c0f2838305c61fac78d45418c6e007c227902b1eca3adc76a82a906763e84a2682688a27144c812849520a5144e24c8493205500a624886370c5e114422780290d565aba246cfc9092e3f321b6c7b913e90ca6020915a80531594228844f06da5acc732875923a200a419487bb13dd00a62a084910aca113c22896b31cca0db43ac875d1c921c8c392853b0c5e005c8f382531c2e00a4701834f133900a60148017283a06921b6c451091a276c1b6863708a215042908e6b1cb2335466b85790aca18f422a85811cda16542f886050de239a44f189cf0aaa15644fa87990a264aec89e4581889e1144b5992071cc90db6317844f08a25acc732863d08aa0db42b885b10bce1b6c4ed85950ea65b344f74579889e394a2b2c565089e1144b57856b892218dc31786aa8acb114472c844f2dda150422e84910aca11f429e85df26c6276a2b2c4511cb2113c72996ed0a82117429b856508b227022b2c47d139e4ffc4ed454188a2113c2a08e531cb2124c72d454188a2113c2a0849b0942407a2a0c451089e409424b903c89ff1d342ca44618862085222fc5df28a9117622984550c22184c2e2443da11a4c021dac4a31cad0e7e218821286db1794afa43298c7a18dc31786412a550bae29289c0824f1feca67411f824e047a172c0432a4105e60fd81df02f10b867f285831e29096e314947882f705cc0b78b1c822b2e3c58a81711535022e08a808a80bb01740bd41598cee044c023815909221264812814b029e05147538fc91d9e07847ca825b08763fd212dc07125c24a120f0c0b1101905660238699046611ec12d90250976258c170806d027a02ac7538103248e00ac78d850d02b240bc1838f9511923fd42c8934916320784a04824a85c3096c767850f2049096e0a78fc902963a9c0a28ecf0a2e40bc0588677008e044c12d80991d9e368494e880d217e3e5434792d884b73b3c4068f950d1e01c4ac080ab037648a20f0c47b03c23f2434c80470466409425d850f1d9e01b409e8ea708763fd44b180ab0b224f5c9a48b1883c31a640a7918083130184019917082f700cc0ed82870121048e7328e17050a38ea047c08f026a048c6fd408f9d9a047471d4081855200e426e8241229651ba01dc4f50cc611c42b585650f124854308853a800f01042304005800e00146de4025ac021cac9884005800a5804012872b000a5804012836d1b1e0dd4988931b096a12cc25384f709ea33646e48daf1b965c040f082932e0500960029601259e009433690710b6e17042ba965b26224c6c29a952707a2281a012c005004a4c442598dc9000a4b3c012931b09ee0fdc1f584f505ba0c5498884d3096612d415296d50fa200ec6679111010209f466586930ecd0206670864b0ce24a4c3b388b50d1622fc8f78cde80770014012931b09ee4c442538d8f0526373c6d78cf50c9600bc85c40259b1e001401284a7096612d41f5960107ea0dec0c481952daa00ec0408f2d1b9233641498693154a076c6e78daf1ace33d469d864b244102060028025096637240028025096a12cc77e96d500761a4c34584a70fa2020431088b30df2023c6b18db528ce35e2047cd7d1166018437c8dcd22be359a040ccd3199a337c665806b11d900ee00280250966117a012c0052c020fac1fa837b032a5b5433692cf0fa20fdca5788bd05ba00ec6e480252236001496794af07ee0fac33688bd05ba23e43e88b87000a5b5434987d1199609f45d1402587d60fd41bd819511f23724667911b0d2600946af403b800a)) (q (ReplayFast.packedGroup 6 0x35641a78d32800701bc0554001933a00f400180010a12374c3ad8755131604cc50e8dd11ace5be433a8dcd059a19f2099c03d000614245d14001807a000c0998dd305225be428480050eb61d544c586e927f2000467f8d7112ce3562000d6f913160c541fb83f10616142400286750d3a22d40009105035e3512000c67507ee0c541f5800505ae01cc4c596f9116a22cc88286f906ca470c3e987c90e62202498e915119f600048af4809845e00146aa8d5705d21abc37e896f115d1f4e1fb831507d6001416b877b0eea258c36e92f10c520e046814731800a34f46a981e9263a233467c46e9862a0fdc1f8830b0a12337c3e98b888523000c01e8dd305221d6c4c58cd92dba0124b698509062a00142e185bd0b6e17046a7869d116a22cc88286f9263a5b3c1c6806d11a51a860028d4f05565b44b6e4291800600f40998dd30eb61d544c58dd10a120a4466c4509800a0a1413c8d44852317042de8595000a25f445a88b3220a1be41488d4d1ac64c741b291c319e6343469c814b008601b40f480a68523455437c831500d2359cb678d3b028a07a492241afa63a33aa01ec003007a16f41f881af073a084a0d7c1af0b7a0fc446a8cd9026a287410a8a2b021650320d7c005050a0a44664403d862a16f41f8821300e20fdc1f8803c8007000c6be403d873a07a4a8187310159000e6e981330fd626ac3ad8755136619e41398509007a000c66c403d84e619e400283eb00be127401984a31ba236bc6d096f91b9a00f49478259238634441718d3b028e01d419888d1232500f63ba880b0df24414459915122d20a94a5f8dca800716f42e088f9029e07440f481eb06660cd42cc82e3054a1a84405880f220a1fd48a88001000600f46998d1d071e06ba350d33704b2019c9368d388a13003413986790b7a0fc43bb86a1116a22cc45c91050df21f8c28482150426051c03a913719c2518c662815f03ce202466996f90702337c31c86e911c2334402995328a1309cc02f80330a123eac44f82e30226444a4d9cd670b7a0fc410a821300ee0bf4a4949ab8eb6262a4cec93f1b9104ce0998dd293170014327864b1aad25f699486a10cea35c24b6ccd9094a36f2099c5bd0b6e1dd43bb813292d735fc6bd84991af1259e98e867925892596142826d1ad125766b48d630932359248bc2ab1b951a8e2db85c10d45234e2de83f1027a25723f3c7e71b811f2600287c9122e354a3e4c2ab055233e2388c00507ee0fac16b91eb0e2d1ba6020910504864354003822d088e1dd43bb88d30e22321437487c892c7170c2de85b70b820e324aed501014d24fe3af8dd2922f0ab467448db97022dcc17488da921709b41418cca920f00146ae8d4904e23332476cc270dd632ba470d4d3181d236e0028d5505563772469c04121aa44140038713048523360a595909193058c85688c587ca0812340c3f307d20dda31bc055259e4b9496b4455848a1aaa229c00d01a65a320bdc00d01b648ba08ac17b022911461908be286db0034333947c85d714a463c406b80d60bac75784d91d4d0bae26e84df204901ae82a8eb909b640b2006c06b13c600341b6863708aa276c00689f505d611449b59387135618dca26810b13150bae22888c50d02114c47a88750bea26dc175860e918b01ac4f1822312b921f614c887c91874faca0f48c18216513245fc88310e11a063408636916f17ec3b885450b92183c45088eb11121e7c3cd858507b62382458c8eb270d229614c832b061d21f6218887c911b181c230486b8c021ea231bc06b0c6e278a432c5b70b7a186a431c6bf28a5218607082d690bf1ed49f9485d90ba3d2c7aa828d1c35217642e8e4d05063efa42ed6df050238fa415c3dd04e20a2c7d84747a3921d1c140828504da3e423a3c74704de564a414c4b90151203615782a91fa91fee21486eb01fa4e0a3f5c0051a9d1f9e0028f63055635ea38bc3f70e2d1f9685e93f28fa3174c2a28173233d1e66141826d050a38b23c4c00505ad1db679a8f4304ee38523a3cf7904e63ef2399cf4d1ee609e47a0446182161182398c10b2b991c5e00282d88c7b042c94e400d801a18de114893e889f0f14324400da53a00344d9844f08a308ac48b444f8c7a18dc228844f0146042c26086f508bb117407c445381c643242294715893a3942387c8731149146623e85188e0b1eec3654311886a0c42371c42d03764bfa362c72b29c51b0693393a50d891a060c786c088ab114422a86408acb4a742b280f88c5f1a047fb8e4a860b0d1c18244538c7a18bc229844f0bda038c283925f0db91b1636f93f68d83113c22a96648413106410446b1886a511a34fc5ed28311a6e209837a8d03391424e84a31fe519ee21a950e8ca3100c9e54649881242c49e046418c0e59c2310c0a303e918162fa859d8a4a22722c8c6c320751606217958a8af31cbc2b5c5f728d1159608586f48ab344c4307445d8ea653da035c55900d61dd422e937100d5045e08b8df3023a39fa08bc129022e37f22acd42100d515562c18f1680d701ac00689b30aca245c22fc539241501ae0068451089e26cc03589170a7212f4051893f043615e2035c9ef0ad627d400689b308a2113c03584bd0a662704a78897d0ab2117c112893e88bf178c2288455213e43944ce89cf2782237447586032ce24e444ed936b1355) (q (ReplayFast.packedGroup 6 0x71c2cc450b8ee2142c286882d11de1e6a1b6c299061242d41b682d6973b0f440f84b9788fa161a5cac5e3172a18643d984c9173a2f5ca788b96973b1ecc4d387c90f8231d45c987fb18112e5e3e18c72972b148430b4b938c06216a5c7cb8f045631ba5c7cc7518b6149c87380d501ce178c18f84230ee2316c4d3822515ca439448b8c6324ea174407d85fd0dd653fcae084c910f20f8441693830a8a1ecc9c640ed8f6e044c10f8b49288a2f5c076853c971b22c44294b8788b213825c1c603234600341094b818bfe03220d3c6010bc21eb40d387ae96ff178ca054b758a721872169c03304e2017ca4c922285870b0c16983f896e72ee43db8bb696e3028404d802a9633193402f827f26564c5201ac0350942017ca354b158166012c0064aef842a2bae1f2820695372ec43dd8bb6952717843018419040a4cfca2d91a3042602cc0064a2b882e520c42590d70d9e19120d3c68b21ae1acc0d34a1d8e865352381c0790911022e359868d0c89016e38191250e5900be02d802f0115281e2a285f30b0d27d62ff924893df177c29b861a93c7472c9ad49db836a06fc22949d38282465a4e7c04f09fa11e4334879493831ad405b84d0801b00348414709801a1c224dbc00d2d1d26ce006946093570034b5b499d801a544a4bec00d2ab921b6006886c92db0034a94496b801a59b24b3c00d2a61258e006953e8e3b003438e495d801a574248bc00d248d0b1600682c491b700349af48d1801a53d20cdc00d033522be00695328fe7003495b47e7801a54da130c00d04c11f4e00694d887af00341eb47c9801a4efa398c00d29b91c4600694568d4b003487046a3801a438a350c00d27a519f6006916a8cef00343524675801a460a0d3c00d034d1916006864480570034015459da1f218cc26845118a223b6428790468a2314342888ed087670514aac438d8cea5b8a1a9c5450523174c8cf403d8bee167201dc04908e5001e33a86731bc5000e45888dc8003000c01d867d000200141f583f51a9e363c3278289007a36bc8d688b5220a4524694926f06f20d4c5c640038076000c33e80011b4243bc0028d4f1b1e0a2432787790eea36bc3f991ad06920d4c45a90d5220a001c98194bb0aa61cb43318dcb0d86320201ed0ef000500ee001867d0522000433e80031b1e00ec38680050c96353c144835321de1a646d786771b325bec9628daf09321a646cc80051a9e170c2de85b70b82090411f838d0d4200f201dcd8f1b9e00ec148d0ef2db900f6ab88d7c807700340028d4f0512193c11a877b0ef219a493786451a5219c496340038cfa00046e9803d00060a444b68d671b1e0ecc66c800507ee170c1f585bd0b6e0fd42e084a31a9e373c6d0866924de00ec45e83771a52372c16f838d069e0abc5b843b399b200141fa83eb0e1a0de401e849d1a9e36bc019835326021f4c3fe92130df247c469d43ab89ea4d2a148c67d00022e8c01ec005007a1f246a5403d800a0a2413e8d4480634b6c05640038cfa00046e98003006222bc5d183f107ea0a441d580310b7a170401e874d07664d542cb43b387ea012438883f1075600c43bd87790eea1ddc1d9874b0c521a2c23a86dd0d4613dc46946a387ee0fc41858d8f07ea0eac0028699006225744b588db070e1cc469a403d8d321d9c2e085bd0b3201243888699000a1dec1f5877507ea49bcaef83770d4649b46c7803d035e13dc4b587e7122e473a01ec77716e62dfc5bd8b710e6a00f2457c0011ba619f40018291000a00c43bd83f707d61dd4457874d11a25b74b7393f905ae577c469c1af16f923463bb8ba707e20fd41d58b950b7a17042cc8d43174122be00083f107ea374c33e800305220eac002803107d616dc3ba85c106f215c44578b95173e365c6b783871a8122be000867d0d325b7403988ae8523001401883eb07ea47e41bb88d312c60a445c696dd242623424b1c00507ee0fac3ba877907ea47e41bb85c10b6e234c2b9872d0cc60b64314806f0b7a1ddc3e28617292e43e40d796dd16e9234e8fc806f0b7a16dc3ba877700921a8c05493b90f89000e33e80011ba6000c3f58843000a0fd41f591f906ee1f246c78d671a5245241a787fd10061be442388d307121d346e848d39ace19e46c783f107ea476c9118daf00ca484c68883ad02860f241128a54908716f41f8821280071fac33e800110861f2434c85b70b82363c6b383530cf21d9c9098daf0fe63684024800303ca15d469493cd2292372c88288b522d1210e000867d108601cc34c88afa4721d9a421c0010e6219f23e4c28904e6357a398cd8f05120d4c6b38daf1a760764421467d8002374c6e487590cfa1cc21a9c3531b1d1cc66e48dd30e621f243a980010eb222bc468c3f5000a0fac1bc87eb0fa70fd41f883ad1b1e359c3e98dd0915f00141fa83eb06f20fdc2e183f10b6e1dd434495712b02522435582df075e197c8fc85070522372c404cc4f17961b0c62147c98f9233623e9c26f28e51f266e48dd3000200146a787c9050e363a3e4c759000a0fd41f583791b1e373c1a88b928e6300046be843b1b1d1ba6022806f02be073c8e081a28cfb00146c78d4f06a70d446e742cd800a35d46a483511b090a4600282911a96355c1a98d1e852334c41a883551a4906be00287c91a9233b41578d8082671a24ac0403d800a) (ReplayFast.packedGroup 6 0x18e400a80230436087c491894311f6344c9ae86fb125e03dc49386eb018e3a92078c0c912b2100400e802701e2073c10d8d15128624b44a0893712421edc218936b124e23dc18d885922b13456301821281e308d41e680f10761344e30193d499db09b41428fae92af03243e249239246086c4a3491f99da255c48f4d118c7e18c420c879524ce1b7a49cc939044a08a44884d0f867258ba49cc8fb045624e2458c9831162279a382c5cd0e09340e11a82370862340a686c5f70f41342e3dc89f09a131ddc21a90b6841317bc1044d019a02244a683c987062e25e24b2c23504663d348838fc48a1308d411985091afe35241398d5c8a1308d4119850912ca3542499c93312f126f629c91b2926727ac36189bc82e7005401381a502e607d44af89329a07042c1844cfb9dce3bac13c8f0c99f33cec13c8f648e6708d4119873299ef08d41198f6f1f5a09b47f44ceb9ee209e479f4c858ea60eb24b0c76d1c6a09c47bc492b925607d4064896112be247a4b0c95f12af088c49c492b819205cc4ab875d046a08cc49594e1128924ae0ba892a92af03244ab4173819205cc495c92b19d6088c4a2492b8c7e18e431886432a5512ce31c86310d5505ce0b9892b03ea03244b084b312af252c1118994896718c411a8015046605d44ab8c8519ee156ca708f5b0ebe11dc25992ae99ef08cc7b44c8586aa39ac1388fa692573214495496192c205d44a2417382e633ac4b44ced8452086c4ab4ceb846633b46758e0299db08d47724ceb84e23b8a642c175123d257e4af8e4903be380a4afc1e303ba3bc20e9c1d303ae077476f41d39c06074c706494d83c6075c78b482988ea15ca3d6c63f0c6208dc11995f90db60b7a3b0d5f1297a0b5a078c235003a009c11c95c5039d03263b080f10f5a33944cc83c507fa178c9fa81f9122633dc06489f126ba261c18b8cfc8f5b03c410d895881e303c449d47a987d608123b0c0f1044a24ea191c63f0c721ea2078cce506461ecc41480f103d22544300914501f103c63d68829079e253419187b319f2044c672863f0c7218c400a86430466008c685936d26d2177c67d872d0db603c40f7876105b606f4199961d0e951eb641483230f66339431f86390eae254430087a98f5a33b43d4495199d627aa414c32318f20c8c3d9861d19f2044c6728631002a007432185dd19f61cb40fa88290ed5253664283239a0625a467c811319ca08d400a801d0466341c4a6895916fe25e41918d09066a334c05495b2929b341c681896919f23394193894d20fe2dfc684494d92be252c1e1939126d225344a8841f0c91342e4b48cf9022608d41198d0a9a0f1f046838d0312d233e40898ce50c7218c411a8015003a08cc684853301521aac4ac907f1a170cd46808e129a1327ac1938999078627c44ac89bd084653c4324897921ca272a683cce513d6340c4b48cf9064e180c9c89253236625344a58951083e0eec3244d058bbe4e72681c21f19f133c631f863120fe105436d95f08193180c3d98cf101913406192897899f700540138cfa99f3339467c89ea99f717742f181a4819303244af4cf9922633e467d4cff8c7218c411a82330e8e3d0c7bc86ab04e2028c71a4cfba7224d7467d87c11332269c4c389f119fe0c6c4b44cff8772100c67ecb8d22b133ee9c8860301924da44cc8959134e272c19c83b92c0d33e631f86390f6615946754cf7a76225e267ac5dd27e933ce4bc93f3137933c63d98ceb16fe2562677c7c1062133b621986f499d71edc4f8417382e205cc4a54ce98a661852673cf111ebd33962f087c326d9338e0e191fa99c31f0c9d04cdf8e46420266dc959043624ea66bc5950b2e1cbc0d4918c99ab0054013823904660de41bb872b033d334e299861c99a31dd420c90b6999f005401180ef250603ca665c3392c75046e2948a6a8233046c08c8de91bf204ac73e4cc7818a030c5974cc5a8762902660c60b26462bd25d5c6c52212389a5cfc019001e2eaa5cac76f0ba620b24f7c60313dd143621891a281db03b4637850d04562992286cb9501da31bc2fa8cc1134e33145729409219250dc61d8c7318c617349e088dd11ce23ac43a850d18124e1c63a8609086a4a741098103122e40245cf450d81da31bc6618b95198233145729409187650dc63190c918e64f04473887511ba222447585cd0bea32ec31e888d035231d463487a1140e14343074cc581da08a46374cc38846108463a863d181133060768c6f134e08a41158ae514ca036c06780e3122e316c29291d718ea03b4637822b14ca033c1148ae5134e036c48b8cbb1812038c62d85cb01da31bc2fb8b95197f15649c34cbb8862042c1074b9581da31bc4d387b30f721eec63a95b518e519ee304867a81db03b465d8a65044a2b925c7c431170503b66028c75197629942f1860324a618643d987c318e62e541f28431267e3024a2280ed17ae14cc5c74b958bc6180c30c87b3180a31d465d8a65134e468c10995a303661f245eb9445181222bc8048b9518b532f618b91589977178c65d93f518e932ee2f193b117ae1e5c9b687c318e64d749298c090dee14dc3758c5b0dc21b0c8354c858bc631e63d9936c980b1f045bf4bbb8f8618625d5c603122e041c1084ba780064fca5d2c00327812e7e5cf860e97430854ad187d2973f149462d479b8a9e)))) (q (q (ReplayFast.packedGroup 6 0x79c2d28959128d01a64a3832300d2251c00e8027019212c41e885a512b112c6064894712d203c411a823904661d1c1bb837d07ca1d3c997895880d301a44b48233046a03c47098747002a007425880c907a202945ba80aa89630c8c4a3406992d203c411a82331dd23d1c7bf8f1504e209bc71d8fbb09661d7424884b709623f8c7e48fcd00d21d5c7f2494781e23f9a493c74129ed2476214908a922714d40ab46c181e21b0247fc5e3237d23eeb5e8e1906f91e563ca8921124d1e5649188fe8df703c421188fb1a062472360c73319a105ce208926681e303c437d879519a21b0421881728df71eb4078c9130c7e18e43188015046e00743218023128e1ddc37d952b01e24ec419784331a3d1bee4a389130c161e5437d8d1c928f252c3ca963312261bec4a3494bac66244c07893b1128f277c1974945928a252c11e89469a3b244c4a4c63d065d1bee37d89489a171eb4064942901e1277e11a8237021653a24acc9590f5a25424acc63f0c7218c43218d0b2a550c8e31f86390c62190c191952a819702c406546c188321b024a4c2370466038468e482ba53a1f120b9c91302e60cba1eec82b07ba3d0413f8f72925b0efc1e3892c927717349ca93c09227244c115821f044a277c4ac89491275347e4b580c8924f03c44934d099a121f12667c411031a333ca044d1d882a0b7a68dc5e90d46420268cc7b9150d1f1e46a96ca874f1f0c95543a3848e25f20adc3a707460fe2031c15b00c61f1a68bd6b50699007e00f82128dbf18ec36f4d1186aa0ca205cc0750171017602e8287242d082e33690708173044410580b89a0f01b40a192c08b5f175c26485ae9a0302dc276913495d71064acc48a78422083c2d88aea90d3004c00781ce80d301a443488a68d8f011c94444dd89ba194c12095150d8d20364068e9699e71e749d542c3800a0b0a175c52505d50ed624f83b499e30ef4b1246738ce645a22b4c5b90ad1338e2ee93e899bf0f3c6714b498bce337a2cfc0450b3d1e6e303879a9527334454947e787de1f9a50ec0ed169127063e08a1c89e313c44e0471787d61c5a35ec6d10d7933560028d449993001466449f1800a35224f5c42521310ace20282b293cf0bc496949d7ab4654ba4e5c7752ad526be34995e2806f1dc401b419ba52a066a427c5fb109d26aeb3c96c6934f10444d5440d881a50424d1c5f92aa9265600292f284c30f3413049918852421a4c7c6092d01260ea73961e9223001479e47e787ee1f9a45dc8bb0cfa4a722a5c54b0ae51efe71392cf0d89069e3df81a690c30c544bc898710c123fe47f80f1044624424a7c0f1123d2526a1480c890c321844bc831519e2253c4a48d092c69253e18a8cf1081e2524681831519e203244938911044623fa4a4c949044603c44c1486192f208dc1198315129e218418a879501e2261e11b82390e66250a4a7c31f1225250e3ba9644927310cc1fc4861882a218249bc3bf134d1d8631f8631046e08cc3b040cb8072032c8a8492b8a7246223cac9df04462562399c28512d100d632c8034850b0f943ca86c10f5a247c31c86310aca0a149b786ab0d82248c11c82330146272c399872507a20de2399c015004e24aa142c2350e660a147c382731fd50a1613682851f611e561f289230c7e18c449b89390bde4e9493386df0eb61e5249cc9370ebe1ef449c8943046a08cc70981e912460edc20e85651a06253c4ac88b18802088c22188b110a5253e2f09189028a49d24a1c7ad123d24e64918d030636261a49bc3e5124608d411c82330e8e1d643d68379126e18e43188233046a1d1c355842d123224e44a180a3123d250e11a82330edb1db413682831c4924e667f8cda926f17bc9d28d108acb18fc31c86310c8615943d6952a8acb1ecc68589230c7e18e42b2492b834a24aa360c9230c7e18c43604923922624863d6893719a2248c21a8920924724dc66887ad022624e41158431085a10d4a1289951306268c4f383fd063e0ee48ac885311d6248a4a0c3b906720d6a49bc7ad124d24be39290b2924f08aca834923a70e260a490c7b31a1610da48cc3c3077e264247dc4230842263a3d6d2b9019105ce1f2823704661eb416f80e10292053407288fb07ca18e43188015003a009c01184350f8a44ec23c81731f1243e4a3d89af0446253a0b9c2330ebe1d64b5e817291f71f0c07848ad879e582a3d6c32b0f660c5437d8959086a25a44f88401085a10744c389a7270e0efc45646fb8c7e18c49d2907f0db5116e3da936a86471eec4f540f199b603241e8832312b2087c07885ff0c7208cca2381bd28960f9421896bd03e6116c3a6859b0b3216ccb6d918888b703c42ff863f0c62187430c81450bbe247448c87ad198a1b6c3db8d0106623fba191c0f10bfe1f043a0832281e303c431c87c101f2256431f845b043e244a078c9f112b203c41db89eb043e244c3db80c908024d7437d88ef270e261a37dc5db047208cc3fb88df0f06523438686bf06fa0de40b6840f03fa02fc67980f78a6e3412078c9eb01e24e444ac80c901e20f4410f89f108461edc37d80f712251bee2ed8401046e08e4119840f06f20ddc386816d0f06194447383150fb64df416b40f78f6e108c20080f708864d7468340f790a623ac4d3936b13ad03c606489590c72190c078874b079a032466a840f0c7e) (ReplayFast.packedGroup 6 0x26fa4b2c0010b89254e3bf89bf122a177c4cc93f513e6254c4d8852b0896180c848936d13521ecc3fd898908621434a2380fb13b2268c43d936a8eff259460289650f821dfa449c487091218a400784748eff1dfc2ee940b12c91dfe4a9895b0bb207dc4b284d3088e113422589cd0f8222a430e89ed0a421dbc54989d90bf226dc449884d10e621fc3bf4a9399de2592515c47526fd276e03e90f892cb180c4b285dd09a6254c8d986190f66276c29e49df8d220e024edc5210892112c9ae898913e64e1c37585fd271525964b289cc9397105487380d5040a039c37949658c0625944dcc5e1177526de2238449206a41344cdc47308e225ee00792e692cb180c4bd90910ba2134c4a9844713e627b44d487b7130e266ca1483d112b65aa40fb821f1fea259448a843b13b23f24a2581bd1367050c0f94987888e11349e0871322c525ee269898702b224f411287c313e624544f6935d276226244bd86e10dee1b0c375906a935f14f492949a7a37a165c3a283808eff13843bf855c8d9b1b34990499da3ae275ca2c9134933324f41128914930f256c10d893c92f301cc05349698dce259e3e080f892cb1dc4226844b0bf64dd49b54963814606f48de875503e5254e4a985392416254c29c844d0896180c230861d2312494c4f989890f66171c4ad87710bfa4e1c0fb937492bb07dc416495388962574290853312a626fc10f895b12ca27cc4b189ed1526056421887b30ff626224b1c21f12b6180c22587b70ff653c44c4897b086214344b1821292cb25744a9821f180a256a4b1c5e3082a439c398820492bb245410f925312b52566440855e8c37180c2f1861a92af1afc57549559372508c4aa49538a7224524a8c5df19d1253e2ef90e89297028c0f74947870e3e6244ad3731129251630393a6887b10f467c49378646085a34dc33d0d3524ce27491a7222d1b36225844d105915262f287232dd615c4adc85490d9a00aa491c079225524860bd92a901792036759880c923f05fc0bd49198c061594109491789ea59e246dc1bb289a07b408181070419232646485c491a31064a6d48bb8d7e1ecc9fb48b182920a7c05e48af915e39241388f50915f09bc13d8e1690db0ce49f6486185320c4a3e9c3ed21751f260a195588f4f4e94a11825b27ed1e56085830c8ec304f473d4015802a346a399c01511751cc600a8b148e3b00545cf4711802a2dc2384c01513b5022e00a808a8df7005451546f3802a2e3a36ec0151705069e00a81a68d8300545d0417b802a05ea229c01508a5003600a800c8d4b005438446a3802a26da350c015136519f600a961a8cef00544d34645802a42aa321c01510d918fe00a89668c7300544b14631802a1c722b2c01512b9142600a8916858b005416244b3802a236a258c015135d0f5e00a88d0833700540cd4323802a22ba130c01504c10a1600a89ca847300543e94237802a0f5a11ac0150e6108ce00a8710841b005435240f7802a1a8a078c0150d41032600a87c880d3005433e4067802a19da015c0150c89009e00a802a8047019c8ee401d8bbe185c2dd85a901c64f3c07b40158466007400a823501e225a40348565064612cc01180a50df5008e01180690ebe0c8a011c023004e0c8c1e680c88047083407889690a120c8c2b280690c7e18e448f80230d82255c37a95a68047009c2b28015046e0074011891f085a25aa106c0f11a05009e078896900d20c8c2b2875f0a120f4c31c8631046a005400e8643047208cc2598e13014a009c2078761050a2672013c97912d201a419180f109621d541528027041a53dc142801d0aca25a400a823300d20c8c3af823501e212cc70980ab014a18fc31886dd0f8a1bcc30185390c2e177c49946f392d203c411a823319ee3d2c1398f82841b15944b4806906461d7c07884b10a121d541e994f7216e104c8d287c4804f159400a801d12d201a4191875f01e214241e982370046009c4b58cda804f01a419189690aca1d7c11980f1046a005400e84b31c2602940a284b10eaa1d6c1e9802704720f94399837f29ee08343e291b324a6067a258c4b12c6601a4191856507a61ef4430894e896300742b28969002a03c403483230ebe14241e9863f0c7208dc01186f30f821e9c4b5891e86471e542b28235047222c41d684b309620c8a458c56509660c8c21684b08f2b03c411a896904661d1c3a980688acb01a44b480f1046a08e411985650e8e24641f28c8512d224dc3ca84b301e225a42b28cfe8f2b12cc07885650f2a3eec48c83e501e208d44b482330aca1d1c034823911611e5648c840f0f29246648c892300d2342c684491980d212cc078823512d208cc2b28747047233fc3ac83c306f22662458cc85123115961e885648f2b333c3ca4565896601a44b480f1046a08cc2b286fb8ebe384a2b2c1e90aca032437d47ad8402080c1f285b104251bee03491d70f8915960f5941f01e2261c49081e9076e01a43d989690c72007411987ad0f7a1d5437d82851246511c0518d0321f222c44a9894519cd01a603484b3128d01a62b2806885070a0c719492d84ee3882430c015046e00740118777086625aa034c069096725a41908860896324b44b4432381e23eea034c96901e212c44b2832300d2005401386031a164d6c0ac819e896312c44a391d712a112c6013801d00d2)) (q (ReplayFast.packedGroup 6 0x105c0d348bf8f86056244dc68b22de5122179c839103e107c18d825705e522560bd9620911f1794229846f24f522163488884911703eca2548878cd211c201ec9bf044600f2442d0dd091e1c2e03c8398868b0d1438548838e8a1cec015487f99d20852438c6b521ad1ed60ff819907b61cc411c807912891eb62b2820e8eff181c11982168137026c864873381ae03a4013470f82f64322280c4650a6a5bac28045a1a0fa0f94a234587877219222b1c98f0b29157e21a873289c345842b144498d3e038c2f689ce888f1384223405b8c0e539c2a385e908924204102857304061c9c1f283eb08d2016c10980b7046511263038547030e06641ed945d0466009c241894487b7181c2a385e904220854577823307e2487a0dfc0fb052e247201ec1bf12b616844df844913b208a401e83db045623f21edc7b5288e0f9483e822b121a33442ae8904807b0f6c223803d124a113620a93a2807b0f6c34f844712621ed401e4447837a511ca2587ad07da0f9408382052bf605ea1edc7b50bee1dc40b6844700a61c3c2c3855f0efe21fc1ed88eb0f42113444686eb12511c3e2f481870d99111e0b684470b0e17a40c381990d9b181c67482110d9a2bba223c4471b3e1dfa2c3c93509c3062c226c17f19d2512a225c70f0c1d11264f684490b4226fc4ad8871089608ac114942311f9112e3dc85f70ee2111c226844b1106161c2e5860f1142228c426886f09c21afc575856f1b3d220e292858690e3507c4ad44498b4226fc3dc895b037e08ac43889dd121e4fc44aa89c70a4a1122438c1bd288e512c1f683e5086241f4441818b02fe21c467489029107507c3d682051236036c2d9816b19d121c6223844d02da062c0bf8ce9121a172444793868eff113422585d325da157e223844d0ba6157a366c0cf046516860df89f30efe27844ec8435288e08a449e4587845224c22aec1bd031a2e7228fd3f3062e371a271c54f038e061494044498b96111c22584492cb2138a224c447089a21c444188c2837f256c4df8b83122a112411581bf12121494a0f816d031e2434b2c88be837f15740df851f137e17cc11589090f761494223844b0c1e2274451890110de1054a0a84e28a3f15740c6818f0efe161c4e4899719a21ecc3db851f13d1161e0c7818d0b0e05b40df85a1045624322d0c5f3088e11342af888111461eec4c3860f0a6224122c3c77f137626d44b989928abb246c3bf822b13c911265c1844909cf41f4a1b83e707ca036c06784e6837f1dfc2e685d7137506d60da81bf02f5139eaab8ce90a12083a224cb83122a139ca0f945b02fe15742c38449136e33dc4ea89a10ee21cd43dc86cc8893507c0b68447089a11242af887f110a222443994f3283e05fc86480bf28b6111c4db8cf70b421cd444d899e8b43111c44d89c48b0f507c0bf816d28b61dfc223844d089227242af89b719ee21fc4f489a5111217ec39a85848abb1dfc67c89c90ba226ea273c77f09ce171c2d085a71916427c44a89e489cf1dfc223844d089215740b6818b02fe139c4f289d119d233dc2af929d135a21fc4fb88890e6a53ca273c55d02fe062c0b68447089a1dbc2c3855f10fe221c44487dd11161dfc4b784e71375222e0c6817f031605b43bf888b132e33dc38989411349222e0bf818b0892281c0d4881d99d2229a2c3c77f139233a467b929d13422e3c4ea87350d9915763bf844d089215744e489d1136a17cc4b782010f5a10540d487bb12ea161c86893f28abb1dfc44589e51376139c3bf8447089a50241008997082a1c4c4bb855d22c24d3a273c77f088e112c05f80db019e0384284897719761b0c4c284e7103a50d2445c4471116270c4b880bf01b6033c2848cbb23ae26344fb8b9f1a1125c6224844b040608043d685b107ca06a410a80fb0a4a478a445c5f3089a11244b79409040210544b8888b0b0e06a43d649738f7633424b8c447089a220446f855d0e26264c67f897092df1dbc2f980bf01b6033c07085091976475c4b789c512e626043dd86cd052e1bac18b8735123a55dc4cf496f888e340c4b7897f0f76342644d937b270d340e223844b0d86139c43988e519ff1eec9f94cf98b92172c4da48958efe272444a8996922b2e0c2f6891501c61a7c4e7d00902fe081c1f28ce9041e2bbc0dc89cf0a1133a60838ce899ef51345d08ce98206009a673c18f20fa4024a1b83e701ae555c284802707ca55841074cdb88620c8c1074cd18ba6261a44ac76f088e113422585d30e26225248ac77f13c208ac48a4ccf8a12475a5c1cb83127932165d0842d0bd2083c10a81c50b7605ec4908b149743041c81f46cd8be6113422494f30d9a1f5c1ed9426973f1eec3dc89f6971f27443da89d4970708a44df4b7193124a7258ac0f723e92a4e3e28436939f16ec4904989820e26224e6c4190bde273c10480530ade11e43328aea911f2564477469b879a1a6a28fc0f90dce5344397844d0892112c2fc8585111e1f6494d851e937f1dfc4f0439784ae0e5a4dbd1d72192507c398929c917f111c226844b117d1b3622684490d9926c63eb88f126d522fe2e884e3117e157a4d4c4cb0055263e94e932d131d262608180f70d3d254e106802708de15ca3bfc77f12a50076804801c8eff1dfc4c485df137d268e3e089ee931326248c449999c6e23ba4c4c77f0a6e) (q (ReplayFast.packedGroup 6 0x1e3e3a284548dab1b543c74d3da60a165269dc5b10b76141a69cc629256934de31686350d5534d697b859a9a67557c2ca4829a69a0b6a393c72710511c062e685cb15ed144e380851284eb09d47144883915e38aa335c66b110534c677d8e5b03aa3c8a5c7c753098113f671582751c910b662608b8f09fa0b62697c2dd0cce0b5a696c713186523f601388fd0179139686c87530d1213942cd4d2b8f762a0a692c7b90f7632e2691c4bb0092130a690c40f214d347e3488685098526ae2388669135534762a3859500fa4732438c31f064e2e22142c8710509346e2e785c916b5269e0de8607134d346623484c09a1f012492b4a1b8092014c0f7416fa96e286c502816f14b1342e2928a709a130a7416e49398eee0a6449c4d03a1de3e724f2cd0313ca289a681c3c3077e295267fce471f1a09dc7dc4cf9a212197c7084cdf8c5211e2668c52514e5332e16e82db00a219d261ec4bd09861aa423c4347a4020d1c37a49cb8176134237dc5ef0e8a272c37d4bb5a3ee43bc66f4b9f8b664ba236bc47909811b4636b86d100552e3e1ec8b83ac0213021bdc74d0eaa0dea53cd55b0db51c56002958c876b409c1da8715203929a60e58233146b19d405e4a2994522ba41dc8adc945b1a9c354802a93971cec3a689ca926f10c449b454d8a9a1662514c3c1078a30f21a3c3472ab527de2ce85c493e7517c35e49ed8b6a02f24f4d0ef265a430a4eac0450411272e36a8aea938b272c87681a2920b0ee450e455d8382157247ec0d51389218e1f795a30ce91f563038431042a084c0e3832287bf1d44a1e417d804e05f43aa83de8abb06dc01344398cea0fe21efc0270e2250b21b0c5f50a4a24ea05cc60728a21f5420a907f017210c414c821504260434484823301ce568410087f900a216dc16f83f9268e4cd211dc429118502e611d822b01721ecc11487b90622283205cc22b04761f5483f841528a2181c11489fd140628042e583df01f615745068777086a26dc8eb95a3141610e44ff80b92a8e17d429284c904020d848c986bf2c9e237443b851d0f331b9c4934439886a1b0450289b7120a282a1efd45114021054303821504220f7c1f781c70396281421c802728b6039cad08a0b040227fc389816d06720ee4862455d884241fc47e8a028a8710542f487f90f6a081221cc0d5017a16d43fc441d877a343a1efd4d707b508ee3ea94510c161ac4a25940d13ba08ac11d87b30c1a27543a8943d0f76346211dc7d50b4241fc1158a6d13ba1cbc4d2944b28a250342ae80fb288e10741f781bd0d62105430389ed017e0354088966300da01e4ab083b70eaa1d5c3a8859702da50f42a189e908721e6411d8a53063628d211dc7710bee1e7c477886f04760f7a3ccca470636289a1efc83106ae0f7c19c882d0992298a11dc31504761e6416c8863145927b620a90c913d20c549d749e993d229a45298a7914c2428454349e98bee1e7c47988f7104a21644f48a4714aa289c12b86eb05ed27a61fe8443078627961dc8a2893ab2694a2581bd0d62181cab981f32cc627540bf8027016643243fc8bb50b66165c96184af20a6400c13e8f9c93c343243e249dd934a512c0de859b0f3646f403c85b3004e02cc3fc49d18dd64e223eac9d10862511c9d4444b8896514a313c7d50c4d27661118a1e93a308ac9d49451289603ec35896830446284c50b8a230636095c3dc89d093ab07cc0f880452ab127463759085270d0a0e1418f40939f0fe436fc161266a2bac31686de9397006c00781a2858b17bc16249a19342339449249c98a66119425e47ab882e4dba11bc2370f55271e1a182be938b039c01347938f7a03e4a6887931385212e3de884b01f2270ca6842c5938e10cc20c87752b921ef4162943d27ee1c6c390825b07ae1fcc8938161068e5ad410442c588321ef4a1e8793058a1c6c4e249c78f7a212c37d9483138b0f5c39f87aa93871ce41eb47078e0e059c2a846d58daa1b3c01549858f7232ba492c925130a29ea4cfc431053210544d2801f19b60c8c28495ad0429007e0d9817f003d2606ac288f0924b249465649718bbe18442998964826f3ad409b8df4924b25c44d08925130229ec10f899f0c0610c410a8213021a14248048b5e933f018c53d821f14f62d7c4bf899e930329ec6028980937f0f94aa349bb85ca4612492ca7b130226ec03189bb134225c453d89bf124a2fba4dfc0c90c0606e48a288ed06663f824ddcc05134126d666d85b902fe49fa4d0c9a1195524f6211893c935b119c28149a5882a58aa4d0c22b14f5267e5f794f1191d265e1588339257926364c68346932742f49e043bb968e2cfc1dd8b1e857b0af416383f8931b18d431d89878dea53da4b8c971160526161938bae9303087c5af497f8bc6272a4bbd38716c525d69c38cae80c71edc657403d807a018a313c03d0c4d1f2e01e87ca92e70a6c2b24971844a29ea3c3c5d30e261e1a4b7c5df0a664eda4add31f0f9a47fa4aac411121d0ace46f876f2c9e455c2d382b2927b10846154935884a332a498c3230f0124a6a7f887b270d24966139445195d246e19e958e922b10c4286821303660c8a487c5e3267e0814025890d885a246405991a29213507c39890c8920b1c4c19c83b9218a05b4aa3820092074d4ca29490181f6510a47ec0fb11871bac2929388834f) (ReplayFast.packedGroup 6 0x36c0bd8565276925ce207842d079a0cf49e895ed06f2556c1248371046a25ca1a3c013068d35ae18f8a829ad304fc8644d61882a03846b049578e1a255ca294d678c1210d4aa0929c9acb03ec17b4935835a24d26b1d6e9194935868eb929d10d201a41004d598ebe53825a4c29f16911ade2f7877508221ada3fcc10b08c22e8465d85b10b76071449086768ceb038420a95a10ff208045d085b7030a19d4a764789881e0a643c4957a92870cf421689430536103caad8d588d6f1c9435b8fd892e725cc95f46b7a9da0f3435b90892a69068e8c3962303451a6e392869a9477228445188eb11be4dac51d93f314cd357e39a93d89ab30f3439282492bda08d42b292fe9aaf4f849b54d558422531c0a84227885a085410785b1044d354e2e58d518a4a32fa6a7c5251a2f1cd445b4d0b8216573c65d4cc7a6d64e1c5984227974232140e2817b213605440228202843b516c8c3941e802b005457a8015044e331c5384015802a1ecc10e831119af1ee458749fb8f660c4439e48a586562294078841721820db200ac21d198e00544fd87d514120884a788a9528b62c324fdc0b9156d14fe11589fa843b149400a87d5044e087466380b90c1614fc50f945b0dc2331482a4cc78c0e118400a4abd957a2502661d64f161932f63dd8b6c98371ee45424b49885645ea084c1050212009a573cb2527e62d2a378c2a10de12b6e07d823a957b2af441a4acda7e61b0c0638902957b21cca294aab8d8632e2411c4290ee2208a529ca8327e62902347c68f2a89288e55b93f3161927f66638a23018e29124f6cb390dd62daa298c53114111b5620b86d491fb19d447e49718f6625c2179c3bf05e514062f28500912b004c44a45af8ede16ba01ac27100691c562968d0a86e30dc438a4919885a246202ec03300b91cf66929138868b1cf41a2476180da1d822b4c5c10ad127ae21a89ea8a1717f428549e78ee2279a374c1e50dd1278e2ee89e2822b074408a4845851221124eac0fb123925e6210841f1801230e210842314a5217e20f8cc290571eec64c4015802a08a466048138782316a331c52d14050a762108423183508262e785cb1669049614d829d09a1029e2e585c915e1016e18b8ab6802b1ed4114822b0c0e51441048813002a30340538acb15822b344fe8abf0bea0e6455e83b906720d8456185470bd20f6c02d8cd7020e040c00089f6814f005411487b50412204ca28822b014e280c57c8adf15ee0e649c38ad111de23dc1dc88df10b24f0428f8af123362ac2053d451002a303411487b50412204c380822b024a51443038399014e198c1ed8107020608e458a83e501b61b3611982128cc70e64a2886070d9a03ec10a821107ca0fbc0e381cb02f604641008233008a01440a883150cc628a49c388ef11be4fccb2786bf05be2ab41dc8aaa8cc7100c2729159171a198a366c6cd118628a2366c4e51186198e5748add16022aec3898339082a03849fe90c4814f2b9c56d8b1107720ff419c88c3270e03ec47888f7042220f442c81a90d99005611487b50412204ca288311124e4a7405380150dce03ec1cc8af5161a2b6457e866321e64f02409c7b30f721eec1888b1084135144303877504111ed611491428d9b4e4c8ac451f87fe32f227fc6070a8e0f6ca2e810702822c52272c4030a3d00563d986070a8e17a402d80010b8a0f6c08181070b3a13fc00a43db8bd2181c1ed80db15dd0e6630384e30732036c0678ce9046608421ccc60709c60bac40e823319d2046216ec0f105b908262f790c928b6082405380cf0d9a08cc464854f09e22bac3a685988413432420c85ef04124de49b780b91a2d0bae208819704010826303877527ee17bc864945b09e2232436640a78456029c05c8df7232e4ea48648208824b02e409242538006217a092c229141628344fd96a31405046610a83ef13da2bba053d3a9014e02e494e8119024a342ca818252824b4a740538119017246dc305853f01720cc409241198c161f1429f80b90232342c12990d909ca130a08cc60b0a7e02e4198857d0a5a046417587b513990bae25e84c521b21d7c3a9875916de204a104c60b0a7e0cc46858d4e814f4ea405c882b0832029c41587bd041202e417583988f6b1ed45a442eb8c1614fc19882eb2a150e6637b82eb0c1614fc05c83312902094c71c8fcb1fae1394470849d1fa5082630387b300020bac305853f01720cc486c82090f8a10642f7825307320464108951b0b1a487a1ccc9d512f1094e37b860b0a7e0cc4a408ecb1efa3f5c1788a4e84130e6449381cb246d01361298051009a0822053c5ef28b6081caf580a693ab010c4ea482b8c1620aa58cc4a31631353e3709481198a3f526a6c4271a9929263758a488d03011c02286812b0522b64568e749707012423c43dd97060f726a6c429149110e620384388e8b1d1434b478b9d9a048471d46638bea4e7a231c66306fd0d461a884628d9f1e2c36793509a97076c7914d498cb658226a2c5b30b62165a37ad16f0de9350e13e8f7c9a130a6c05e46f59a121bd26a0c06f00e64e9a69fc2dd1a5e1b6a67fc4f705b510f621e8f471efe09cc7ee46d58e761b5213accff2d4e0a3413a48af9f763f7413e8f7e8ea307d42b784c08dab1d143a886d48cd71da4335876a910722bc441828704f63cea457c8af1f1d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74435b842d0aca35cc37b820f185a1bac6b489431fc1013620c85ef27f601324a1c31717e5246e1e5891a91fb575443dc87b0a31236e4d3944a91af132445dc6eb056920d610681ee9037250415bc297062e20d4418881b10aa0adc45d851e914b0efc179c2f31b41208637b907890330cac14c8cf28567100c1dc82b32d85049e0938c928dab23cc48e882513ce0bd217cd091289a17c44ea412785f21e5c093873d00061b5465985d7005223043d58cab18de49944cc936a8f570cac14c8d0a8dab0be43cb81270e7a000c6598c2d08062ec418d899719f90d6e21d901a86af0384674881d037223f217bc18b04050ac606880f10aba025c0f9412785f2000c0938bb105ee0ac41df83c318de250c62442f7824e1e5c45242b1a74a2d9420085d903ee2ec43cb8771185a0c6c67e87b30f56328c1588c6f04ae1bdc26485fd0dd60ad4655944b115a03ec7c982f70daa20849bb91bc856b1dc42a293752ba90ac63d58ca3274a2d942ec81f7082e0f3c4a19091085a514462485b12b1e32ac0ba8791066e13244b4870d105e0d6a093c4230ee22ec45f983ff06420ac41ab8b65018e00a42308cbb118232ac2fe85b1035231bc39a83bf0e1e1ecc9bc8c490c46049c44b8ca31076356c40b82b48e1f108c46b435797622fcc19083ff2192507ca1280bf02da3124311870f078631bc40c83390d7e0d5c9fb88310f665b0a158cbb1065e0ac45b288db132f0edc1df83c318de312448dc42d1235236e5f980c703ee30b414b8bb106420ffc211877111b631bc12b8d470f66265c1e894491ef2096c132499797e6312431189969a8f0ffc6d148db818e0f3ca2688db027a3a4a158cbf3185a0a5c1978bb106420ffc21187712192509405f91b51892188c1e18d4705623d0c40a83cf2c1e2122387d41f02fe1c3c04b90c9036b0f3c0da4da3852e0c5c0fb84230ee21bac9c3803711de23cc42987cf104a0e1428f48db852e1dc4848945111b6368c2d885f11956328c3d99379024e31226d1d091289a17c448041b5836a07ca1cbd437031e06d40f843458f7a0d1217cc00305f232d431e8c2d2a8631bc6d187b3253a475ca6880f901f606a45d8872f0dce0efc12b831b072d368eaa18c6f185a32cc201929d23ae03ec0d48bb105e60efc18d8da190a645626cfc3c30c91342e46084311a150e5e17b9397072d10be217963c9b3311046cc4d779aee3fba6cec18103e9366621f8fbe9aef10ec80c478d812e009a17cc2f90f1a32d2452ccbb0862042c0d981b9114935d65d5884b87a2028c849478d8f7a105c425468f885e446497f868f0f610be665a863d17e630b418b87bd136e2d94063961518de4a748eb94d101f203ec0d4872f0e7e1b9c8b782f9289231220c0c1810322009a376d16f224d0d16a008743224e0f3c2dc85b10dde1bb41a2802b0e421d8c3c6455790f214720fec55703f9330e3d99362937313244b488dc933b151c2ee860310b6143408687d501ee558c58a4929852e0c5ca2141a78d86069c9f942ddab3a4fca0d3d4eb11c9000e57a8b090006069c504821f152a25fc20a88bf1592243c4ce8b0f1aee24a20e5c60323ae10d44e08cef290d069e58480030c064d749d88ac9152a10840fb85d9080213240d38b0f0ee21bac2fe8d9915ca26e46bb8b0d270e23bc47988f70fee237c41687d910b2330c84a86bf1b3a2c0c6cf81cb01f64e0c2909417236635d40fe41cba346469493a83ef0396071c16e4d9f862a3b842214d9d8a8a146457e89bd15d9366658785fd26ba2b24375877127622a540fb860328a210b458191a3042603ec0818d991aee4e0c9c3852111de46cc416854515f9069e9d88a9503ee180c3bb929d23ae10d43e089c119de041c0d380f929a24d6c2d28ae516062c3439f8afd02ca1dbc851896915b220bc19c83b9081936663ba85e1082e4f1c3e187ab21e250fc86b4a23a2b2214c40f883913d525a62fc943092bb0c540ab4003961236643be800315ea282410f8a9512ba1ecc6bb8435265e1d0c4ce495d941253c455b4003961236643be935d15ea2b2402d895d161e35dc0018a2292bb4d74564842115ea175c55b877d0ede180c94e843501f613244b48a230f664cbc3d787430e821b9c9ad899d160646ac57e8a950bf220842a2895c92d34a7407d8421156e237440f89692355366658685e1156e2bd430188a9161e1dc445f87c325722a549b1935b15b22c0c6cc8afc9b3727044ce4d998bf6049a28cc5f90992148c28c46cd8c0e1b32093c1f726c215140934d97957e1cd45624d959b2a0efc8814d95953a0f0c5674d938bba15d26c8c3e9053e546a6c0cd81090d363620894c9030a362e0bd82069b130cac85a4d87a6360b7a6c2d0f9070259aa6c0c7031b01360e23e938a9b031a34877830c9aff131434384bc9af73edc7dc84db1d25118e41483f308c535e620a86c0933b1f0407c8cef0bc626726bbcb0f0f6e2c326bac55715f9267630484350eee26724b5c7b32af90dee2088777086a18246b091d72b464a74a2c886912fa25ac31c82a301f20deca7b42eba3ae2e8494e81c502f60bac6744d738472087465d4d7191ea21d46b7c7150c1d357e9b581ad1abd35b614f8026913703ec413484b909610d407c94d123ae226ca4e83a52ab532160d68735215108e65d08c85020608e458a80f707ce) (ReplayFast.packedGroup 6 0x209442c944b289a0bd4221892514aa095c1c392092986339c52c42498456175c1e8824904a64a54a04909f2d0e16c4aa39409017e4a541f68435254a2a1c522969d14ea1c34205425384562762124c5d70492094c84f85b1082250241e8954707da5792129c22b04461ee45108a1104a62862124c7b90bee08ac52184210446074494a8a11062e0a5c12489250dd64e1c48e88f111e623dc07d80ff0fae209442c944d05ea110c50b8257070e48244f385ad0b110926480944a846b2cbc9b58b2483db103c1e8842d067a1b8c124955b0469039e0c694092992039c06a85b10a120844aff81ec8baf08a41158a0887b72e3428f4359845208ac4ff434b8ec6431a1a3d0090d3e499c0bf83e704be0d1a15cc7b32afa1cf2063c5db0ede101406382b927e6237447388490fb60d2a153c339080a2154153883106b10f662f28952875b1c24427845285731b0c06382b927e50a9e3b7885310aa212446f82a6874b46d44ea42c1a2de18a48634127989206b46598127076e0f0c1e29611154651340dd89b2824f049c16083ad065603941fe8315185a0e942108b650c92176c651821b2792179458486bf19fa32d421a860923ae369cad181b30ddd0eb61608315065e0eb41e289992c210eb6446863d07fa32d465584230e1e19246378ca3118208e43c943a587fa30b421091590c92214c65188eb16e24e1c65a4347804e04143c042c1989206b439e87b3024e0c5454d83c3068e475c1f18da701f25344abe81a90dce1cbc39f873905822fd4638832b112e30bc5d9883f104a359494e42c197e631bc3688339112e0b0441d8ca3106241fc2068b64868f06b439e82a512910b1e4c483da8583140c88e846d135105966d08e1f1ee209fc79f41279762312409387ad058e0b040b28315035a0e94195926517ea2f845fb8409068d0e9619782c102ca0c5409387ad07fa25a442a88df074a06b465943a5a782328c10d919b16c90b1e1608165062a06b415292650dc2049c3e281d10f5a40641e982c71eea08f46258c41189a2f341a3c5d72d890b1e9a2934125923c3c83b8e7703aa09fc798839d1f650b060b281ad0e7907261f3816a82cb36a46d38da307c6475c3048435035a252419581651e925514160845d058e07340e483472c02513c9484347886a55f43a9924d075a0f9c16f42c79b46059422e91d712920cac30484351e9255145d88da911060b1c1a383d8858310d43bb82cf0582196c1fc86db074a1acca7b416592920cac5d88da923ae05940e4862f232a46c4a7b462fa3ae368c6d4812712922ec40b281c9039a1eb46d384350eee3844b0082bd074a53dc950862f097e31fa0b2c32b1b46475c21a87772a76384415e8165074a26326d4cda323ae10d43bb8949024e07445d883d32afa0e741cd875f057a53826d3c1472539368e0a1929c9b433684139828b1c6136867d782711ce5361e9718e5a9ae7014c23a4d479cce418413f8fa28f5b0f1c3d64d0ba40247cc3964099813e02640134b9182be45e24f5c9eb26ae575256bce2b03ba3b924a1c0dd29f50f8e09f929c852b30b418d8bb0837f59e46c34125824a17120d6c1ad15ae06fa0d6c1ad024e24bc07286d92166479c3ad872116120a5468582da852b2e440938b09035a4e9420b80e50db2362485991e70e421d6c4978771062a250c68582df052a2d946168c6f18922ec40fb84010dd60f8a4a1c1ad2166479c390875b082e039436c8d89125e342c16f83f307de250a685c37504a202740fa4cf380f607ca642d44b1be233a231fc5090b6616c4109821107da041c674863f02d52e460d6812723ce1ef465a4ad7a74a06b24f5c5fb1909264619e944d03762e841e58103030246bc0f64943879e563a427c34303064ed23d6c3c517211b5636a81e303b2383a36ace4f03ae3c62364c3cf23d1188e21687ac866f14d4a7241ad835a324c5f985eb07fe0cdc36a8cb5109e31bc085942316ca086c446846119762c2465585bb035206e40d9873508a6269c5d88c7f09120c841df847d0e1e1b24624862313aa0ce444b8e89107607ecb2e484f866e06b464988c113211e4e0df8b088dab06b46498793066f2fcc1ff81ad192630b44a18297066e31bc4f5942316ca2b5ca118b6503ee32d461684210bd61bac2fe884f18921b2467e86d5270d213e3b88339109e4cc44458caa93d706b4649942316ca27ac56bc21b161127ae0d68c9317e630b44a1833718de18242f58ad708420ffc35891d7036627ac42984430f661a96a6880f90e725274352958893d731bc6168943103e20e43de89ea95af0ee4a428c48866f2fcc616829712860ffc0d68c932c2a32d419b89919612508c0df43378dd61dc42168421284651340dd8b6501f607dc1e7933113220cdc9a149d5a352500c28349a7814614d40a949998216513456b83c31545265e0f9848f0ecd25a62219159084630c2377c5030a0a11bc2668026846f18cc3778236835b134c09381ad037f086c5b241ad97e60ffc269812703a217bc20c941f2192516c0b680bf12d231bc1e081ad0f6650f49bc936f0e1a31248c3894119760adc61641ad92d231bc4db8cb509a6049c0df8cab0e6a33c40d685fb26d6312447894e70fae42a465141bfa192033ca2d8bf3111a181c1198c2d042217f43758943037d25a686480cf28b626dc65a84d3024e)) (q (ReplayFast.packedGroup 6 0x104c3ba825f0d3522c602793bc867b235413486890985097e19e825f169206023f3c0752bb91c7e65d81b9036611842dd88c1021610c404e850911621f9a1ebc71f07ad26b6086810f1b390f2e19e81bb0796097ca26810d030207c21b9c373248126a61be8047049e4b7c316876693332b9c5a2466793fa326a082c72515d6104c19e83cd06f2199c1e6833d0e4a104ca9640d3853e041426680d30179264646a95810d26166a02ecfbb1e2a38ec7a3805d1fc51fbe2f686e50ced0f5e39487ef07ae03e21dac3b5097e2bb24c6d0f72439261e24d904292ef42f42b545839cda38342c18e588f1759a43c5950a8de310c4ae7820e87e70c945be4341821610c43ca83090d061bc2187c62d2a5a0fcc1a0956f061d21f61f983e92d4a54b23f7c7290e3e1d343f743b58a520ed23f3cd6d2b99198e91287e7061914c629886628fdf0f5ca7b47e78612430485f868d0fcd0db6085843106560a64207887d01ca545c1b6425d8fde09723bfc07d0e11138e21884e307aa0c8c3c0877e8c7318e410049698dc62802316c62d0c521d2a4a9c92f16d50c6618c91aa8f1b02743c649498e6207ca497c5f70a5232fa48ec22915e5244e2928b54920316d46844885ad4a1d9a41dc0a312251f5e2ac936a8a171cd447887d70a1517ae30485ea904f2f2c62193f3189d205656d944a8fcb08e44c48187041e561c0a947df8c1210d43bb8439934a105400f90912b46572c431843904020fe4a7b920126691ce603b903e8e13221495094f68d1f0604b484585879a1d0c347450b8b9e07dc2a288b70a16161237fc22115091a9668f874a841314a430740ffa3562caa02cc05917fe03fc02c82090e12088c37f91d7253a040c284809d18861a945e5835716811a9626485250bea03ec2108317052e209c5a086e7031656a40fa45eb8f7a17ac352470980b21bfc62890150bea4e1c47a88751886172c9ee4357889a497c4d2817f0b6a0d5a37fc0ff0412112402c863e8d6f041c0819557041a223c674463f84462d02104c05904522b6202cc05901fe1bfc38487390c7e082448d86b704462cdc59a8b31167a17cc3dc8d568e7308a456447098dde005235bc4350c121ada382cc3526d6302237fc0ff00b2088c0b98b3885f30c6c591405981fe0164304843505f21ade94e91d72b46145608181810a120274b4842f98ec6005417c87b486f71eec58642f985d60dea17ac317165508c618b8bf8811b14d40838ce908a626b202cc0ff00b202349d282ed011a08c49d287ac84630234118891b04464e9449786ef1aea07b2118d3a50f690236046942504620bb63dc87ac846350943d68413132250941118b2b0dde1efc21083ff062e0a5c9c386eb11e223cc50e8b5f16b61f5c412873505ea1c3a046c08d02bb08a466b408d811a08a4587408d84461c940468229002a2a5435b8aeb21921afc05f8ab7286a2c0c50e959b10290236a11873880b3349417c80ff0446016431f8b6b0c161f1404686f702b907b65aa8a1d16be353c5ad415d87a207b437784030c7e1bac80d815d143a0924591415d968e0efc58f408d8c7e2da202cc229161e088c11482f901fe182c38487c50fca005454a8675089a0384ad0925f030a20742d88ce92b86073cac38d5500b201ec0a98315080617342fb87710452108430586f70a7612449c386eb11de23dc8288e791f6a3b1476e8de511be216428a808d05da1f3c41687050886279c3ef815d0dfe08c23f2d07f15290e2e663897685f303fc114822305f21ee43dd8cbd0c7e2c4217cc38b05f218fc3d6c22316d50be61c5822305f218fc59542f5a9860e1c17a479392ee1f945a942f984460e2c3c9863f2ce61bbc14b83170b9a17dc31f822308421efc9c386eb11e223cc47a88f705f224743eb882510ea216417a915916be2d6c307850f140e0e1c50e47938c7e2cb43c985f716ae5a246a84793852e0c5c1ff85f70842112437787bf16c22d74b3f93870dd623c447988f511ee0be448e87d7104a21d442c8b4b05ea183c8ac83870a1e281a1c5c22304520e2c55d8b11153205cc3028af88717088c11485f70e1217341c58a8b02e63544558438b8b9a17dc11483ff062e0a5c3b180150f26539c9c386eb11de23c447a88f7123a237c3eb887510b24fcc8ac8af315e20edc2a2860f0a1e281c2c281a907161cbc95f8ade8f27088c1148ba7151d1d8e0b987b48e7308a454a47098bee2a5c20894e724ce322c6a88af68c7f427ca0480db019e18fa377cc85032232140de809d03dd19ee6fb919681ff175c115822301fe19ec5239425142519ee07f82230456175c33d8a15136e4fc45308a590bee1ee42e486eb270e23c447988f511ee1f5c412887510b21bbc51c907f1add1bbe3dc85f708420c5c14b891d01f6512ca2682f50a3e268452a83870712530a371c73526d64d5ca61467ba84a094a317c22b143d03fe111822b0bae03fc5288a4714261eec1e8929501ce16b65258605146d03fe11585d701fe2974111822b07a2039c50f424986360efc38740ff844608ac2eb8a430492297c51c8a150f7603fc53095430b12295c4f284e48b13475c0d9929d0d6218243bb85ed19ce19ec205c0bb0b8a154431a863b0e72261a07fc297062e297c3dd80ff174e295a07fc5f714be1eec21081d10dd64e1c48e88f111e623dc07d80ff0fae) (q (ReplayFast.packedGroup 6 0x264c14f4331866203fc17b804d11a2512c4d0941f02da4324148838b0a5a15142fb85c90c16183c45188810ac21c3457596512a0a2dbc7e8433181fe0bdc02688d128962684a268291071617dc2e48d71053f35349b58a491a190a46026838b05ee03fc01489a10bee172414887150a16183a148d09103760f3c1c985b10316598410141c98a8a026c0e48cd127820a4446e816d11d64dac2928a63079e594a0e4c09b0bee1724307893b14e628ec45b9091037651341e7872f0b625864a8c409b820a28e452b860514bd013602680ff07160bdc115801f0c16026a08dc5f70b9224ec65f8a5081371bdc5b783310f8a3fc402ec6eb149d013607f900907160bdca0f90c902fe035c3998509009a2684a25806d00f2433c2cd93ef07bd0136115801f00b20ff421185452012432406b8509283e05fc399816d020a01342fb85c916de0cc412d81c911de23d447b888110ea21642b0860f08861c3408d8529076e026c02e41c98ad603b439783cf0e720ec200fd009003e06cc4988508803f10c466d821302fe007c2dc81c881e710c43ba941f28b64324259841901e60a7c4e7438b85ee0e2a1e5c16d05210e4e84881bb13690e2e1158a8485ef03fc1a1823500b2112422383fd181a0bdc1c58bed17822fa45ef8bd1270e1cd411d83390772096c47882e707250e2e1a1823500b2112422383cb18c2307464383b90716139465043cb868608d402c844918420e2c1e58c6718aa2e9c63243cb862e0ff41dc825b1952139464642f781fe111c17b8bef0b920d0c11a80590bea11241e583d50b92104c9c38cbf11de149446f93c117c9104e5fe836117cd0f5622485f50686104c11a8059283e43240b680bf07a9104e5ed8d51179d0f565f185250c1e228c418886f12ae25021e5cbc7177e353c5de42f781fe0d0c11a8059088e0bdc1e5838b07aa31b45d28c6a87ab0c5c1dc90a10a3e2e3465843cb846a111c61342f7868608d402c85f508920bdc1c583cb077717241ea85250c0a0eea1eacc5f174a31721e5c3170b920ff41dc825b2142147c64e93df10ad0eee65f8c76871708d402c8343283e43240b680bf01da0ade14b831707fa0ee415b851f1282215438688172ada2baa17bc343046a112417b4343846a42445d0842d079e16c4ac783e70686362a17bc0ed186a353c60b423588c232ec08585b10b7606e40d9817b12420bdc01342218716331c59b41ed885a088207fc2230c5e088c07f40c7852e109406340ff96b6088c0f6863d0d6203fcb4d8b5f0bea550c8eb81a9253a03ec11a83b58a4a132430788a110ee222428e9567298508d602c8b2706e608d442b4395862e096e1dc870e83db088c0f6423590ea244c30741ed83da08d40f6825a86fb2c9c40a8b2886e7101459a8b45062e0ee48ac41ed81fe00a446081ed16d503fe68d80fe862724ec54140ff844603fc317430f84562852110c1bb03e6563c04e834319ed03fe1118221061e5134aa180fe861f0c3c110831286830ee428f4313820a106c02c83fd04b61ddc94e91d7086a06a40d98b3908420bd450e83390772110c4298839072a1cbca7b8305a4020c12187c22304420c3c8eb86b1036617aa187c221061e08d6a2680ff81f62dac211823511e6209459c82f50dd603fa187c22104b701646068b6b046a23dc42c825b05430bd459c425b87fa24142214235a70e2ce2110c0290e3e18f465d810b118206e40d9845302a605442908315044617d4082860f114222ac4758859046a0ffc5b5842308860dcc1dd4105820a173c2e485cb0442096c1148a8f29ce2bc212dc22104b6539c3da425b8442041412d81730541096e2e485cf04522a42110c1050b8e427c110822b2bd108861a48059020a171c84f8461299a346a082c22104b64ea415082290a7e14c42fa8105136e08ac501889d14150416115825b04420a8400a89a1045217d4298853f2752539c5028a03141a227445b8a0b0e6a041450042a1a752539c1a4805903361fbc27183d50c12006c087903f1342336c0d48229045628144b48a0c84b70884114834900b2096c3fc914284b70d24110805919760c3c00a945910d211842d88229198218f430587b50822539c33b820700de01ec03e825b0f8a0a84189814d18790c4e03e807b00de1f9c1a090bf0dad0a8637089830a764174557905e84b70d2402c84610b6218f43da8411040e539c0858431139a3f6412d90f506261e54150814d29420ed206fc0df0a6a027c0a9430f8ec608861a4822100b21c7c65d81b907a20c3c0698d9c86e74dac50e430f8c1608841a48059061e0f4465d81b3037211842de88c1021618f438f8431288e1f140fa819103020a7c1b98765255a12c4a9e430f87a232ec0dc84610b622304085863d0e4a3f6412d90f52b7e09a43e94235846a2ca2110c221252a502484f85b107a20d2402c843108b60852110c3d1069201643df822107ae4a74351819106fa011c4d6425f832202840fa42218692016421894470796097c34d89a104421f5c2968a8284bf0d2402c825f0e4a104c218944707a20cd4187810d021e26b40c089a8861f10c418786f110fa1d9a3ebc5f30fae088c1158a168dff26049b5450b914223ac9b580ec88b7471c4d642218efa249434d822116b6287c50e852d1a2d08862f9822114ca29dc285845a8d371bfc5b5425f87a2) (ReplayFast.packedGroup 6 0xa053c0a700050eee460891a87631c0400143ad869201621d2c7750d9d0e5e27989328727071c534438b8026223a00ec53700390cc602683730f5603941be85cd16722dac9c388ef11be4f043658b5b0e1a1404198437d84462d545b4837d009a105c36c913b1a350df602686d901ca105c6c491e721661ef43ad837d1672254c5a7437d814618844d381f302be02321b9c7ab00b10d8602981f4868b595415694ca86833fd4808855b1de10cf64a481f480ef01dc19e4337923e507a11bc5ef0f7a10643c887210e361ddc1a28433046e1fcc36f941e8643107cb424305879e0e5a17ace8106aa3ad2148d437003e551a142d55f21bd096e0dd9602841317942e284cd07b1026e19c83b9231d01361158209009a50dc05f93f104b6026c6628a711206294a12dc04d19ce0826111809b0c5d0586b09816121bd07262478b8e81ff064c2378576818f475c94e81030a12027431e84e7018d026e04d91d7253a040c284809d0c7a01342738105018f475c0d984350c12568caa1929d0eee190c063841b060a56a2063c7bd01f253f43598d5a8137072406380ff0136013411084e703da315c5e98acd168d07260e480ff018e026c0f68c5b159a2f5a0e4c0ff0392031c04d804d0efa139c0f68b4d133223744758cc68393088c0e480c7809a088404d80ff0412096c02c84e7050a031c5f784270bee323c9f988dd11d623b43d040c783ee2fc464880c718550a165948793166d096e104804d09ce088c1424209870603fc2e6809b009a139c201820900b2096c9b588ef11ee088c46f88590f0a0a443618b2a85230dcc593425b8772088c5978b5909ca2cf2104c04d09ce08243d64221a896041c081820d037a252c18940ff81fe088c11041ed918207b2110c1c903da28720e4c8c1143903fe04d80ff0442096c111804d09ce2ca4446837d0391096e11180ff0442096c02683b905220f6c0e4429189ce0a120e4c4e7166e072459d4285911a2d7a12dc04d09ce041402c888d04462cfa110c04d01fe088c2738b6316da07263039447037a151c2cb91bd0626258c3ba85e707ca0a142e240ff809a139c07f82e300b2096c026822309ce2daa07fc1c901fe0826104936b11e220f439a8cbb0352225a104c10500b208d431f41ed879e07b20e4c04d039230dc9f882231679072611a87ac8137041402682f50392082463482210892013404d805903920824657842911da34344778bef104607dc5af4221809a08240e4809b184d08261898535052107261048321020a013404d805905ea07242048449044615f42e6822111de237c3c287830d7e1c3419b8331925e2d3a104c04d0892041404d82f503920164204832106621c142e688ef11ea237c43a90950f0a1c3435f83370be6082460743318be615f42e6822111de23d446f88750f0a1e0c35f870d066e08245994321820a013417a8c75009a041417a81c90642026c02c833117f6109419c81f70be610242e6876f052e592442488a311ba42543c2870d0d7e0cdc1048c82866311245b54321809a026c61a42f58bca4244a268ba1037616ec08183ad109e0e94013820d013a58fa12dc3fd04b6088c17a42858d220a12148d44728960fb435b41c9809a0724148809b00b211240828bcd046232e49c388f710b245641dc822316950a4604d8c328393013404d805908920724148831311da309c634842507fa0ee46578d0d11ee088c42c82f522b10c4e2a388da8523013404d8059089217cc14883130642168c2e78b4d16864e1c37585291b050c8663a892f18a50c4e189822316550c4e1fe831704b61eb217bc3fd04b50a46026809b089203fa0e4c72301460cdc23285351afe1b4c2a440ff84462ce204dc4611976034c2dc81b903660f62026c04d013608ac53b404d852203fc02689b72a86026c11a80590392329407683b909ca2faa148c0ff009a046c04d8c88839303fc02684350c12568c8eb81b3253a33a444a83fb046a01644db811b1916026caa18bc11822308c60186c30772107c9e483211709026e04d80ff009a046c8eb81a9253a03ecaa186b1136e07244d082f700b20c4c2f985c90a5a0ed414843138be601642e4852d076a24ec60c42f781fe013435881c91342475caa1809b023606a494e80fb136e17cc02c85c905ee0ed45398a63147a428217bc5ad14a1072607f804d136e1ac408d809b00b2072417b84350c12568c8eb81b3253a33a444a83fb0316027465693c111d221640fa83b722b2147c18d8b7a85ef304c1b08c28839307242f980ff009a475c0d9929d19d2027421a86092b4605ec04d80590b92046c0d480fb2a8626dc1da82910a42055c18a8c99053f428407642918b92183c49d88ab17ca317442c8340839317cc07f804d23ae06cc94e8ce9013a10d430495a302f6026c02c85c9023606a407d9543136e0ed42f98c0112f230641dc893b0c9214844ae409b81fe0134358863d1342046c4db822b0e2a17cc189809a8237112400f8588809b08ac02682f714ed03ce00f80f2809b0bdc07f838b009a0a44198811b134203fca25944707ca54642d980fb084601642fb91bd0e5e1e7c47788df278208ac528823b14e5046e08d852d00b217dc2e4860f12762284475936b039242440dd842d289a0f3c2d8951907ce15e41d741c998160eec5ec411b80b2072408d842d19a2)))) (q (q (ReplayFast.packedGroup 6 0x2343bb815d04a60414304843500b2475c94e885b0c7a553c85283230172073c1e883d72a99094e04682530c7a0162129c2c1011a0574129830f009a0d62187d29d01f6475c0d4808d00b210d4304815d20fe02e420a899f045226842fa86c107622b441da8ad28583023402c863d136e094e111830e811b02343da815d01ca094c046c15d0622039400a80e304521a7c053907f0c1211848eb805b253a157c0af805316061d0449382c1011a557c2b143118bae10d430483490eee0574026899f08710bb65048325156d029e0ae80a6856f057402d8015099a2b1434f945102da250455f423baa9a1a8a0aec22b0476057460d423b845608ec0ae87b30446595c50f423da1f62d540608be2847705741158d2a843b46d49a2820282bb08741148cd7043a1ee40ae8223088e2daa10ec15d0f660c420aec23d02ba261410e8c472b9208ea10ec15d130a08f43d9821d04522c0a10ec21d0477088c5af421d843a17bca1e93f724be309c3d3870d0dda2fbc11d8c68847b182c0ae89fb0f7632b20aec15d05da18f411e815d0f6908f60ae85f30f6618343dc822316d60164a6880f9253a475caa1872f0dce03ec0d48a1d047a225a159c5450a3211644ac8878841f122499e8079041d0a762848210847b20fc42087d9112216aa118d26d0912068e03c815082bb068c0ae829d0461068e11881a328461ecc14e943d27ee1afc386805906861ee463a823d19350a763d9965684770ee411d423da83e05b486480bf157908ee1fe90c9283e02fc0b6881a846f21a48c34231846208a41bd42319a4a112441581a30be61eec61984210f761ecc29284c906ae2fe4118829701f24a74373889a846b1dbc38992ee843b2064a119425046d068e11a863d02b9016e072805b00b22b6400a836d0209016e00a80e50476016c10e8b710d3e05b40d1405b8476087400a869f02da0d4c2be80e500b608f465d405b8476087400a869f02da0d4c93383e520fe17cc2be80e500b6083c11ec1a903f22bf411c83da84770054072821d28462c3210ec0e5228502d693383e50d3e038c3f240a7a846005202dc0fb13122acc561892916010056053863d00b6029c195810509e6039400a82290c16118465d80b50be2087456c822907aa10bc11483d504762c3205ac32b047232ec1e9886907aa06a41258ad9062a138c05a83c3047a3d647b1814d13c102d65508aa705ee2a72053c4f300b2029c15980e504524a748eb89b70bea0f5407d81a9085e039411489b7002a02d41a680e5002a08a4226816d1606068e1a98afc814f0164279805b0566039400a822903460a740538af315e22bdc2f983d51275029e0728229159208a405385f507aa08ec15b429d81ca0ff411480a7075a0c54864945b1ad2033c31185f507aa2b2430788a1115623ac42c9387145245620d1c0e5075a0c5400a8229089a4e94070925f02da0a7422585b1034603ec4538215230e10b443440b5802a08a42fa80a7016a2c12225cb0515f624f46cf8aa0853b2bc457b829d1b3e2a7a15bcd511621016e28080e500b618f4230810b197616c40d484f303f2089c92f810508ca00541148ad315aa2b743718ace80b71404072801504520164279805b253a475c4db80fb020e06a415b834d960608a41ea85f5014e10bc11d80b4856f26dc226841302be0d3415b442f84522bc449d8af6869b05ec22684150dea34e466542b78c1210ba05ac3b515fd016e02c80e5002a08a458180e5045202d457a82b700b62c3c1138adb15910ade072801504521134070925f02da16c40d180fb044e355211dc93b113a2aca0d1c1a306a62c0411d8ac283472b2c11d8b10816b03941d6834d2192507ca2d93a5017e05b405a8229056e0f542fa80a70896183c35f88a315d620c4386894115c902d620c8775085a201c05a93f715d61d6c3a681a2889708a42fa80a708950ade5608adf056e2ac2280c2b30452039431e8cbb035213cc0fc94e704722b64232c01504520f6e5818b0f01362872159c05901ca00541598777253a475c30484350206041c3bf87b5233617a411c8b1501ee21a44eb89d3027a4c6422e84c308c90ace07284f3233608e4280805b856608a4587822900b608a41ed8ac08a0303948cd8239002a08a4864941f017e05b42808ac5156a0adc570450181ca466c11c8229161e2b2402dc05b05ee2b92279c0e50f69138e55d8ab501362ab2266c22315190f6e00a822915962aa46cb897727e50ace00a8229158a2ad458283db127a2b8414b86c3062e0aca259c5590f4112c6653817518a111962df85b50e4e3f6a1bec20d0c8611a497e8d1881cb088c072437382aa055c081810701ba142441a4331837a07ba179d29d23ae263c0838103036614240f480f12d62015416d42c387fa0c6c9f140e5809a0d5c3d5837307fa039494e91d72a8603ec0d48b39143a0ee459182f905e50396072804d06ae1eac2fa8b6b1672354c5aa40e589a6013483f837d01ca0dcc1988349253a475c21a95430206142404e8161009a41fc1b987ab16722d6c50e82f9214105860c9846f01fe015c142816105850a46224829088b71cd437f40e78f3a039a0dfd31f037d10a62fd8d5e882f174c436441386ae35821c5c00f07150fee1bd8b0886430ff419043dfa9ce1fba1edc01512390af600282bc87b3180c6bc43d59982) (ReplayFast.packedGroup 6 0xb0c5d742b5a67a122493690eb03dd02e66898ce5058e07dc15a8c9b197231442ec85f909920b643d99369096202e465342d98bf24d7437b81ed18ea0ce41dc876f186a180c38e840103ee581c65385dd236624ac2908c83091211f45dc82630586095c4298f9b10ee4d94177851a856b4d740f681f70bf60ad416c87b30f6e4db49b48c99186631cc2e388d719490b669ae81ed08020be416c8c3318e609245db42f9a6ba07b460b8c5b05ef09245d442d98bb617ec3b8935d03da180c0fb82d918121c141dc8339013623bc47984c92c0e06a441687d9184249d42bf91b301f6148428d42d98c061bac9c388ef11e623dc46f87d910b24f0428c82c3174626f45d642b58bf64d7430181f7189e310c61d8bff0bb61bac26488fd056a30fc4de8c44858f2d7c9ae81ed19ca2dac5a08b69143a2ce43db82f905ed0b163db8b6a814f05d42a293c111ba239c42687db014e1752160c6c9095e47da15bc01501ca29f2115c01f134217fc2f68619289606f4a2380292c820f94115933e84a7007c4d0944b04a6511a072c01f134203942ff85e30c320324a2581bd288e00a4b2083e5267e5464115c73300f24fbcb3140e581ca007c35889a081cb0394114c01515250396064801f1342512c00a941f02fe432400f89a111a21ccc21b96630eaa03920c7c18f237650dc30f88b1201207bc93e80d70ab906ee27b931e82fb361c0be9053094240aa0bec4a52d71041671a8fb9025a3a4a073c17f036e07ba064c01f1342039c37d8741134a41fc08285e3237e032400c801b0bfe18640be853c820b005408240e7803e27744d040e5838201e42cd401f8376007c1e8818d01ca4a54a0484312bce427a00fc0e70bc64db4072801f01ce08ac3af85e301ca08a46c8833501ca15f430184310a1a084c15389af2a0226340f384c1009e47fa115c0e7135e039c072822b01420a9e30189148457039407381f5031605fc191850c8453039c4bf80e48447005421b40e7802a088c073808d01ca007c00a80e5133e081ca788c9284471eccb704207802a2fca079c409088619442d382a681cf0054073879701e62a4c53f40f381ca03cc0ddc99f01c9039e00a8cb301ca0b1402640e581ce50a40728bff01ce178ca1480e503764db406a87b314ba51145e541bb81ce3014a1480e518a1039e073805a81fb005465940e781fa06ec1e892952812039c84f80bf0b62171caa582230452081c38695752549081e201831f040e1edc115829fab3a1e0a114c015150229bc51f87b7034d088e00a9295284a29fc64a8bf52c9632da0ddc0e5023503f607290912a8606ec2d8872f213e108407e411b802a312207ec01514b631342fd80fd0dd61e8c47988250fb20c64a7f965f179103961a4811b2722178c07282b726da301406a87b316de08d40c78c2505ee300a072c11b0bc64e442be8223045203949b687b316de08d40c78ca705ee318a072c22901ca046c2f1939126da1ecc5b7829e856f046c2f1936d0f6603942a283cb04690a4693a821304a70f94a8c42358bc6180c8ff89bf040908a608d834901a9046e00a80e50452293411a8c07023630c43db82f726d60c944778bc311be43949e08c1e823700541148349149a039494e8609086a1f7c5e1811b183e50dc148867a82370054192876f0e26174c08d8c1510a24d3c1f089b8846b0054072877d04522934aa18a92840f005464b95bd17ed06ee84885b1079e51340dd842d040d08ae00a8c5928262f52103c253075e1ce41f39199040d08a600a80e50efa041400a84212a86475c94e81a901f6023421b831f01da1ecc850832110a6207c41c88970e5e53dc37391ab194643945f9410595260232072c34901ca04149c885e319ca4db460280d518161ecc61b8b6f05ed041600a8c2d01cb03941a481052722178c672936d180a1ecc18f80d519720bdca228bd881ab494c2f1936d0c06105406490e721ca269406a8229003606e414e871110c601e40f9875f06660b62114d07f0a79088e8eb81b3086a4a743bb85e30c06551ca879437081504160728105002a10dc3d984212c5201342fd87a111ee2164161815d802a2ec2082c015136e32ca048c4910121039600a80e514a2339452640e5811a178c9c88ce526da30145338d6b0f660bdc54340b98a8a08d2053c5d30e26135426b84e10f0d023600a8a7c80b700546164059802a328a026ccb5002b088c00a8229009a2a5200ac05b02ba02e400a804d045205cc046831100b1023605c805b009a08a416080a702ba02e400a805b009a08a4082808d058e2c0a046c15d017200542f6907f01c602342fb805b009a08a45618afb1566181c0724105811a02e4026822902ba4f0438988dd11c623ac4199387056d029e0ae80b9002a17b483f80e3014e02342fb805b009a08a45828ab9111a181c56580e595de03ec494408d80b6057405c8015009a08a4111808d15322c1c05381730d3e0b1ca288b1115ba05b45808ae91452105a02dc15d017208a402d40b98bae0136115822306a60574026899f045605740728223020a287c0ae80e504560234461804d017229ec2f990e520fe29b438a805d09650416115810486a705740728a1e869b0f9410943438532103c3c483a305ad0c464468ad4861f04343c042c1911a2c0a129c1bb21f902d616380b4820b05740728a85011b)) (q (ReplayFast.packedGroup 6 0x86c504939114ca176c0798a7b0806180c20d91b3150a0a7c3868a310492293c2868b93021a0a9c10680ff0aee11a429e423581e629ec0468603003e282411a811b0fa229dc9ad841b150a108c2fd8cf114ca10b48d195a304260c4c3d0805d021a0c7c58a80f70086013c4af875b0aed0c4e0798a7b003e282411a811b0fa229dc046860308362a146788a65085a0f6421183c5080623dc42c93e7088508d60798a7b003e2824046895507be539c5328a85081a29da079c0f3046a287a079c0f3023602346778a85043628241e89447005206f4a258df103e20f9452780fb2cc6060405985fd270e24a44778a4111be523435f8333199508d6079811b011a33bc5428161032e1f54527938701e6046c0468161032e1f54527848d19de2a14211840311ee2164221831b146103cea288a65011a0ee419c80f314ee107420b9607141205b450f8029046903ce046860326b646cc2a380f30a86287c10d8a09237a06f4189874d128a129c9bf40f386422dbc0794321811a26740148a1f04362822079ca410a8e023430191b326b6514453283b919de2a14211877d064203cc42a870d11be4dfc5298a7109d225c2246c08d12aa50a453283c114110f5e0a2929c87630f5c10d83b083234a740818ccf0d6206440c580c681731c7408181470286494c34780b888cb512c46d814708bf16cc8c44453891a38ea225c4e704422eac05c4437918e10da21cce3b1f9a12747ee4437a53a040c8eb81b30f1a4d744c784350c06106c3e087af29fa18ac238920f2d6110ce38e8c05253a02e408181450d1d10be3e08a2288531c7430185e3123e062c6748aee884b180c4de441b8f824d6a206c5450851102e29c892b0c3a16cc4b143dfa852180421a8d9b2b460f7a204c9a31b35101e09e833c84d35604679826886ef05b420b43718ea6528a1b6c6292ba50d665e286c3182d0d4e5fd8aab19350c961fa800506ed0ace06383d284331ecc111808c83fb037472141f99a7249820b8c4b7009211da08dc11b02e2339462741718236180c0fe8c4702e217741598a5d26ba46246898bff26b64fd429c8c430f6631443758c3f10f64e1a0b8c1fd188e311410c8c510bf615140fc8ad9023605c43db8429187610b448791a3082a03ec5e582b314ba4d744948bfe856707e41128ad882e331140fc8ad9168206840b883250432314408d935d17fe1bdc3758f04843307e456c81fd188e174c08d86030eee10d43e080f90dce475cad182190b4a29740af89ef08be0d4c6218c3f05662d0210cc11b0f8203e421a877703f22b6430191d72b4616940af835304322d021a9c6030bc6186c4648d0123fd0c9610c8a5c83fb0c940fe8b40864b0dc40fc8ad9023607f45a085e3237e0c9462284ff06a50c960fe8b4103f22b643be87b3064a0d4e1128a5c864b046c2f1860324be0c920fec1f904362b620fcc1f914ba03941b641f983f20d4c62241f983f20d645a041f98ba6100c08d939118764d745ff84250ede07dc0fc80c70d62512c62880fb1a2617f43db86eb18864e1c26488ef27061fdc46f882d282e07f484a4015802a58a214ac0150529049e00a8126835b00540d64003802a000a1fcc01524c90f8600a8b9887b7005456343d7802a2d9a1eac01519550f2e00a8ae2876b005458443b1802a2c2a1d7c01515450eb600a8b2086fb0054649437b802a31ba1b9c01518fd0dc600a8b8118910d6600a8c490bc60d4c622892b0e3a111c2248c3f12b612246238c4308b211f480f435386b2139c1a9435994ba0d642d0836d843e2d021acc9a1003e2d0410f8a5c86a7005462485dd12560c4c0634325802a312462785d327aa185c62188271012148429c84c911ca30fc4398b86863f04342b2431999021edc6414311816604f4b1342f98b6e271c07842d98c06468ca2e86dc856705c415942658ef21dec01540c5818a1f0435482d929a21d5c22f83330e9e03e495983a729fa1aec21a815904ca25bc300861d26b64a740e584b91bee59040fa81a506e25524662885c818b117c1328a308183030458980c51635030606080c316ed099635482d90f82099410f8b7f1671099617c86a905b221c4089833313821a9c13289c10f8253443ab9539043e287217cc7c102b20bce10f8b2285b31f0416c82ef88664cba16cc9c328550b1e1f292d4858717e42a28b9683db0054af041618bc65322053c5db0ede07dc05340c7802a02e40d68cb3002a07b405c91d70efe2d94655801518920054aa18c6f23ae4a740818509013a182421a95a3024e0ee419c816119260b0c65180c706fa14ec1b942c38bf207dc2a2840d0fba16ba0b0c0152a8631bc19c85f923ae4a740818509013a06cc0d48609086a568c0938453107631fc23e82c31946058406342c38a8a1034b26882e83db005405c81ad1966005420180b9035a07b46558c490e7a32d45d88c6f013609240d48cbb185905d600a8b6481730b0c05c87c10c3a14e49fa85dd115218044e087770e3a4d7421a91d7253a534407c8da7119653f40d98ce902821cfc2038d0b22de18ac35d83f908360b6c40280510a260bcc61f8c81174631ec0ba871319f50b0e05c87c127ea177430e8539056a177c4548b5f16822da45aa8b4f16b6116423e8713203e221c82440b98172339465682c326ba309a161ccaf0f6e311c4ba88f710b2) (q (ReplayFast.packedGroup 6 0x3c940af804523f226f40cf4099806a053c19586f720ae00d419586f705364ec404c829d093e124c82391fd20c5026601a81430292053c19586f701a20a6c9d889bd013e187419093d50f861d7c684809924ea07141c9923b1a7204fc10d81fc827f136426d8ec2806b0cac37b80d105364ec409f8521006a051c14e861d0ebe131201ac035028f1284734403585361b5429080d12762019c195829d137a00d497a807b224212fa01ac6d50226051c0ee81e31de63e4c0af819f034203741238ea51eae136c01a41478daa0a947178e4f03be38240af819f034203741238df31c3a136ca5c413f86561bdc14d93b1028e04fc0a685390539053636a8491029a4c1473481e3092e3ffa0a3c32b0dee415c19586f701a20a6c9d881470a7208440df829d84362d3a0dfc14d0ebe4c143ae91d1278e2dcc0448e68829b39a42519062827f39840f1900681e3403c0ec8f2a81a3019c30180d1029a051c29b8539234608448d2910907de0a1c21681bf24ae177400888690a8e4ffc1d2921481a3180c9d88067053a46cc30b80d100a62e4427d9275027e084a068c0d10c3a1d6c3aa875f0f860cac90586f70c0646cc689829d05360a94167840f12e626ac1bf849107da0cfc10991a32b4633a40789405028600b47c0846b0db61ab4a7082d303ba399456b8e171cd639b4327889f045e19e417cc6fd0c4d0b4e1698ee315ae3a0c77d8f011e0a017c327919c85a738147058dff0c9e442c44f42cf8c06034430e86170ebe1f0c195920b0dee46cc689829d05364ec403382a502260f4c1c18ba1085a514410991a305f20e741cd81c5028633a41be8471059e549433894e1022a0b4c7038deb1c0237fc26e8e0885a73b8c56b8f030ca60b4a1bec6470c5211ac1c094e1022a380c7718ad71dee45cc77d40d19a260a74301829b23660e8c332837d01a2040c14391a287472e0c23c805312bd0df614d837d074624621bec29b06fa0e8e029804912bd0df6334865f0cca0a7490587670c5a08cc3669275027f04fc143429d8cda01548c891888537019c68980028527404c2aa8ffa850f0f94ab4427b86aa046a0fecb5916a62d444f58b4483230e8c15e418184360eb205cc62921b9019e0c880b90a72187419093b100ce1c7449585b312c6031c1e8862104be07cc0af818119d203c468440b983224ec414d832b06fa0ffc05c8c7b175a308464f8b5b08024e4421b8c630492329a05cc3ff0322180c9c88287080207dc19580670536344c11085d107b226ac0fe837d07a202e494e829d01a23424263827b17122ebc5cd8bb90bf222ea13dc27b181e314c641824918f90a1e1ec806705360644689822127622d3c59183d104f7134c22c89ab1fea394c13d8293050e3e5481592511eb50ffe37783d983224ec41ec437d83224ec41be83d988ca031a1bec1910f6618740a3814d00ce0a6c4f789ab03fa180c9b689010539064603381ad024e0df439e83d1032207d21bec0a7053601642e9832b00b61084201812702ba019c18a837d07761bbc328837b07aa1c3412483d12a9a01342af81f4871743fc982801b001e07cc0f783d103490df60ae83bf07760dea18fcce924e90a6e14d8195024e0c7c29b853908950c7e14d8195024e17748c4429b8536109414d884b024d0a6e1be829b063e0f6429b838a87b3112c18f42cf859e29e21bec5dd063d0a6e14d831f824e019cb48429b80ce07d414d85b90aea15cc33484750a6e468214dd3d52c6e019c0f791b3029a051c2df831e80cf05240a1814f05360c84684878d00ce057c93a43218b6a49e2189cb9f237d019e0a18149013a025c03381430292027418985b5063f342428443138536053c8c442f78bbe57dc9ea415b82b6501214dc143035a0a6c94e873c8537049c0a1809d06560eec642929d06f6029c02d815d07aa01342018248817b0a6c06880bd099e34fa161c097013a052c0a28a350f190a7e6cc8d768443088400182350477089404642358442000c1be8235193617f49ae8c1704762d540ac93b10f662f8c9c383ff062e24a447b80fb10b246948ac890f102508ee110821b000508d6110800306fa102410d8b5484430df4110811b04761c7411a8c9b23ae145494e423586fa088408d9429046a0a7c64c87b716aa08ec9ae8c1718b6100437782f7191d0a7e1be82212572046a110c22104770234072829e844308ec1be939118b60ee419c8221088e102c6448b5511b633942d98c991986581a11dcc8f0476023400f829f843e2d5211dc37d191e4e4462d83fd0692031c9ae93b102b2301460b8be30f660e5464d4235a7220df2079d42902e6000a053c1ad01f902360538a83011a1f0c04680a726e22a0a053c08d014e1edc54288c7011a029c3d9861d011a029c3db8a850f66301450f81f714e233bc53d860326b629dc2a2929d01f610d43d786e70a4217e42648b950aad029e518829f14ee023411a8a1f043628249c88a6501e629ec301823b149e10c410981a9014e29c42ef894f27ea29ac54289b1058508ee0468235143e086c504939114ca0efc0798a7b0806092418d842f1509029e0468235143e086c504939114ca0efc0798a7b053e29dc2a2841f0bb607dc201877d0ede17e426480a7299e2e54426811b10b223bc46e83d108864dac84a8a5306362a14386823b149d0a7e0468235143e) (ReplayFast.packedGroup 6 0x453c04640e188ea525423940d388be0052068c6170029029e2ff801480cf482c00a405ba6ba005202cd3ad058d013629c81de806f181c0838390802b016406983b500ce0dec00a805b0292023401b804d021633c444683d4806f005402d81490c7a023200ac0d3002a00dc08580a700ce0dec06983b500b20ef40684037802a019c1bd80d3076a01641de8037029202340d689fb01a3086c070403781a600dc053c283011900de03380d3076a104c068401580ce01641a480d3076a081c0538015006e1ecc111808d035a27ec10d817523ae1a7c5b88236806f019c1bd805901a60ed41038317002a10d4304841f077a147c429881f107203f41ea89350e5e53dc373803681fb214c40f806706f6081c18b8015086a182420f8799006f53bc8d5401580ce0dec02c80d3076a0c5c14b82e307fa0ef4026810b0a3e214c00a8036814f081c11080fd009a029c085c2290431029e033837b00b2034c1da8317052e0ef427280a72b82023207ec22100ce0dec02c80d3076a081c18b83bd0216139410d80fd136e05d2085c05906921ecc111808d035a0fe4370810a80b3034c1da806706f6046c0a4808d014e0f0410d8175082205cc1cc822100b21ddc31e860923ae4a7421a841300b6568c4349459040e25b427282a30f6603e202cc11b01a60ed410d8175029202341cc83d529ce01640d6806706f6013439e840c82930a0c069c0d3044d049e1e8811a81a7049c0d680d30c7a1cf2069c06706f6034c1e8811b0672049c31e80d3076e019c1bd804d00520f540c6918e81c303840ba412780ce0dec02d814901a60f44093815d052a095c7bf4149829a019ca9d8148829b18f40a4c255035a034c1db806706f601340a483d5029a063439e845a831b06a465d414d809a05241ea806706f6029c0d6805b0e7a100c124815c829300a445640d3829a02340a4805b0c7a034a0a4c14d011a052401a82e3065d05260a4814d8226089a0a4c08d0292034c033837b086a18f430491d72a22016ca9c815c8293034c31e829481c3029c033837b01c2466c20a820106ee0162069c14907aa034c00f81ec81a7029c0d6804d02920f542fd806706f61cd421387710e7a100c9f288ef11e623dc412885901a6016c0a68207072a0a5c18b82dd0a3e046c11a929502ea07dc3e780150709053606981ad0e7a1f1401a86f7002a0d6c7f840d38f5606b439e804d02920f542fd806706f61cd49f288ef11be029c0a68175291a1f141fc8cbb01a64cf41b9847d02ba0efc800414d8bf6019c1bd873527ca23bc46f80a71032081c0a682dd023605cc11a414d814e4fcc9e082350b5201620a4c1490052016a0a4c88b05c605240a68229002a0632114c1ad0e7906360a4814d035a0b8c37b87c506b50536046831d02b905260a482e3009a053411487c50e7a023437b85fd12523fc401a8206829b06b4113414985c60052033c067076a0a0c04681ad014e052408d821b02ea514411c83d500b20ae43e8414980ce0ed40d6821b02ea0bac0b981490cea1cf40a6406780ce06343d98223011a06b405382b70236049c39e829b087e11043a19127060a46e402c925f0e260d2c7e1829f048e342a15bc223077602320c6c2b7077607b400f818d134107b60f6808c856f046c1138127056e0d5c053830500b24f0446e88eb2a8606b4033804d0f8a4e1c02d834707f21b8414f42b7844e0a6ea2880c6829323040a44247868e0fe2033c3cf076a08ec1e783b500ce06b4053873d079a046c10d81750472514402c87d107a9019e033808d048e0a0e11283b4848f019c113c08d056e07b2033d1d72a860ed44b580a7035a0e840e6839d29a20f54033811b0fa2016411c80d0831b06340e18b9c827f26343314069acfa01a409f8e5883fb43dc87c41df8286028c2038154837f33544f882771991067e2f081ac829f053cad9826d125906461108b7d0d862eda0c4ca2b26fe014cb4a41819d52411426f901e82a7219c30c41379e3e3fec0ed8e58826304dc0988e62829f0a0c7c3414d87f21b843e280151041042e0938fde81bf103c01a8943048e118c16b40d381a6042c65d80df0a11052608587f9024e089a0a3c3a9060e1ec20a1c0a30a72055a09fc4991cc903c67b196c91cba38a2034c4a5130d019e2c087c4806b00d4093840f035a019c195831500d20f8c94e91d70c1203ec0818107035218e41d880f107b60ebc1fd8403114a16141e540f180d24a7401a8127081e041c21a91d700ce0cac07894fd0b4a0cfcaad40f1865601a401a81270c124a7408384350206064420783e30c7206042c2953b1b4603c422e92b30ebe1d64b4b40f19ab23842034c03500ce01a407883b480d300d40d6873d0656005437b87c51bce049c2078067054a044c0b995a124be03842268185073219d440e85b100d2218c1f0815b2b0e570c80d8fb502a639e4828836f06d614ec83d8f770922195c138818881e300d4068c21b02e900d619593b1053600d43738967043627b204cc47f171100d601a87c11b4e187201ac603006a0cac37b80d1205d00d619586f705364ec40338035029e026409f80f1053a127c2498143202e47f47ff414383be07640a191f91e1647f477c41439e5e47f479040f180ce4ec414d832b0dee00d404c89bd013e050c782914701e1050e0ef900e827f401c0ef81d91dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec915843107e60a641a1898d07a60df4691829302664ab4861413f801a01b409dc3f310e20a6420e4115862a044c08283fb241600341f9887103a60a6409a813f0c3a0454037845f067504561fd810502260c540528e7b250e15ec3408d2305ae0df43ac8133075a105409d811483a70a6446a8483090239ec94382d705b60f9487a90c2827f17fc00683fb02260c541e983f310e20a64ac180a5259601cc9f781d30b2d00361fd810502260c54b34800d0bfe04fc0f083d307e621c420782992382187422f914f047e1d7c19582e507c108fe3aa875712a218540be95b10bc611ac8c28d2e83c359a418a813b0536257c398914e827f0fec09a400d87e604ec0064135864e2a92006c327020a0fec00683d30562044cb34920b062a21c45528b73053204d4698835f086255ec09f893f00d104d603a87730c0625fc3c481cf129e58c2006d66907f6041418a813b00ee09d4552829b28b221a4006895e820b0fec082812f844a000a087ce6b1c2e195c11f8803220a233c45a87190c4a1bf434e8e6d0eae3992082c01507e621c414c8421083e0fec18a8603026a0434087810501d604ba09ac4312b9e085a082c871062a0fcc210841f07f604340878105025f0d0c1e98135025e37ba082c8710646041418a83f30862180c2ef84ed09f21c5c856410587e621c414c8421083e0fec08983152cd20434218810f03c2041421384250696268416982571ff1109e07583d3081e25f449c8425884a01a2082c10506860f4a212d23d2a3a430a210c3fb064e2a9419383c117350df66ca832706f9107e08983fb0159107618a86f088370fcc16d863710e1105e021955888273b3c76883951da9103612b89a088170164021955288133adc200cea7072a3aa200fc01f13410fe605b83f887ff013c27b918487fb419c1ca903287e70c9c1f943fb81ca0c9c17943f989da13421f6d69500290f8e3d294c487c302cc3ea811087b7253c00a43d98bfe44321eac53900290f2e011838f0e6d0f16936870302a90ef668e90f88777178c00f936313410d4e37c88b32afd0c66299914084e70fbcb0682c6847b2e7c9b141e98bfe187430c84af2ac9049e2ff812682eb412482c8393206105ae2ee9636824f165c2d993ef26c503562da817480b300540f481eb0c0649d410983e502d60164a1485e301aa08aca8c405980b2049a02ec327011901660f581e9002a05ac3018213086249d401a8df7002a07a493a8603042610c40f5816b19ca0d249c8950323ae55644a79145230a01649648b6f06a60174139875f0631017637083bb1fda08f402e43bb847a3312139c6e11d1e3a1474e8e9b04e606421a9c6e106a6199c74e416b8c06084c1f69275013a0514674845f02d501661f783e500b10ed66768cea875b15dc2a392112519077e1d693c4812712440494085810a077a1d8c4a303bd0ebe29781de875b148c0ef43ab8942077a1d4c49f03bd020e04181de874f12740ef43a58936077a1d1c49903bd0e6e24b81de872b12540ef43938926077a1c8c4a503bd03564bf80d4824b0fdc09242f78a6e0bda16cc19905b10e160bf8428816b16a405a42498d0e0922072c11301c90dfe2c78706864b0fac19241718cbe05c2158d2b90029037606e82b084cb0994322437d878a0f045c5437b8bc647fc022909a86ef067c0fc4373a4da599c0be406380c632b21adc65f1ae50d5e0ef8453225e10e21a5ccef00290cce394888485370a6c801432fa39a151c69e4035865e00d419943479c260cfe0c88fde8413151c68e91cd036e082219cc06b04410cae03a9438863b1cec2a6431989720c1630e801485f714cc00a42eb83f627e216ec8830321054e2ff8152810f021c0ef42d38a56077a167d191237d04ae2ef8014820b04140959698835b48b4ac3410982120c320cfc1ad0c06067a15cc1f5056f257c001416382c6059c156418dabde06320cfc1ad033e2eea156c1ef03190a8e0ee8e68853f13c426880bb02a10a7679581d71cd1076e71d81db1e290a6e6a58e5a852f0cf40ab417d82fa13140ef42958bc20052141c5bf0a9e342401340bd808e01cc93685ff0506103c05480ab27aa37c401387c301790a0e245862905f5098e0029109262213a4886425788fa077a124c4ad2259078621890f703fa36041c095ae81df085410989d701de1cc43d440efa8b221a4077413983c204e474482ab1d5504e615482ad1ec104ae09c812b1d41022604481de80d3130c03481de848f01f49504237ad62077a11ac45903bd0676b18819c8453151c90a4227980a0052111ccf5002908662ef8c78840f50cc00a42019bee55620fbcce5002907b6199897f0669077e00a81ed15da0a742f19189002a07dc0f68aed053a22fc2048319190632040ef860308c2303c29b8ba7046907b60fb801503da320c6778433241507b60fb80150c064f5411a8ce519021184607879706324e1c47788df27e607b20fbc015040e07dc46d845f0a7a08ac100420783ee268400f8201969e087c04641f794d6089457641eda722314c38e860308c22f7460780351746098c47086f706363e120efd3b117b9074e2d996e4829b11c4b3c814c831b074c00141159dde3d8c7c6826d022905d62dd861882e71f0c3918d5b13c64d9c1d5861c82bb4ec4064414d8e420e9a0a4c8ff0029042e8df801481fb) (ReplayFast.packedGroup 6 0x41fc2f6927d02be103c929853303da018c372810d0176069c5b7910d06da49841074063803a01d403180a50119018e00e807507ca0fa48d2841124fa180c109815f081e494c29995a302221b740ac81470616018c0fe4075843214dc0719267016a112434f815707ca1b9402286dc803b007400a815d0c06178c129838523fe081406d80cf0a120d3200ec015003a104499f816107be06140cb807504320df41cc93b119d20c7c0d6807b01da071c07b836b2aa1071e02d86f700f60864764810780b62e2207bd5ab2a3e220a076c01d00ea05840cb818519d208641cc831f035a055429c837d00fa539c1ab407581da07b40ad801d02c2065c208933f0006101403a81da81db07b40ad801d02c2065c4aa8411267e178c45f840500ea071ca8c850d280a1b841da833e80eb2dbc8cb850c803b101400a86030bc6087403a821900b6089c07681ff21924cfc8ff8aef07ca03ec08381031a2a1b7407b81a9008a055c29085390dc20a44a28801d04620884264825723c604e45f5429187a6503421d86e10eda064480641ff80ea00542f180db121a07fc3b0814b234a49d4374820483ff005445f81ff002a01d406d80cf0bc6101415b8291121a086493a81550466057c29c95c30dc20c9c9858274856f005403a80db121a0f4c02d84050bc6087415b9275280a0b7215bc5e3052305048c441ff802a01d406d890d07a60ada0ebc5e307e20fac36e820480eb0054602840500ea03be1f9808c80eb101400a81c702b6178c10e800303ae242403a951902b207fc14880ef07a60e7419a86e1068d0a4600a815b0bc6180c20283af066a54220ebc405002a056c00191a50a1a243c19683d303b5071e2f18603052103be202833503b503a62f1860301d21ccc276890d02be071c46280ee82b300548ff815f03ae0b640ac431996ee08d45bc415982b2005216cc01523fe4cfc1f2840f07d2180c2f18aef01da056c202833506320dec16c89c48633005420280ed066a103c0ad832306f607f62028015066a056c18c81fd046d0c6600a815b080a13042998df7066a000c4c681db28a20f4a16cc015267e0f9430185e315de47fc20282d901ee16fc2a3810d065a083c18c823b0005083e1078104881f445c2b382d886f71d7c0ed809a847313a4029856d2d3d076e7dd81e31c75075e00a80ed02b6101419a80fc82b7056c037859f1cf647fa0adc60324ea084c03683e52b3d03b600a85e30472243c99f820501da052c3b086e924e903b600a8239121e0f4c93380030bc6081499f821901da055439881db1c6a075c78940ed802a08642f18239040a4cfc06780db0dba0fc41f7890f07a6499c001805b080a08740a0927502b60dec45f80ec86f7016c37b82191f82258404c423980b6005420283e5234a345420791a502060f9468a821928a208e448c81c501b60dec0ab85390a6e1c0c1ab441d89be0882207c4190432178c10e83d3281a103c001841d028a1b84076896103223efa076c6e103c603b471f441d881e000c10c841d02ae07fca84441d8ec21ba48ff440f843214dc071869f0dd2055a202c01502ba41fc0018225276202321e5c00d01190ed62f1860307a60dac70983af8ebe186218bd055205a0e4c82240638d06018a177c683002a018e355923d249e091403142c39382005206ac537002902f6245862924da01cc10c80472672094405580bd1be2035416142038432055a0efd02d20c20e5482241b5875e08820d3c0bb0166141a0ccce491fea0e6c7fd4187873641320bfd03120920e6c73541198cfe0f2a08ad0251cb60e6c81e40f3822a3f3205fc58b271d01de3d9861312c9018e43582ef23e5007645f85e324be2fbc02d8c27062e301449e80bf193e0074656806300ee113c08d4077980a018c65685e324be2fbc03b9226817f178c92f8bef180a5104656806300ee080c0c38199267e0f942f182030c0633a408c86dc80ef02fc0718221034e016c613401d9606139c581817f195a327c2e980f302361c4c2f1925f17de10146028caf0432018c211878311ca21cc207801d0a72050c051804d02aa06d41db875b0ebe2ebc10e8077076a194200ec5d3003a0884361823503bd103e2f1925f13de2dd411086e112b608d42c8417f96064324a11941f28b6033c0bf878d0f862dd49fb87a70d7e121c9308326880735cc2b681e18c52078400c90f88773338400a43ada7fe00521bec5e31b190d7e20187b719f90cae1958e6686873c7c79183a51c190cae1d29044864f08dc92b830e862b45d4017430fa0c241141d38e6682e717fc46a87c7067505360b9814c81db03b41dc880885db399c158d02d0762418213ace67205a0e6c822423f875640b210cc05b00690786315846d09a1074e98f803b02ad070e0e181bf8e922e7a0cdc77f0e161c2209ac1bf1216241a04dc135002a000c10c81d3011a0054001821f0846180c54a907f117e2adc1768b0d288a2b240cd843117260c3c08d8213035208fc581809b15ca07143998b1503c108fe00a86030006066c08d9451133a2b942c38afc83c32bf46cf8aa483a7000c09fcd13002904ee274856c826b2c3c00a88c70005045671d839b1f9104167ee8fc9072a3f32052c3fb044a04d2006c10507f6003400a8533025d003600a83fb020a044c18a920b001a57f408a89a12b0e04fc0528e7b0022)) (q (ReplayFast.packedGroup 6 0xbb40c5819101da59ec0c1c3591865057e0b280dd176a43e40cf81bd02bd059606e80a7012e43e4314825100a20cc20afc18301ba2354051821903fe07cc0af87cd05da43e4348823d02b6012c16d875b0432097c0c8880900b60594b3d8d2d1ac5060e0e081ff21d6057e0ff818303260c7a0adc2b5034a029c0b1859881bb0374051814d03ad037600e80a303ae44240ad82b903e61f346b9926f2696424c314830f01ba064467c918b04d1037605181f30572057c10c82db01ba031a0adc01d0502028c0eb944b02b606f450d428187a2031a102c3372191074e12b903c814709dc04b409d8cba09143b240978146027404b820503a60ecc14741d3840a0e3405182190536074c203833901460864140440780b2101c0518205012e0a3ea2584888503067c6c24205813a028c1c682050502103c0a59437051e031a102c0a300b20e3401d820506ef3fec7fa839520160ddc80696ef04410816051838d00760864102843b02090816051840f013a0ecc10c820505de10ec2a0440f871a016405182190536074c20784159ff6400c1c98ff4881f08640e9843b080b3f347e883931f910e8e2029025203e0e8c8154405880a40f41ca9052880b0e4c1d4904287ef3d8c1c98f5e851f028c5d54281928a151c0f2816a817b0a041478f64802b02f400a407780ee00520b9c173002905360a6801483d307a400a43bb87760052093c127002908f611e801486770cec00a416b82d600521fad29f00290f661ec8014835b06b400a43f1906e00521efd29900290ed66c9801482a7054c00a40e181c200520c4c18900290136026801486270c4c00a431f863e005217bc2f700290b3e1678014875f259c00a4321864200521ccccc30029050e0a18014818b031400a438da7aa0052153c2a700290e164ad80148397072c00a437d92de00521bdc86b00290de6682801486df338c00a436da6da00521b5c9f500290d7e5c9801486af334c00a434d8a1a00521a3d37f00290d0eb2d8014867f4da400a4333a67e0052197d1a300290c969b1801486474d6c00a431ba7220052184d3b100290be693a801485bf47fc00a42dda4a6005216cd1c100290b368c88014856f469400a429fa312005214dd1b300290a462ee8014851b180400a42778c06005212fc7c30029094e3e080148487186400a42378c2a0052115c613002908763088014841f178c00a4205802a052c04e80a327aa0864945837708763f7c74a841d1f8d07fe0f8805903dd07f67e483b11c75067e0cf8d3883db1ad414f41e3802a17fc6718753065d06be2228014833b18a423b416f91520052049c109289d017e0ee8e66800f00740b7819d002a16f42e185c10b6e186403b8059079e07443bd8779145a1d6c3aa83d11086079c0d7811b000e372466c805f23be1faa02fc0050b8616f42db85c124c6349c1aa8db6800f005429c877b0eee531446a8cd903a237244c580072afe22d445c91050fc6024c1fd87eb0066227c04882a500be0cd46ae41af9b92336414587ea833b00540b785bd0b8617042db861900ee14e44b883f1033a06bc25a8e19276506be00a86a10ef21dec51685bd0b6e17043ba9215000a0fc40f981e30ea206bc03e8e11054e468caa380352326234a0f1c0150d4216f42db80051c4e17043ba921507e2046c15391a32b4600d48c98b6f059906be3a886950c61067600a816f0b7a170c2e085b70c3201dc29c8971000a1dec3bc83f10eea0fd4516819d03e6078c03e848f0ece07b412f83330db60a9c8d19547006a464c0d7808d043e2caa0f6c77907e21dd43968629288e43720f1c1f503e6057c0eb875100a60de40d2419d802a16f42e185c10b6e186403b816f0142363c00a843b054e00d46be416f8b7a0fc40b7819d03c60c9402281ed228e084a0f6c00507ea1cac1bc41e3802a16f42e185c10b6e186403b819d096a05bc29c800507ea57f4b49836f0ae256ea0ceccd9002a170c2e085bd0b6e18644b8800302de067469483490fd6078c0198d8f06de373c32b875f1b920a2c1219105116a1d541c68dd0833b077466c416f802a05bc2e185c10b7a16dc30c8971025d05be00a85c30b8216f42db861912e2000c03b853903da06744af875b1a5215d40b7419d800a0fdc2de85b70eea17040ce81a1242a0b7c6628dca83db00542de85b70c32170c2e080770a720fc425a81ed1a52581402280210db907b60b693b302dd076e00a80010f6621920ecc015082a4eea0ebc4c1046d035e4a680d6838f25fc00a41b5939200520d3c68d034743e410c80730345065e0378150830b08b432b82f92601047e3af811f01e613f4146827707363e2a0b0c21902a9057671d83a51f99056e303810319d208cc799415986360d7a0abd69f02130864024810881af035c70641478ffe024209bc1b5011904367fe81711fe50426027815681ef0a644f4830881db086408440e9821a548a06dc13706860a6c1d280d783b23922067c257208502d612b8fcc80f73f244498fcc80eb1ddc30485c480c73eec3aa82e0803b005400e80750456007483f80750bda018c1028899267e035c3798b6f065a075c0ad860324a644cc29984f711921ccc30c807b24ea01f4079407b80f20dec11b4063803a01d483f86030bda0f94ad1821300c603a48c440638c060f941098411083246941f5801d00ea) (q (ReplayFast.packedGroup 6 0x4c7c985821903de071404d814b009e0c9c314862b07f201ec13b8553221239ac0918cd91c2e0aac2b6895f1c060d5408741f982960f5406a930b03de4c7c45e862b07f2071404d81411cca3b548218dc903ba3c042b68517051a42fc83141ef917a18ac1fc931f112607b605383ad0a8e01da03dcfdd08ae38ec14883a71afa01ec7e680a70b160ef20e2c0d507aa03720c3d035030e39ba0d7d4c7008a062e21681c510fd061611a8f9505d240ba0adcfdd1c760e9c7e64097812e3fea092c1fd1fb9037e1aa834f2021008609280df04be34e4245802101be034c68783a30ea606bc09b40df84be34e406f82b9269604940be81150ea6121c9828312824b008429e40df80421d7c29e806902fa0614b3c402184be094c35f87b300020a3c115964702b607bc06f818b00421d7c06e81d7064e000ca57934b10d2016c1ce94e101320a8c782402184be4d1c1478219043a037c0f6807703de00840c585510f660004115815b0572159c092418b851e037c3d9800104be08ac0ad818b2cf204960fc81d681bf086414781ef0042097c10e86e10612052c051814500de06b40c595bb024a0a0c06f82730429049614781450432052c12f822b043a1b8403b81250d6a1b6c15b8d2e804308740108167287e01da0f7c28f043a07bc0a2821083df1ecc000825f051e08ac0ad82532c8e087410c934703da01dc0b181ef0aa20ab414e85670cb6075a14ec2ad1ae6075c3a9825303ae1d7c0f98003053a25342c1805b11d907be3d9800104be0a3c115815b0316166cb3c875303ad056e10c86e1061234e4245848721f207b40c5800f00fa162c0c681f303de0f440ad428f84be086469c8d85051d09ce1f28272851f0ad414783a2856b042492b428f84be07e2140c3a91eb5032e26d80ca83d3414c7e88ed306ca3e720e9cea707523ada09bc9a1026e074a0b5c16d11260dbc3d980010a8e029c14885c503c211d46b9800f02d505b68978471007611cc31494c100d1045608a816d1ca60e4c72c4193843249ac4918154830b0b64449837281ff08640f4853d025603fc1b641718eba0ed2086c39b1cd103fe3d980010ebe1d640f4821d04320cd415280350d0614f409581930d1218d43388699212210c415380290426004c07f954d134215440b8825b0b8a0af42758257054e03fc01684d3021a09d482386af110605fc0cc81851ebd04360f28281021a2eb2140d01f1dee156c824410d848240440868f4f1a223bb2120c3c3077e30e20f4c63504320c143ac875f006a0cd413b829f08620a9c14d812b042655340b8813704b605d408a82bd03ca3d8c1a8811a82e35a7c0b88360838704ac23841938d0a412c10c81c31cda064c1cd903326163af4120825703d109ae3af82b884831a14825839b20664c2c75e868320e61a247d480a706d6098c48b969f1ed641bc008800f04e2090428b87fd23aa3b6a0f4c12914f5070e34286891f5208640e181e90b3626820f4c0ad00b2404c0f2840b1e0e554c75e82df03f6011c7b5826f03d22c7a0e1c68504ae412a0c9c21903821a1482d417383ea04a4175416d822a0e941d5901e82cb029c1ed8038812f05948054039837a006423d803927de07c402280a7012e5564a254165872a3fd201cc0a7012e00e418240a981ca0232038c59b06761d4c2d9832480730c94095853c803300e40b6807101a6006446d86990976120405080a7064205941ef814900b2025c3ea81bd04d6512c01a83e103250066053816d00e20c14069801906e202a4053809702e600d4046800d1fb905ce05082a68153029c0e180d0803305b40388321007205941ef80d3014e052402c8097176a0064054940f02e6589c02381f1051e164c8fe81371ec640147cf8eb105010a3e18280d3014e16543a9904282db0164b31944a80e301640b68070850309bc58b838920cd07a602c816d808a55ca038c1bd0072029c04b80a9097212bc02c81f102da0dd4140807103d23fea038c0a7012e01c405442818502408432a904e85031934325902283d33e64821867904fa3c7c1a991f082db029c04b80a9095e12e40b6904303d212bc01c805903a201c47fd859b203e0a0402088450e9a4122140c9471e3d05b62578f5e80e30b044c84039814e025c01c82d91a824b4201cc049007219b41a182ce8073029c04b82691ebe029c04b826900b23fec0b880a7012e09a402481d1208605b477b81e506763c7c06984b525a206ec84780711d52412401c8f9882db029c04b826902e2410c144804900b205b48a49553220a51b2134c04900e612ac054423d8f1e027469a4229814e16fc2da82bb0d72165c1f18236840b1d4c2cd40198022006405441eb8322030474e416b852205ac00889f683830b4c04641bf8442149c046418b814e062a0c7c54707e9062e148822882cb052416c818b021605940c7817d060a0794189874d037e070201cc039070e21120e0c1e503d6029c04b80450faa084447d9641034906fe08582d9031605940c7817d014e07940df81eb012e0a540958d390dc20524a5282d52b02064e0c982f30119064e046822107f635ec2938d431fa5063e182875301a646f20c5c33100b255ca0bdc75f0609059602984fa82bf050c059815481db086419a40e781ba029c04b90ef0432059491b815f21f20c2410280e7031e067c0bd838505be) (ReplayFast.packedGroup 6 0x98c7b3828b005e0a442a385c509d2078423a8011001e1672017c99b21de3e8c0dd8eb9014e15f46e5812b09d217142c5858d20de3ca41c78023101e20443fa87e3036200bc7818ed700a606741c040658d320ac2021c043230a07648e3404f87fa412a022c0ad0043004c010813f02da0106148829e802b0054010813f251900560098219002a055201bc15d1fa1005601080130212080c01b801500d24a2c0ab80d3060a08643af8759052e484404d873101b500de148812b263d0086009821900820c140698021022a05541018193002a029c09587530ebe166439882b88043004c1828037027a008201bc013008200dc8fe80b68083004c0be8037008201147694041802605f401b8041008b04f4182802185ee0082020ced507523b3a01bc041006d00860108338808301ac0098041074601cc0519358806f01140408041009e0b9c0358013074601cc051806504aa08640898037087a02bc33882591016441404c81d3008602aa04cc099263a40aa057c013008201ac24583a2808301ac8fe8040812b004c182404181020104287901e8083004c10c8405015e44b4040804500ca0e4c1fb826d00820c143ac87530ebe05d48258095082902be04080fb0d0e1a0c28840818026020405786870d0640f428b9056815f020400982191fa24094022912d1ec6031c81e80af20aa0c1409f8020818f02048fe806a8103011400990250026095407d821903d21be44598fd120a609e433c96f080d703ec040404580260114681804500d60ea406390ef1f41031e07d804523fa020204cc6590552032a040c01302c101ae02290ef1f29011600982190746045420280a301aa01147ca92510d124a247ad86ab24c2010c6a48503062e01ac04c84510101011606a8013022a028c10c840507460e4c7cc92510d124a2435592610086011432e8d490a0601ac09c80c681ab004c08a80a3043210141d190251f3a4944344928907ee1aac9308043008a203432e8d490a0601ac063c57708a20c6205bcecf1da20e4c76940999d5e3a9c1c98ea880f701ec0d5825c80f708bc3e587ed0201013e10c8fdd07523f2201bc2811ec90056009821901a2029c1e2401380f6004c06a83d5002a012401d8475044642fa00ac0150026013c04c83d5061e035401b821902a201ec88482db029a064418394e080f7016c05b801307aa086437b83d704a601ea00ac015002502de02780128133004c06a819f00b645ba038d0ef01ed013e01b83d5034d00561ea82ee802703541ea804f2212004c0388219002a071404d809900b6086c05b801d04ce2c8cb3d8b38816f01c40098015038a490a04cc037001e006c10c831f19d2065a027c013002a01c401b80d507aa086406e81d70136051402d83d705f20adc197821b00de0ccc1f7804f26b20b5a00ac03707aa068a009c3d5002a43bc03880d501ba026c349819f0c5200dc10c805b29ee004c23881d7028a1b1c10d82b705b60ccc027401387aa43bc06a80dd06d6004c0eb8d7308ea0ab486682b880270a4413b80d507aa051410881af035a004c23a854a802b086400a8099028a3b2204cc0d50c6600dc10c8151139601c404c862907aa02dc34b81d708e235cc23a81ed055a0ae41d08868816f03543198037043205444e580fb00e20054314822107aa148411881ed08e204940c2898f28a2217c653844113a1026606a803707aa086404c401581aa01c401b83d50432005404cc0dd0462121437780e6802b01c404d801500b6051406a819f006e0f5404c82ed04362ce418490c9030502660a280d507aa4424a708106802b03540cf8071044208641868b890132309c3a28219061a01c45c480d507aa086421e91090029026601b80d507aa086412b843d2212060400ac0152d420492038c0d5016e067c34486850d0e088401b83d5043201c40a2928d061a028c04d8ec917120f1c0c0837704ae1d7c0a98c2680e302dc06a86870c520f5410c807100f611c46b982910572090c2dc817080f7043c0c34071816e048c3448687006e03541ea821900e20b7c199835b07ca0fa4086811f06160262038c3d50456087405b80370432054406a86330c52040c268807b028200dc10c815101aa058c674805b016e048c343863507aa04344f6821b0006031c0de8070818f03540b1803707aa154406390932cde59d20a0cd7304d5048e34294f6816f0f5405b825308aa0dea05bc05b043200dc1ea86ab0cc2197c05b815125f2576408680f30132110408f814e816f0f543558219006e352402d801d0432028c027821b0135013e4f682a11fc100de13b803704560a44107804f029603541ea80b70246061c87f930507160632091c037016e013c0a5814107aa08641089305021f110407940b78456013c0a583d5016e035e7379069076240d205bc3d5009e052c10c8441024900de06b83f90c6618ac0a5804f07aa00dc35581d6806f0fe431980d5016e0f542ce8037090d035e0a583d5021e090c3af8123260a07cc06b809a8247052c08782430ebe013c1ea821901e610ec0cc410da08e0434817410f821e013c0a5814107aa075c09181dda67a0be2091c04f0296075c0a0858d05f1043e1ea807b80ee090a027d30b07aa035498f81ef038a026c45e862b07f20a440fc827704861ecc0278001074e07742b68ef6809f0f5445e866901aa)))) (q (q (ReplayFast.packedGroup 6 0x93c989820b058e0ed41f685b90e064cf410b407f80e64c34274802f21de04d409582db00fe360405385c50b1a0e7a03fcb6f1c2501ce877802f0cda017470940498cca022a020d6a101763f72017c07304d212ac02480150155009e25e8114804b04a474d40238d3200bc00a8041004e00940118061011a024403f831b11a9024600a808d005e0104048802680ff3df4090812d1d8e26ec747402f804e009403080a3002a129c017808d01ca01fc7bd809184fe0bca03fc0a300c200bc01381d116323dfa017c8d500fe1a5491294a723d1009e0518e3a804b008c05180150a7a02ea011c0a3004e024405d84f50046018487784f70d3203046668ded005e030cb0080252405030e0518f4705b6384c1578b7c8183028c0138091017613d4011806121de13dc6be8f7f005e09fc7f280c12c020b6c1a28b7c818307441a483d111b23eea05dce3b07223f4205cc12b016b0bec14f402781460244233869905f60054020802681231a640fe82fb02f9018604880a300c2433c0de93ee80c3028c34c81d7002a0eec05a83d12c02018205ac0a30d32056c03482fb020d0246051869900d2075c048960102060d0a048c015003e01860488f46806700cc0308147113d0246051869902b601a417d801503a238ec7e6828b0066018404887e1220a227c15280f501823a62051c015008601d629080a280870c6c00a80c7003e02e403680b500b23f4417d80a1019222bc15385090086040c0618fe100ea036c0464075a9ee4a7407c837f017608ac03a40c3802a1bdc8f9816f253a359c88a8fdf2a920642021c0b501420054063801f009a02e40618059019222bc1538fd105f6279407e86f723e605bc94e8251222a010c16d81ea81fb02d4061801513ca0284063801f054e3f841d780db843e27b2064c0b501420a9ca8140c780b20134ab940c380b23eea05ac0c302ca49b400a80b51341030e7e880150a7902e600a80b9134205940618fd1097214f2061c165002a06fa05cc0b90afa49ac05a40b989723f4425c8015014702fc0df403b896e00ea026c1e500d9009e00a8027053e0be4095918501f9009e034817d037a01f414f80b90599005610c8013014600840a1804d02aa0c140af801502fa01a41728079004e030c06383d1079e1d5415981b70625030e010821900260054051815f02aa01a403c80d3060a0134106875b076901b6051806d04ee0f6c17c839f040101b617c827704260f94036820f01925462036c2f9062209dc1cf91d700da1ecc01a81bf011a08844388e990186132459c87fb16d501b6036809584ee0e7a036c09506da0be4036827704260f9418d950323ae00d402c810913420eec14a812b06220c140f8940f095e12e4085862d0ed60dd441487470182036a085c035052610ec170410980320c9423d8d4481a304ac06841078ea21daa081c10305220f44a6686c5212612d406841038d8a06541e880ca809b08640268020800f0fac003410182fa05ac03440f78136008411d40eb8256090a074c12b0f660db2070c63513b60c7206bc12b01ae0c9406ec78f05de03dc05382190ebe00d419a80dd0862026407486cd01d634cc165888281bb43bc124888281af03dc06b8347069600040eb90ef006a04040148219066a41fc01a8299014e0e7c21880e101d21b340e680dd01d60f4c488805682031d9c90989df05f1035e10c810103ae035c87783b90eb600d419a8e1106ea063c1b18431057904063ae8759047a4c140c340f782ca23e2073c32107bd005600a8013043205ec02640e384362daa070c6f706060d32063c013041e038c08580c681bb0da40d040db865a2dbc74c40d5822a05f40f9807d2255032e01081f50092554a060c0c11449031e66f921c8083052400f403b817e010401d40bf82560a7a05bc35f039d02be12b91e281330bf41a640898422084c2188df6810f10b40c58212810b28bc5198713144d020e10d8a0e80f7007410f8225151101ae053823680bf0cd443080348047017c0358023074a4152011c02300be0cac820406b8046017c1958e5e80bf008c187802304ea4c2c73380130046411475c807b1e0601ac041875f05be017c0b940838cbe0c8c0e1824280d7008c822801300d501ee6e5801300ca01ae053840c80cb08e41ad40238046115c176802300d6019482a406b8026023434383811dae0474733406588ae08fc733402380464184032807b004601acb3390ff001e5a7c1ec84e905b1019601190370d0e4c1478e96670afa01948778f9700f604ac03580830b1641bc355866120723d7437e82710231020e053831d09960aec122802a80f7008c035806500f6020411f90288103004c29e407b9126029c04080e10022003c87c859d0c5211c4892818880d737546d2865f0cf901960118e551ce2197c3438065298211d2032c65f19ba599c87f800f08ee0f6427481e28047008c733402f825613a405f402380ca008c0438083010a0e4482a806b014e372c8778fa300f600bc040c4030f9901ee053857d072241546e58089025613a42e2858b0b1a41bc794811903aa1bf4781926f20d901ae89f8fa30cf24cf4449870324aa3ca427b8ed720d63ae417880b100f500be02f8f0280470e4434c9055005e44fc6a3913f1f464cf49c788930e063ca483784f71dae008c18a8eb8805f0e4482a8dcb014e) (ReplayFast.packedGroup 6 0x10c00180270032091c0cd90dd007618cc35381f5132e1da42b78569003e001c11585c513960fe41a680db022d010e13b83db267a06f404d4041801600fe04d803d802608ea01dc02107f6028405182a7006900de13b80030102009c14d816d01a900c60098074805f008472081291d3d00ae0108e3b02523a62012c021004a38f2014c731062207d2013c1bd0015003e00381da801701b40f94001802600c4000800b004e01a2005c001006200ec01b802b002600c4000803b001e0f440eb9601001600dc13b81f7069a00a421882a7042614f41ff89a108de04ac274802f21e2095c72c90491d5204a4042400f806e003c1a64039858a2da2007c013000200c401d80390a7a075c0058277001d00ae0eb808109ee017c015403980260004018803b03ae0ffc01b808109ea00e401e802b060203b44ca94de8057075c27a8637005500f6009800b07ce0f9491a8367005500e60098031000200dc01d808103ae0ffcb00802b05fa538404d807b010500ae0eb84f5007200aa01dc013004d00de01d803700b2026a01dc01303a202b401bc001006200da01cc4f519fd00de01a815b10e20082000c00100331c0c0ee400586aa3802000c0370eaa00e400283d100261ecc000847b0032029c29e82090076004c0538331037a02243cd81a48077004c0544005802600e4002807b0119001600980a701c2001429e4039814e0344009803108f600640804037802611ec00c80a7006203ac009853d020100c6009817b008614f2010c0130119005613b80f302b6019401b4013827e00c40098039052a019c0108015000600ec071821b16d228741e08159164500ee02d821b16710086010801317420174a28809f012500e6009829e8063004c16e402780b202b200fc04d02f9003e27b833305be104409d83968017372466c83a71b5d00261d1810503ae002c04b8009009a0112005c05911f100261d180131342033c01381d7020a0e8c009800f0072407c0188f5f045a45241a782890ffa200440191050df21fa43f88847116a00ec78f806f007a3e6433c843f0012413420088cd003e48340ef83a3045608747af8289079219cc1c18389208e013c345874d0f4a34043a5866f0c760992004c03f002607ec0bc8177046a00240058259019a0b8c889403d8036041201dc6f9203e00fc0eb91f11f3255c4204803505fa104c058803c80630edc0eb83a30026011c01840398746004c20640278746075c08281d111f1003e77a83951ded0016024800500720bec03480710226009c32f86a7025601cc03f83570ebe003c06c806b145a1af437b8467036a09dc052843113e601044d08233007501060348a2d0ef615f42a8816702d20afc020407f804e03b4967955080e7001401c804905f601a4013807100e628b4035807f0d7a1bdc17f83070f15010603480272d5a0104130960080ff03b41f992cf2d5901ce3af835680e304fc046406b86fa00e601c80f68057075c01080ed0055017e01a81c701d9017613b8086809300e405f801305f602b2020c03b13421a94170403b840a01aa01cc0b90072005400280411ea6017400a803b03ae198417792510d56017c07980492c720f2a02fc0ff03ad010601c804100bb58040819310808300e4002803b00ba01040eb866124a21aac07f830c80830054020405d800a00e400a82ef03ae01060238059009a554a01dc015006a017405180f2807300e4020803b063604ca01dc041002a00ec02e80a28077010401c800500760bec02a80ff24c1015617d82ef00aa00d429080ed05320a9400a81651342013402c812b09a6017c07d87c9082e0db46908507050a01b43ac84c7035201c47a883411de23fd406f832880e302bc18d824080bf0bec17780ed002a013402f840b050d0156076801509ee51d4683828700bd00ee01d80ed01ce0b4419083f0809300540774041817e00e417d80050092010407481870ebe0c6c0dc912311050106095804103e5012617d865f0d561a244418043825601063af836c8073001401c804100d213dc0eb404180720054095804d016a102a01cc0b9000a00bc02680590196025c1d180bd0a42010c00d8039051209f479c83951e6d00e67b2826f1f4100bea7081d700d213d417d8015003600ae0ad841b0119006e04c8034801f04ac01586d122f9001605c802100720104017800521de53e4711812b02fa012419a82cb0592141c69d84cb00aa122499e801b001e24da02ac0d70f6619aa002c03929f20104017812b02fa012402a800500e601c41cc80d680e30124092807108560f2a039c24d12f6092a002c049000a0f341ae957b066a0f2c0924055800a43bc244870324aa121c6c0800f0fa618a419a957b04a1006600c80ac8093008401a805d024900e602090ef007249b4a7040398042010487794e1007202b2020c02f21de599c8fe86870d5619840209551014e04ac06e8242808300bca4f80e6805f12a4010802f0092010402a812b0a0a48dc03e822924a901560ed84ef24aa029c09580d30b890106b7c84e9246e003c92a83d908ee0d2c85f402f805e43bca70805509d20104002834307b21c0c87780350862017a02ac04100aa01cc33692cd06f101ce01790ef29c1015601790ef293607040784041805e43bc02a84f50081015601790ef008201cc01790ef1c464c3403f834300aa)) (q (ReplayFast.packedGroup 4 0x2c0dc831b03a2001400c802d00a6012c02881d72246007c00e8759004639ac00bce49110638ac70b80171cd9008e01081291d463aec4418e911d16005c75e401f8016072400ece6f004204a475f401984ee00841ed800b07f603941538035005600a40474001804209dc0098005076e00041ed801901ca0fec02c801d011208441cf8127230a00d44d08063005d0076009802100320f4402c83fb01ca0744000800503ce0074076803500360a941a6801f0eb61d7c26080692c020ffc0118e6b1c0609ec70b4023804204a475494e11d6e00cc745401f84ee008407682a500020f6c00283051cde04a400f875d1d7e5c2483a8f0904f63db200fc01303ae0f74b0083ff1d5a3b040198e8c803b008c7f3875f1fb9006613b800107b600f4001400584ee008400c800107b6001409780078026008413b821307ca084403c839f022202cc199964101120fec0ff83d1034a00d414d802322023f72002c277004201f400c800107b607dc01e800307f606f40f3805907a2091c91290dd0c6a18a4353825b003a001401a80231fb9001613b8021002603941ed8031069a10c415390c3057a00144dd8007057d00160108057094e11a47b1872d02360bd4098812900090076010801301ca03d419a80230049006601e8041003a09dc010807d091e) (q (ReplayFast.packedGroup 3 0x3e0038081040e0002003c0e90001000e00780010f660c9409585b3007a000c0de8027000e1902006c00d0041005e1fd80208027004c0e54015802658c2007c0131341002e009941a8013004c13b950e800b087c0104001807e004c000800f009a00ec2058005002609dc010803b07f6028c02680271342002c0d981a901ca00c4aa980350036032c023834d001203ec69b80ff0d56498404e865d0aee154400a808100aa01dc263821f015e2c7200ac01306f204da007c02104ee00040fa83fb03a2001400c800f006e005409580350036090c1a682a7067a00b4029805103ae1d4c3ac817f0046005a00cc00103ea) (ReplayFast.packedGroup 2 0x87b306da0a540018001041e001401c4003800615f40cd80010f66003c0048011000e089c16180030afa025405b961d002a002c006802a8023031400b961d00c23f72004c0010f660cfc00780c5000e004c0eb83af086a47cc23c80110011004e007803b0025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34535 : (runProg 6 (evenMask 217) (s34535,get4 s34535 0) p34535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h39 h44 h56 h79 h80 h84 h96 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7704,(R u1 Z3 1)⟩,⟨(R (R Z718 u77 77) u80 80),Z4739,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5523,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u109 Z2411 109),Z6756,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z1000,Z4897,Z1000,Z1000⟩,⟨Z1799,(R (R Z5784 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6909,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3991,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1182,Z5041,Z1182,Z1182⟩,⟨Z1972,Z6108,Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4387,Z488,Z488⟩,⟨Z1359,(R Z5328 u84 84),Z1359,Z1359⟩,⟨Z2206,Z6476,Z2206,Z2206⟩,⟨Z3180,Z7572,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3538,Z7735,(R u65 Z28 65)⟩,⟨(R u16 Z792 16),Z4766,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u32 (R u29 Z1555 29) 32),(R (R Z5568 u56 56) u120 120),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u49 Z2490 49),Z6805,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z182,Z3758,Z182,Z182⟩,⟨(R u93 Z1083 93),(R Z4946 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z5841,Z1831,Z1831⟩,⟨(R Z2652 u60 60),Z6984,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z360,(R Z4058 u84 84),Z360,Z360⟩,⟨(R u32 Z1212 32),(R Z5083 u84 84),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2030,Z6184,Z2030,Z2030⟩,⟨(R u124 Z2983 124),Z7366,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z508,Z4487,Z508,Z508⟩,⟨Z1396,(R Z5376 u84 84),Z1396,Z1396⟩,⟨(R u45 Z2297 45),(R (R Z6544 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3235,(R (R Z7612 u44 44) u108 108),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,Z7771,(R u1 Z45 1)⟩,⟨Z906,(R (R Z4809 u56 56) u120 120),Z906,Z906⟩,⟨(R u32 (R u16 Z1626 16) 32),Z5620,(R u32 (R u16 Z1626 16) 32),(R u32 (R u16 Z1626 16) 32)⟩,⟨(R u113 Z2518 113),Z6828,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z3813,Z261,Z261⟩,⟨Z1125,Z4970,Z1125,Z1125⟩,⟨(R Z1868 u108 108),Z5956,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2742,Z7026,Z2742,Z2742⟩⟩,⟨⟨Z383,Z4114,Z383,Z383⟩,⟨(R u93 Z1287 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2082 u120 120),Z6284,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3031 124),Z7500,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z547,(R (R Z4608 u56 56) u120 120),Z547,Z547⟩,⟨(R u32 Z1419 32),Z5424,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u109 Z2323 109),Z6612,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3296 124),Z7639,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R (R Z7818 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z980,Z4837,Z980,Z980⟩,⟨Z1736,Z5687,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6859,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨Z1147,Z4996,Z1147,Z1147⟩,⟨Z1945,Z6020,Z1945,Z1945⟩,⟨(R Z2784 u120 120),Z7204,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4262 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5181,Z1341,Z1341⟩,⟨(R Z2159 u44 44),Z6412,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7534,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z579,(R (R Z4695 u56 56) u120 120),Z579,Z579⟩,⟨(R u29 Z1480 29),Z5476,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2358 109),Z6692,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,(R (R Z7669 u44 44) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7711,(R u1 Z9 1)⟩,⟨(R Z722 u77 77),(R (R Z4747 u56 56) u120 120),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1507 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6760,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z1004,(R Z4905 u84 84),Z1004,Z1004⟩,⟨(R Z1813 u103 103),(R (R Z5798 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),Z6950,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z4015,Z332,Z332⟩,⟨Z1195,(R (R Z5047 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1976,Z6128,Z1976,Z1976⟩,⟨(R u113 Z2934 113),(R (R Z7277 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,(R (R Z4407 u56 56) u120 120),Z495,Z495⟩,⟨Z1369,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z6492,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3195,Z7578,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7743,(R u65 Z32 65)⟩,⟨(R u32 (R u16 Z796 16) 32),(R Z4787 u84 84),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u29 Z1568 29),Z5575,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6810,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3763,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1107,Z4952,Z1107,Z1107⟩,⟨Z1847,Z5852,Z1847,Z1847⟩,⟨(R u124 Z2668 124),(R (R Z7002 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z364 16),Z4067,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1224 u56 56),Z5096,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u39 Z2035 39),(R (R Z6208 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2987 124),(R (R Z7378 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z512,(R (R Z4499 u56 56) u120 120),Z512,Z512⟩,⟨Z1406,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2305 45),Z6560,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3258,(R (R Z7616 u44 44) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R (R Z7779 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z927,Z4814,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5643 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6832 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z268,Z3823,Z268,Z268⟩,⟨Z1133,(R (R Z4975 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5976,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2758 u56 56),(R (R Z7100 u44 44) u108 108),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z391,Z4134,Z391,Z391⟩,⟨Z1307,(R (R Z5134 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6356,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3035 124),Z7506,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4655,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1437 u60 60),Z5438,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2330 45),(R (R Z6632 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,(R (R Z7645 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R (R Z7822 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R Z986 u84 84),Z4848,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1753,(R (R Z5694 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2556 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨Z1155,Z5001,Z1155,Z1155⟩,⟨Z1951,Z6048,Z1951,Z1951⟩,⟨(R u39 Z2801 39),(R (R Z7231 u44 44) u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,(R (R Z5188 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2172,Z6428,Z2172,Z2172⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7549 u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z599,Z4707,Z599,Z599⟩,⟨(R u93 Z1486 93),Z5488,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),Z6713,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,Z7673,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R Z7715 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4753,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1532 93),Z5552,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,Z6793,Z2469,Z2469⟩⟩,⟨⟨Z165,Z3722,Z165,Z165⟩,⟨Z1008,Z4914,Z1008,Z1008⟩,⟨Z1818,Z5806,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R (R Z6964 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4030,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1199,Z5056,Z1199,Z1199⟩,⟨(R u39 Z1987 39),(R (R Z6144 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2956,(R (R Z7313 u44 44) u108 108),Z2956,Z2956⟩⟩,⟨⟨Z499,Z4422,Z499,Z499⟩,⟨Z1381,(R Z5347 u84 84),Z1381,Z1381⟩,⟨Z2232,Z6512,Z2232,Z2232⟩,⟨Z3207,Z7582,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R (R Z7751 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4795 u56 56) u84 84) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5580,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2510 113),Z6815,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1116,Z4957,Z1116,Z1116⟩,⟨Z1854,Z5862,Z1854,Z1854⟩,⟨Z2705,Z7010,Z2705,Z2705⟩⟩,⟨⟨(R u16 Z368 16),Z4087,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1251 u96 96) u120 120),Z5103,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2045,Z6224,Z2045,Z2045⟩,⟨Z3011,Z7391,Z3011,Z3011⟩⟩,⟨⟨Z536,(R (R Z4575 u56 56) u120 120),Z536,Z536⟩,⟨Z1410,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,Z7622,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7793,(R u65 Z69 65)⟩,⟨(R Z933 u84 84),Z4824,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5649 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z276,Z3848,Z276,Z276⟩,⟨Z1137,Z4982,Z1137,Z1137⟩,⟨(R Z1920 u103 103),Z5992,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R (R Z7138 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R Z400 u80 80),Z4162,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1322,Z5158,Z1322,Z1322⟩,⟨Z2133,Z6380,Z2133,Z2133⟩,⟨(R u124 Z3082 124),(R (R Z7515 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z565,Z4667,Z565,Z565⟩,⟨(R u124 Z1455 124),Z5447,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2334 45),(R (R Z6648 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,(R (R Z7660 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,(R (R Z7826 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z992,(R (R Z4872 u56 56) u120 120),Z992,Z992⟩,⟨Z1759,Z5700,Z1759,Z1759⟩,⟨Z2575,Z6869,Z2575,Z2575⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨Z1167,Z5022,Z1167,Z1167⟩,⟨Z1960,Z6064,Z1960,Z1960⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7241 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z4319,Z472,Z472⟩,⟨Z1350,(R Z5314 u84 84),Z1350,Z1350⟩,⟨(R Z2183 u108 108),Z6444,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7554,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4718 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5498,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6723,Z2382,Z2382⟩,⟨Z3417,Z7684,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,Z7726,(R u65 Z24 65)⟩,⟨(R u16 Z788 16),Z4759,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1536 93),Z5557,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6800,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z174,Z3738,Z174,Z174⟩,⟨(R u93 Z1070 93),Z4920,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R (R Z5812 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2628,(R (R Z6975 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z356,Z4042,Z356,Z356⟩,⟨Z1204,(R Z5078 u84 84),Z1204,Z1204⟩,⟨(R u39 Z1998 39),Z6160,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2970 u60 60),Z7349,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z503,(R (R Z4454 u56 56) u120 120),Z503,Z503⟩,⟨Z1385,(R Z5358 u84 84),Z1385,Z1385⟩,⟨(R Z2238 u108 108),Z6528,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3216,(R (R Z7598 u44 44) u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7760,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4800,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5591,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u113 Z2514 113),Z6821,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1120,Z4964,Z1120,Z1120⟩,⟨Z1863,(R (R Z5871 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,Z4102,Z372,Z372⟩,⟨(R u29 Z1255 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2074,Z6260,Z2074,Z2074⟩,⟨(R u124 Z3026 124),Z7492,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4599,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u32 Z1414 32),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u109 Z2318 109),Z6596,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u32 Z3274 32),Z7635,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R (R Z7800 u44 44) u108 108),Z88⟩,⟨Z959,Z4831,Z959,Z959⟩,⟨Z1723,Z5675,Z1723,Z1723⟩,⟨(R u49 Z2532 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3866,Z283,Z283⟩,⟨Z1143,(R (R Z4987 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1936,(R (R Z6004 u44 44) u108 108),Z1936,Z1936⟩,⟨Z2780,(R (R Z7154 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z406,(R (R Z4174 u56 56) u120 120),Z406,Z406⟩,⟨Z1329,Z5164,Z1329,Z1329⟩,⟨Z2153,Z6396,Z2153,Z2153⟩,⟨(R u124 Z3089 124),Z7521,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4679 u56 56) u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1474 29),Z5452,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),Z6664,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3335,Z7664,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,Z7845,(R u65 Z127 65)⟩,⟨Z996,Z4888,Z996,Z996⟩,⟨Z1763,(R (R Z5757 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z6880,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z299,(R (R Z3958 u56 56) u120 120),Z299,Z299⟩,⟨Z1172,Z5028,Z1172,Z1172⟩,⟨Z1966,Z6084,Z1966,Z1966⟩,⟨(R (R Z2838 u103 103) u120 120),Z7261,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z482,(R (R Z4354 u56 56) u120 120),Z482,Z482⟩,⟨Z1355,(R Z5320 u84 84),Z1355,Z1355⟩,⟨Z2187,Z6460,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7567,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z671,Z4733,Z671,Z671⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5504 u56 56) u120 120),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6740,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3456,Z7697,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R (R Z7705 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R (R Z719 u77 77) u80 80),Z4742,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5525,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6757 u44 44) u108 108),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z150,Z3710,Z150,Z150⟩,⟨Z1001,(R (R Z4899 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1800,(R (R Z5785 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R Z6910 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3995,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1184,(R (R Z5043 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1973,Z6116,Z1973,Z1973⟩,⟨(R u113 Z2927 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z489,Z4402,Z489,Z489⟩,⟨Z1360,(R Z5330 u84 84),Z1360,Z1360⟩,⟨Z2209,Z6480,Z2209,Z2209⟩,⟨Z3181,Z7573,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3539,Z7738,(R u65 Z29 65)⟩,⟨(R u32 (R u16 Z793 16) 32),Z4767,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z5570,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u49 Z2491 49),Z6806,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨Z1091,(R Z4947 u84 84),Z1091,Z1091⟩,⟨Z1834,(R (R Z5843 u56 56) u120 120),Z1834,Z1834⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6985 u44 44) u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z361 16),Z4062,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1213,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1213,Z1213⟩,⟨(R u39 Z2031 39),Z6188,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2984 124),(R (R Z7370 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z509,Z4494,Z509,Z509⟩,⟨Z1400,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z6548,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,(R (R Z7613 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R (R Z7776 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z907,Z4811,Z907,Z907⟩,⟨(R u32 Z1628 32),(R (R Z5621 u56 56) u120 120),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2519 113),Z6829,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z262,Z3814,Z262,Z262⟩,⟨Z1128,Z4972,Z1128,Z1128⟩,⟨(R Z1869 u108 108),Z5960,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2754,Z7027,Z2754,Z2754⟩⟩,⟨⟨Z385,Z4118,Z385,Z385⟩,⟨(R u93 Z1292 93),Z5128,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z6288,Z2083,Z2083⟩,⟨(R u124 Z3032 124),Z7501,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z548,Z4615,Z548,Z548⟩,⟨(R u32 Z1424 32),Z5426,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 Z2325 109),Z6616,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3302 124),Z7640,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R (R Z7819 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R Z983 u84 84),Z4840,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1737,(R (R Z5689 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z6860,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,⟨Z1148,Z4997,Z1148,Z1148⟩,⟨Z1946,Z6024,Z1946,Z1946⟩,⟨Z2785,(R (R Z7208 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z441 65),(R Z4276 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,Z5182,Z1342,Z1342⟩,⟨Z2161,Z6416,Z2161,Z2161⟩,⟨(R u124 Z3100 124),(R (R Z7539 u44 44) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4696 u56 56) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1483 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6696,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3357,(R (R Z7670 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R (R Z7712 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z767 79),Z4749,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1509 29),Z5530,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6762,Z2435,Z2435⟩⟩,⟨⟨Z162,Z3718,Z162,Z162⟩,⟨Z1005,Z4906,Z1005,Z1005⟩,⟨(R Z1814 u103 103),Z5800,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4016,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1196,Z5049,Z1196,Z1196⟩,⟨(R u39 Z1978 39),Z6132,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2942,Z7279,Z2942,Z2942⟩⟩,⟨⟨Z496,(R (R Z4408 u56 56) u120 120),Z496,Z496⟩,⟨Z1370,(R Z5340 u84 84),Z1370,Z1370⟩,⟨Z2229,Z6496,Z2229,Z2229⟩,⟨Z3198,Z7579,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R (R Z7748 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u32 (R u16 Z797 16) 32),(R Z4789 u84 84),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u93 Z1590 93),Z5576,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3764,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1108,Z4953,Z1108,Z1108⟩,⟨Z1848,(R (R Z5853 u56 56) u120 120),Z1848,Z1848⟩,⟨(R (R Z2677 u84 84) u120 120),Z7004,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z365,Z4070,Z365,Z365⟩,⟨Z1230,(R (R Z5098 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u39 Z2037 39),Z6212,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2988 124),(R (R Z7379 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z515,(R (R Z4500 u56 56) u120 120),Z515,Z515⟩,⟨Z1407,(R Z5389 u84 84),Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6564,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3259,(R (R Z7617 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R (R Z7780 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z930 u84 84),Z4817,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5645,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6833,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z3830,Z270,Z270⟩,⟨Z1134,Z4977,Z1134,Z1134⟩,⟨(R u109 Z1905 109),Z5980,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2760 u56 56),Z7110,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z392,Z4138,Z392,Z392⟩,⟨Z1315,Z5136,Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z6360,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3051,Z7507,Z3051,Z3051⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4658 u56 56) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1442,(R (R Z5439 u56 56) u120 120),Z1442,Z1442⟩,⟨(R u45 Z2331 45),(R (R Z6636 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,Z7652,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R (R Z7823 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z988,(R (R Z4864 u56 56) u120 120),Z988,Z988⟩,⟨Z1754,Z5696,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3880,Z292,Z292⟩,⟨Z1158,Z5012,Z1158,Z1158⟩,⟨Z1953,Z6052,Z1953,Z1953⟩,⟨(R u39 Z2807 39),Z7235,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z455 u77 77),(R (R (R Z4299 u56 56) u84 84) u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1347,(R (R Z5189 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2179,Z6432,Z2179,Z2179⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7550 u44 44) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z605,(R (R Z4714 u56 56) u120 120),Z605,Z605⟩,⟨(R u93 Z1488 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z6714,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3382,Z7677,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R Z7716 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4754,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1533 93),Z5553,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2475,Z6794,Z2475,Z2475⟩⟩,⟨⟨Z166,Z3733,Z166,Z166⟩,⟨Z1009,Z4916,Z1009,Z1009⟩,⟨Z1819,(R (R Z5807 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6971,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,(R (R Z4034 u56 56) u120 120),Z353,Z353⟩,⟨Z1200,(R Z5073 u84 84),Z1200,Z1200⟩,⟨(R u39 Z1989 39),Z6148,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2965,Z7332,Z2965,Z2965⟩⟩,⟨⟨Z500,Z4435,Z500,Z500⟩,⟨Z1382,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1382,Z1382⟩,⟨Z2235,Z6516,Z2235,Z2235⟩,⟨Z3208,Z7584,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R (R Z7752 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4797 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6817,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1117,Z4959,Z1117,Z1117⟩,⟨Z1856,(R (R Z5864 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7011,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z369,Z4094,Z369,Z369⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),Z5105,(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z2067,Z6228,Z2067,Z2067⟩,⟨Z3015,Z7489,Z3015,Z3015⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4576 u56 56) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1411,(R Z5410 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z6584,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3264,Z7626,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R (R Z7797 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z934,Z4825,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5668 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨Z1139,Z4984,Z1139,Z1139⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨Z2777,(R (R Z7145 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R Z401 u80 80),Z4166,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1323,Z5159,Z1323,Z1323⟩,⟨Z2136,Z6384,Z2136,Z2136⟩,⟨(R u124 Z3083 124),Z7516,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4668,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1460 u84 84) u96 96),Z5448,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u45 Z2335 45),(R (R Z6652 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3326,Z7661,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R (R Z7828 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z993,Z4874,Z993,Z993⟩,⟨Z1760,(R (R Z5703 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u49 Z2576 49),Z6871,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨Z1169,Z5023,Z1169,Z1169⟩,⟨Z1961,Z6068,Z1961,Z1961⟩,⟨(R Z2835 u120 120),Z7244,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z475,Z4335,Z475,Z475⟩,⟨Z1352,(R Z5315 u84 84),Z1352,Z1352⟩,⟨(R Z2184 u108 108),Z6448,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7556,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4719 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6727,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,Z7688,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7729,(R u65 Z25 65)⟩,⟨(R u32 (R u16 Z789 16) 32),Z4761,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R Z1552 u96 96),Z5558,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R Z2485 u80 80),Z6801,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z176,Z3739,Z176,Z176⟩,⟨(R u93 Z1076 93),(R Z4939 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,(R (R Z5813 u56 56) u120 120),Z1825,Z1825⟩,⟨(R (R Z2649 u56 56) u60 60),Z6976,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z357,Z4043,Z357,Z357⟩,⟨(R u32 Z1206 32),(R Z5079 u84 84),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u39 Z1999 39),Z6164,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2973 124),(R (R Z7355 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z504,(R (R Z4455 u56 56) u120 120),Z504,Z504⟩,⟨Z1389,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1389,Z1389⟩,⟨(R Z2239 u108 108),Z6536,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3232,Z7601,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,Z7762,(R u1 Z42 1)⟩,⟨Z883,Z4801,Z883,Z883⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z5594 u56 56) u120 120),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u113 Z2515 113),(R (R Z6822 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1121,Z4965,Z1121,Z1121⟩,⟨(R Z1865 u108 108),Z5874,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7019 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4106 u56 56) u120 120),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1278,Z5113,Z1278,Z1278⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6268 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3028 124),(R (R Z7494 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u79 Z544 79),Z4603,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1415,(R Z5417 u84 84),Z1415,Z1415⟩,⟨(R u109 Z2319 109),Z6600,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u32 Z3280 32),(R (R Z7636 u44 44) u108 108),(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R (R Z7801 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z960,Z4833,Z960,Z960⟩,⟨Z1727,(R (R Z5676 u56 56) u120 120),Z1727,Z1727⟩,⟨(R u113 Z2549 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨Z1144,Z4989,Z1144,Z1144⟩,⟨Z1937,Z6008,Z1937,Z1937⟩,⟨(R Z2781 u120 120),(R (R Z7156 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4175 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R (R Z5174 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2156,Z6401,Z2156,Z2156⟩,⟨(R u124 Z3091 124),(R (R Z7524 u44 44) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z573,(R (R Z4680 u56 56) u120 120),Z573,Z573⟩,⟨(R u29 Z1475 29),Z5453,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2339 45),Z6668,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3337,Z7665,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,Z7850,(R u65 Z128 65)⟩,⟨Z997,(R (R Z4890 u56 56) u120 120),Z997,Z997⟩,⟨Z1765,(R (R Z5770 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6889,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3974,Z300,Z300⟩,⟨Z1173,Z5036,Z1173,Z1173⟩,⟨Z1967,Z6088,Z1967,Z1967⟩,⟨(R Z2839 u103 103),(R (R Z7265 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z483,(R (R Z4355 u56 56) u120 120),Z483,Z483⟩,⟨Z1356,(R Z5321 u84 84),Z1356,Z1356⟩,⟨(R Z2188 u108 108),Z6464,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7568,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z682 16),Z4736,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,(R (R Z5505 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R (R Z6741 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3458,(R (R Z7698 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z7706,(R u1 Z6 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z4744,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),Z5526,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6758,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z156,Z3712,Z156,Z156⟩,⟨Z1002,(R (R Z4900 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1811,Z5788,Z1811,Z1811⟩,⟨(R u113 Z2603 113),Z6947,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,Z3999,Z329,Z329⟩,⟨Z1190,Z5045,Z1190,Z1190⟩,⟨Z1974,Z6120,Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R (R Z7274 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z491,Z4403,Z491,Z491⟩,⟨Z1362,(R Z5333 u84 84),Z1362,Z1362⟩,⟨(R Z2210 u44 44),Z6484,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3182,Z7574,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R (R Z7741 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u32 (R u16 Z794 16) 32),(R Z4784 u84 84),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u29 Z1564 29),Z5571,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z6807,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3761,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1095,(R (R (R Z4948 u56 56) u84 84) u120 120),Z1095,Z1095⟩,⟨Z1837,(R (R Z5848 u56 56) u120 120),Z1837,Z1837⟩,⟨(R (R Z2654 u56 56) u60 60),Z6988,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z362 16),Z4063,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u32 Z1215 32),Z5090,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u39 Z2032 39),Z6192,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2985 124),Z7373,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z510,Z4495,Z510,Z510⟩,⟨Z1402,(R Z5380 u84 84),Z1402,Z1402⟩,⟨(R u45 Z2300 45),Z6552,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3242,(R (R Z7614 u44 44) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,(R (R Z7777 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z908,Z4812,Z908,Z908⟩,⟨Z1659,(R (R Z5634 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6830,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3816,Z263,Z263⟩,⟨Z1131,Z4973,Z1131,Z1131⟩,⟨(R Z1870 u108 108),Z5964,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2755 u56 56),Z7033,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z386,(R Z4126 u84 84),Z386,Z386⟩,⟨(R u93 Z1293 93),Z5129,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6352,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3033 124),Z7503,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4619,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1425 32),(R (R Z5427 u56 56) u120 120),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6620,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7642,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R (R Z7820 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R Z984 u84 84),(R (R Z4845 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1749,Z5691,Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨Z1149,(R (R Z4998 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1948,Z6032,Z1948,Z1948⟩,⟨(R Z2786 u120 120),(R (R Z7220 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4280 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z5183 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2170,Z6420,Z2170,Z2170⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7546 u44 44) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z593,Z4703,Z593,Z593⟩,⟨(R u93 Z1484 93),Z5479,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6697,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3359,(R (R Z7671 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R (R Z7713 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z770 79),Z4750,(R u79 Z770 79),(R u79 Z770 79)⟩,⟨(R u29 Z1510 29),Z5531,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u16 Z2455 16),(R (R Z6772 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z163,Z3719,Z163,Z163⟩,⟨Z1006,Z4907,Z1006,Z1006⟩,⟨Z1815,Z5801,Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z6958,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4023,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1197,(R (R Z5052 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u39 Z1983 39),Z6136,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2946,Z7280,Z2946,Z2946⟩⟩,⟨⟨Z497,Z4415,Z497,Z497⟩,⟨Z1375,(R Z5342 u84 84),Z1375,Z1375⟩,⟨Z2230,Z6500,Z2230,Z2230⟩,⟨Z3205,Z7580,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,Z3553,(R (R Z7749 u44 44) u108 108),Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4790 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5577 u56 56) u120 120),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2508 113),Z6812,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3765,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1111,Z4954,Z1111,Z1111⟩,⟨Z1850,(R (R Z5858 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2681,Z7008,Z2681,Z2681⟩⟩,⟨⟨Z366,Z4074,Z366,Z366⟩,⟨(R (R Z1248 u84 84) u96 96),Z5100,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R u39 Z2039 39),Z6216,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2997,(R (R Z7382 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z522,Z4507,Z522,Z522⟩,⟨Z1408,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1408,Z1408⟩,⟨(R u45 Z2308 45),Z6572,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3260,Z7618,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R (R Z7781 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R Z931 u84 84),Z4821,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5646,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6834,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z272,Z3843,Z272,Z272⟩,⟨Z1135,Z4978,Z1135,Z1135⟩,⟨(R u109 Z1906 109),Z5984,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R (R Z7111 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z395,Z4142,Z395,Z395⟩,⟨Z1316,Z5137,Z1316,Z1316⟩,⟨(R u109 Z2121 109),Z6368,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3079 124),Z7511,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4659 u56 56) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u124 Z1443 124),Z5441,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2332 45),(R (R Z6640 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,(R (R Z7653 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R (R Z7824 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z990,Z4869,Z990,Z990⟩,⟨Z1755,Z5697,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨Z1160,(R (R Z5017 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1954,Z6056,Z1954,Z1954⟩,⟨Z2828,Z7239,Z2828,Z2828⟩⟩,⟨⟨Z459,(R (R (R Z4300 u56 56) u84 84) u120 120),Z459,Z459⟩,⟨Z1348,Z5192,Z1348,Z1348⟩,⟨Z2180,Z6436,Z2180,Z2180⟩,⟨Z3105,(R (R Z7551 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4715 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z5493,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6719,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3384,Z7678,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R (R Z7717 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4755,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1534 93),Z5554,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u108 108),Z6795,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z167,Z3735,Z167,Z167⟩,⟨Z1042,(R (R Z4917 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1821,Z5809,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6973,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,(R (R Z4035 u56 56) u120 120),Z354,Z354⟩,⟨Z1201,(R Z5075 u84 84),Z1201,Z1201⟩,⟨(R u39 Z1990 39),Z6152,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2967 u60 60),(R (R Z7336 u44 44) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z501,Z4450,Z501,Z501⟩,⟨Z1383,(R Z5353 u84 84),Z1383,Z1383⟩,⟨(R Z2236 u108 108),Z6520,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3209,(R (R Z7590 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,(R (R Z7753 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4798 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5583 u56 56) u120 120),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2512 113),Z6818,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1118,Z4960,Z1118,Z1118⟩,⟨Z1857,(R (R Z5865 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z7013,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z370 16),Z4095,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z5106,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2069,Z6240,Z2069,Z2069⟩,⟨Z3018,Z7490,Z3018,Z3018⟩⟩,⟨⟨Z541,Z4595,Z541,Z541⟩,⟨Z1412,(R Z5411 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6588,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3267,Z7629,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R (R Z7798 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z936,Z4826,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5673,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6843,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z3857,Z281,Z281⟩,⟨Z1140,Z4985,Z1140,Z1140⟩,⟨Z1931,(R (R Z6001 u44 44) u108 108),Z1931,Z1931⟩,⟨Z2778,(R (R Z7152 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R Z404 u80 80),Z4167,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,(R (R Z5161 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2144,Z6388,Z2144,Z2144⟩,⟨(R u124 Z3085 124),Z7517,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z567,Z4671,Z567,Z567⟩,⟨(R u29 Z1470 29),Z5449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),Z6656,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3328,Z7662,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,(R (R Z7831 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z994,Z4875,Z994,Z994⟩,⟨Z1761,(R (R Z5704 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2577 49),Z6873,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z297,Z3885,Z297,Z297⟩,⟨Z1170,(R (R Z5025 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1962,(R (R Z6076 u44 44) u108 108),Z1962,Z1962⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7250 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z4343,Z478,Z478⟩,⟨Z1353,(R Z5317 u84 84),Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z6452,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7560,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4720 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5501,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6728,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3427,(R (R Z7690 u44 44) u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,Z7733,(R u65 Z26 65)⟩,⟨(R u16 Z790 16),Z4763,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1553,Z5566,Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u108 108),Z6802,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z178,Z3741,Z178,Z178⟩,⟨(R u93 Z1077 93),(R Z4940 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5816,Z1828,Z1828⟩,⟨(R (R Z2650 u56 56) u60 60),Z6977,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z358 16),Z4046,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1207,(R Z5081 u84 84),Z1207,Z1207⟩,⟨(R u39 Z2001 39),Z6172,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2975 124),Z7357,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z506,(R (R Z4456 u56 56) u120 120),Z506,Z506⟩,⟨Z1394,(R Z5373 u84 84),Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z6540,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3233,(R (R Z7605 u44 44) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R (R Z7769 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z894,Z4804,Z894,Z894⟩,⟨(R u32 Z1624 32),Z5597,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2516 113),Z6823,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3806,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1122,Z4966,Z1122,Z1122⟩,⟨(R Z1866 u108 108),(R (R Z5926 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2731,(R (R Z7020 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z380,(R (R Z4107 u56 56) u120 120),Z380,Z380⟩,⟨(R u93 Z1281 93),Z5114,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6276,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3029 124),Z7495,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4606 u56 56) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1416,Z5419,Z1416,Z1416⟩,⟨(R u109 Z2320 109),(R (R Z6604 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3291 124),Z7637,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R (R Z7802 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z962,(R (R Z4834 u56 56) u120 120),Z962,Z962⟩,⟨Z1733,Z5678,Z1733,Z1733⟩,⟨(R u113 Z2550 113),Z6857,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,⟨Z1145,Z4990,Z1145,Z1145⟩,⟨Z1940,Z6012,Z1940,Z1940⟩,⟨(R Z2782 u120 120),Z7169,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4176 u56 56) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1335,Z5176,Z1335,Z1335⟩,⟨(R Z2157 u44 44),Z6404,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3093 124),Z7526,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4687,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1477 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z6676,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,(R (R Z7667 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z998,(R (R Z4894 u56 56) u120 120),Z998,Z998⟩,⟨(R u39 Z1770 39),(R (R Z5775 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),Z6893,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3975,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1180,(R (R Z5038 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨(R u49 Z2895 49),Z7266,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z485,(R (R Z4356 u56 56) u120 120),Z485,Z485⟩,⟨Z1357,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1357,Z1357⟩,⟨Z2189,(R (R Z6468 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3158,Z7570,Z3158,Z3158⟩⟩,⟨⟨Z696,Z4737,Z696,Z696⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5508,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6744,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3488,Z7699,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7708,(R u1 Z8 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z4746,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),Z5527,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6759,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z159,Z3715,Z159,Z159⟩,⟨Z1003,Z4903,Z1003,Z1003⟩,⟨(R Z1812 u103 103),Z5796,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z6948,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4012,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1193,Z5046,Z1193,Z1193⟩,⟨Z1975,Z6124,Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R (R Z7276 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z492,(R (R Z4406 u56 56) u120 120),Z492,Z492⟩,⟨Z1368,(R Z5335 u84 84),Z1368,Z1368⟩,⟨(R Z2211 u44 44),Z6488,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3183,Z7577,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3543,Z7742,(R u65 Z31 65)⟩,⟨(R u16 Z795 16),(R Z4786 u84 84),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1566 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z6808,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3762,Z189,Z189⟩,⟨Z1102,(R Z4951 u84 84),Z1102,Z1102⟩,⟨Z1845,(R (R Z5849 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u124 Z2662 124),(R (R Z6994 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z363,Z4066,Z363,Z363⟩,⟨(R u32 Z1218 32),Z5093,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u39 Z2034 39),Z6200,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2986 124),(R (R Z7377 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z511,(R (R Z4498 u56 56) u120 120),Z511,Z511⟩,⟨Z1403,(R Z5381 u84 84),Z1403,Z1403⟩,⟨(R u45 Z2301 45),Z6556,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3246,(R (R Z7615 u44 44) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R (R Z7778 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z926,Z4813,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5639 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6831,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3817,Z267,Z267⟩,⟨Z1132,Z4974,Z1132,Z1132⟩,⟨Z1871,Z5968,Z1871,Z1871⟩,⟨(R Z2757 u56 56),Z7095,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z389,Z4130,Z389,Z389⟩,⟨Z1304,Z5132,Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z6353,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3034 124),(R (R Z7505 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4651,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1430 32),Z5430,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2329,Z6625,Z2329,Z2329⟩,⟨Z3317,Z7643,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R (R Z7821 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R Z985 u84 84),Z4847,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1751,Z5692,Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z1154,Z5000,Z1154,Z1154⟩,⟨Z1949,Z6036,Z1949,Z1949⟩,⟨Z2787,Z7224,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4297 u56 56) u84 84) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,Z5185,Z1344,Z1344⟩,⟨Z2171,(R (R Z6424 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7547 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z594,Z4706,Z594,Z594⟩,⟨(R u93 Z1485 93),Z5480,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6700,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3373,(R (R Z7672 u44 44) u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R (R Z7714 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4752 u84 84),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u44 44),Z6775,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z164,Z3721,Z164,Z164⟩,⟨Z1007,Z4912,Z1007,Z1007⟩,⟨(R Z1817 u103 103),(R (R Z5803 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6959,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4027,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1198,(R (R Z5053 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u39 Z1984 39),Z6140,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2952,Z7286,Z2952,Z2952⟩⟩,⟨⟨Z498,Z4418,Z498,Z498⟩,⟨Z1380,(R Z5345 u84 84),Z1380,Z1380⟩,⟨Z2231,(R (R Z6508 u44 44) u108 108),Z2231,Z2231⟩,⟨Z3206,(R (R Z7581 u44 44) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R (R Z7750 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4792 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5579,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6814,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3767,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1114,Z4956,Z1114,Z1114⟩,⟨Z1851,(R (R Z5859 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z7009 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z367 16),Z4086,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z5101,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z2043,Z6220,Z2043,Z2043⟩,⟨Z2999,Z7384,Z2999,Z2999⟩⟩,⟨⟨(R Z533 u15 15),Z4570,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1409,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3261,Z7620,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,Z7784,(R u65 Z68 65)⟩,⟨(R Z932 u84 84),(R (R Z4822 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5648 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6835,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z275,Z3847,Z275,Z275⟩,⟨Z1136,Z4979,Z1136,Z1136⟩,⟨(R u109 Z1917 109),Z5988,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,(R (R Z7130 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z398,Z4150,Z398,Z398⟩,⟨Z1321,(R (R Z5153 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3080 124),Z7513,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z562,(R (R Z4660 u56 56) u120 120),Z562,Z562⟩,⟨(R u124 Z1449 124),Z5445,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2333 45),(R (R Z6644 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3323,Z7655,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R (R Z7825 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z991,Z4871,Z991,Z991⟩,⟨Z1756,(R (R Z5698 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2574,(R (R Z6868 u44 44) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z294,Z3882,Z294,Z294⟩,⟨Z1164,Z5019,Z1164,Z1164⟩,⟨Z1957,Z6060,Z1957,Z1957⟩,⟨Z2831,Z7240,Z2831,Z2831⟩⟩,⟨⟨Z471,Z4315,Z471,Z471⟩,⟨Z1349,(R Z5313 u84 84),Z1349,Z1349⟩,⟨Z2182,Z6440,Z2182,Z2182⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7552,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4716 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z6720,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3385,Z7681,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,Z7719,(R u65 Z23 65)⟩,⟨(R u79 (R Z776 u77 77) 79),Z4756,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1535 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6799 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z172,Z3737,Z172,Z172⟩,⟨(R u29 Z1044 29),Z4919,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z5810,Z1822,Z1822⟩,⟨Z2626,Z6974,Z2626,Z2626⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4036 u56 56) u120 120),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u32 Z1203 32),(R Z5076 u84 84),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u39 Z1996 39),Z6156,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2968 u60 60),(R (R Z7346 u44 44) u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z502,Z4451,Z502,Z502⟩,⟨Z1384,(R Z5357 u84 84),Z1384,Z1384⟩,⟨(R Z2237 u108 108),Z6524,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3211,Z7592,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,Z7754,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4799,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 (R u16 Z1616 16) 32),Z5586,(R u32 (R u16 Z1616 16) 32),(R u32 (R u16 Z1616 16) 32)⟩,⟨(R u113 Z2513 113),Z6819,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1119,(R (R Z4962 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1860,Z5868,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z371 16),Z4098,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1254,Z5109,Z1254,Z1254⟩,⟨Z2071,Z6248,Z2071,Z2071⟩,⟨(R Z3023 u60 60),Z7491,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z542,Z4596,Z542,Z542⟩,⟨Z1413,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6592,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u32 Z3268 32),Z7633,(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨Z87,Z3618,(R (R Z7799 u44 44) u108 108),Z87⟩,⟨Z941,Z4829,Z941,Z941⟩,⟨Z1712,Z5674,Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6848,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z282,Z3861,Z282,Z282⟩,⟨Z1142,Z4986,Z1142,Z1142⟩,⟨Z1934,(R (R Z6003 u44 44) u108 108),Z1934,Z1934⟩,⟨Z2779,(R (R Z7153 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R Z405 u80 80),Z4170,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1328,Z5163,Z1328,Z1328⟩,⟨Z2146,Z6392,Z2146,Z2146⟩,⟨(R u124 Z3087 124),Z7518,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4678 u56 56) u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1473 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6660,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,Z7663,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,Z7836,(R u65 Z126 65)⟩,⟨Z995,(R (R Z4885 u56 56) u120 120),Z995,Z995⟩,⟨Z1762,Z5707,Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6877,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,Z3886,Z298,Z298⟩,⟨Z1171,Z5027,Z1171,Z1171⟩,⟨Z1963,Z6080,Z1963,Z1963⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7258 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z480,Z4351,Z480,Z480⟩,⟨Z1354,(R Z5318 u84 84),Z1354,Z1354⟩,⟨(R Z2186 u108 108),Z6456,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7563,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4731,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5502,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6736,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,Z7691,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R (R Z7734 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u32 (R u16 Z791 16) 32),(R (R Z4764 u56 56) u120 120),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5567,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6803,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z180,Z3756,Z180,Z180⟩,⟨(R u93 Z1082 93),(R Z4943 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R (R Z5839 u56 56) u120 120),Z1830,Z1830⟩,⟨(R Z2651 u56 56),Z6981,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z359,Z4050,Z359,Z359⟩,⟨(R u32 Z1209 32),(R Z5082 u84 84),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u39 Z2003 39),Z6180,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2976 124),(R (R Z7363 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z507,Z4479,Z507,Z507⟩,⟨Z1395,(R Z5375 u84 84),Z1395,Z1395⟩,⟨Z2241,(R (R Z6541 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3234,Z7606,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3577,Z7770,(R u1 Z44 1)⟩,⟨Z905,Z4808,Z905,Z905⟩,⟨(R u32 (R u16 Z1625 16) 32),(R (R Z5613 u56 56) u120 120),(R u32 (R u16 Z1625 16) 32),(R u32 (R u16 Z1625 16) 32)⟩,⟨(R u113 Z2517 113),Z6824,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,⟨Z1124,Z4967,Z1124,Z1124⟩,⟨Z1867,Z5938,Z1867,Z1867⟩,⟨Z2734,(R (R Z7021 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z382,(R (R Z4108 u56 56) u120 120),Z382,Z382⟩,⟨(R u93 Z1286 93),Z5121,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6280,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3030 124),Z7498,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z546,(R (R Z4607 u56 56) u120 120),Z546,Z546⟩,⟨(R u32 Z1418 32),Z5422,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u109 Z2322 109),Z6608,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3293,Z7638,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7811,(R u1 Z91 1)⟩,⟨Z979,Z4836,Z979,Z979⟩,⟨Z1735,Z5679,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z6858,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z3874,Z286,Z286⟩,⟨Z1146,Z4993,Z1146,Z1146⟩,⟨Z1943,Z6016,Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R (R Z7181 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4182,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,(R (R Z5179 u56 56) u120 120),Z1336,Z1336⟩,⟨(R Z2158 u44 44),Z6408,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3096 124),(R (R Z7532 u44 44) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4694 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1478 29),Z5474,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2357 109),Z6680,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R (R Z7668 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,Z4896,Z999,Z999⟩,⟨Z1789,(R (R Z5779 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z6897,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3978,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1181,Z5040,Z1181,Z1181⟩,⟨Z1971,Z6096,Z1971,Z1971⟩,⟨(R u49 Z2902 49),Z7268,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z486,Z4367,Z486,Z486⟩,⟨Z1358,(R Z5326 u84 84),Z1358,Z1358⟩,⟨Z2204,Z6472,Z2204,Z2204⟩,⟨Z3169,(R (R Z7571 u44 44) u108 108),Z3169,Z3169⟩⟩,⟨⟨Z714,Z4738,Z714,Z714⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z5517 u56 56) u120 120),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u109 Z2409 109),Z6750,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,Z7701,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34535 ok34535)
