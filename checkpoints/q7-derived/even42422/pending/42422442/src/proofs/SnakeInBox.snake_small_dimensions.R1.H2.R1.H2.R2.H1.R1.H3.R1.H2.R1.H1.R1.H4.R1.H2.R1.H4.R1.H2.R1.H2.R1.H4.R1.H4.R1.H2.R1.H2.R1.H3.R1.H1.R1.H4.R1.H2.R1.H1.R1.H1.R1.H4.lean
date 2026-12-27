import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s40070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827138327379996) (lf 1044917583902015510) (lf 57349)) (node (lf 127005875364007) (lf 7822320294045380313118) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557845983368) (lf 9298239993616737894484) (lf 127557845983368) (lf 127557845983368)) (node (lf 7584210991) (lf 138003205521488) (lf 7584210991) (lf 7584210991))) (node (node (lf 9740205152082650513412) (lf 918829992434565166) (lf 1044926379994939430) (lf 9740205152082650513412)) (node (lf 61026184060943) (lf 109962437656616) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804653084887) (lf 85221547048972) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 7305649318299359805448) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 963886874261880899) (lf 1062968266563715140) (lf 12013723795)) (node (lf 135801968320663) (lf 7379517380278345973806) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589668568) (lf 1071941933398343700) (lf 140752589668568) (lf 140752589668568)) (node (lf 3350935) (lf 76970377740300) (lf 3350935) (lf 3350935))) (node (node (lf 12684861589) (lf 100066027552796) (lf 12684861589) (lf 12684861589)) (node (lf 17114325175) (lf 109963377180726) (lf 17114325175) (lf 17114325175)) (node (lf 13282160193960349040712) (lf 1130533259983028262) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342663) (lf 140747018469390) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 878296495940796446) (lf 8560036937906308562980) (lf 1204363)) (node (lf 3288670245) (lf 9372026940224896368670) (lf 3288670245) (lf 3288670245)) (node (lf 7449747527) (lf 1130480481410842632) (lf 7449747527) (lf 7449747527)) (node (lf 1974385) (lf 1130534362850115672) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 1080962874132160564) (lf 1153052357631524902) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 9298122875837170237480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510288983) (lf 1130484879860072462) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280234678) (lf 74772159791112) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 117110136283269) (lf 15033172035) (lf 140750776565830) (lf 117110136283269)) (node (lf 1414164371881738282) (lf 9371846805035894243374) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1892515) (lf 1130522263792844822) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 1044912086343876620) (lf 3424537) (lf 3424537))) (node (node (lf 15101075615) (lf 9298077833243826683932) (lf 15101075615) (lf 15101075615)) (node (lf 55531042086981) (lf 138550679928886) (lf 55531042086981) (lf 55531042086981)) (node (lf 1049465172316979368) (lf 138003205521456) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3514795) (lf 747678906567671828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 900827139132686376) (lf 1044925280483311652) (lf 9463472261)) (node (lf 1044928033423917192) (lf 7084333443002902364200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192777) (lf 85221278613512) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 1108015261108060268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11610988677) (lf 954868679756505152) (lf 130849266335792) (lf 11610988677)) (node (lf 3691421747) (lf 7822230229749414133804) (lf 3691421747) (lf 3691421747)) (node (lf 1827027) (lf 1130522263255973902) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703804) (lf 8707754990291166740488) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 100615985488019) (lf 7526983236581629083676) (lf 140751984590928) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 7527091336166825705524) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564517) (lf 90170355908644) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 738668407435853838) (lf 3211559) (lf 3211559))) (node (node (lf 88255274378863047984037892) (lf 138548935098396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 138551351017536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930637) (lf 16844980292) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457393) (lf 1044916484390387732) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4764917767) (lf 864785690951942188) (lf 8560262117887677497380) (lf 4764917767)) (node (lf 59926672416781) (lf 9297969753449839362088) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704738771093) (lf 698136016963354636) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415221) (lf 666607516205088776) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671480967) (lf 13423108168) (lf 140753998102576) (lf 10671480967)) (node (lf 134702859460757) (lf 8855355984270085161004) (lf 134702859460757) (lf 134702859460757)) (node (lf 696349) (lf 747682760227078164) (lf 696349) (lf 696349)) (node (lf 141304358904001) (lf 1153049057083326472) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 188425) (lf 7822194192156302082076) (lf 9076861052532334362712) (lf 188425)) (node (lf 1564735) (lf 8855392017465150701620) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 1130538757407031332) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 140747018207246) (lf 3350935) (lf 3350935))) (node (node (lf 8412526037914533249156) (lf 9297933719155262193694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745221) (lf 8855392030659290234956) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091597) (lf 138001997496390) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408255) (lf 747680006884605974) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548871) (lf 963856087936163868) (lf 140747555340310) (lf 548871)) (node (lf 8486322024707295297670) (lf 112160789856286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 123159664394326) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192090799) (lf 138004547862608) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11342520453) (lf 1080959579020197934) (lf 1153030367398641702) (lf 11342520453)) (node (lf 91277957943850287122169870) (lf 8265060171711282511912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211661586583) (lf 1044920335097200652) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 8707601867903835865096) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1946329107) (lf 14227767363) (lf 1062977062656868420) (lf 1946329107)) (node (lf 1107986125593821334) (lf 9371765740242601426990) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 827427) (lf 738675561106538518) (lf 827427) (lf 827427)) (node (lf 3178761) (lf 140746883989516) (lf 3178761) (lf 3178761))) (node (node (lf 157234323775510) (lf 8265006121918684200988) (lf 157234323775510) (lf 157234323775510)) (node (lf 9371810785588483047582) (lf 9298077847537477845046) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13282160193960348811304) (lf 1130537658029604902) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178833) (lf 1153049057485979662) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 918841536971112478) (lf 891802890870849572) (lf 1597587)) (node (lf 7046766629) (lf 6420241649148895789096) (lf 7046766629) (lf 7046766629)) (node (lf 183625824469062) (lf 698140414741495816) (lf 183625824469062) (lf 183625824469062)) (node (lf 62129856913489) (lf 140754334449752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42333143932939) (lf 1135014320561684532) (lf 127550328700976) (lf 42333143932939)) (node (lf 35737416622121) (lf 9298239969427482083368) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510288969) (lf 1130493675953225742) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 1071931485487235080) (lf 2072827) (lf 2072827))) (node (node (lf 954862087049461892) (lf 1135039060579942512) (lf 1153040265150922822) (lf 954862087049461892)) (node (lf 1548443) (lf 8265096203806836424750) (lf 1548443) (lf 1548443)) (node (lf 1990851) (lf 1130533258909286422) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 1153040261258608652) (lf 3408159) (lf 3408159))) (node (node (lf 1843393) (lf 116558702215196) (lf 1843393) (lf 1843393)) (node (lf 97926681079912863791333380) (lf 7896161332227578953792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 138004547862576) (lf 7449976939) (lf 7449976939)) (node (lf 3342691) (lf 1071938082557001748) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11074117765) (lf 954870334661230632) (lf 8560181053094384680996) (lf 11074117765)) (node (lf 1400875) (lf 95668786282536) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1044920334828765192) (lf 14295916691) (lf 14295916691)) (node (lf 140753663525096) (lf 1130537662861443182) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13758734477) (lf 1080971125838446656) (lf 1044953867785797680) (lf 13758734477)) (node (lf 12282388627) (lf 7527091331768779194412) (lf 12282388627) (lf 12282388627)) (node (lf 1728715) (lf 1130533258372415502) (lf 1728715) (lf 1728715)) (node (lf 1720444884563640382) (lf 1044909887320621064) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118208171532423) (lf 9297870667660967264284) (lf 1108013059601662032) (lf 118208171532423)) (node (lf 4094074925) (lf 9297978767246163886132) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 90170356006948) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 7969732108252646506510) (lf 3326247) (lf 3326247))) (node (node (lf 95119098552453) (lf 6420223629252828135454) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 8855355999663247949896) (lf 48933166964805) (lf 48933166964805)) (node (lf 110016824881924623630630988) (lf 138004279394372) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3252619) (lf 140747421122580) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 963864884029186092) (lf 8781695104366632828964) (lf 11208302727)) (node (lf 130303739125925) (lf 100066832859176) (lf 130303739125925) (lf 130303739125925)) (node (lf 134154915848340) (lf 698140415009931276) (lf 134154915848340) (lf 134154915848340)) (node (lf 139104664576181) (lf 8707529810309797806088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96217938911367) (lf 1144024267454660680) (lf 1062958370958917700) (lf 96217938911367)) (node (lf 1098981675319574676) (lf 8855392013067104190508) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101321431) (lf 85222083821588) (lf 15101321431) (lf 15101321431)) (node (lf 141304224555201) (lf 6051171644292049518604) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5972860937) (lf 94568469331996) (lf 8781713156148537688168) (lf 5972860937)) (node (lf 4228309039) (lf 117659824472116) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 137999849750566) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 1044913185855406094) (lf 3506497) (lf 3506497))) (node (node (lf 88858040197222780681601030) (lf 9371729702649489375262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 9371954907919625748556) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127590573) (lf 1130531063107223622) (lf 139104127590573) (lf 139104127590573)) (node (lf 711654507528044572) (lf 972859988790083606) (lf 711654507528044572) (lf 711654507528044572))))) (node (node (node (node (lf 1138821) (lf 10940022812) (lf 8781713111068560949270) (lf 1138821)) (node (lf 22542605918217) (lf 8265105202209998159902) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 139652339056726) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 138005084799056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 900812293645844612) (lf 13087653934) (lf 1071947978161913894) (lf 900812293645844612)) (node (lf 131404458746023) (lf 9371864816135868874792) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798002144061571270) (lf 1071941932861472780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 747672309497905160) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5704687637) (lf 1144030866671910996) (lf 1108015258624950340) (lf 5704687637)) (node (lf 450613) (lf 105564793733166) (lf 450613) (lf 450613)) (node (lf 1892581) (lf 85222217875478) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1062926485121695756) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 7822320292945868685340) (lf 14966579351) (lf 14966579351)) (node (lf 17248559293) (lf 8265105215404137693238) (lf 17248559293) (lf 17248559293)) (node (lf 128108608430249) (lf 140754334040102) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424599) (lf 675621313334919188) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 1062939679261065252) (lf 2483101701)) (node (lf 57727649128457) (lf 7527046293573482151976) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436448841) (lf 747682759421771784) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695729) (lf 1130534363923857512) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9887797121270128132100) (lf 963877534855512118) (lf 108857020432432) (lf 9887797121270128132100)) (node (lf 62125695672361) (lf 9372080988917983051816) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509769) (lf 137998239137806) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585663037500) (lf 972852292208853000) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2080563219) (lf 17046986878) (lf 1153051260267364422) (lf 2080563219)) (node (lf 1564827) (lf 117659421818926) (lf 1564827) (lf 1564827)) (node (lf 7315726437) (lf 1107970730551590934) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 666610813397794830) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 117658213859356) (lf 1351843) (lf 1351843)) (node (lf 5839069255) (lf 8855401031261475225664) (lf 5839069255) (lf 5839069255)) (node (lf 16040943819) (lf 138005084799024) (lf 16040943819) (lf 16040943819)) (node (lf 3309929) (lf 972858889278619668) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1006706695) (lf 1080956280485314600) (lf 1153030367264423972) (lf 1006706695)) (node (lf 15772000427) (lf 7084360464600666636328) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 1071941932593037320) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 140753864188020) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552966797) (lf 1135012670153392192) (lf 1062977062656868400) (lf 112711552966797)) (node (lf 3557072917) (lf 105564659515436) (lf 3557072917) (lf 3557072917)) (node (lf 1663131) (lf 1107970730014720014) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 1107960283043332104) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 963857191810515078) (lf 7379454319987958022172) (lf 1108015258624950352) (lf 963857191810515078)) (node (lf 12953559197) (lf 8265006135112823734324) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 1044925283906158628) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 9002749776382260445198) (lf 3506479) (lf 3506479))) (node (node (lf 125905424130181) (lf 92369580261406) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874311) (lf 117661166649416) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873101) (lf 138004682096708) (lf 132507057873101) (lf 132507057873101)) (node (lf 3449251) (lf 1153049057888632852) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 11544059948) (lf 91264834207782) (lf 13355835527)) (node (lf 846771849111306380) (lf 105564391079976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254295) (lf 747682759690207244) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664330421) (lf 675614715459846152) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1171593) (lf 963882476215304259) (lf 118753162035268) (lf 1171593)) (node (lf 1499191) (lf 9298122878036193493036) (lf 1499191) (lf 1499191)) (node (lf 14967038111) (lf 85222083919892) (lf 14967038111) (lf 14967038111)) (node (lf 1157564758318907584) (lf 1153002877862707212) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1286299) (lf 95667980976156) (lf 9076870070726705397868) (lf 1286299)) (node (lf 8523341871) (lf 9298239976024551850036) (lf 8523341871) (lf 8523341871)) (node (lf 16040911047) (lf 1130512369261789222) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 891790796914212878) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952352403462) (lf 9297969747952281223198) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 139651667968076) (lf 119310502125705) (lf 119310502125705)) (node (lf 9298240007368016167084) (lf 1130534361642156102) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 774708756574732316) (lf 82468741349398) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 1138823) (lf 1134992876326379548) (lf 747687701318516772) (lf 1138823)) (node (lf 57727649128487) (lf 9371909846634584522782) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758972044) (lf 138554572243056) (lf 13758972044) (lf 13758972044)) (node (lf 1080995317913796782) (lf 17181925456) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11476770955) (lf 918833285130903604) (lf 9002983976757023670310) (lf 11476770955)) (node (lf 1071961176664260774) (lf 9298113868637915480104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 1107970729880502284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 8781397851398063046664) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136283283) (lf 14362894422) (lf 1062958370958999622) (lf 117110136283283)) (node (lf 532533) (lf 7822320302841473335342) (lf 532533) (lf 532533)) (node (lf 1876131) (lf 891797948437413910) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 8560181039900245147660) (lf 3162383) (lf 3162383))) (node (node (lf 12953313437) (lf 7822338307344378200092) (lf 12953313437) (lf 12953313437)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 132506789159081) (lf 138001997414448) (lf 132506789159081) (lf 132506789159081)) (node (lf 3318163) (lf 738671705970737172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 774711505823563816) (lf 140748494602276) (lf 4630618117)) (node (lf 128104447402121) (lf 94569274638376) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965257) (lf 85221278515208) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510795824) (lf 140754334580840) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95118293049483) (lf 900827140743299136) (lf 140750776483888) (lf 95118293049483)) (node (lf 11216124826914795126824) (lf 9297942734051098345516) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123159866687700) (lf 1130512367651176462) (lf 123159866687700) (lf 123159866687700)) (node (lf 1153060609606975724) (lf 140746615717896) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838921751) (lf 6346391615862070296604) (lf 1062968266563715152) (lf 5838921751)) (node (lf 2056371) (lf 131953073193006) (lf 2056371) (lf 2056371)) (node (lf 7852630117) (lf 747687708499165220) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 6051207674188580175886) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 9371954881531346681884) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 123158187999296) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 17181925424) (lf 1941613) (lf 1941613)) (node (lf 3309933) (lf 891794095449096212) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1543626759) (lf 1134999476013858856) (lf 1071946878650286116) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 7896017203845363302440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135043605) (lf 1107970729612066824) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 7969633025762309292040) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154370575) (lf 918844288233209928) (lf 1108015258624950320) (lf 3154370575)) (node (lf 99517816152213) (lf 109962706092076) (lf 99517816152213) (lf 99517816152213)) (node (lf 1024097) (lf 698140415546802196) (lf 1024097) (lf 1024097)) (node (lf 141304359002353) (lf 8781623031379431981064) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7896026205551422750854) (lf 92369446043676) (lf 140753998102608) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 109963242962996) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 1071946881670430756) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 7969741115451901263886) (lf 3244337) (lf 3244337))) (node (node (lf 125906229436549) (lf 7084324430306089467934) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 9372026963314640552008) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 138005219033156) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391869) (lf 7305649325995941199894) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7305658333200028598407) (lf 1135014320024813612) (lf 140748628820006) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 7822320299542938452008) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311441748167) (lf 85221546950668) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513849524) (lf 1153003977105915912) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1543675923) (lf 13690830915) (lf 134148203872324) (lf 1543675923)) (node (lf 65424633159703) (lf 138550008840236) (lf 65424633159703) (lf 65424633159703)) (node (lf 193520556769360) (lf 1044920335634071572) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195139) (lf 738667310071709708) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 7896017197248293535772) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 9372080995515052818484) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 1130522264866586662) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 972855590743834638) (lf 3342661) (lf 3342661))) (node (node (lf 100616656707719) (lf 8264961087021922041886) (lf 100616656707719) (lf 100616656707719)) (node (lf 118760746303624) (lf 9371909876321398472788) (lf 118760746303624) (lf 118760746303624)) (node (lf 9298240007367613317292) (lf 1130538759688732742) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 878301993364799516) (lf 891795194960723990) (lf 878301993364799516) (lf 878301993364799516)))))) (node (node (node (node (node (lf 155653) (lf 918841536836894748) (lf 1062931982679932950) (lf 155653)) (node (lf 127005338427527) (lf 109961766567966) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772262603) (lf 9372026969911710318676) (lf 15772262603) (lf 15772262603)) (node (lf 8523735147) (lf 127553751547984) (lf 8523735147) (lf 8523735147))) (node (node (lf 11342520455) (lf 918841538044854318) (lf 891803991053746214) (lf 11342520455)) (node (lf 25841409253391) (lf 9298059825442386935848) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415303) (lf 137998105182220) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975260759) (lf 738665111048454152) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14161207443) (lf 1080980466318344259) (lf 1071975465952673860) (lf 14161207443)) (node (lf 855784546461073558) (lf 7896026214343152943150) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843877) (lf 1130537656821645332) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 891789696731316236) (lf 3449251) (lf 3449251))) (node (node (lf 846763051944411276) (lf 9297978754052024352796) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 7896125297933001785398) (lf 12819226783) (lf 12819226783)) (node (lf 13282160193960349040680) (lf 1071947981182058534) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359055) (lf 8560262105793049591822) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335435) (lf 864777994370547742) (lf 8781397866791225835556) (lf 1335435)) (node (lf 26940786647049) (lf 138549069316126) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436399631) (lf 698136016694919176) (lf 5436399631) (lf 5436399631)) (node (lf 62129856946281) (lf 1130537661385048152) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 12080930868) (lf 108856349327408) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 123156577386536) (lf 26941189365801) (lf 26941189365801)) (node (lf 5973401673) (lf 698140415144149006) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 972852292208689160) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810733704834072708) (lf 15033983072) (lf 8560262136579375169606) (lf 810733704834072708)) (node (lf 1564861) (lf 8265060175009817395246) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 1044920335768289302) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 1062926485121794060) (lf 3375389) (lf 3375389))) (node (node (lf 1581213) (lf 9371864809538799108124) (lf 1581213) (lf 1581213)) (node (lf 46734412128261) (lf 8265042170506912530496) (lf 46734412128261) (lf 46734412128261)) (node (lf 1080992019110232232) (lf 127553751547952) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3539297) (lf 747678907372978196) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000343173) (lf 918826688060915747) (lf 140748494766116) (lf 10000343173)) (node (lf 1044928033423917192) (lf 7379481348182792060968) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396716473473078755400) (lf 137997836746760) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507124990184) (lf 1130538762238869612) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13758472325) (lf 963875879145463872) (lf 134148203872304) (lf 13758472325)) (node (lf 12282405043) (lf 8855247897879028072492) (lf 12282405043) (lf 12282405043)) (node (lf 1827019) (lf 1044920335231418382) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 9002902895471056437256) (lf 2089087) (lf 2089087))) (node (node (lf 118208171532435) (lf 7822131141761518780444) (lf 1062977062656868432) (lf 118208171532435)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 6778560549) (lf 137999715696676) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 738668408778031118) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414891845003001860) (lf 139648446742556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 139650862661696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 118757658394692) (lf 68727060930605) (lf 68727060930605)) (node (lf 3482023) (lf 1062930883168305172) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 878307491996762156) (lf 8707836070477622345764) (lf 4765048839)) (node (lf 59926403915789) (lf 7084369471799921393704) (lf 59926403915789) (lf 59926403915789)) (node (lf 134154915848402) (lf 1130481581190922252) (lf 134154915848402) (lf 134154915848402)) (node (lf 68727329169461) (lf 7305577260705321746440) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 13422362691) (lf 108857020432452) (lf 11745222791)) (node (lf 134702322458773) (lf 112161729380396) (lf 134702322458773) (lf 134702322458773)) (node (lf 1024077) (lf 1130494775867523092) (lf 1024077) (lf 1024077)) (node (lf 141304358772929) (lf 9076861008551869251592) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 5972877321) (lf 7895981168451274506268) (lf 1153052360986968152) (lf 5972877321)) (node (lf 4362592303) (lf 116560312827956) (lf 4362592303) (lf 4362592303)) (node (lf 7986798631) (lf 140748495478820) (lf 7986798631) (lf 7986798631)) (node (lf 3375425) (lf 891790796243107854) (lf 3375425) (lf 3375425))) (node (node (lf 8412526040113556504708) (lf 7084333437505344225310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 116561923440716) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091565) (lf 972886381565771846) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473791) (lf 7969741119849947774998) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 155659) (lf 1008892084880957468) (lf 8781623039076013375510) (lf 155659)) (node (lf 1384489) (lf 8855392005370522796062) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 131955757547606) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 130852286480464) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13490004101) (lf 1080971124630487086) (lf 972868784883367974) (lf 13490004101)) (node (lf 96218744414351) (lf 8855355982071061905448) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164759) (lf 1130531059214909452) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086116386390070) (lf 8781388844198808289288) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 46731190509587) (lf 1135023662652096579) (lf 1071984262045827140) (lf 46731190509587)) (node (lf 1107989974220062870) (lf 7379562416274619760686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 876647) (lf 1130493676490096662) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 891789696731480076) (lf 3211529) (lf 3211529))) (node (node (lf 157234323775502) (lf 105563585773596) (lf 157234323775502) (lf 157234323775502)) (node (lf 1581121) (lf 116560447045686) (lf 1581121) (lf 1581121)) (node (lf 13282160193960214593576) (lf 1107976778201088038) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211601) (lf 9076861011850404134926) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 954849988058832926) (lf 90165322580004) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 6641602578033813061672) (lf 57727112224777) (lf 57727112224777)) (node (lf 183623811121166) (lf 1130485978969063432) (lf 183623811121166) (lf 183623811121166)) (node (lf 62129856913457) (lf 1062977065811017832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42334217805837) (lf 864791194952532022) (lf 129749620391984) (lf 42334217805837)) (node (lf 62125695688745) (lf 9372026945722454507560) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691792317210438565960) (lf 747682759824424974) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2089211) (lf 140746615554056) (lf 2089211) (lf 2089211))) (node (node (lf 7822230220957683957892) (lf 16912769148) (lf 9003056051943247773766) (lf 7822230220957683957892)) (node (lf 2056381) (lf 8855392014166615818286) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 1071941933532561430) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 1153049057351761932) (lf 3440927) (lf 3440927))) (node (node (lf 123158188507292) (lf 9298113862040845713436) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115941660810297348) (lf 8265096213702441074752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 130852286480432) (lf 16040960235) (lf 16040960235)) (node (lf 3178857) (lf 140747420860436) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074183301) (lf 963877533915988008) (lf 8707755005684329529380) (lf 11074183301)) (node (lf 3154485291) (lf 9297942731852075089960) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 1130531058946473992) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 1108016360619688046) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049477) (lf 12886237248) (lf 1062968266563715120) (lf 95118293049477)) (node (lf 16308953267) (lf 100067101294636) (lf 16308953267) (lf 16308953267)) (node (lf 2056403) (lf 1071941932995690510) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 1062924286098538504) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118209782210711) (lf 6420223628153316507676) (lf 140753058463824) (lf 118209782210711)) (node (lf 4094009373) (lf 9371765743541136310324) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 137999715794980) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 8560027918612425900046) (lf 3375405) (lf 3375405))) (node (node (lf 125905692598437) (lf 7084306415907579953182) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 112163608428616) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630956) (lf 129752774836292) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277175) (lf 8781623037976501747732) (lf 3277175) (lf 3277175)))) (node (node (node (lf 13355786375) (lf 963877534184423468) (lf 1153049058962374692) (lf 13355786375)) (node (lf 130303739125901) (lf 9297978760649094119464) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 1130485979237498892) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 8781316786604770230280) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 783713206178758790) (lf 1144024269602144328) (lf 1071965570347876420) (lf 783713206178758790)) (node (lf 1098977826827436180) (lf 116559775957036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17114603743) (lf 137998641954836) (lf 17114603743) (lf 17114603743)) (node (lf 1157564759124345056) (lf 639588118269378572) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 729109) (lf 9297933718055750565916) (lf 9076861061328427384936) (lf 729109)) (node (lf 4228309023) (lf 123157382692916) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 91269867536422) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 1062927584633323534) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120685952419553314) (lf 7084360459103108497438) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 131955086458956) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307497500845) (lf 1062958374113345606) (lf 130307497500845) (lf 130307497500845)) (node (lf 878288799225069596) (lf 1044917583901753366) (lf 878288799225069596) (lf 878288799225069596))))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 9076861016248450646038) (lf 1204357)) (node (lf 57727112241189) (lf 8855401012569777553438) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 131956428636256) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 135250333057104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1138699) (lf 1144021519413788718) (lf 140748629082150) (lf 1138699)) (node (lf 131403384938639) (lf 8265096200508301541416) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 1130534357749841932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 747672310303211528) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 46732801187861) (lf 1080981565829988419) (lf 140753326932036) (lf 46732801187861)) (node (lf 4362526761) (lf 9298023799943902789678) (lf 4362526761) (lf 4362526761)) (node (lf 1925349) (lf 137998776008726) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 140746884153356) (lf 3195149) (lf 3195149))) (node (node (lf 12819095695) (lf 109961632350236) (lf 12819095695) (lf 12819095695)) (node (lf 140750441922748) (lf 8855401025763917086774) (lf 140750441922748) (lf 140750441922748)) (node (lf 132506789388489) (lf 10402431024) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490135) (lf 7969669061156398088212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 10603749406) (lf 1071946878650023972) (lf 4630585349)) (node (lf 7046766601) (lf 7822194198753371848744) (lf 7046766601) (lf 7046766601)) (node (lf 6510223437) (lf 1130494775062216712) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 1130537662458789992) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537246859) (lf 12215148598) (lf 972886377069330480) (lf 10537246859)) (node (lf 62126769446957) (lf 7527055302971760164908) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622493385) (lf 85221681168398) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304224719085) (lf 1044909887320522760) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691175955) (lf 17046683715) (lf 1153052359779008582) (lf 3691175955)) (node (lf 2056383) (lf 9371909855430677545006) (lf 2056383) (lf 2056383)) (node (lf 7852597349) (lf 1130538756467507222) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 666610815545278478) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 9298122869240100470812) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 117660629778496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 135250333057072) (lf 16040943787) (lf 16040943787)) (node (lf 3342697) (lf 1044916484390289428) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1543577607) (lf 11275624488) (lf 972867685371740196) (lf 1543577607)) (node (lf 11745452171) (lf 7379508369780556333096) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610181) (lf 1130534357481406472) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 140754334679156) (lf 16443662515) (lf 16443662515))) (node (node (lf 7527046286980775231620) (lf 1135012667535679552) (lf 1071984262045827120) (lf 7527046286980775231620)) (node (lf 7852171301) (lf 7527172396562072010796) (lf 7852171301) (lf 7852171301)) (node (lf 1126021966727823514) (lf 1130538755930636302) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9445881521099733975230) (lf 140746615816200) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963870386419851410) (lf 7527028272577902870556) (lf 140753326932048) (lf 963870386419851410)) (node (lf 16980123837) (lf 105565196386356) (lf 16980123837) (lf 16980123837)) (node (lf 7449944167) (lf 1130531060825522212) (lf 7449944167) (lf 7449944167)) (node (lf 3522863) (lf 9076536752677232869390) (lf 3522863) (lf 3522863))) (node (node (lf 99517413499013) (lf 9297915704756752678942) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 8855446071655795523656) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873069) (lf 134150821412932) (lf 132507057873069) (lf 132507057873069)) (node (lf 3187075) (lf 9076861015148939018260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 11543273516) (lf 972868784883105830) (lf 11208417415)) (node (lf 1062952877763674276) (lf 9298023796645367906344) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 675614716265152520) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1155209) (lf 963882483530252364) (lf 127550328799300) (lf 1155209)) (node (lf 3691307031) (lf 123156845821996) (lf 3691307031) (lf 3691307031)) (node (lf 17114587295) (lf 137998642053140) (lf 17114587295) (lf 17114587295)) (node (lf 1157563658807279808) (lf 1153003977374351372) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1302683) (lf 9371729701549977747484) (lf 9076897092324469669996) (lf 1302683)) (node (lf 8523341855) (lf 9372026952319524274228) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 91269867634726) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 7969885230639977381902) (lf 3227973) (lf 3227973))) (node (node (lf 100617059377319) (lf 9371756724247253647390) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 8855401042256591503444) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855504637150434525356) (lf 1098987171132375110) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 878296495806578716) (lf 1044917583901917206) (lf 878296495806578716) (lf 878296495806578716))))) (node (node (node (node (lf 1204359) (lf 1135014318951071772) (lf 7305658340891777351716) (lf 1204359)) (node (lf 2751782921) (lf 123155906297886) (lf 2751782921) (lf 2751782921)) (node (lf 129756131049612) (lf 139654083887216) (lf 129756131049612) (lf 129756131049612)) (node (lf 1144046262788374702) (lf 1130531064315183192) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 13624254603) (lf 918841538447507508) (lf 1153040263003439142) (lf 13624254603)) (node (lf 1071952929991475342) (lf 9371900844932887904296) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798001593970114710) (lf 140747891376140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 1153012773199069192) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516339626117) (lf 1135024762163740739) (lf 1071965570347958342) (lf 99516339626117)) (node (lf 434217) (lf 7896107279136445759534) (lf 434217) (lf 434217)) (node (lf 1925351) (lf 1130512368188047382) (lf 1925351) (lf 1925351)) (node (lf 3211535) (lf 8707754992490189996044) (lf 3211535) (lf 3211535))) (node (node (lf 15100797085) (lf 7896125283639350624284) (lf 15100797085) (lf 15100797085)) (node (lf 1663171) (lf 9298167919530025418806) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461640) (lf 10402529328) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375457) (lf 7305649324896429572116) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 878296496611885096) (lf 891802890871013412) (lf 2483200005)) (node (lf 128104447385737) (lf 9297933724652820332584) (lf 128104447385737) (lf 128104447385737)) (node (lf 7584096337) (lf 137997836648456) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107241) (lf 1071986464089030764) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112710479093899) (lf 918839888039215168) (lf 118753162035248) (lf 112710479093899)) (node (lf 11216124835161333678124) (lf 6715425585324827770924) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119311374647496) (lf 85221681266702) (lf 119311374647496) (lf 119311374647496)) (node (lf 9445872513900345131196) (lf 891787498379329544) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30238650327059) (lf 6641539521041959993372) (lf 1071975465952673872) (lf 30238650327059)) (node (lf 1400987) (lf 138550143057966) (lf 1400987) (lf 1400987)) (node (lf 7315693637) (lf 1130494776941264932) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 675618014800035854) (lf 3309861) (lf 3309861))) (node (node (lf 29140078370853) (lf 131951865233436) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789314) (lf 9298167925027583557696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68727060930667) (lf 108862053597252) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342701) (lf 8560181044298291658772) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2617368583) (lf 783720904101576748) (lf 1098968476817162276) (lf 2617368583)) (node (lf 1417261) (lf 8264952085320225423400) (lf 1417261) (lf 1417261)) (node (lf 134704738771155) (lf 1130538755527983112) (lf 134704738771155) (lf 134704738771155)) (node (lf 9224480056519836713138) (lf 1152999579059339272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961448981879698046982) (lf 963880284506996808) (lf 140753326932016) (lf 9961448981879698046982)) (node (lf 134702322573477) (lf 9298059827641410191404) (lf 134702322573477) (lf 134702322573477)) (node (lf 794653) (lf 1130485979774369812) (lf 794653) (lf 794653)) (node (lf 141304359002337) (lf 9002983960264349253640) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1543675913) (lf 9297915703657241051164) (lf 8781695132953935151192) (lf 1543675913)) (node (lf 12684992669) (lf 7822338320538517733428) (lf 12684992669) (lf 12684992669)) (node (lf 7986864231) (lf 1130534359360454692) (lf 7986864231) (lf 7986864231)) (node (lf 3309873) (lf 1153012773601722382) (lf 3309873) (lf 3309873))) (node (node (lf 6641602578041397330052) (lf 7895981169550786134046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852101) (lf 138551887888456) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104396091621) (lf 17181139012) (lf 139104396091621) (lf 139104396091621)) (node (lf 3416479) (lf 738672807629848598) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 819750800632234030) (lf 891803990382641190) (lf 1122313)) (node (lf 1433647) (lf 7896107275837910876200) (lf 1433647) (lf 1433647)) (node (lf 135804250415315) (lf 137998105083916) (lf 135804250415315) (lf 135804250415315)) (node (lf 1103514964915290292) (lf 6125057697579801018376) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659219) (lf 13691805772) (lf 135247849717828) (lf 10134659219)) (node (lf 100617327796375) (lf 139649520484396) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321433) (lf 1130531059751780372) (lf 15101321433) (lf 15101321433)) (node (lf 3219847) (lf 7969732107153134878732) (lf 3219847) (lf 3219847))) (node (node (lf 1946329101) (lf 98966515908636) (lf 1946329101) (lf 1946329101)) (node (lf 17114341567) (lf 7896071254737473241142) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 1044926383417786406) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162439) (lf 1044913185855504398) (lf 3162439) (lf 3162439))) (node (node (lf 127005875314855) (lf 100066161770526) (lf 127005875314855) (lf 127005875314855)) (node (lf 127556839325832) (lf 123159530176596) (lf 127556839325832) (lf 127556839325832)) (node (lf 1957999) (lf 140750777180230) (lf 1957999) (lf 1957999)) (node (lf 864780749122306076) (lf 8560181045397803286550) (lf 864780749122306076) (lf 864780749122306076)))))) (node (node (node (node (node (lf 286725) (lf 954848888547205148) (lf 1071939182068891670) (lf 286725)) (node (lf 8486285992611741450374) (lf 7896125284738862252062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 138552693194836) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 138004279394384) (lf 8523735087) (lf 8523735087))) (node (node (lf 13490004103) (lf 954858784151855150) (lf 7969885243834116915238) (lf 13490004103)) (node (lf 34637770711055) (lf 9371846801737359360040) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441649815) (lf 972862741059141644) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975260727) (lf 7969732104954111623176) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7748434236364146507923) (lf 1080980471888609364) (lf 1098997064119550020) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 8855256906177794457646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942181) (lf 140747891441684) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 76971183046668) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 7527136358968959959068) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 8265060179407863906358) (lf 17114325167) (lf 17114325167)) (node (lf 108807456308923179341512744) (lf 1130534359494672422) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457359) (lf 8781623034677966864398) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597579) (lf 900809546275553310) (lf 1153012775078117412) (lf 1597579)) (node (lf 57727649128485) (lf 139648580960286) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747471) (lf 1130481580922486792) (lf 7449747471) (lf 7449747471)) (node (lf 62129856946257) (lf 1130538760896692312) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1155085) (lf 12080144436) (lf 5369266224) (lf 1155085)) (node (lf 35737416622125) (lf 9298167911833444024360) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510288981) (lf 1130485979371716622) (lf 6510288981) (lf 6510288981)) (node (lf 1144050110474928310) (lf 1044909887320358920) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 954848892909928580) (lf 16107044931) (lf 8707836089169320017990) (lf 954848892909928580)) (node (lf 1548467) (lf 8855355985369596788782) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 1130531059885998102) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 140746884251660) (lf 3391773) (lf 3391773))) (node (node (lf 1843357) (lf 7896161312436369653788) (lf 1843357) (lf 1843357)) (node (lf 97926681115943860034904130) (lf 109964048269376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1080992018976014504) (lf 138004279394352) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3162467) (lf 81369229557780) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074084997) (lf 918826693899681832) (lf 891802891542118436) (lf 11074084997)) (node (lf 127554691580040) (lf 7527055300772736909352) (lf 127554691580040) (lf 127554691580040)) (node (lf 14430150867) (lf 972862740790706184) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541484) (lf 140754334613612) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11611119757) (lf 1008911876090257472) (lf 135247849717808) (lf 11611119757)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 2056415) (lf 1130531059349127182) (lf 2056415) (lf 2056415)) (node (lf 210015244697662) (lf 1153030365385375752) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 118209782145171) (lf 8264852999531353325596) (lf 1071984262045827152) (lf 118209782145171)) (node (lf 4362575901) (lf 8855256909476329340980) (lf 4362575901) (lf 4362575901)) (node (lf 15906709733) (lf 891802896575283236) (lf 15906709733) (lf 15906709733)) (node (lf 3260711) (lf 7305649321597894688782) (lf 3260711) (lf 3260711))) (node (node (lf 88255274414894044026257412) (lf 9372080982320913285148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 9372081002112122585152) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 138003205521476) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277173) (lf 1071938082557263892) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9597689991) (lf 918828892922937388) (lf 8781623046772594769956) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 7379517376979811090472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118761551708308) (lf 698139315498287116) (lf 118761551708308) (lf 118761551708308)) (node (lf 13724904574675183108148) (lf 666607517010395144) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11745353871) (lf 13423370312) (lf 972886377069330500) (lf 11745353871)) (node (lf 846776247694688404) (lf 9371864818334892130348) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 630813) (lf 85222083657748) (lf 630813) (lf 630813)) (node (lf 141304224686305) (lf 1153051256106614792) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 729111) (lf 8264916049926136627228) (lf 1153055659521900632) (lf 729111)) (node (lf 4362592287) (lf 9298113875234985246772) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 140754334023716) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 78070694838286) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 8855220868584682405918) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 9298113888429124780108) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057627309) (lf 1130522267014070342) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506559) (lf 1153012774138593302) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949679992627228) (lf 1153040261929697302) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 116558836432926) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 9372026971011221946454) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058031) (lf 138004682096720) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 110512261111941) (lf 11678277678) (lf 1044926379995037734) (lf 110512261111941)) (node (lf 131403384971431) (lf 112161460944936) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609976533143) (lf 1062934733606715404) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798700558169410289718) (lf 1153011673687425032) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3557007381) (lf 1135023667417153620) (lf 1099005860212703300) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 7896071250339426730030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 747682760361295894) (lf 843843) (lf 843843)) (node (lf 3227913) (lf 76971183210508) (lf 3227913) (lf 3227913))) (node (node (lf 10671546511) (lf 9298023790048298139676) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702576) (lf 9298113876334496874550) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132506789404873) (lf 1130538757541249062) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244369) (lf 1153052356020912142) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 954870333990141982) (lf 972867685371478052) (lf 1089541)) (node (lf 3288670217) (lf 7084324435803647606824) (lf 3288670217) (lf 3288670217)) (node (lf 183625824469006) (lf 738675560167014408) (lf 183625824469006) (lf 183625824469006)) (node (lf 62129856716849) (lf 1130533264412213352) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887652997285959254020) (lf 900819991971561526) (lf 130849266237488) (lf 9887652997285959254020)) (node (lf 62126769446959) (lf 138549740404776) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709622509781) (lf 1130494775464869902) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056435) (lf 891787497708224520) (lf 2056435) (lf 2056435))) (node (node (lf 954862087519248516) (lf 16912449603) (lf 1153049061244076102) (lf 954862087519248516)) (node (lf 1564851) (lf 116559910174766) (lf 1564851) (lf 1564851)) (node (lf 8929278100447367282850) (lf 1130534358420930582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 9076861010750892507148) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 9371900838335818137628) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 116561118134336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 138004682096688) (lf 15906726091) (lf 15906726091)) (node (lf 3211625) (lf 891794094777991188) (lf 3211625) (lf 3211625)))) (node (node (node (lf 738671712145571973) (lf 1008913530189774888) (lf 8781541981979301953572) (lf 738671712145571973)) (node (lf 11745468587) (lf 9371729708147047514152) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 1062934733338279944) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1130538762373087342) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479093893) (lf 12885450816) (lf 1071975465952673840) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 7527136367765052981292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728667) (lf 1130534357884059662) (lf 1728667) (lf 1728667)) (node (lf 141304358887647) (lf 1071931485487497224) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 118209782145159) (lf 6641584557038233780252) (lf 1071986461069115472) (lf 118209782145159)) (node (lf 12953559221) (lf 7527136372163099492404) (lf 12953559221) (lf 12953559221)) (node (lf 15906676901) (lf 972867689868099620) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 8707601871202370748430) (lf 3391789) (lf 3391789))) (node (node (lf 99517145063557) (lf 7379454321087469649950) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 9298077857433082495048) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016382146554406048989228) (lf 138004547862596) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309943) (lf 9002983966861419020308) (lf 3309943) (lf 3309943)))) (node (node (node (lf 10134610055) (lf 1008913530458210348) (lf 9076861023945032040484) (lf 10134610055)) (node (lf 130304812884133) (lf 7379562412976084877352) (lf 130304812884133) (lf 130304812884133)) (node (lf 65426915254343) (lf 738675560435449868) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 1153002877594271752) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9597722761) (lf 954875276826345539) (lf 1098987168514752580) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 9298113870836938735660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321375) (lf 891797948303196180) (lf 15101321375) (lf 15101321375)) (node (lf 1157564759124345024) (lf 1152999579327774732) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 729097) (lf 7084333436405832597532) (lf 1153051262549065832) (lf 729097)) (node (lf 8523341879) (lf 9371954894725486215220) (lf 8523341879) (lf 8523341879)) (node (lf 15638257831) (lf 137999849914406) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1071934784022282254) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 8855247890182446678046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 9372026965513663807564) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127393965) (lf 1130533262130511942) (lf 139104127393965) (lf 139104127393965)) (node (lf 756694358065217564) (lf 140747555078166) (lf 756694358065217564) (lf 756694358065217564))))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1153051257046138902) (lf 1335429)) (node (lf 3288670247) (lf 117658348077086) (lf 3288670247) (lf 3288670247)) (node (lf 130305886871693) (lf 138553498501216) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144046262788374758) (lf 138005219033168) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1006739467) (lf 819754099167117364) (lf 8560262118987189125158) (lf 1006739467)) (node (lf 131404458745999) (lf 8855392010868080934952) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798002144061571222) (lf 1098963530625744908) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 7969741112153366380552) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339626131) (lf 1080981571400237142) (lf 972886377069412422) (lf 99516339626131)) (node (lf 532535) (lf 9371810776238875213870) (lf 532535) (lf 532535)) (node (lf 1990885) (lf 85222218039318) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 891789697402585100) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140077751713934) (lf 9298059818845317169180) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 117659958689846) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 16844881968) (lf 132506789388457) (lf 132506789388457)) (node (lf 3539287) (lf 8707538824106122330132) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409392645) (lf 13087522846) (lf 1098968476816900132) (lf 1409392645)) (node (lf 92919941079177) (lf 7895981175048344272936) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965261) (lf 85221278351368) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 1108013062084804712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11610988683) (lf 12214362166) (lf 1044943972181000240) (lf 11610988683)) (node (lf 62126769446953) (lf 7895990184446622285868) (lf 62126769446953) (lf 62126769446953)) (node (lf 1008925627905638600) (lf 137998239301646) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304224653501) (lf 1062924286098440200) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3691241495) (lf 17047249022) (lf 1153056757825585222) (lf 3691241495)) (node (lf 1466539) (lf 123156980039726) (lf 1466539) (lf 1466539)) (node (lf 7047258181) (lf 140747891458070) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 8781316789903305113614) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 8855446047466539712540) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 9298122889031309770816) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 138005219033136) (lf 15772246187) (lf 15772246187)) (node (lf 3195245) (lf 1062930883168206868) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617319431) (lf 11274838056) (lf 1044925280483409956) (lf 2617319431)) (node (lf 15772016811) (lf 7527082322370501181480) (lf 15772016811) (lf 15772016811)) (node (lf 48933972254741) (lf 1098963530357309448) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 140754334695542) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 1135014321366990912) (lf 140753058463792) (lf 1171471)) (node (lf 7852171285) (lf 7822320301741961707564) (lf 7852171285) (lf 7852171285)) (node (lf 794709) (lf 140747891392526) (lf 794709) (lf 794709)) (node (lf 9445881521099197104318) (lf 8560262102494514708488) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 963870385950048390) (lf 7822176177757792567324) (lf 1108016358136594512) (lf 963870385950048390)) (node (lf 12685058221) (lf 7527172400960118521908) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 1062939682415673380) (lf 7986815079) (lf 7986815079)) (node (lf 3178801) (lf 1153011674090078222) (lf 3178801) (lf 3178801))) (node (node (lf 125906229502117) (lf 6420241643651337650206) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 123158724870216) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639757) (lf 138005084799044) (lf 139104127639757) (lf 139104127639757)) (node (lf 3219847) (lf 1153051256911921172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 13087637548) (lf 1044926379994775590) (lf 13355901063)) (node (lf 1062944631225090188) (lf 9371810772940340330536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1540279456911376406) (lf 85221546786828) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 1135041812513980628) (lf 7969669054559328321544) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9530605704) (lf 1008918479804039244) (lf 129749620490308) (lf 9530605704)) (node (lf 7986405415) (lf 9298167914032467279916) (lf 7986405415) (lf 7986405415)) (node (lf 1144037465621446814) (lf 972862741596012564) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162371) (lf 738667307924226060) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 7084360458003596869660) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 138550545711156) (lf 12953575607) (lf 12953575607)) (node (lf 16577781959) (lf 137999850012710) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 8560181040999756775438) (lf 3260741) (lf 3260741))) (node (node (lf 96218610196615) (lf 7379517371482252951582) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906121) (lf 117661971955796) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298240007368015970476) (lf 1130537660177088582) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 783715955829489692) (lf 1062931982679834646) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1335431) (lf 1144021518205829148) (lf 747687703466000420) (lf 1335431)) (node (lf 7046766631) (lf 9371954882630858309662) (lf 7046766631) (lf 7046766631)) (node (lf 129756131049612) (lf 139654889193596) (lf 129756131049612) (lf 129756131049612)) (node (lf 1144046262788341934) (lf 1130533263338471512) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11476787339) (lf 954862082686738484) (lf 1153049059096592422) (lf 11476787339)) (node (lf 1071961176664260750) (lf 8855401018067335692328) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 140754333827084) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365782) (lf 74771354484744) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 117108525670533) (lf 1135024766928781398) (lf 1098987168514834502) (lf 117108525670533)) (node (lf 532521) (lf 8855337970971087274030) (lf 532521) (lf 532521)) (node (lf 1990887) (lf 85222218137622) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 1153030365653811212) (lf 3244303) (lf 3244303))) (node (node (lf 1581215) (lf 8265060165114212745244) (lf 1581215) (lf 1581215)) (node (lf 1728707) (lf 9371954895824997842998) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 16844980272) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473761) (lf 738671708118220820) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 783718705078321192) (lf 90165322743844) (lf 4630683653)) (node (lf 92919873962120) (lf 6641611585233067819048) (lf 92919873962120) (lf 92919873962120)) (node (lf 62127843418185) (lf 891797947497889800) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 1130534364192292972) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112711552835723) (lf 918839882200670272) (lf 127550328799280) (lf 112711552835723)) (node (lf 11216124835161333678120) (lf 7379508371979579588652) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123159866687688) (lf 137998239399950) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153060609606975676) (lf 7969885227341442498568) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 47832447049751) (lf 7084261378811794538524) (lf 1098997064119550032) (lf 47832447049751)) (node (lf 2056363) (lf 139649654702126) (lf 2056363) (lf 2056363)) (node (lf 7315693605) (lf 90170355744804) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 1153003977508569102) (lf 3326245) (lf 3326245))) (node (node (lf 88253503491431971867082756) (lf 9298239962830412316700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963880284776317062) (lf 131954281152576) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478797) (lf 138001997414468) (lf 68726792478797) (lf 68726792478797)) (node (lf 3285391) (lf 1153030366190682132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 878297596391964716) (lf 1107975676206120996) (lf 4764852231)) (node (lf 26941055082509) (lf 8855247895680004816936) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 140747891343368) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 5534689829625983565832) (lf 2007157) (lf 2007157))) (node (node (lf 10671480971) (lf 1080973869248479299) (lf 140753461166128) (lf 10671480971)) (node (lf 134702322573461) (lf 7822338316140471222316) (lf 134702322573461) (lf 134702322573461)) (node (lf 696397) (lf 738675560972320788) (lf 696397) (lf 696397)) (node (lf 141304359002305) (lf 1153040260990173192) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 188437) (lf 6641602571436743295004) (lf 1153049062452035672) (lf 188437)) (node (lf 16980091053) (lf 112162266251316) (lf 16980091053) (lf 16980091053)) (node (lf 7449927751) (lf 1130537657895387172) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 78070694674446) (lf 3359035) (lf 3359035))) (node (node (lf 8412526040113757855906) (lf 8855211861385427648542) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 139651399532616) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823949) (lf 17181925444) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359103) (lf 1153011674626949142) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4899020807) (lf 900815593925050414) (lf 91264834371622) (lf 4899020807)) (node (lf 26941189316623) (lf 8265042157312772997160) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748119) (lf 891797947766325260) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298262528114529304756) (lf 738665108900970504) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013707411) (lf 1135019267223158860) (lf 17180524612) (lf 12013707411)) (node (lf 135801968418967) (lf 7084360467899201519662) (lf 135801968418967) (lf 135801968418967)) (node (lf 17248821471) (lf 1062934734143586324) (lf 17248821471) (lf 17248821471)) (node (lf 3293443) (lf 1153011673955860492) (lf 3293443) (lf 3293443))) (node (node (lf 1279055281468375052) (lf 7527091322972686172188) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12819292335) (lf 8265006136212335362102) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 1130531060959739942) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 1062927584633421838) (lf 3211591) (lf 3211591))) (node (node (lf 127004935774343) (lf 8855301933377975222302) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044953874296258696) (lf 9371954912317672259668) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523751535) (lf 140754334302278) (lf 8523751535) (lf 8523751535)) (node (lf 864776894858919964) (lf 1153030366324899862) (lf 864776894858919964) (lf 864776894858919964)))))) (node (node (node (node (node (lf 90119) (lf 954870333855924252) (lf 1107967979624726550) (lf 90119)) (node (lf 8486322021408760414342) (lf 8265060166213724373022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 139652204838996) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735787) (lf 129752774836304) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 110512261111943) (lf 963877534318641198) (lf 8560181054193896308774) (lf 110512261111943)) (node (lf 61026049777679) (lf 7822338313941447966760) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804250415255) (lf 1130522263121756172) (lf 135804250415255) (lf 135804250415255)) (node (lf 65428660084791) (lf 8560027915313891016712) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1220629) (lf 14228414548) (lf 140751984590916) (lf 1220629)) (node (lf 1107989974220161174) (lf 100067235512366) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 827459) (lf 140754333892628) (lf 827459) (lf 827459)) (node (lf 3547567) (lf 972854491231944716) (lf 3547567) (lf 3547567))) (node (node (lf 1288063580368977934) (lf 7822284264148849655836) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17114325151) (lf 112162400469046) (lf 17114325151) (lf 17114325151)) (node (lf 13282128667113555558440) (lf 1098969578946330662) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539279) (lf 1153040261392826382) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1335443) (lf 900827138461597726) (lf 90164517273636) (lf 1335443)) (node (lf 2751766537) (lf 9372080983420424912926) (lf 2751766537) (lf 2751766537)) (node (lf 7449665551) (lf 698139315229851656) (lf 7449665551) (lf 7449665551)) (node (lf 62129856946225) (lf 140751985139800) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 24740957888523) (lf 13087703092) (lf 118753161936944) (lf 24740957888523)) (node (lf 62125695688749) (lf 131952670539816) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973385289) (lf 738675560569667598) (lf 5973385289) (lf 5973385289)) (node (lf 9372058511608756486326) (lf 1062924286098276360) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 954862087519248530) (lf 16107724912) (lf 8781623065464292442182) (lf 954862087519248530)) (node (lf 1548459) (lf 112161863598126) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 1062934734277804054) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 8707836057283482812428) (lf 3359007) (lf 3359007))) (node (node (lf 15101075613) (lf 8855392004271011168284) (lf 15101075613) (lf 15101075613)) (node (lf 97926090784102505085681668) (lf 112163071557696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925227) (lf 129752774836272) (lf 1925227) (lf 1925227)) (node (lf 3195235) (lf 972858889278455828) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10000375941) (lf 918841537642201128) (lf 7969885242734605287460) (lf 10000375941)) (node (lf 127554691563656) (lf 7895990182247599030312) (lf 127554691563656) (lf 127554691563656)) (node (lf 16309199059) (lf 1130522262853320712) (lf 16309199059) (lf 16309199059)) (node (lf 140753663541480) (lf 1099009161364930670) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13758603405) (lf 1080969471201927232) (lf 17180524592) (lf 13758603405)) (node (lf 16308936883) (lf 9297969755648862617644) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 1062934733740933134) (lf 1826971) (lf 1826971)) (node (lf 210015244632126) (lf 972852292208951304) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 100615985488007) (lf 86871887822876) (lf 1099005860212703312) (lf 100615985488007)) (node (lf 8389140541) (lf 100067638165556) (lf 8389140541) (lf 8389140541)) (node (lf 16443580645) (lf 1130512369127571492) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 738668409583337486) (lf 3309863) (lf 3309863))) (node (node (lf 99517413531813) (lf 6346436652957855711262) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 7822338331533634011208) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 127553751547972) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162487) (lf 1107966880113098772) (lf 3162487) (lf 3162487)))) (node (node (node (lf 10134560903) (lf 918841537910636588) (lf 1153040262869221412) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 7896026211044618059816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134154714497172) (lf 1130484879725854732) (lf 134154714497172) (lf 134154714497172)) (node (lf 139104664576213) (lf 7969660047360073564168) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96217938911371) (lf 1135017070347386952) (lf 1044943972181000260) (lf 96217938911371)) (node (lf 1098981675319574692) (lf 7896161321232462676012) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1024029) (lf 137998641790996) (lf 1024029) (lf 1024029)) (node (lf 141304224686273) (lf 1153052355618258952) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 172041) (lf 8855211860285916020764) (lf 1153056759033544792) (lf 172041)) (node (lf 8523358271) (lf 9371900851529957670964) (lf 8523358271) (lf 8523358271)) (node (lf 16040927463) (lf 91269867372582) (lf 16040927463) (lf 16040927463)) (node (lf 3473729) (lf 972855590743736334) (lf 3473729) (lf 3473729))) (node (node (lf 30239724199943) (lf 9297942726354516951070) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333810761) (lf 123158993305676) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127590605) (lf 1044943975603830854) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539327) (lf 82468741185558) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1106053) (lf 1080971123422527516) (lf 1153049058022850582) (lf 1106053)) (node (lf 2751782949) (lf 9298113863140357341214) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 138552827412566) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 134150821412944) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13490266249) (lf 11677491246) (lf 1062940778772955174) (lf 13490266249)) (node (lf 131403384971407) (lf 9298077839840896450600) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116066455) (lf 1130533258238197772) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 747672308155727880) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5704491029) (lf 1144030862041055299) (lf 140753058463812) (lf 5704491029)) (node (lf 4362526773) (lf 8855301942174068244526) (lf 4362526773) (lf 4362526773)) (node (lf 106994141370981130044981282) (lf 1130494776001740822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 972854491232108556) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 7527172387765978988572) (lf 12819095703) (lf 12819095703)) (node (lf 17248559295) (lf 9371900852629469298742) (lf 17248559295) (lf 17248559295)) (node (lf 132506789404841) (lf 140748629696550) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342673) (lf 675621311187435540) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 1080971123556745246) (lf 1044925280483147812) (lf 872488965)) (node (lf 7046832169) (lf 7379472340983537303592) (lf 7046832169) (lf 7046832169)) (node (lf 183625824387086) (lf 1130493675550572552) (lf 183625824387086) (lf 183625824387086)) (node (lf 62129722695761) (lf 1071984265065775208) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887797112474035109892) (lf 900827140072210486) (lf 17180426288) (lf 9887797112474035109892)) (node (lf 35737416605737) (lf 139649252048936) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441764553) (lf 85221681004558) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056427) (lf 74772159954952) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 16913031292) (lf 9076861042636729712710) (lf 1237015)) (node (lf 1564843) (lf 8855401021365870575662) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 1130537656955863062) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 6051198666989325418510) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 8855401011470265925660) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 9298113881832055013440) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 134150821412912) (lf 15906726059) (lf 15906726059)) (node (lf 3228009) (lf 81369229721620) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1105927) (lf 1080956277062172707) (lf 9076689887159191650340) (lf 1105927)) (node (lf 11611234443) (lf 6715425583125804515368) (lf 11611234443) (lf 11611234443)) (node (lf 8929188018558074372242) (lf 1130533257969762312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 140754334629998) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835717) (lf 13087801408) (lf 140751984590896) (lf 112711552835717)) (node (lf 1482805) (lf 7896071249239915102252) (lf 1482805) (lf 1482805)) (node (lf 2056395) (lf 1130537656418992142) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 1098953083654373384) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 819742003734659206) (lf 7084306414808068325404) (lf 1099008059235991632) (lf 819742003734659206)) (node (lf 12953559213) (lf 7822284277342989189172) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 1130522264732368932) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 8781388847497343172622) (lf 3457327) (lf 3457327))) (node (node (lf 125906229469349) (lf 7527028273677414498334) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852103) (lf 116561655005256) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104396091627) (lf 130852286480452) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342711) (lf 1153040261795479572) (lf 3342711) (lf 3342711)))) (node (node (node (lf 11208351879) (lf 1080971124496269356) (lf 891803990382477350) (lf 11208351879)) (node (lf 130303739076749) (lf 7896071247040891846696) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106488855) (lf 1130493675819008012) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 675614714117668872) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171597) (lf 954875284275494988) (lf 140750776483908) (lf 1171597)) (node (lf 1098981675319459988) (lf 117659287601196) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 17114587351) (lf 1130512368053829652) (lf 17114587351) (lf 17114587351)) (node (lf 1157564759124213952) (lf 666609716033650700) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1261056275651919880) (lf 8264925057125391384604) (lf 1153052362060709992) (lf 1261056275651919880)) (node (lf 4228243487) (lf 131953475846196) (lf 4228243487) (lf 4228243487)) (node (lf 16577847527) (lf 891803996086911014) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 140747018371086) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120682653817520134) (lf 98966650126366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906183) (lf 138552156323916) (lf 128107668906183) (lf 128107668906183)) (node (lf 9298240007368016167116) (lf 1071965573368102982) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 878294296783290396) (lf 891795194289618966) (lf 878294296783290396) (lf 878294296783290396))))) (node (node (node (node (lf 1597573) (lf 1134996726765027356) (lf 1153052356557783062) (lf 1597573)) (node (lf 26940786663433) (lf 9298122870339612098590) (lf 26940786663433) (lf 26940786663433)) (node (lf 15839371466) (lf 139653010145376) (lf 15839371466) (lf 15839371466)) (node (lf 9372026984762366017710) (lf 17181139024) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9597722763) (lf 864790095440904244) (lf 8781623047872106397734) (lf 9597722763)) (node (lf 855780147877691534) (lf 116559507521576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076770979996205891734) (lf 1130537656284774412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 8560036922513145774088) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117108525670547) (lf 14362001475) (lf 1044943972181082182) (lf 117108525670547)) (node (lf 450601) (lf 7527172397661583638574) (lf 450601) (lf 450601)) (node (lf 1876163) (lf 137998776172566) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 7969885229540465754124) (lf 3293453) (lf 3293453))) (node (node (lf 1302685) (lf 9371846795140289593372) (lf 1302685) (lf 1302685)) (node (lf 581699) (lf 9371909859828724056118) (lf 581699) (lf 581699)) (node (lf 128108474212521) (lf 108862053597232) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277145) (lf 1153003977911222292) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483134469) (lf 774711497837576227) (lf 1107975676205858852) (lf 2483134469)) (node (lf 128104447402149) (lf 8855211866882985787432) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223433) (lf 137997836484616) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488510992464) (lf 1130538761970434152) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758472331) (lf 13087719478) (lf 1062958370958917680) (lf 13758472331)) (node (lf 11215908654132681343016) (lf 95669054717996) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1008925627905638600) (lf 891797947900542990) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664527037) (lf 1098953083654275080) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838725143) (lf 6198817663272125448220) (lf 1044953867785797712) (lf 5838725143)) (node (lf 1466523) (lf 9371954891426951331886) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 140754333909014) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 1153002877996924942) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 9371909865326282195008) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 17181138992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244397) (lf 140747421024276) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 1062939679261327396) (lf 4764803079)) (node (lf 15771984011) (lf 7822230227550390878248) (lf 15771984011) (lf 15771984011)) (node (lf 5704818709) (lf 1130537656016338952) (lf 5704818709) (lf 5704818709)) (node (lf 16577880243) (lf 639585918440816648) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080497675) (lf 918844280247222307) (lf 1071986461069115440) (lf 2080497675)) (node (lf 64324987297813) (lf 8265042159511796252716) (lf 64324987297813) (lf 64324987297813)) (node (lf 794701) (lf 140754333843470) (lf 794701) (lf 794701)) (node (lf 9408965512754617893054) (lf 8707836055084459556872) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 963870386419851398) (lf 7895963154052764991516) (lf 140753461166160) (lf 963870386419851398)) (node (lf 12685058205) (lf 7822320306140008218676) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 1130533259848810532) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 747675608838094862) (lf 3211569) (lf 3211569))) (node (node (lf 125905692565637) (lf 6641602572536254922782) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 131954818023496) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127639725) (lf 135250333057092) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375485) (lf 738672805482364950) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13356032135) (lf 1135001675037114412) (lf 1071947978161651750) (lf 13356032135)) (node (lf 1062952877763674252) (lf 7527172394363048755240) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1540295949653041174) (lf 137998104920076) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 1135041812513980596) (lf 8707538817509052563464) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 1080976073842098252) (lf 130849266335812) (lf 1204243)) (node (lf 7986405399) (lf 131952938975276) (lf 7986405399) (lf 7986405399)) (node (lf 1843297) (lf 1130522263658627092) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 7527082315773431414812) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 139650057355316) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 972868789379727398) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 1153030365788028942) (lf 3293509) (lf 3293509))) (node (node (lf 127005338443943) (lf 7527091324072197799966) (lf 127005338443943) (lf 127005338443943)) (node (lf 127557845983430) (lf 9298122900026426048596) (lf 127557845983430) (lf 127557845983430)) (node (lf 9298226494919463764140) (lf 1107994370387132486) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 878300893853155356) (lf 140747555242006) (lf 878300893853155356) (lf 878300893853155356))))) (node (node (node (node (lf 1597575) (lf 878294296917508126) (lf 7969741127546529169444) (lf 1597575)) (node (lf 57727112241161) (lf 131951999451166) (lf 57727112241161) (lf 57727112241161)) (node (lf 15839371404) (lf 698134917183275016) (lf 15839371404) (lf 15839371404)) (node (lf 1144045712696983726) (lf 1071975468972752984) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13624270987) (lf 963869282075697204) (lf 9076861025044543668262) (lf 13624270987)) (node (lf 1071961176664227982) (lf 117659019165736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973401685) (lf 698139315632504846) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280365750) (lf 891787497708060680) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 117110136348821) (lf 15033720928) (lf 1107994367903793222) (lf 117110136348821)) (node (lf 499755) (lf 109962840309806) (lf 499755) (lf 499755)) (node (lf 1892547) (lf 137998776270870) (lf 1892547) (lf 1892547)) (node (lf 3277079) (lf 972854491232206860) (lf 3277079) (lf 3277079))) (node (node (lf 1843359) (lf 112160655638556) (lf 1843359) (lf 1843359)) (node (lf 46734412161093) (lf 131953610063926) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855486620552901755048) (lf 118757658394672) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490145) (lf 7969732111551181389844) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 900812289282998307) (lf 972867685371641892) (lf 4630814725)) (node (lf 127554691580068) (lf 6715398561528040243240) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192781) (lf 1130512367248523272) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 1130537662727225452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10537246853) (lf 918841539252813888) (lf 129749620490288) (lf 10537246853)) (node (lf 11216124835161333661736) (lf 7527082324569524437036) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123159866671304) (lf 972862741193359374) (lf 123159866671304) (lf 123159866671304)) (node (lf 1153060609606910140) (lf 8560181037701221892104) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 84023517546408279781031942) (lf 7379409283991684235292) (lf 1108004263508508752) (lf 84023517546408279781031942)) (node (lf 2056347) (lf 7084369478396991160372) (lf 2056347) (lf 2056347)) (node (lf 7852564549) (lf 137999715532836) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 6125057700878335901710) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414894044227608610) (lf 9372026939125384740892) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035937878814244998) (lf 9372026958916594040896) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792478765) (lf 10402529348) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375473) (lf 972858889278717972) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2617434119) (lf 864785697394393132) (lf 140748494864420) (lf 2617434119)) (node (lf 59926672416805) (lf 98967321215016) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470319253) (lf 140754333794312) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329415253) (lf 666607514862911496) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222795) (lf 1080973874818842696) (lf 140753863868464) (lf 11745222795)) (node (lf 103915996881045) (lf 8265060173910305767468) (lf 103915996881045) (lf 103915996881045)) (node (lf 1024085) (lf 1130493676355878932) (lf 1024085) (lf 1024085)) (node (lf 141304358904033) (lf 8781695088973470040072) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 5972877333) (lf 7527046286976412385308) (lf 8781713147352444665944) (lf 5972877333)) (node (lf 16980091037) (lf 7896161325630509187124) (lf 16980091037) (lf 16980091037)) (node (lf 7449927719) (lf 1107975678689460260) (lf 7449927719) (lf 7449927719)) (node (lf 3473723) (lf 972855590743572494) (lf 3473723) (lf 3473723))) (node (node (lf 8412490009117514285188) (lf 94568603549726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 8265096220299510841420) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 108862053679174) (lf 132507057823917) (lf 132507057823917)) (node (lf 3383707) (lf 747680006079299606) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899020805) (lf 900827139535339566) (lf 972868784883269670) (lf 4899020805)) (node (lf 61026184060967) (lf 8855337967672552390696) (lf 61026184060967) (lf 61026184060967)) (node (lf 122610110881991) (lf 1130512367516958732) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041811574325428) (lf 738665110243147784) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14161191059) (lf 1135019269370642508) (lf 1044953867785797700) (lf 14161191059)) (node (lf 135802505322647) (lf 98967723868206) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821465) (lf 1130533258775068692) (lf 17248821465) (lf 17248821465)) (node (lf 3326211) (lf 747674509326467084) (lf 3326211) (lf 3326211))) (node (node (lf 10537312397) (lf 8264961085922410414108) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 105565330604086) (lf 12819292319) (lf 12819292319)) (node (lf 62129453998121) (lf 1062940781927301158) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293511) (lf 1071934784022380558) (lf 3293511) (lf 3293511))) (node (node (lf 100617059360903) (lf 105563719991326) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874296258696) (lf 131955623329876) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826572574767) (lf 118757658394704) (lf 69826572574767) (lf 69826572574767)) (node (lf 878307490923020316) (lf 972859988790345750) (lf 878307490923020316) (lf 878307490923020316)))))))
set_option maxRecDepth 524288 in
private def p40070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bd2986c7610f9d1e9e3ea87a70a1d4c2e0d98206a6131f4c3e3530782c6414a982c02101a54c0e116902aa5eb415497092f4a60306bc02a92638ac6498a97fc39500660eaa97ec5ab0c314bee31d85670c314be623582f102a94bde31d91dea5eb411402b83972592020438587d50ee240f41d584dd07514bce31d8618a5e34bac2ce52ada55a17ba977c30125794bb632786b30ce94bae320905ea5d309fc81552e78d96186a972c2550681495e92b8770a5c700cc95552e1a5524b7e2b5839907de0efa96ec1af0aca07ba96dc451075640f2966c1ef259a1cfa96cd05925af18fc82f52d584fa07b2969c1f30c354b461cb81af0aca07bc1d982f108d61a8a967c27b01d54b363e9870925970204964c03320794b1e0bf8047244d4b161cb856108da0eca961c4ff09794a7e94f8748a58346d43be52bf80ea4af60b08fdaa5771e643a352b98986105a95bc4ff20bd4ad62918616a56715bc35385230c3d4ac613f81eca55f17c4956c5230ce917d61ca82bd056e189c12d905720be1acc2f885f50a46102c33a8451074d4aae1ca853f08a60eaa954c16d20a506060c08678a54f1b2c82f44998d3e18442964497892e130424c52a580ee4772951c44509294a8622a83aaa50f0be4943529f8ec21ecc2c1529d8ac211cc1d9529b832249f294cc7990e1d4a5e0338090861715d403583c086130c24196830aa52b151c2d0403b835a00ea943c1af250d4a4e0d782f5043a07bc9278588a52306bc13e81ed251f036c38ec7430f921c72946c48507814a2e009800f029d4a260078150a50f156402f81ee87770e641dd42ef80e20efa175c2ef064a0baa3edc0770fb5055e24183ba82a7055c00d81528cff0c745a9467981f6048a2fcc67f0a2a19e22fac5f90a2617d2942c5570b0d4a0e180823ea503193c33b527f86fa0c0a93ec0fb02a149ee3b087b2a4f30b7409141c1835a00dc13181c0a4d7193c935527781f604a293ac11f05d149ce2d585f68d4b1aac35486ee8d431a8428e86a4a4e342fc8608623217949be0d98577041149b61bb91cea4d715bc365869ea4d31a7c34e83010925499e223865aa4cb06d4127802aa4c70bd40f75261803a14b292fc39700c60eca3e2c7bd0f8949761618340a4b706cc2b9852ca4b31874384447d820611f4227473581021cd492bc7d50e1549563d787598f921d62929c58524a307b4927c61d0f5549363e98754a4970fac1e88c3ea493093414b524785a2340a922c52d0d5a195426952438ace1672920c3470d6148fe1ca83a8a47b1f4c3bd523b89a2106291cc2f514c948de0d681c0a46b0a5c30c52338ace166a916c6ad245948c61ca853507ba0ea2917d1bf0e6d48b632884d280770b4429b803b038548ae29a83e10b0d48a633886bca44f03ec092522589e60e1c36a52238d5613bc34c86d2a4430dac09a8188a43f0dbc06c818aa3ff0d8c8ff46e38cda199c29646bf8d560dec27586e30da615bc1a986bf0b5604b290ec4eb0d561b8c90dc37b0da9486623b92178e061caa096c6a90d7a1afc327854b0a59049e09380130259000e0058003081e02ba37dc00d0df61be290ac5b10811484e03a92128fa3460c3cd47218fa21c82909c399091e15d41e15211870a1b5a907c549046e167a906c62b0aa61622905c537038148261c086d0a40f118425c520589060f028f5c5470b390026004800123d5480e1658340a4030b0c18251ff868e0e328fec7d30f5547a60b891e8a3f703ec0aa46d78d561b5a8fcc44509a547de12682709997333466584d2a3eb47cc3d647778f321dda8f9c7d50e6947c632786a2a3df15ac8f251ed81f61cf602582e302511c06380873c814705dc05151eb8a6a161c8d783aa8f2f1ef43cb51e989a60cac0c151e787320ef28f2c399077d474e0d991d2a3bb0e648ee51e3839200aa8e9c2070ada15e41fe4af589ce136c57a4727a3a61c9a8f0c5fb05391f0e382872c8f0b1f0c3c251df8b5618528eec579077d476e2bb8206a3b306cc10451d78202053a8eac0fb029d1e0e3c191d38fbe1e6a8e8c11d022e00aa8e7c24d053947361cc83c2a3970e642bc83c2a39306cc2bc8208a38f17ec8e2c5b90c71470e2228466a3831dcc8dfc7c90e2946f63ef87828f6f1f243db51bb8c9e19d28dcc359236f1aa435f51b58faa1dc23edc579040d1e4e00480010a7617341d487b70f921dca382c7050f091d363ed874c8f231e843c947038e061e428d9c7770f321cea368c6ab0da146c600480010a6a0ea42c391af8ee21f543d651ad8b5617c23dfc7bf0c7146ae2b791a30d3d46a62b78614a34f093414c51a58ad2166a2d2c45f09a5168e2d185110b49468e28e85230c291f7628885130c291efe3ee87df0f7d1f0638287c0a34306d40db8340a33f093413b517d8bfa45f28cec40509a5466e354835d0bda1b02392c7db0e4946660e3835504e1465e1cd839d09a5465616187a5849a0d541a0476b8e6618763e9873e8c37186c28d861c8e0f1c1c3b547538e0e1d4a37bc6f70f4a143a3e1c7c30fc51d3e3e1874ea32703ec01547d98fb61f628c8c763231f1f7c393518d8bfa462e1b991898d8e461e0c591858fca1cbe3d0872ea3071f7c3ee518186aa09ca8bfc50f0f561f4c3d2517d86ce1b1c8bdc38d0fba1f7c3b1517986ca06228bbc403082d45d62db833b09a5) (ReplayFast.packedGroup 6 0x4cae822800b1d060f6499082310afa0fec54053298b564c9e3658614a643002c2be8246a61f1ec4387c7990e1e0202974c07723954b668d79284a4f71c4493d8584a5af49ec38852cb8c62161295fc7490a1e1d843d4528d80ea4a3282ac45d09a5081e2b58399257d04fe1cc8075091e0f02005c00b20aa15ac10383c5073204fc03583bea57f0f141df413f9d06002c95f813e8f9f086c02a856325d104fe0058207078a47bc82a400ba08a002c9658e8300ca3d1c82a813f0f9d4a9e0b28fda8f9f40ac00592cb1d0601a480e80671fb60bcc822856500ca3d1c0279055042a4c643a487610f9e4b64953905d084e416496b85470b2a1f7482d86c30d154b5e10383c520aa4b5c2cd52d9840e0f1482a92d90b454a9e005904525963a0c0328f4720aa4c3c2ca842720b24a9c3ee530f80164b2c741904500ca3d1c10383c520aa166c96cc42725b11ed63ea87b4a5974b2c822530784720242975c18502a11c663e98718a49b098429d841325a1415e92682b88d6f00840754653835e4c3a005c00b2089082602180908017082480e856500c606bc1cb9055205608549658e8300161adc28b85190a22144c2a2903d20ae4c1c7a3827d03da1d0439f87d50fa61dc43aa92eb2642194c7ce80fb008600ac0499291030a109c8ea90590fba18641c08253052d194e81e852f0ca600f41d6532188264c8238fc18d02a11ade10492cb1d06407481582150aca018c0d78207078a41549838f4704fa07b439f87d30eaa4c9a09fc567084e416206bc0630d6d002e10492cb1d06407481582150aca018c10390551fb60bcc98c87410e8a1f543de87130e3e4ca42a2903d20ae03c47a380d72522002c1d8813e81af03cc77c80d70072098420980b0a653082480e8063205608547ed93190e7e1f4c3aa92cb1d06081c1e2905501e23d1c13e9327884e4bac9199058a5d7188482a92eb0572415c1309320a60f4b2c0788e82a5974b2c1034209840e0f1482a8209260e151c2a2903d20b6415c1e68e8304724a5c02180411f3a0bac77c82d50826107c5ae42099fb6415410383c502c23a0c11c820901214c1e82a856d040e0f142d082391d064b2e1e6903c8fbf13fc25f475d8fbe1d741904507878a0242103d055040e141c0388f4700d63a0c03a8fdb00ee4074027801f260e40ac1f7856b042e4b2c38787990e8e4b542b1815720b9141e103850720a94c9601c932181e63be296ac1af042e4b5298ac0810aca0e5c388870f0ec21e643c08747076604e496e52c98c9e1a72329c5470ca640f2283c50700ce3f6c37c806900ce0fd4041901d1fb60bcc98a52a988de4c82283ce83208a4aa4027800f257a01cc80e81671f3a159410d81af25920e5c04085070e161c3c82e87d50f32121c3b8874725b64b7491384b905e2066c0a952f18a8a16ac31d85f2a5b74bc496d53238a461862990c39704361594990931985e64b72104c04302ba3e72103c2091d064154103930d873215ac1f983be8fb706cc3ed52e9a4c61934346930d0e911f3623084be8efb018c974471582d63e7237cc16520a50ea61a78270840f08247419055208a4c6438a83f520a640f40b28fdb01e63be4078902b1e8e1be402e8039072e06cc2b6820705e20c0482e856108da4b143be877f0faa1e643b887cd25561a3482d8505084e151c1d490590b3a104c31d90568e2b024402180411f3a3be40ae8fdb01e240ac7a387150df3407410a86f88e2b15b438a852f0b414c6611c901d263240aa990c75b07654c6610593211fb603cc98c8ef88d6f4b7493182f10d6e4172990c56500c60e5c17992dd0e9203cc07887611df23d1c3c08095252204dc1d9531f8a26186298ec5690b394c6e26484c309214c6698886f98aca018c0d7839704fa02540f692910e821d240c287d50ec21be43c083b308d649f40a88f9d01ee00d40065315a03a03c48158f47042a09f45328a4324fe0df4989c335052d1c5681e80390ada0e5c2d0854520ae104c1d487730f921c54815826101620254988c0f11e8d4c3e0f682bd249b493439f5303864e0a5a97ac2f303dd4bc62309310a5d34b143ad92628d1719343455263835e498a970c3a90826415a968c5a90b994a362b5839907de4a32966c48524f94aee22484d2a40b147c290802aa0bf0e5c17c929d25ba1d6e95d877e8d6f121c0aa465388b2416a2fac3990ad20fbc9024209a0aa4bd498182088a0f015417a92cc84134b8410442918ca60d02104c5090a06411402b82090ada159c80e90592592020438787990e8e4ba40f64209a08a4b449548057261e4b240408209203a4c4c8154209a61e14bc978903d2056417402b85072592020438887610f024a747ed81b30a060ecc235870f0f321d6c38587d50ee24c3c2978d4b1a9214fc82d9319041209ec975905f0bea0adc82c825b0b561854148828d0be21adc35983410da604042798158a0bf417c3599314a633417402b85072592020438887610f024a747ed8503076611ac98781f325d64bf482c84271e8e059c7ce9317831a49f298ac38b09fe1bca968d2d120894c4e28485030e1e1e643a381ed04f609fc82c92ef8c764bf2968c0570a0e140c96480810e221c3c3b087990f021d1c1d9846b25de4074968864f26214bbe9779311a0b614fc81e52ef8c9e4bbc351530fa0ae14ec81e52f5a606)) (q (ReplayFast.packedGroup 6 0x4a44953926701e6082c2118f411e963ba479786350aae00d42c487ad236a3d0c941c40f2461499e079820b1f36483c77b9267006a4aa4941929d02a54aa6824904f0aaa16243d691b5246240ea953d29100ce479c11f92a724fa1f540cf92a908463d247a992af88da2f42954d04717aa12845e852a796a2108c7a4816b1e5d2d46823816b1f352d0e5a8831516854a8693e929d833e12f2948d29125270f441e39040a523019c8f39279a0920f7481d52698a66162a933c40f2075494e1be8304a4a340a41179048a49b02cc015522b88463cba914d1a30d3948963ee9232a447468c976521d884610847a75021a43a40bc10a9020a43b08741179018a43715cc1025215a42a411c1e3903ea42b0f6c1e7903aa41f40a431a9048a41715e41e051db8ad60f028e4d197267112662b78498a2eb15dc934505f80ca479282ec05b2521416e2ac9292a0b3156492950538a624b2a822c55924a140f62ac933ea05715bc95a501d80c64aa27edc6af22e91f56039934a8fa7014499a47cf85ea1f3a3e5c62724991f2602a92d48f7b018c82f47a9872e4a723d0c06326311e7e07e92788f3306b4905478d8d5248a235fc6bf243906fe0d681be838b06b40e241bd835a06f20e1c1ad03850e961ca83a4874f0e541d343ad872a0eb20f8c1af03e107a60d781e887670e5c1d941ed835e07b20f5c1af03d51db61f092a08e631db439847618f421e7a37fc7610dfd1c463b087108dfb1e6437e477f8f321dfa38bc7990e2d1d7e3de87ca8e271f243c646f58faa1c4a006c7d30019143e3d4850e86431d7c190400d8dea003237ec6fd00191bfe37f800c9f3b1acc2a592ae9e8f15c41dd4ef980c64b72177c39905dd352e3569266838314f40e0447d873a11f26a4c39b242900ee114803a8f8f1aac90d47b38ada483a082c1750209196e356865a84b306d412c46cf8d561b3a369c6ab0da51b5635586d4840b06cc1024409873610220c1c1710305078e0d881e283c306c40f041dd836207720efc1b103bd16de35785b68d7b1aa435e46bb8d521aea35cc6a90d710f061cc83c0859b06dc166444f873a113a0edc1b103b506560b981948d831aa4360477180e6476a09fc575027d1d261c09222891b1aac91243c380ee47221dfc05d00c63cfa06bc335065e0c12005c00b208a035c02e87b2877b0a4c30d4279888a1242005c00b205608bc329827900ce0ef496d800b242641742aa857907320f0c235903d0a6a0f142c387ad0f561f543e987710f8e0efc34682f1011e1f6a1dfc279077a15e41cc865300ce0f0c24684892426417496d83f120a605ac7ce80fb0366010c015800b207a14d41ca83c51a92352c325864d20b6134c203809b0a5a3be42a5803925c106061708180877b0ef480e800b0ca640f429a83c50ab209e4909905d267e016c98843bda03a0e64329827900ce002c1de83bf090a15c4829905926921d243d9d3451e8d1d260058559035e016c14381ed0e921d843d9922a8e7f0f849a041ef8ab206bc99e81ee84f3194c7ed92a700d209e40788f4700b2477406b42799fb605948298653078a0fc439f8061208909d613a832704f14c963118580a54f3f6c80e805f254e0f14329901d00be035c035800b0afa05747ce823f04114a9e39f92a720a54b6e2bc8653256f01ac8f252a1807a4a8239fc65301ae002c9a3830b20ba155495b90590e7e407481592538432494a95bc3f123fb01ac8cac57123c91cfe1f8806b23b90c2e1f8839909060c2a38ac5ab0bdd1be617f818f029d0eae2ab873f23fa4a1206bc0d720a61c5432983ab001640ac10c86f91fb6019c822855701ae414c1ea80fb0e7e1f4c3d5922a8df3035c37c477b86fa465206bc00b208a1dec00583ab043a4d1c82280d7250a3e7422b903c87570eac00590450ef70f2c81e43aba03a0eac7ce90450ef6414c0b28fdb01f64d343bf87990f6240ac0058557045e48ae915903c8ef740ac7ce9347001641142ab8397045e4a143d687ab0faa1f4c3b8877b076611ac95b865309724b6c992903ca69703ec9a5534f859e04a21d5d02b02d6414c9a3800b045e4adc00590450aae0e5c94287ad0f561f543e987710ef60ecc23584b908a240f401e83aaa5f31d843a452cb845e4b2a97ac21d25e91cfe0d783970e7e1dec0f792f907654d36329806900160f542ab839707664b14235905d26970c040aa5349843240aa06bd3470ca6002c2ab821d0b0e1eac3e9873f25ea3f6c03380fb01ad4d1e00585352079494610c81af241a09fc928534581e2194a976c56f25d9494e0d7827f0c56494a9a1d24f0b094d0601e922b235e4a8222bc03d072e1eb43ea877108ae0eaa99fc21d24c64cf69278586a3b706cc18091daa67710048f241578aea055a950c3950a6a4a82741c3971d054ce691684d30206113a95ad2b50d39194e329902aa66f06bc14381eca6570e541d55321835e07ba97ac1af0ab24bd2976c6cb0d394af62a592eca56305fc0914e8388de0eca329ce8302da194a51ec1af2561194e99590531d064af4995839926423a0c005823102c2059c7ed8f9d00ea03ec93e815506fe06347a3805107863d1c00585510aea15e42b88305203a416414f82c304fa18ac51e83190ca54cd62ac92d4a57b121495e533380e24732998c5350aa618ac2c2532f8a664a12996c4510971) (q (ReplayFast.packedGroup 6 0x1eb42c5417b9e9a1e2c7a28ca9194e05ec0348003078a002c96e877101e63d4c7748561209a3d24236904f0ada08149858f4305e20df417d8039011648a47a8816b1e5e16940c08fd8a4531934955868d0ebe1dd2827cf4d02f64b743b88f530f163d140058003209a3d242368f411e9608bc54f504d8ee23d4c2b080f31dd20f141fa8f4b1e86413c9414f4d8016108c7a645a580d206cc02180fb253649f40b98197053a19e4193833d04a60b9c015839b0b493d360bd904d047201a4079800307e60f14005903b1dee103c7a690291f364dd4825426b84d616bc2c4504d8016108c826520f86ea0e4a8e5c2c305c947062bb8204857b0c5415e504d82f601a400183c500163d342b991cd209240a490792510b161ebc3ac808f01e6081477b827b0572098482590510c7a2a9a80dc2cb1a953f6614683409e9f095429645a58b4a47227a6d1cb20993cfe28d85ee8f1705ec03491ca8f1316cc2c4c09904b10efe8d7858082f705ec79f800b0006406c7a285651e820f141df8f4907ea3d2c7ec8f42877f05ec79f800b00064b7480d8f45077e3d047a685891e9648747a785651e860f140798ee90072103c221878b0f1246d491e83a7093e0eca7a7cf550c7e08549884589878a3d3490e82190aca16243d58f550aca187491e932103da4b14178827b1ea61b2c9594f4d8c6a18cc3168f4b1e9a4dd47a750238ade48a280dcf41078a0fcc7a58f430ab23f6610c863525521eb48da928301e63ba20bdc00b0846002c0bd901b00d6408a7cdc53b012a00e4130871d8162470491f417b8016000c042817b25b640ec1fa9047205209f402d81af078a03cc38e81651fb11c7677b840f007202541ca871d1f3611541d3876f0e32003497580da8e3b49f407d81850e3a0552988c4a115394b6e1e2931082f70f141f980f300d64dfc96d817aa6ff01ac81790271dea15648179283236a1eb429a85810c524d1c819537d830a4dee27b81aaa6f3118c09453778fba490a9bac5670a8a18ec2ce53738a8a1672988d31126e54b6e10c92daa6e740a496d9048a6e31034918536f88aa0e9a9b6c54726394dae1c08340a6cf468c353535d8a6218bc2c0534d80ce49f29a3c57123994bd602f92f4a5d703dc97552dd811e000a927d2b50c6a493a96dd2b50c6a18749a3506982fe049a811c425239a15c4811417b884a47342b890688007002c001817b25ba01a49a68f3926ba024402192daa6bb082c11c8f4b1e8218d42c587ad236a03cc77492831e854d36005800325ba4d34034920b08464d729b2c11902094d862998586a50700e4941534d80d2482c9a652dd82f6000c9b093671e824b7479f8f39042a4a840b29364a5bb4cfc7a28f3f0aca3ce402f820b0f421d1c3bf83b308de4b729b3c00b08464d9a9b4c53f26554d9e0019361267e3f649aed05125864d724fac139026e27d29b0c17b00064d8479c8f3f1e963d0410c93411e8a08fc53d92a108de4d960cf84bd1e914d8e990875b07654d860bd800300164d0411f934d01e6108c824901b20523bdc9888559012a29ec9afc13720b94a8653d813713992f4e13e81ec82f72f4c00592a1267e05ea96dc15d1e5d2f4e96d934117a6108c0055279a4f2002a96dd2db00154d760b29046a6b718fc2cd53598ad24b229abc459178d4d56281923ea58300e42ab928325820eca9a9c46526a3132420c534d88463f629a5c7130ee54b6e90a806b23b64b6c81f83dd20c14d26159917ca68f1eac2c5c58b0a0616229a2c63514fd4136212842320994d0603591e6a67f01ac8ed533d89e6065299cc40501454b866a28d4709a52d4637e87468007002c5a880430006108c797816b25bb3d249618f54a523103c91f4003a5c22d44009806702a206140aa92dd0006476c0218041005a002c7a28ef720763e6c04a840f2052067c38e856d25220e9c3b991bf01621094130904d2096151431d859ea523114422a84b7208d1c7617892911e8a3bdc814871d20354b76033800323b6002c90a92c325b94cd62119050a5bb002c82883c720854a4680d821520511c7604a805b04fa1c720bdcf45078e3d0a001cb51008200b4009806700164b8494892dd02aa0bc4001877102f63d2c7a28ee91e86155c941904fa36a3d043d68635045e4aa20bdc42320923bdc81d904f250615548da920f24a21eb42c4400380860104016800b00063d2c7a28ee91e863cfc941876f0c3a3be410c8f408007108c8248ef720763e6c80d8095072a4a0c0d7805b0ede1dcc00691bf02f6000a98cca7d14ee10fc53f5311a092406c10c9028a5c302245a852dd80ce479a949d1af2551493e92792a8a4f34a4c93c52db87ce0f6c82052d5a55214d401e87ad236a4caa965d18f03114ad602d827d0ab207b2954c5350b094a9e2b883c0a5433d2c1ee8f42a4cf18d4316906896a3002c9338b50a53b1d6c77c5267a586019c8f38bd308463d52915c4ff20712f4e25e84ff20a12d46005926700ce479c04880f3041608e494e8b51077e108c90e8f411e923cfc2b38565254205ac91580fb24fa05540cf82f11df21d1c3bf83b309423d5431f8bd2a54318843198f4d0a8a166a5a8d1e716a14a760058b51079e108c7a44b519e8a406c8148ef700b609f404a8b5101f649f40aa818505e21c7606d871d03d1499e033809100ce4a9c950806723ce) (ReplayFast.packedGroup 6 0x150c9ad8f2c9e9b4444721c5431e9939060ed8ee326fe45ac7218e41046e4f249e89388a7b3012c2a782e303c14dfe0ed847f0ae64dfc89780770afa47348f2840127af12149e453d58a6e4d6a9e9c4791a93026c6a4530da61a02029e8c04b273d4c3694c930ca79f1d6415c53cd8aae0f64018927b8a6e49ea9e5c5b304b14f2696c9012a77f148c289867aa52714dc2a9862b26224d6a8b8c02f00a2020223fc47f277e3cb48b8929322d6154c38e91510c52169488853c7a2c2076c0b68ee2a78b00bc2a9862924f749ec040447fa52645ac0ed93c51dc511e623f847909a54f161f59150a787102c91f53c18e3a076c0408ee2a76f011c0bf92c70cf2114416792dd26554e4e0ed93bb1dc54a4e8b89293225e10848a8529383b63b8c9498053271e404a949d39322a2076c77193b727764a4a9dbc1db1dc60f7c8885293a1b245c49db915100e21c740ed8ee301021c2c38491b50c3a28f484f9293277e3cb2949d293009641b49489110a527390c7209111252241b411b9292947b157c51e53bf81de4ede9db8f8aa77b11ac8e653bb806644429d5c2d327554ee62a3859aa76f45c42129150a76b076c771808102da05848b09013251a3d4e7a9912ea767058480953b180ea47ba9d7c40b275b150c91f539b8abe00bc9cd53ab8a82070a948c54325214ea620185b6a74f0b0c18353a5a6564e8e3bc871101014e860ed81671dc54e7e0b38fd2a73b01c48f75393a7263f4a9cdc287273302049cbd25903d94e561f785a0a727076c771815b02d2404c9469160a71f076c771928d02da45829c4c07325254b660ed81611dc5488e2bc82049ea70f4c8a8471d83b63b8c11690d8875718d41e8858483b7076c38e909f075645ac1fa8f530aca488a7a9d2d91ea54d6e01b825d246d4b6696c906d25d7150c88852d9875645ac86c871d213e08540ed823b1e8a404c18482f314d13d4e1d5916b21b21c7484f82151ea6404c18482f308ae1d048f992d920da08ec53452d9a2221c7484f90d9042a076c01f9229038648dc7e982cf05a609748b98f2d08c241a27a9c3ab22d6436438e909f042a076c946912f00c603c47c58bd30e8247cc8888f4520da48a401f8fd30386010c07d82cf05a63d4a914c03d05a2070a7a2c3f5008a08ec94b445780be0bcc99043aba1b21c7484f821503b615641d5912f00d60fc496c8f450b061eac30e845700be404c7ecc48526813d1629a911088af15640f6827f24510eae888871d213e018c86c82150a6a0f2c94281ef05e6404c22b8067075603ec7e9471d83b643647ec916b045e1c741f88f45225d1c7686c8fd922d608bc38e823520da14dc888803f26b64bac897535b87964a143d691b5269f48fc26e932aa5d7444403490d91fb245ac11792d922a20f742c587ad236a4a0c975471d8e3a01a41048fd3269e0b54168917320da01142a781e0a69f01a486c8fd922d608bc048804522224d3c8364fd98e3a01a40ed90d91c8639041fa8239270615b4104906d252a3f4c110917305ae297a38ec1db1fb21c748b583f5047215b494a471d83b64444167806921b208bc9a7906d008a08d438e534f8a6a01a48fa935b271d3f66167806921b245cc7ec906d05d608842a0934f047245ac9ad9389271f4774897538980d241b486c8221269e08e48b5938907a245429c4d2850f5a47cc0e180371e5a03b49bf51f5807e0f2c0e191f525094d6e0ed83c507e244bc8889285007e413e82787aca69f076c10483f107ea44bc7a2916a9fb301a40ed90d91c8639040228235270645ac117871d8e3a44bc0488f45878a45448888ee91e5a03b42118f8a8e3b08d4022806907e215e43ed9297040a141e161837d060d076e86c8e431c82458438e906d008a4d6c035934f271245ac88891510c6a3d1484f87db03b615e410282c306fa1dec0ef854f22e6114c1178a97154e11a432182df1fb1076e7a2909f21b24e248b5935b22a218d4283934f00d61c74836804503b6078412d8511040a09ec92ac22f1ea30ae492a858a9e8b4d6c9c7938922d6141c7a88f44a72314448f2538fa6b601ac9a7871d20da4e360228090a7170d548cf5389a49e4d6a9c3c0c9083d141e9ad806b269e1c7483680450a0d4d3e38e906d22c208ec8b5934f07ce45429a7d0d926b601ac047871d20da08ec8b592d9046a427c105858b0f56187495a934ea70b01a40485383847601140349292a703159c2d0537f9f16108c8a8536f8a92077a9add151225e108c9a7c0f11f154c468f987ad0b094c363d8858a8e3b444401f854322c2436407880f31f16454479683db04ba103c04a871ca5d703cc79652db807e150c96d82d125bb1de438081c2a5b7115499552d98c5648a27a8c3c521b20fcc888916b22a208647a8529b8ace4d6a949c56d0a924946985820503c21dec0ef524f80d64c32914d19522e1488e897921b80d647ba827d1f30385413618482f314cd3d4e8b9846102513d462ac80ed1e5a169431a90d89e8b45448888f451f163d2c86c4f4d807e4cac0e18451269d3d2e2ac924e9e8b086486c4f438ab2087c0f64f398d96488a797c03d26dd3ba629a92d925053a0e149857323b11e2e149921a8b4b4a4c941417b80c23a0a001cf4d02f63ce400181651e91000e7a680031e860fd47a5800b078a03cc77492831e8246d431a822f05f7)))) (q (q (ReplayFast.packedGroup 6 0x518e0ba817710ca219c015545da8ba08341118c30a8bb34e410b8c2ca8ab515411282191a7151566a8820d1af54b3e0ba8177259e00ac6e58329067609dc0d88d55191a0974268841d28ba2192967c329067609dca2a8d7f191a05dc0b983991b9637ac01c856500c6518c6aa825d0a86083491b92cf0e65518e6bf83991bd6018c2b28dcb0072145c0bb817303be082ca318e2b047631341e680810e124b3e30e8bd303da4b3c6635463841635fc1cc8deb1b9600e41e5853528c61ddc9a754638aca1ec41d58e06a8bf15f4122545589a205d40bb81b300560e6428b841d28aa32346e58deb0072517c6aa81df041608d411b8c4d1c560f94a30c05727a3155c29a93d10101517e6e5825d10ce51762078e06a8b7015c040545589a21074a2a84d1083a097c4339457a8ae31e42068c80a8b305b464254558a2e0e64a2a826110ce515e20984111b7d51560ba817118f231f4636853b03be082c11a8237183e322401983e50c62155c2c287ad236a4cac2288167024a319242ec17502ee217442d802aa8a7097c6365451808a012c60f816718c91e361ac878ca89f18348f2544d8ba21774296544b8d5e16c42695449836a06cc14b54478286052401554398bc21114257943908c645dc3715445888a12bc232429f85c60a7aa21c253053951061cd84168bb7176c2e7852ca87f19a4337852ca87b1474288867aa87710041fc856b23991c9e39384f8a87316341da83f6a86f03340c154358992130c24a437986f20e1c3785433a1e63b241e69116a86307cc14d542f8b5a1022a16c35f0d7935266a484d284cf0d0c1528266853f153c0f1429b853e0cbc14d42678496099aa15c5e1082d50a60f98308a84f1b7ca0fc60f283d0c3e5ac830f170150961be81f32847035c14c54218a92078a3dfc4350f7d507e1c286d4a83b1134082541b86a646daa0cc3730d8d1d4e2a681de85130a243a9842ca82f1ba48db54158caa113a8f0c0d523c11d46144872f0ea1504e1938323064a07cc14c86cb060950462a7854d0d81503e1af91b68f7f0d9c2fe87bea81b13ac36b540b8b721b023c8c1ff24fd174e2ef85d30a5911de3c88476a7e30d7427586db070246dc36986d50bae4fc29efc35d27bd4ffe06093fea81309341c2829ca80f0dcc9f65405838e0b92a01c56d0b3550062ff86c6a7ff02d401553fd838e08f29fdc2c305d14fe6261841aa7ef1a040978308a7eb07e418153f38c1e0e1414c806f05394fc62b7812ca7df07fc0718296a7bf1b949ef53ed8bfa1b1a9f5c54d03c14fa60e393e527cf1acc13953e5838e0b9a9f1c44509254f86037802aa7bf178c8db53dd8bca4f6e06482768f7f1efc36353d78f8610b29b3c56f26cd461e1b991870d894f262b7869ca78315d41dd47858f0a10a29ddd22d0cf54e8630286c6a7271a24605538f84ee02842da8408a67f0cbc13952eb97ae129c5ff52d988b6134a8b5c6890d891d4e3a987868f231e443f2512f8aea4ada0eec54f03b9444620484d2a1b311842fc509f825e1a04183506d83e60a5a7e9c54903b93d3603a91e69e5b150c9ad4ee384420c823c5c5490e9701140ef471d84424d6a35bc3f3267d11fe2a393b4864300fc9d591b325550a16023812b02e2134a0edd3c921b211fc38591f3236a4e847e980fb0d6e0a14190939325b21c740ed8ee320263cb40238f4c8d6f4bac190447f850a4e4c9c74321a0da11fc3a583211ea644bc8b5878b046e427c2b2939325b21c740ed8ee322220f349e086b70e11464e0369192a73f15940f64321864243629c7d2d927810c860ed8ee30e3a4b641e2911100660c84836854320264e7c79650138e6a4d6a190d111064244bc0ed8ee3006645ac3c583c525b21c743a582372782427c38485650d6f187491e845703da4c841d9901304f60bc423586b6a5b345ac0ed8ee300a6015c809938f225d45ae0ed8ee322d6015c96c516ba2d64b66190912ea2d7076c77193bb03b63b8c8b583d90aae4f04384861d247a4b641d94e8380de3a0a98bc4610e791ade0c6806d0d6e056238fc06d0e3d4b66235874b03b63b8c9eb92d92026059c98b8fd2a7af1c743a5806f00da427c809936982723be23a7c0310e6a4f521b4c05301010c863a5807126d211fa160c55900aa3d0c99082c106d20a243a78320a78f156429b86350b094ed62b3863f0b394e7e077874aa2a313ac3694f5380e246523c5c47f03b63b8c3c59151078a46547a951518f1611fc8a8912f26d315c48e693d7278d45460ed8ee322a24e7a9b1c45926d1454623f878b0e961d7484f93c901f615940ed8ee300aa1c743a5818d0e3e47547c5c46b05e24d8a720c70f0e8d1e2e3a5806d27911d76037878a8e974f6c14281db1dc63e2c02891110066020438591b5276a4f243a58503265648fc22892c71e5a103c8a8474b850a076c7718f8b00a2444401980810e121874720909f17a64362142c1db1dc644441ef9150850714dc018855900a21c2c38491f30c3a1e640e187d31e864c84160834905060a143ae874b04cd4f6e720909f03b6086c77153d1a5ae161a991c51d26454ed60ed939f1dc54ece02481dea6ff15249215173890a47328b0c747078a1c3a720c1db1dc64ecc0ed8ee321b208b4720906d00624dfc8b58f8b00a24ed438591f3275645cc0b6816722c23f4c2309111258e) (q (ReplayFast.packedGroup 6 0x115464d863f17c13e6e0038c810c6601ec967802d28a631b429e82231f3652127edc007259e08b47ed83d319013f6e016805701021c2c8da802d1fb55216a29923718d9520e02b817702e603ac1498c712903085ca3fc565273151de20983e5247d51d66e38d6b046251d2003d457000d3e6e39b875915bf0ae413d946b01e9001e7cd84d10836001c03d864b259e00b4194833b04ee05dc0b980f515be380c6ef82311ea60f1407582931ae651d602a855927312b7e130817112be01ec3198ae10c9251c4569840109fe136c56f5471878a0fac7a98de69f37134420d800704c201ec194833b04ee0ebca2b947107a63e6aa38c3af00f6380c1ec8f9b87f62b4a003c64b259e00b47cd853d0446001c02b9013079a4ed61e98dbe800f01ec0168007078a03d47a993b4800f088c29e935b0e6e46fc1309013000e515c05853b58652098419d827709a210746dd841315c5389e0b68e269f3709849678329067609dc2688f9b276a51c4025841d15c6104ca3a547180f608f2a37d3a3247d4ed67cd826100f6192c194833b04ee4ed4a2e8d630c7e28dc319800aa76b192c194833b04ee13442a4841d04c208b451893b50826376a7cdc64b0f7632560bb817315870a4c07547bb80f603d23c9c4131f35192e3c9822d0c951ee63dc8777247d192e5618c1f04c20ca419d8277259e0cc4325829d0f7600b42688171083a30e429d87cb08261ee44af877709c20eb2561c33b0662192c559c0f105391eee0788c508f270cec325827b259e0ca413b8793005a1eec3138ab3183e011463c945318da14ec15c923723e61d5a559c62704c20ae43ab87b523e61f2c0e08c39008a35023ddc4d119223144130841d1566373a3c9c64b04f64b3c016879328a61eec29e92370e6e1d6415c86270c66382a3c9c33b0662192c14c829d259e0ca413b84d1083a012c13d802d0f262b0c313946f192a098415c87570f6a1f2ca3a4c9598f20f3464a546f8c4e0204385870d236a1d6415c82611fb731e429d9457247d2b0e13d8c911b9e09842098a31046e38bc31883e51ea11e4e561805300ae05d40b9947d0f2605447ed93c582ce33b27edc0530f2612140b38ae582da33d23c9c6270b5231a468a826108261e4a561c057078a32545728ac31bdd32561e28ac318f92b96313826105721d5c3da87cb1b762b0e2bc82ee8f77514c6368d590c4e0ae43ab87b50f963502325d3c50f76192c5618c2d06520cec13b92cf28e2189ca29817702e632541238fdb0e1a1d64a3b8ae49fb700b426884c7099a3f6c040805700a605b49708d09251a35327edc16d02c23534684928d1a820f346a24c9582ee05cc514828115cb03ac6534ac3985a082ca2e8231040a15b46a8464b8f764f14325820b28ba088c11282050ada3122325c64b06520cec13b92cf278a51c42d494530c4e14f40e087370f6e1734208875928ee05dc0b980eb1975192e3dd8329067609dc96793c528e2514c26384d1099a3f6c0168c6d183e14f411192370e661874572864b18e2015451e464b8b52189c636853d005a088c91b91f30f5a1ccc0d68015002e0ca419b946f191215b463c839528fe1bdc325852d0a8e165464a82e705a62b0aa3fc55b0aba326463e85f528b151be2a9858507ca31e2572c329067609dc0bb817328de28a23ddc329067609dc96793c528e2514c3dd8c6d15ca082c112820d191251446384ae58a7a189c2d4802d28fe48da3ddc4d1259e1074194833b04ee4f14a3886270b52514c3dd8ae50a7a0704a3fc7370f6e515c2e6547785020ae2572cd411567104c0448a308f77082c3dd8d4108262acc13f8ae51a711eee1058225041a1eec2098dc728a235aa3ddc20d0a7a082c02186270b5200b40b8895f0b9a1eec3808ae5038a04346705471a8a613446488d5928ee10746e78413146208941069470a8ef14f4648820b03821cec3bb9476a8fb059c680547b81d6332aa3bcc91005a13440b8841d1b9e104c4af923f075a51dc6288043021e3402a3bc3df1c154f169678329067609dc2688171008a012c20e93c51b9e32446288d01082609844af9477039a51e60868abea8ef28c410b823128e3360c71794518ada08129e2c4d1083a4b3c0228329067609dca38945102ee05cc13093c508262acc57280eb28d92b9655984c7066208142bb86d70c0a2b929e2c261187251dc6b582050af215b46dd8dc700ae0f642988231278a36faa3bc27f042e28a2a38c04b008a00b40e6945128e230e4a3ac16719d151ce2418306a8e309840b884130a761f2c559895f157e1ee413f8777247e0eb40898ce1184e08dc1f28cf8a8df0a040758c60a8a751bca298c8ca8df09741308d54a8db51b4140827d1b0551b626884c7099a32ac13f8ccaa8d705dc0b980eaa8b703ac65752cf86520cec13b84d1259e369c63a945b083634f413194630822366aa2dcc751b4e0ca419d827709a205d40bb81b128ca00ac20e8d9304160e64209853b0072365ca3588d9247e023c3bc8c350e22516aa35c3cb079a368c11d8c34a8cf35ac13e8cb2a8cb05d40bb9466a59f4b3c194833b04ee13440ba817728ca097c1308c6d036200ac20e8c790732145c63e81df28ae320431983c711ee2364a34c08f0b320fea9ccc17702e603ac13d9398a8cf077c0d8851700555196194833b04ee4b3c268841d28ae) (ReplayFast.packedGroup 6 0x36dc0b6858b0b563164310932718b9523e2ac8557045e05d40bb91b523e61db40b68c1f187a30c46138f2d036630b40258399005536de0b68c5086d316ac92d41599bee37ec95e8df2809b05641b4804d1b46056463a833b065236dca4881b1036609c469e8d67047e00dc29b82290ab2523c2c388390f5a02ac8da923f1b2552460268da302b236dca48849d02ea05dc015839907ee364c0268da302b236dc63a84d11b36106420788d8a92301140218d931a7a339411492daa91f05c40d887ed042634f26dbc3e71b3521162aa858682b301346d1884502b208cc61a80451b6d05660268da302b2364c1ee8d9a9c5705d40b9848502a105660268da3108a52340168c7509a205c40ac80450086364c69e8ce51b361064941840f0ef21c040e1810d12a602344c74159809a368c422802d1b3e31d461a81591c560202a46c5351b25513e0e982709c571c2c8da8d932506366a0acc17502e6015c02a80531b2e359c688848502b20c046c98d9b1b66103c2aa91b09b6f08a469e4845809a368c4af833b02ea0ca40bb8845005606c40d985190a4e09c469e8d670ab2084c6cd8c7509a2364c20c83dd0b4a18842f948459b3631d42688d930832103c47d404d98ea257c268817502ee0134422802b0732364c6cb8d9b0832103c7158db70c7610846d54db798ea364c2078db711ee367c27f843b11e938ae6c985250a8a133424e8db70c8217bc3598daf08c6114c477484583620ca419d82710a4e0134325895f0a8a21147158599240b48ec2f94e2b8a8a513a422cc75036234f40d98d6706520cec138820f09a205c441c87ed01561064422464b82ea05dc902404d809a082c4af864b0a8a38ac2ce45a78b4e1bda325c64b290a03d2a45c42126ea36aaa44c6210b39521619d833102ee05cc2b3856d16830a64075464b92be013410594851b3e0fd46c980451a7a150c0218ce506520cec1388c7502e2366c91d840f0c9606ec5a08d97078e263c087948896830ca41988337251a17d468883071b660b9417b8b40a91315142668bc716aa119c3389295290f146c2fb54859b26010c6728c75099a127422a84651b3648ec20783db01162f1aa2dc3ad0ef21c04914539b88aa2a1a1b4c16d186901360268369186a05b46cf43699b2601346cf804319ca1154266846518ea366c91d840f01122a1a026cd9318ea0cec198804d0ace15b42b58dab1ace0a646cb8369186a0fd46cd923b081e0f1c0448a7686d3018c0bb8173079a4e6ca2d404d9b2600b44af8c7506760ca40268043009630d41388d3d259e36ac6cd83df08424a446cb8779251a1c441b48d10a8af0fbca29cd970842366a967c54509a218ec2d58c9b883217ca026cd93005a257c2a28c7502e2339464d863b0b564b3c1e283ef07ea365c6cd923b186a013402b840f0be602040e981c90e1629544a991b502260e9a64dcce51b56514c0228c351b36108464d8d96a8a7257c2a2804d07ea166c715895ea89f38ac2cd52cf8a8a417e31d859a9c770bd45274e2b8c8236da4afc00712be364a67ec56d0b413376311858299374a340ad8d1092bf001c63a8da7259e257c1318c9b1a79257e00392cf12be326e022804b186a2b760b38ce492bf134420e800718ea369c209853b259e00b4194833b04ee192c61a8d3d082614ec11381c114621cec1238777247e0f141e691ef1b2d192e69e817112be00b40218ce5021a05c40e2873b0eee52141d64007a59e0ca419d827709a2001c646841d1b96326c626804528a6192c0458deb1c0e103c1e38ad28c97001c9678c9b189a192c04591948c97001c9678c9b189a01146aa8dcb191a00b466e864b15ba38ac1ee8e0695bb001c9678c9b189a01146aa8dcb191a33740168adc99bb0cec198820b041a08946bf8e2b0ada08141f9905f0539192e796873b0eee192a64dc007259e372c0168c8d1936355402582ba9937088c796873b253233747158c9b1bd6015c1e6808099bb088c796873b25320f948b880812526331c02a8e3b28d60a4c6bf4c9b84462b76796873b0eee081c325d2911c0d0aee0b38cfc800f4b3c194833b04ee192c00382bb19ba022c266804308ca134420e8c9b04c2515c2098add290e33d4a27919519d9521e0b89485821e257aa2bc4cd008611941308dc328ae2b4c2538adc99bb0aec194833b04ee4b3c325800719ba326aa3cc0950161513e26883c9083a2b4a66ecc4504c20ca419d827709a2106c620863308222b8407a8cdd1fb6100266ecad31ea60f3c61e42bb86520cec13b92cf0c96001c64d802d09a2337420d8c4101ea0aec61c4fdb8c7e317215dc261082205cc0b8895f0c6605dc29d8fdb078a48fc3b9875901d609ec27082bb15ba0e2c25981aa9fb72b4c7a983c71879337664d84d1083a33740218ce904c2515c7cd4cdd89a21074021804504c2104c7cd8cdd19e218cc5708089011628c4569820d078e33846768573289e08127cdc17112be010c0228329066e0b94a3c4c9b89a2307c022841d28a6515c57140078c964b3c01680071fb631f42b88c9b191218c429882311f3652148f991e50f5a0f142c54f9b846218c42b8802d0096319463c83e50a6232049b891b50f5a16140b48555239a32142418c989937192c0038fdb18fa15c496784d1083632043198f9b009631e4a2b8c6523ca47341f79445190a))) (q (ReplayFast.packedGroup 6 0x42c1d34b55991231247018de7162e0f4c268817502e205dc6af8d51036210641fd898f15a62364015804b03a633e40868b549c3f495c1d34d5f962e015c1e9802f02ee05cc11184210102404c717870b0a061bd4a3c8cc3273203ac1498d7a962f103c6e34207809a12d458b8c49040e371c0bb8175073206cc015802d1912380c64d8d51009635360b38cf899370f7ca538d5e962f081c4af833b0652151458b85ab0c764dd411b827124092c5e4af91ef07de2c5c64d86411c4d326e58b91ef07de516458b91ef07de326c0b68dfe99372c5c8f783ef09a210641039171009a0cec194840f02da387c116862d151608dc1388d4d04ba2b8258bc4d10832257c0268c1f1882314461c862d081e2fac3e4c64118b9081e3e48207295e3cbc6208c1f0f9215ac4af8545073213440ba84cd02ee2c5c2d5863b193606c401584191872012ca5485f3081e309c1f781c9188a11949cd4c9b92be1f2458b863b0b561514268833b065209c464d4b17a95e3cbc6188c410f92013419d83310532314413f862d1882307c26884191872103c5228b170b322c92a57cf2f186208540264f2f809a08b479754a582d235da797c04d0f92257c2a2839909a20cec0ba832902ee3cbc6388055295e10649e680810e12187451e94a5192149660409259147952be7978c8107be31e2797c7c9040e3cbaa56c16719e152ae70583df1b9d52a64af8545067605d419481770b5618ec2f9859f04e207240d8802a9e5f01343e4895f0a8a0e64268833b02ea0ca40bb84191e5e52962d5863b0be609c40d8802b03924dd2797c02f073205d40bb94a5036200ac02594a900aa02043858709236a187451e8e0b1b9e34042078f2f25be387aa54d4a502ee05d41cc81b10056012c670815b02d234349468d76a94b00bca528d731ad634e479694a7a3664a42a52c02f00aa0204385870923e6187451e8d591e5a373a6b1cd731ad634e4207825d15a51f2625a804d191231247018d7b1b8e015410b802f081e0f7c040870b0e1246d430e923f0a061f240f68d631985528e6c18d6f2933109c65554978c96166aa3ac29928d54f36017803318f14d1611e85a2a2e305b46e14e4b872606aa707d22f016136de2b68bc69abf088c796429f80960a7a67ac61d0f92330a65fc5670c292f1e11b859c896b12d456fcadf18820f7461c4adf87ca0fac6df4ac3a3e61eb42c1474f8a6a161a25ac04d293208c46db84b5190a320431a94a5295231b429b8031294e4a643d885850aa21554a4b8d5e896b0134a4c82311b6e15f4017874f15be2b0c1fd86351bfe377c6df8e170aae015c29a84ff01021c2c38491b5247a4caca48845108d612d256fc4d102ee05d43a7841912be15340d89499005e01345e382311b6e0e640158cbf0b5617cc2f7825b039233d48b8870b0e1a46d43ac94af15be18d46df8e1726c61acc7074adf95be01326b1c27b28d533d62be8dff08024d1265fc4d10e9e10640269499178e36dc2be8cbf0c6a33d46e18401081e2f2267ac04d1b6e52643a78cbf0c6a52c265fcdff1c1636fc3158e4a8e9f0134a4c82311b6e1d3c67a8d6327aa4a4c65f873b295a4a6431a91711c15358e02694990462002c31a8d631ab2154c2d28d409ac701340058db71a9a52643a78cf5046245c438591b525063502684cf5301e91d3e017823102ee05cc2ab80570e9e34225e3c04d293208c46db817702e61884a55802f178e2b0c67a855700ae4f34684c00b0842108c6ac8ca7273203ac1498d3899eb08c42be84d1098e1334970874f252601540288def1ade32dc123875c958700bc118857d09a205dc0b9841907f633d46dd8dbf0842108c6e78cb3158651d267ac02f19ea377c2ab8057294533d60d8817502e205dc20785a511b229dc4c78557005607340258b55021a33b25e3d499009a36dca55857d09a205d40b884cd02ee0e646848dff197e35340d8802b1b861064200804b081e119467a898f021e2f1a65fc2310e9e4a4c02a80511c3e35dc64a8cbe9a1301346db949929561884a568d631c5605846844d6392be0134a4c8db72956358c31094b1873205d40bb81b10056012c7258ce91c56056c68a4e4b873208c472587ad236a52bc941815b1c563472725d331255215442aa94971c95358e31094ad073200bc11885ab0c7a15c48b8870b253246d43d88d6303621534a57852d1bb64a0c95493630aaa383c3278e12a95f05d40bb81b10056012c678928319d145c60179171010201540298e2b1a1a325465154ad846209749ea874f0e6e01440298759057209ec715946b194552ae3108231190a5294a548c6d0062529c94c87b10c4208c42c554a78102014ca5354a9846252941cc817502ee06c4015804b18ca056ca53ce2b18d1529663e855700ae31e401994a3a61e4aa2a50cc6d18fa4f3602b93cca93f08bc2d25499809a08bc61c8db7188a307c0268c410c6a52642d2549d88d60542a4dc63d0ade4ca2a4cc5510aaa155c62c8c3d292f120c8e65495844a4f52a49c63d18b936de6db816d1871357e1188c991abe1d3c949805500a2392c6c58c9519a136de0268db712bd524602b83b2a91f05d40b89327809604926dbc53502ea05c41178db70b0e1cfc3d691b523e605b460f8c2700723cb499592ab185a114462a804b05c604aa6dbc22f0aa2154c2aa948f0f5a) (q (ReplayFast.packedGroup 6 0x3cb42a9862b0a6a2b0a085c8d7014e0a7c0d9804d02ea05dc676810b1902382c701862b0c960e64911802b04f60114005822514ab5254441d3cf0e6d192e0858e0b014e377c2138a548217029c14f833b0662042c022864b1105042e02680a7053e235c67684d1036610644af833b065209c4436810b0af22b4e04591e48217134420c810a931f371c1128d408217263c085840f01162b4c1e383dd1bcd042e0858dba90db05d40bb802b28c6145c29285f70be6191c21986e510d933b612d8d6319da22026b1c04528c933b642e8ced07ba322412e8d5099db06cc42e817502ee33b43fa8399005600b40218d6304ba35449338d590aa6527a6b1c17118da32246488c650a86089431a855325aa4cc422a87ad190a47cc1f881c302262542676c3af131e2d5612e84211ab1235e053829f06760cc411c856d11072acc102488199020974005485d99da31e214fc8d7053d1fd626884c7099a31f412e92e0853f0cec441829f009a257c19882971e5e1fd4a36885b10ba2204a4a873b0eee4a0ca334881998609f46bd485d9a7209f4653485b8b564bea3facf2f06620cec14b8329110609c40b8885d10b61fd4055923b1101217614f804d1e5e0cc419d829716aa0ca44418271014e13440ba81770832358c42e83c50056389ca2a917104ba35041ee8d50a2e302245144e2789a2131c2668e2723de48126b1c29f009a3cbc198833b052e2d54194888304e2029c2688175098e13340bb841910ba00ac8b894551ac60fcc902d2051add358ea2a84d1098e13348f78d63240b08349705171811602245214f2f86620cec14b8b5511060a7c053804d18fa31c46308c6d041a09f41cc817502ee389c325802b23ca023c41e4e2789a210640458089148610c45224b55853e235c7138b549c8f02240154e278676235c2688329110609c414f80a7009a389c20c8c9b081e3cbc723825d01162b4a797d46304ba391e2118ca69c4f0f1c64d4df3878e371a6afc33b066251d2676c25d1a81220e14f80a7009a257c268833b02ea0cc40bb81b1008a1064325802b10ba235c14b8b55110651b497e86210c7633b42118caa99db159413e8cb3078e330c10c85a49107220c2078c9b884632ca5aac42318c1235e07880a690bb0e64053804d18fa36ec20780f1073235bc19d8331052e32dc13e8882853f029c0ba8177053e377c1cc885d03620114015485d9ae63204053804d06760ca419882710016097410680f1052e32ec13e8a290112217214fcd73014e013414f821511ad29560788cba91af3204053804d11ae257a41dc17502ee20e441d802a91af1594031817702e603ac65d8bd30e82109c8f98e0b0b5612d430c85670c96380c02293d5001512d631e8e16853f0cec198820781e20a5a053c33b066205dc0b9829f14aa029c62082071bbe015c9e6804d190208b425a800b11ae0f346df48f585a628aa46bd0130a8636fa25ac04d096a081c46b80a70ada257c2a282370b3a190470b429f814e3104026822d053e257c2d5804d096a081c46b863b0ace18640538c411bbe015c9e6833b066223d414b947f1ae523d64af85ab009a12d410388d70c76159c30c829301e90a7e103804d096a235c4af83c50e19029e47a93cd014e013425a820711ae257c2188b41081e31f414f898e968336ec02b84210846373c65985ab0c76159c30c8293290235aa4c7c98f18f923d60538c1f081e30e2053c95f009a12d410388d709a2029c5aa8c2d08322d0497885670c7616ac0d88c3d0a8a05d40bb86190846308c1498c3111ea23dc01581c9042a2a2a47ac5ab0c2a17bc19b84cd0876317435993290db6196c47a852c96ab0ca419d81b904e2029c026895f096a081c46b92cf168330f458bc42118a129565a080f48e1b151438640a7840e029c1e983df1b751c3631d9232814f081c053870d18f9263e2108c908e1b01349e6842119220a7e211948318c1029e02684b5040e235c4af84d106760ca401780a70372326c13884191b764bc4085c4211b9d029e02684b5040e235c4af84d106760ca426384cd014e09c49708421053d029e053802f009a257c25a820711ae134420c870d131e082c11b8d6f00aa020438587090dea1874a3c8a3d0215263e0bb8175036205c41168a3112a6211c015804b03a633b40868a548a13373c2848cb28e1b015c2688419014e00bc02684b5040e235c4af822d01021084385870d0dea1d64a3c898f021708dc0d8817502ee042c97881c911f600aa4c7c95f009a12d410388d70a8a05dc0b980f5290a03ac13d9489057114263ae8d6a8217134419d84c7066213340bb8173053251ea053c98f0e121874385804d04ba096c017895f096a081c46b822d162e042c21080a7053f4b3c6ac40a788420e5c8da825b005e13440b884c7099a10649788dcf247e140c284853f1c8e108c14f8ccb1a024e646c18237014d042e8da825d04b613440b88d45083236ec9788395247e37bc284853f147a37cc6b7829f046e33b4053c953014e042a58bc04d096a081c58b88d6931f013412e825b096a081c46b898f162f015c02a8d6f1a8a08dca32804b2789263e026802f1abd235e268817502e205dc6448c491c06379c01783d3072e015c58b8b5504ba35440d8841907f6371c4c788d711b2029c015804b19f2042c3858d5f845a0202085d1b50df6) (ReplayFast.packedGroup 6 0x131c1988337099a196c35986d29c4f05846344cd599a215bc66a85ab0d9618f430b4e0783ea18626f5cdeb07b237ce1e98e029bd7379c1f58dde9b97013403d8d769b4f157c51e81ed050e32ba6bfcd7b1b064cc46b54d7780e203d24afc95f0575358e119822d1b45257e1058d631a62257c25a8d77045a05846884d7792be082c6b18d31096a0134039821b045a359a698c0491a61358e4af8d63186a08846164d63844e08b469e4d55a8ba359c69e8211186933c66788e029a63153413781de92bf257c0338c80998f0214640495f9a62082c6638d5507ea0244032806900d61c34079895f042a528a6aac0f3009a01a46aa81651a1a08546884d559b3e08546bb4d319aaa34c46d182151af53556698822f043a359a698c0691901349e076804c99e337cc6f34cc7801e01040264c8d82ea05dc292852700553206079804c9103366c4408cae989b15bc30c495f809a01940358d9b195e108c6cb42bb8576381a286c043024914260ba8177036601dc01542bb92be35546e584d1082e14346638509191a05c40bb8cf1189a0f7c0288c810e6a096c0698047057533c619d832902e205dc020827301a532064af82271aa91cd62a1803f0e6a48da4afc509191a05d40bb81b1009233c46bf8d31190200ac6e583991bd6018c2b28da712be03b46268033042e4e624afc509191a05dc0248175190206c4015839912be37aa640cc8100ea01ac6934d319ac634c46264d639c4e01ac6b14e278a12323402481b102ea05dc01583991ac7372c1e38dea9a630f7c6e54cf199e201a40398d279a4e05846264cf18a12323402481b102ea05dc0158399190337ac286895f8846331a286c50901de3232284cc81189a143466380a512be01b42844c818a1a331c0528c808a1b02942868c4d084637ac035895e8a1b035405287ba827706bc38c861d03da07a406d850d02760032676c21107d6156493d4c9181c60132640c06512bd31e6038946a98db0f4ca384c65a69648fa630c531043e161260fc581235e4a0a5aacd9b1c162b4e51e8d72958704f43448d30931f290c06c89cc91af207c440c42510db108c6f7485d80ee488a40fc4d1098e133465d8ccb084232da3fad4a1191114260b08d26896b01340078c350256308c037850906520cec3fa8277009e313460f8261096a3f6c60f8c4d04c21344620841b0c66104457044b5986230d419d833118a20a6413f8627096a082c41d47f5986a207c3fa8c510c5a31023fac509009a04ac3fa8c2290974ca4096481f8a1201340958c2300de30c40368c2906620cdc425830305e6207c6188c3506760cc4628829904fe1f24582484b9862085461a47f58ace1fd240fc5090e1a0f1440f483b84fe415c51e481f98821424026812b184601b4614806f186201c461e87bd0842316462885690feb18ec2d580e30c311426026812b184601c461e806f1862159460f8c3518920864620863507a2169461c44b5a6de5174514429f84c218c415c412b81aa03d2085c5450b3d029e1eb901c811b00fc2a187f51e590136053895f053e0234085804d1c0608e49ba404d814e0a7c0d9810b1b7e01340ba81770afa04ac25a804500560e646ef83cb045e0e640ba817102e61fbc40f884107ee142442484af02a2212c09b8d1c8a131144087948f19e112d6085804d011a04ac0538dbf12be16ac268841906760ca426682711102002c112883b1462010c0458a2f096a0e7c2f98a330a96119a095c0a7053e06cc0858dbf0a6a32044af808d0b56134420c804d067605d41948177041608d4138800b0e3a47cc3d6808900560e6428b8ddf0be60f2c2ab86212551042e053829f036601340ba8177021604ac1058239046a14241cc8e468a1314246e38d511bce103c01c825d0a8648dc1e387f5a36648fa284c4d1098e133431a864b0a124a0c2d287790aae1c04a4a92e08a1336ec6a08557292a14dc988412b82561fd4284864b87a20f746dd45098fea0a7c04685fb03ca192c6dd84230a11192e0bb8175053e06cc325802b009a04ac31a808d0216134420c895f065205c41988173081e4a0c47b87730c7a1c4c22184f71c95192e3fa804d0256257c14f80a7011a4dd43ae810b06760ca402282710c964a0c3bc8701292a329c2118d448feb0a7c05381b3011a15cc0ba817707322b4c015464b808a21744c7808b145d04ae4af829f09a2029c0d98419011a4dd43ae804d02160cec0ba832902ee371c207812b073200ac022804304e2354467c825d1f3504ae66184231bcd042e046895f021604ac9ba8c888257013414f808d02161d7463080a7036605d40bb812b008a192a095c1b318f20f74630817502ee04ac325c02b0732108c63e412b98da08940218c6518da0ca419b82e505a2022c529410b814e0a7c0d98c79009a082c11c8235191231b4044803f0a6a0f740ba817102ee00ac1cc8c7d0aae0eac3d691b523e64cac0e1803b08a20b3c0958c64811b029c14f804d02ea05c446b810b041608d4325808d18da32246488c79007e14dc1ee93310f5a46d48f9932b038600ec22882cf18ca010c095408d809a029c14f88d70216082c11a864b011a21b45aa87f490db134402680a7053e06cc20c88d702160ca419d823504e2082c325895f011221b2046c1b302ea05dc1cc8579005602348f2464b990236fc7058e030016))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c3848dab236a18742d5856725e248fc296948b04e214fc11b8daf1ace193c9318db28fa717d403d83f88e1f0f4c6cd45f58bea1f4c6c945f58bea01c41cc82c10a12359c02a828312be0aec4568d9f07de1c346d58da70e8e31b438748ad8bea01d457245f587320b04284828312be05d40bb802b18da364c3e985f51b3e22b4572c1631a212b762058c88915b367c6c981b11a7a150c02692db276e33922facd6706620cdc2fa928d07de36cc1868d1105f222b23e9c3df1b350b06007804d008e2b74007804d008e0b043e98ae5278a059c007804d008e34042138c9e95cb003c436c0ef00991f4e141886d0ada003c0268017057615142d5863b0fa6496a436c86d0582003c0268015002e0aec141854515ca003c6b78d831abe5262634c4c706621b6c36a486d8582003c0268015002e0aec141854512be1fd44368ae58b5618ec2b3852d0fa71f4c2d58015002e212e19486151096391a436c1e5005a003c6af881f00aa079404087090c3a28f44368b548feb1fd41e683df1bbd1fd69da8dba8fa717bc06785f08583059c16047bb8c823e721a4c54324510b06141800f009a011c572800f25bd0a0e03d828315be0a0c6e383df1c050a0e4af82831b46371c01983491af61f4c6f382c10aca01540408c6919ea1c22160c283069235ec02a87bb00f60aec16087f51aa11f4e14183491af601543dd8da31b8e00cc4af82bb02e205dc3e9800f00e20b0466180811aa21c2c384826f236a18740698bd308164d523e9c39905061eec0ba81770fa63544638c1b1009200aa3e9c7bb06920a0c6bd895f00aa371c01980810e1647cc8da854305824cac0e18047022233e21a4c2830f761f4c1cc83490a111f4e6f38e0301de1e662118cc28693011c6a642c19b8e150c019895f02e205dc04087350e16096c8da93c301a50a0e14182c1006636fa160c28318e2257c1608799009e01c46cd83491ae51e6616082831ae601546cd895f0ab24e641a4ccbb1c821f4a17dc05520b10b063dd8c710732142402394ad050731c43dd895f1a323244007804700920a0c160863505f632541a48799266251f23ccc00f0f624a64040805302ce33647158ae48693350467485371b9e154c2c2803b8f5a47cc01d42fb8c6a0124023839912be0aec17d8d4119d232cc29b805101021c2c94c91f30f62070c2c282d70aaa154c6e98dd70692373a17dc6350092011c4af82fb02e61de48da87110f5a0204954805100a615546518cd106024a2a17dc63512be0bec29a932b12be47cc3cc87b1253202040288ca71932327a3ccc95f0b150d262d5864f0a96496a160c7bb1a323244024804712be34f46c9948d19ca03bc657805101021c2c8da91f319324caa141c7bb1922011c0078d1918e2257c141808100aa014c6708d0d1c565292141c7bb1922012402380151a3231c4052895f25321ec46f582c100aa0a0a160d2990f621c2c8da839912be0aec6b38d6b1afe338431a85ab0ae24d8c9548d870aaa152c6c5864f0a590a0e29b895f0e1647cc0e1879906924a643d887090c3a4f1c6768f430c52092c14182c09bd7350469e8d390a6a18d42ac858499233464638839912be05d40bb85091bd6102c6f98df701021c2c38491b50c3a32449188d411ad606c43e9802b00e232ca6fbc17502ee013c02a802b036234e26f9c7bb1a3237ac63883990a12257c6f9840b12be1c2c94c91b50f62324491893c71ad537ae63883990a1234643dd895f02e205dc069825b1bd61e6439d92991be7020402a805101de32aa6f5c2bb02ee05c4069826f073214244af8d3d1a7218d402a855901021c2494c861d0f621f4c7a192a91bd5346663883990f7601ec15d802d006600c42848d189bd732cc13d8c789a331fd46a04c718f7631c40198dbb1937326c6df4c719a32257c6ef805701021c2c8da8c711b7d34664af8d190e16020402b8dcb80a203bc65b4d19a36a31c46dd8c9b81de326a64cc111038532462058d9b2462364a644c25b01a531c629a934e98db00cc6c94c6980aa003c01693988feb091469847bb809a372c3dd806f0fea31a46b78d83084235ca634c95f009a1eec03787f51b9637ac634806d1c4e0134027895f01021c2430e8f4318da09fca294c6d809a01b40b08d2a98d301340278da3191235ec717802f24b11fd63fa82bb0b5601343dd806d00de372c4af8c6d192231a46f38d7b1a461ef46268e3498d3372c3dd8c6d009a013c4af8c690e8e4a649e6808098d3257c6e587bb0fea31b464882bb0b560134036806f189a31a46b78d19250e37da634c04d0f7601b4037804f12be31a4638802f01021c2491e8c990c6a35cc68e87bd1c25326668887a91b6531b66368e0307b2377a3fac2bb0b5601343dd806d00de372c0278c990fea038c72547f58c4201343dd806f1b96007400f807b12be0aec0b8944d0a5a15342ef83fb1bd609043fa8951145e02ac53b4c998c42257c2b78c711bce31f46b78d191bbe37dc01783eb1c824a1a638c95f18d200bc6388df31af6348c3de8e3498e30f649864c69991231a46388c9907b21ef2725c04d0f7601b47258e27805e389a725c95f009a013c6e587bb00de01b415d863d1bf6392c6f98d7b262a348a725c51d057618f431085ab009a013c4af84c706620f642ab808125321ec430f85850da614cc3278e509c8f) (q (ReplayFast.packedGroup 6 0x1a40338083052e124c52192a11a22343413e8ca2807700ec141806b1901157606485ee807705644af864b078a0a0c61c83ef18920e643868509096a011c6138049185a30d42ae8c5100764cc22aec159096a0a0c1cc895f0c961c3428480c302ea01dc0d993ff05760f1461c83ef189214d40168047184e0124616855d18aa152c2d594930be51c3661c83ef189230d46208635078a30c42ac8f4b2552308c3d580710c3a1c342b88c79239a09ec24281ed00be30a2386c0711abd192e0ac84b501de056415d864b0e1a3122325cadf02b212d415d864b189203bc386cc2318821c342128c508c97056425a8c41187230d4141839912be18d43258509186203bc7a58c228c9714d4007864b0f5a4cc42c28c510aaa4a9c2418c5885070a0c0ac8c3d050b0a14620464ba3e646d429a802d008e01249958c27193230b2142c159096a108c1424283850632022fac64b1bbe0f2c6df4283850617d44af833b066205cc0348065052e1e646ef8cb70c961c3a3ccc95f05060cc4034833b00ca0a5c26384d100ce0aec2668799197632ac65183d108421ef466a8cca8f33257c2fa8283066201a419d8065052e05cc38783cb07a236fa387c083131d0a0e1418de702b23124701870f190117d666385f48e1f01943cc45f585060fea2aed36305ae4b72142c0ef18450a0e0ac82bb05060fd43e4815905060fd415d82850aba16ac2b38add02b20fd42d3c0ef09690a160ac828307ea30e46208c3d096a0f1415d895f0fa6169c1428b170c9e317497684af25790a16616803f0a860cfc26881750652131c19b84cd05ce31549d5873b0eee4cac9b18451050a309a2d3c39707ea056462c856107ea056461c82bb096a1f4c616803f0a8615b40d983c50a8a257c2d38c5d0d6617d43bc87010e6a0d2412d8c2708c21eea2fac03f0a864eb4995840b08a24ab22d3cc59185a06b41948337099a0b9c62a865b0c9a0b4c9d588a70e66169c296428385761514141940305761c342fa465381e608f22fac283057615140ac895f0676131c1988337099a0a642fa870f0fea0194033946d0106042c2b486d7060a126c32947f582b2157239ac03f0a8648da387c159009a1c3c020855c8e1f0aec1418545292d17d661a85f5009a0104a4b45f59b2e36ac032870e850705644af82bb0676131c1988337099a190431d86d5050615b42b4858f053217d402684b500ca019c24d830d0ca651b4440465382e627245268a47158628fa2fac2bb0c7605642fa4283857618ec0ac82830ca51c3e2138cae8ca717d40264283857618ec0ac82830beb03cc2aecc3d162e3102141c2bb0a8a056425a80830b4105660ac82830fe90b062138dde850701ec1418d7700990a0e07782bb07320b04284828306760cc414b8ad302b20f1414193b102b252ac32983df084a32ca0acc8ad0aba0aec141870f02b21f4c6a282c112be36ec6e5873482b31574456870f05820aec4af817102ee35bc02a85f504de36ec0698033081602043858709236a18741d3923f24c6114429f81588beb22b42ae8d6f00aa17d438782bb0506257c6a2803101021c2430e8a3d1bde16ac31d856701de2b7619d833124691cd601880810e1646d40b881770e6a2b749d648ad8e1e03bc1cc82c10a1222b402a8051195522b619883990582142419d82970bea05dc0ba8ae5005606c4646870f05060aec2b5895f25e622b2572c70f05060aec1cc82c10a1217d44af833b02e20cc40bb804f00ea01c414b8ad328da22b413780d308162d0401980810e161c248da861d074e48fc57284510a061eec0f68d8e9683058468a4ae5806648fc281853f03da361a569c56b25dd22b656988ad1b7e2d540198e4095a705c40bb8d591b9e00c439a808104b61c2c06991b5275d22b60b881770c5a22b412d80d308162b4c51e874725320204212803319652b4e69c8d6b00624e8c9d648ad907634e439a8d6a8e1f01ec0268d7712be17d42ae804d2476013c00e801f05760a0c2a2807b18fa00bc04087090c3a03d40378d6f147a37bc2d5863b0ace1c3a329c1611a3915762ae865327991c3e30a85ef0e1e14b2329c55d0066326a2aec6530aba0ebc077881f11ae109c70547d3846e34c2329c55d05760a0c2a285ab0c76194c2f780c90be1194e1418567057618ec2d5855d00ae17d4160854500f6257c19d8171066205dc3e9884b01021c2c8da861901de0a5c56980d31b6e102c45693ad0ca522b615d85450b56159c42583af11592b4e15d855d04b609bc2fa828300f62b4c329cca70846194a569c05712be0ebc15d8735115b2d046df484b803e49823e9c5670c7616ac294852b10951c3e2d583291c8e1b2c096455d809a0aec141855d0e1e01b403785670b5618ec02b895f01021c2491e861d0c32185413d939f1a1a1ea46c586cb1b1d1c3e2b385ab0c760cec198923526ea159c31d85ab1c0e01322aec95f0bea157426884c7099a1c3c66584231c151c3e21084271975157602b80810e121874026806f0aba1084569455d80ae0204384923d009a01bc2ae83b300da18746c193691a5515762ae85651b0517d615d82830a8a17d46d585670e1e417a2fac5f528a51c3e3878d9b0bea365c0778423195d1c3e14187d31b2600cc6cd82bb0bea365c38780570a8a257c268833b0652013463a8419003e00740409457081e) (ReplayFast.packedGroup 6 0x62a9dac12108c94ece2648466a75f4c5402282e498a30f1462853ad9b0e2ee29d1d20515454e7e2a38675273714742ce5399843a3a6a9c4c25301764ce29b4c5490a8e0baa9b1c4232171284609c813514214d5606a829aa69f148c28d86a2a6871114232533f8a9617c299ec1d905d54bce36592f2a65306d40d98298a64b07fc3c8806d05354c7e27786d6a62b0b943a881dea6231f740ef4e2b9c564882986c54d0be14b9635792e4a5f71b2c1a092f3851a0c12977c445095e118a976c5450b3a146c2f8526fa4de0a6a971c147028200aa96fd2cf25bb01cc14b4d1d8d5a3472967c29d052e15cc985409d813a4f2a960d1b70baa375a6cbc3571b2d374e22684d282370d5c08d8dd2a57b0d0c1c64e278ce235ea6dbc75127660b9265dc373231e460c6db475185ca153c174426586fe389a125c2c319750926125875083730b9c1a081b90492099264fc11f1af60bac1638c9ea56b0b9c2a68d668d931f9436452ad8bc21b02950c14b22e14a4e1b3838ca5230464174528789e2065293dc4f10296065293ac5750d3d1d463008750a4df15dc34f526786f61b841c95261845241d292cc4cb08c948ee2799196a46b1edc3d7523380ca01a414b5229866a0b6c1394dd78d522b4c24684f30ade375a6fbcdf71771488e99f8392a433147c29286149ca30d540e98e50a417005c0148124a40b0c5c5cc51fb8ae6185a8fac56d0b39370e340812f1b851e660348798a3c315b41234dbf86e636fca0c51dd9ac631241178c34a3130f2c75d4e4b86e6392a8b8c2c3060545ae84f822f1895427e61b82331b4941b633a82e6a0bf019c0a750578b1e14b280ecd69043630da809d2430b3a15a436b4fdb866a09c2701ce031d353e6e2b4869e9e9f113c269413d86e60db409e8dbe9e970b641a04f439d36089c8124f2fa01a058476e4ee980ce0552728c04104e1392e1268297234e03542fd91889c8f0a7414b85731c8701a49854e35848e08fc034926e9c5f00fc9db4e2ba30a5062713c14727e935361c28d4c9c270e0c3d24c958bbe3252703c0d11bc5380e74682131dc1379e0838de69bff1a6436b4df7863a2a8a6f9c345068625926f5d40b0075379e052817c9bc7071c13a4d4d8c2618446a64d9f8bca09d2133c26706861d346cf4dd7a32e04b26e9c1cd05c9373e35982e89b971acc1754dc78bc246da6e1c6c51b7f46140c44db78d8a427c0c44db3836e35426d7c60f091936ae10091a69b4f50648f0818a9b471abc12883409b3f1d941c640e982ea0b143d240e781d2039a6cdd09305e640226cbc11b286d35260688d489b2701cc1024d8f8cea0ba26c5c115023600aa6c3c3151731360e1b28adf1aff46441c64d7b86ae49d26bbc355066a0b641384d738a224c7a6b7c335064e0cec69c4b91866a0c9c17340e781ce00aa4fccb91026e27e26b5c2c70cb5359e17382e91abf012c0ef4d5989c6139c4ce4d51858a00aa6a6c3550f4a4684163852c9a8b32cc2314751a43e0dbc3a84ce98d2e33a2693c2991a4e0a726a0c403080a096269ec3850d561a5c3488d39a3423d3c1a04d2b80924dba693c06f2615347616383409a33145428886a29a2b00840aa4d0d8caa14b2680c40107ee01ac8e64cf9813a096267ac4f3070e1b5a678c11f030533b6309852c99d31a442964ce1888e118a66ac251275133461b2818a998f18449d44cc38e0e0e3265dc37f06812b0e0e38ac305c932de12885b69967132420b4caf86aa047c655c0d10305329e0e782469947077c0228400993f073c2964c9b8cbe1e9a64cc1c7048d32561aa81d51923093413946098c1218342964c898446404a3e9c3cb0fa50efe1f683be8a1315942844c618ab23182642c54323e931f61e88ee88757155c1d54c79846e4e222d2c3dd0b4931d61e892c098e30dc4a0047bb8aa61eea299c533108917d62fa8cf098db0d549f24c59844a4a4a62ac03725212f4e02d8bd286db0db48b54c51807e4eb2622c063273d30f61f192e2987300f49b14c3184324ad20abc39902ad1ea603087a8910315344404c2d86a6505a3c5c23b0f1530a603b920a984f04740c146c586e61b12611c1f324fd2d5627583810da52d0637087c6962f321c64284d295cb48640c44adf826e062256ec37d20d92b4e27983870da52b0e19a8325038e09ca4c7c299053a025c9f0495f8bda46da456c38726792206024826f03c51fd62a583688fa7155c29a928500661eb43d591b5247a4cac24f9490877f14d41df92e28f9346d48f98e428f7714c499247998aee4c2a387c5690b41169e03391fa8a1305ec3ad8456896b05d40bb8c70850b16ac2b886148507152c95641efa68607b20acc2f303dd00ee15d833b0662056414185a7184631043878285187a15ac01d8297084a4bbc628403b807605641418c4518821c3c25a82bb050a30f461c83db0732257c28487d3008e30b496d8c26850b0a0c0ac82848e1f0a0c0ac8c410b4e308c387842318791c3e01d8159050631146208c4907ce30d42d38c2312be0e64387850918623d2c61c470f988a310462483e7186a003c61c84011e964774618470d8a6a0f8482c45a782b2169c141c28300ca349a141c283190201ac01d864b8c96378c6ef83db1b75192e3258dc3079e36fa325c3c9078e37fa141c03b12be320419d84c7066213340b9806b010a))) (q (ReplayFast.packedGroup 6 0x155c2ac8d70aae31aac2c586210c3555be6b895611ad955b69068e0d0c6a162aab5c61d186236142138d70aad337a46e483cd18953196206853b18ca110aab3c565041a2f4c3b58734aa630d4ca98556584be48daab1c05b043209f40f74efb84be3beaab0c53507964a12aafc5590b0d55769a8846683df15640f7437186e2487c30286c98e5e1b22124c0d9049135363558d4ca97f0df4a5f4509841e1422aadc0670411555e0798f248e2f00dc12e94792aae1c5c281873b0e39555e5e994790e8746fc3a15547aa8e556caab9128aab70f5c1f49120aa8f3b7476983cf1d893f3e7e78edd02d639b27e7c16d02ce3f3a7a1cf430436551aaa7d54f224243bc1ed9128aab3059473c5557879a441aaa7d54f220e0f1c8a0554f875e0f3caa75555818e107aaa9c20f20f155460b29008a4bf015410b80808f97159492f47b9882600e43dc87caaa9f43f41e49120aa9b0b4c87c554b807e0712aa4ce9d07923a7aaa3c20f1d1955162648462aa8713a49f1554188c654fe2608500aa7b08b41139030aa7703cc20f420580d208129f0c01b27c1488e1a79222aa73032413a55378346049251dc5c5147554d61a69505072554ce95c8500aa631ba435e552f85664af2a96c6390f3b1f043ce552b86a61b9c6e355298ad60eea3e8c7d109f14ea62ea93a8aa4f179c33686c0a7af03649eb550baa160f941ec90a2998f09546634d5989b235629d0c3712741549619d803b0b720ca413b54df8062002a4c7d329131d04ee02c813aa7d30d549f4504d825e4132a6dd4db29bd548e2429510a9e7548406950cd873206cca794ed59d620f7476a4f59a12e3d647c2827f1ebd425e84b90cd20e5548601081249d0f08bc11682211d0d547e1918306aa3b006400780d2aa373a841089070aa330d9456f551780e649f2a8ac2c70cd6196aa89d4c10b41544603a83c0aa1f15e4296550d89522f7212bc2570b6d542e85483cd216953c6a7890c904663a8aa7dd2931d6253ec76a55099d4a3a741e58e9eaa0f0d643605505865a0c8c1734d4b858e352a07fc0ff024953f610682231d25427e0d894fca0eb41d484f550389b2135c547499589b2136c4ca43c387860912a80c013058a046498a4cf186ae33c29b2c44926c9533616394cca9ff0f94878424b82e6092a8b5c5e3278541d6116916a9d2f3a5c83a5293a52643fc1e69122a9fb06d413954fb87963af2949c3d907ca43921a3c347252553e62a685f6a9ef0d5c6c58182a9eb16e401d54f38af25132a5bd4b7217d3c8e12f825d1e4553c6116822f1da953be750821b20e153b62a3854905cd2ebe26c84d5175d53ae3448bb2a9d3464495e54e7868a0d0c4b4522986aa48a2a72c4d709aa23baa71c359287e1b02a70c2f514d1537e816907304223a8a74bc22f045a085474b4f4f858a0ce41638f4ea9bb0d5c6d982e905ce06c46c554dba9b63a541068e84a9b7088c10b901ea98306c4a6054d9a802034aa6bc0c300554d9616293648e9715343a554878a22521a525ca4b054a28eaa6ac3650719534e33982e6a9a3009c29654cf89b2136c26b89a0a99b19ac6a554cb894212a45e854c988ca0b8c2314d678cd6359a948c66b2521531e225868f0929531626c84db09aa26aaa61cba709ca262aa60c1b3047952b6196832305d9271e4e394aca8ff0e04348947ea97f33a436b536b8d560b0c9b554bd8aa61612a5dc335064e0bb283ad4bb20ea08cc74754bb8436087475254b9894a12a45e754b79e0a104c85254b580da01bc8b854b386ae05c46a8d1a11aa20d0284bc28104fa425a866c287219952c628e85110ce941b60d881b720d952be2528a0ca0db14ac28c906ca95b272c4f182a313b152ae78382632059275610c8c44939312945d649c793aa272415289c693ab0aa415789d49f4f3a8c0b38fa6a9530ba43278d8f8ea2363aa53cfe91d46056c7d354a5894212945fa54a389422eca68ac0191a295286294851f0d45527e29485170cf54b061c392c0a9330d9c1b28a1c94231b8c35e49f9942227e2a4bc62f218d524e0ae8fc89a1b465c68684d2a58305cc35591a125810b3632b82cc99570d6c6554c2786b6032c6134da786fa369aa47c28720f152361c5946da8da2daaa45c04b04e152260d792bf03d549162ba924486d70dac1b98b9c9b870df40f983731846370c182495f86ba257aa42c35d0681520e2018c4ca0af165482b54818a9a17ba6ebc3870d5605cc8d091b70bae375a32cc659089a0b32a3fc2cb060951f60f9837d234d51ee7698fc902b640223d3c6610f4d51d60d881b3047d51961cb9464a8e31664324546d86322ee265fc245197e0a6aa35c64f0d3d37fe1c08dfea8cf15ac296527b86fe49ea979c1f315ba0a6c19a92f2a8cb018c5a88c44a8c70df40f994630e5e1f9436294190d0217eca11546386e64edc0c480d5025e0a3e56e833518450276147809ca8bb07cc06b9429031a2b72a2cc1ff052d515e16483409b4f463c8c18cbb066a369aa2ac54904e9369e1b98da6a8a7010c09154378a2219daa0bc5470ced502e1bb8392a8070e7423154018092011c17253f586ce4fb2676c61119d94f962cc8246a7c3003c09253d586b24ad436053cfa44e4c529e6c359002e50fc9e5c2e900960b9a9e3c043047936de0bf8db6a78b0dcc0c453c386b219c436053b786e6) (q (ReplayFast.packedGroup 6 0x10946e843c180120f141e089d5160b12147a649d580120f141e0813f00ce079c11a820b160a18845808d790ab246544ea4b05878a339c1f091951609339e19c8333060a0f146bc8da11c4a0bd45cf862b23fa3882582c33d06660a6419c83051bb235b46ca8dd105ea18ac13f8b0496030f841f38dc093ab35e46d08e251c42371417a827f0a6a4a7c0f5445785ea09fc58343c183ce002415ec2bd07a20f746de42bd9bc20f2c6e041ed87a238020f3c23b03ce37a470280f1084633120f4c6af0d563f620f3c23b046a1abc19e83330d5603c414b8fd91c0a33142128e30801308d411d820b06660ce40f6861d001235f46d281e71a4a0af46f481e906160fc471b8305241a548a15ec0090476082c0f6861d046a35f46d2923d0d56018c2b28c451df21f2c51e8bd304f60bc4673846b256638c20f4c0090476082c0f6861d046a35f46d281e71a4a1ab435582bd198a09f402d8bd303d2498c2a882f1258a38da15ec23b046a00246d28399041607b430e8d7d0d5e0cf4267833f098a0ccc0d882bd053238c42af827f03d60f0417a92451c6d0f067188dc91c363694265854d0a9e38b4719846308a6189c3218b2a83cf1abc355805f08ae0bcc51e855103d24f24718400983da48f430e823504160ccc19c800913aa1eb48da81e706060f042ac8c311602115c35684c50d56132c6528d2100ca49a469993211a36124c03186a7147a15bc69653218d5e133c19f84c503620e64922854d0a9e345c6948d2f0a72347a934cd21098a132c34082f50efa12540f58d1b04fe4d1c6964b01986215645808ca524d234cc17a8ef903d6346c13f83f11ea634b2934c6ab0616346c0318c450f9628f413d846b256634b2580c55908ad0f0611a83390666079c18181ed247a1ab43558d0f078255cc6b880610f520ecc6c6846b0d4e15bc38ccd85084235d21e0c1e7046a343c19c83330606082c0f6800926120cf41e085750ae2363414c8d8505ee1c641f88b01050255b21e0d32100d60e6435786ad036214b42a78d8924d2363417b864d0d1a11ac23883c107e235e2990c5551b1a49a6185871982ca35e20f3c20b046a07b400489d50f5a46d40f385510ab255c4ab941e7841608d40f680090c3a1ab435581e70e3230c499082f119ce49a42ba92c5891e1a9a934d23d0416187451e932105e230c426786ad098a1aac26592690d4e15bc0788ccaa4d311ac1d980f11971339e10581ed0c3a498c0788cd28e33079c105823503da002491e833306721c646b883b308d649a4103830519cd081e357833d06661aac2b782070c3d49a6ab5956c99cf08d42d38ce31ae2082c0f6800913aa1eb48da923d1b1a4b146bc8153011e35b429a803d265611440cf84b68e3308d40f3820b03da00244ea87ad236a1c640228333067206c493483052ae255d46718d6d0e7e339c6bc55758ae236141cc80670b4e4754a23818501260374656828101b555c619c8333046a49a41828399008a1abc35684cb036214b46b6854f039e362461c8ce30b4e03ec2429378a4d30e6435784cf067e13140d8830b248a35e42a6854f1ada35d46c085391b11079e0f39269011e04fa934c20b046a07b4004861d2ae203c49345571846a35c402e956d81e232b20f3c20b046a07b4004861d03ce03c49348d7100ba32b2934cc3100c632e22c3cd7500c637820f3c0f103cd0af60478f5283cf161c105823503da00244ea87af0eb2187419e8333052e079c15e8c3105ea334a15ecd75041618d415e41e783ce1abc3558cad050236147ecc5710c3d161e047823506720ccc1828b80801318746b4855925ea344c2c387ad236a49a46da82f524c63be46cc800919cf0fc47ec40099b42365400080450e7e00249558ce708a236c41719276a4d318742c387ad236a4bd4689923d0d5e133c19f84c5036249a46d0956d1b320e64922854d0a9e36546ce8da90a7236c2ab6c6ab188a3be43e5827b05e211ac9598dad084e03c465852698c3a1aac18584871b32311477c827b05e24acc3decdad084236720f6c2350476082c3d581ed1b4a35a42c3c5590b0e14d46ca41ed8f561dbc11a823b04160ccc19c89d51afa49a46f4806303da1a043de9263060a34943a3877f0f9611ac0a9818d277b33142118e0483db08ec11a820b0f5627546be876f24d237a42b280631c6e4ef40f687470efe1f2c235956f0ade55b2ab7ce3108423812ab6c6ad0d561a72a44c5110d394ef611d8e37046a35f435786ab04f609fc718856f0c3d14e629c8453081a0e92934c23b0d5e133c19f84c503620e646e492691c6e4914185852f0a9a153c70d8e2d1c66114c1d2840d1c0949a611d82351b920e541cc8d7d04161abc35683330d560ce40d886810ac60bd4182920d0a5a14bc2a6854f1c5a38cc32692691c624ef49e4c27b0c3d4ef66be82f50ac601ac10581eb0e8a1d7c9de868ca4d309fc2d49488a41b35f417a833d066615c414c8e3104fe2c041da83f11606386c238816b1a4a169c67d49d593aa1d3e1cc86af0d5a06c4934852d0aa215c43a7920d1ba149a62a6854f20b615646c08d890c6249a282dd05326c238fa4ead56d2ae655c413d956f13aa36f495486351bc1275635686ab00c627543a3877f0f9611acaba957720b64f246ec55778c6a3702abac0630d5614d495483ab207a18848118e14aae7) (ReplayFast.packedGroup 6 0x37a46cc86350396002435786a907f61724205840f0bee09bc63f45c98a6a00cc91f87730e26110c27b816d02ce37943e68cee8a07029c11b86a70362014c2a78abf1bd2366431a80090d5e133c35685b9082e0fec6de840d11b22f2492d864280a7072c05382370012082c0d885030b9236d455f852f22e6014c31785850f5a46d45e881611a2d014e6e48d2500661034029946ea2e701dc2bc91730af201dc99d5277899603ec8b993789b6b17242dc850303961a9c0538237041637a46cc905b0f5a46d46de8bd180664dc22e4c5c90a06072c1058bd10a9a07440e78dcd1b5238fc82d87ad236a343c61c816108a233fc93b8d2897a3172428181cb0d4e029c10586af0d5206c455f8d991bea36f431a9361006616943d68c7f236a48c42058bd11bd92afe35786ad0732543a2e4c6a7014e08dc35786ad036237a471683990af22afa281c1cb0d4e029c11b86af0d5a06c42a885030b9237a47168399157f153429645c98416029c11b86a70396154400481b10a062afc2e486af0d5a15542a98c3d0a9a14b41cc83fb1be2237c31e8dfc987b076c71f858b0f5a46d461e81611c3a3f646944abf8d4e1abc267833f098a06c455f86350aaa36646da8da9073215349224abf8d4e029c11b86ad1b4a37a4716862d073215341b48e308a07140c319862f1b49140e10585030b9337246de85551bb2058468b848f0601140e2a885030066103491f91b50f5a162c6f4807702da058470d91731a49072e35380a7046e002410586af099e1ab40d88c4b186e30fc1cc85790a5a30ec297854d0a9e072c0e78c4f18ae18c42c587ad0f6a46d46218417081a0e9455f85c90cc62d7255fc6a917de198c2df8abe8d4f00243538c43014e0024353842118a615cc35786ab0846187c1498c248d4f029c11b86a72ade1abc35585730c3e0a4c9de47a99a3e1ea470a46a787b2082c353803328c13f662438fd8a4eb55848f6d1af1a1d1a9e93a8dd502da059c0b08dc519d6345c23091ec86031ab4355857706021a9a93ac3d90aae029c105927526c21eac91e949108d61abc355816702c233ac68b87d500e603ec93e81550e3e51740fd8cb50c3e109c6e8527584160f6402b8033261e4cba7ecc6ad0d5615dc34e4f8b8d5a1aac93a4e4198860f9c623448389061a72687c53507ca4bfa5e8c26f0bed22be2c292d724bd224e357833d06661aac14b8cc50c3e108c2b88de88eb71abc19e83330d5615c47a982970c3d115e313883a814f0024053824483431ab4355869d0d3e11ac17888ae814f115c053832b098a0ccc19c84cb03621524a33875b0b1e15a42c88567060a224c0d084911e9a0e4c45bcb81062a2e920d0c1a10d562e045ee8bd10d1239520d0c6a90d561bac37681a102a5224e19c8333060a06c42a494671126343c6fc489387ae0f4c70c887f9e9a38023adc1b10a92519c22b80a700121abc356852d0eb636f4019887f11170f7c6f0487f84161ab4355887f0d3a121c990487f9ae201546fc8e4126011d6e3ad83cd116e222c19c8333060a3f6443f859911c921fe355887f126a131426586891126246243fc339066621fa449c4911e9a3642445c33d06661aac6da8d8d11ca166449382991c9a09fc44985fd111522de3ad83cd04161ab4355869d0d3e11ac24382f128be22be94e87ca8eb7082c35686ab1ada15944578dd90d3a1a7c235848705e22c0477c875b292122be6b6833306721a0417a887f860a22da22bd2c5014e00240d88c4b0a92115c43f8c3a88af30cc61b833d06660ce42b48567060a316c14c845718a521fea338c3f18661abc35686ab0a5a21fc62d88af160234b6243869c915f1594031820b0d5a1aac34e8f8b0d3d21fe61b8c330d5e0ccc35583390d020bd41829477115e21fc2cc8d2ca8ef30fc1e38c42a8cf1abc356839928cd517e0b68d78a64305b46f2529fa53e4c0297ac56b04892c8659085fd1639249e355921890ff0cf419986ab0bf609fc14c889310fe17f42cc8926a58b0024a2f52b3805e14c4a3b5269882648fa906c1611a5134b630a8c529a2705846924cdd89061a9a5cbc3e51b7922c62988cdc814f0ce4199830300121314265824513aa22c42c785670ad6126c5cb8c5b1b1a34cc6fc80a71c4a3d3472a4b9786660ce41818b971a1f0cf419982991b3235c422b8df0972f0cf419982990d56344c6878d8505ee11cc5838b970bfe2e4a689c2f5241a34b4583827f1a25483617a84731729339e6ee83cd18bd22c60d8833906660c0c00482450a92275435786ad0a5a0914458839906720ccc181920d19ce49a47ec8c5b1bf20f346ec5269986635c41e68d6ca41b0ce419983030b323d346c88e551fb30bd445b4f4d8d521aac27f86ea91630ce4199830304161314265839909363d346878d711af2363423682f711613d361cc8b011e9a34cc690877d1a353d3617988b699cf1314265839909360ce419983030d5622bc46d88eb16a31a246c682f31a652c065808c471bca0f346e24b01960230ec1eb8dbc96030f241f18c3e93ab1ab43558f9a87832c046e283dd1c01079e24986a080bf118433a400983ce002415e83c103ce002411a806b07320114357833d099e0ccc35581b101e603c414b80a3005603dc02f8fd913a9017e1ca83dd1a3e35d46418cbd00be4bd40d78039012a2d424eacdc1196a)))) (q (q (ReplayFast.packedGroup 6 0x38142068a77108e48fc1fd8773008a1edc0ef825b25a238c492d827701da224a0acc0b30d06014c35786ad0d520564704854d0bde18841d18e050aae1c4e96a845108b214fe33a8e1082b305645cb853e8cbf38746988b168a7f02cc083815924b20ebc02980090a7e15f41fb8a7908aa1164711453f8166041c0ac92590d060ebc029800913ea34bc22c8a7910920fe41fb8c6310990566059868300a600240ac865f0e2627d4697853f08b229e44248c631c5a21346874c6380121abc35686a9036234c42a68c8b0a5a16342f749f5820e002419580a5081e060c543810f12a51c4e05981590cbe014c63e95610e2634ba32fc6ad0d52153c33a41598d060024546800900a610cc54084b3154502ce341800918c602cc2078a8c8167318c0048cd327b2132c05984630d0634a40ac43a18aae18bc954415980124f6469783a113ea114432f815909662a342198aa28cbf197c62792751c59197e02980091a62308432f8c8a9a5f002471f8d31192d27d629a853f1c650e86228800927b20ebc69789f50742343c698853f1c7d27d62a480530012131419986ab0672132c1fa8f45150a0824387849b00ca0c1c53d819514ca27d43448d329a1f014c00483a11a62343c6274d2f801234a62068a8c98c7002466993d90166114434180531c2214fc6ce8c631886343e02b80332749197e8f6932e8167334c34180530166343c62180570066197c6418d2927a23812694c0091a5238242098a8c9a53152443fc6af0d520e8c2f7465f80124f64708853f0d060ebc02981b11a6238246ce865f0a922a041fc849d0d5e1ab470c887f107f163442b852c8cbf0ebc1cb86a91c0a0fec2ab863114f220fc5418a770b0a197c2de917e9a1f02cc6698d9d0d06318e631800927b2012c029833d0656343c702936f01e609da687ce091c2214fc2ab905b0f5a46d466e80f31905337601c926898c71abc354854d0bde318c706863d1c31318e21380f119790e8e3208e188167334c3418cdd081a103c1d180b2909b152402980090d5e1ab40d88e3f109a14b42b384211c792136420884907ea114c70e43a3809600249b785490d5e1ab40d883a11a62108471e85670a5a00a406281248743152435786a9191e17bc31d8421192502ce207840d0012014c0598a7907420e8c0ac884d19165184610484d801234c46278161258e34a20acc00900a6556c0798c8b02b231aa059c40d081e00249ec804b075e014c1fd8d0f0166489c0798c97191631ac29f815980c20564210884d18e61d74649484d8846318a059c00927b2012c05981a508662132687c04b001207842a68cff81e6323a059c33d099e0214a6e80b301e2028a669ccf319a6337634180091519334e004840d081e326e67f8d3118cd316e62782311b51180e30185fd109e326c54a4c2b8c3a1abc35686ab10822a1429685770ade35b46e8860518892e5e2a78b968cc72a0c53c866314a5299e34083af098a0ccc19c84cb1a4a126c183847305ee299a612c305043648e2281c4cb08c613141d784911c7e373470e850303b52f6610d9300972f002435686a927b2496433a488b9b22085c6dc47cd8c0218145ec475b84fe290a281c45308da2fd2029c50300a61d6c1e983cd1b811d6e62183c71875014e2818053187e222c6de468380121a0c69884cf082d1a0e26784188b0f492c62183d91bc1140e281806500a6007c35786ad03620af42c38de1197237a42a4852d0ace10946f845878a06014c15e806700d2019400f80090d5e1ab40d886830f16152412d852d0f9a188428882bd06660cf414b84c5078a0ce426583030b0e0f1c6e48d171b2a1c3c2b3849b0eb51f36199833d052e1aac30d87cd197a2c262108ccc8f9b1aac30d8427084638323adc7cd195a1d6c66947cd8f9a36346c2847305ee0a0458147cd884e39343adc21508e64132353cde90d0737241e38e048a070f1428145879c0a36746ba85870ace085441d8e0c8b9306bca3240a7814e17246f283c71c0117261ed83c91bc1029e6de8dc1079e3712029c3c500a6029c00481d080a7014c0e58dc900a60fac6e0450f957e35a21dcc5a90c461732053cc3b00a70e64357833d099e1ab419f84c506661aac19c81b1072a029c29a83e500a62afc922852d0aa215c4287804f00ea01c403583b918560c341508c251866316c62982f9050e06bc5818b0903e2180c34192be8a1f029c1f283c507ba310c281c0092719014e05383e107ca0f142a7854d0a2214d41ca833306720bbc9c8804f00ea01dc0358c2b1866311c6278c57184a15643ad8c530b520a1c2818c5b0606014a281c1af0c9a0be428792f903e1029e00481cb014e312c1e281d180d64e320e5c1b10a92519a053c3df1c09014e35686ab0aea3372004c0a700a60f1495280530d4e029c11b8009187e2e5c6f440538d4e072c0298de08397014c6ce81b1014e2afc0e781d10a9e153403b85790a06014c0e5823704161abc35587cd1a5e17246874d2f8416029c11b81cb00a606c455f854d0a9e140c2bc807703a2073c3e68d129a1f483468781611a5d343e2c587ad236a343c61c92b302c2114466d906918d51f367028e111c1249dc3188cf30b161c4e8d78c388b931884318862b0c2a38f2281cdc100a71a9c05381b100a6153c55f8dbd0362029c029854f157e1a9c2818ded046e) (q (ReplayFast.packedGroup 6 0x72c70285bb0742096c02980090b161eb43d58d9d000a15646ba885d04f63d42002ce111b8246d461c8cf31c0a14d41ca86a90996120c0ac8e0108c64aac2298005074a2a6452b85bd0f4d120e7028e111b8214d41ca86a91c2a193424187db1aea06bc81e82f50dee46c42de8a6a89070ccc19c8305060e01dc93b43a38c6236721d0c0b31bc2072c70283991b82014c00486af099e1ab419f84c50362153c9ec8abf248a14b467985510ae238343118e151aea14d41998339060a087417a929f14ca1cfc62183f11c0107766e080b31bc2072c70285350d06014c004832b0d520ce40d885551906198c704841319ba46d43d683a11c22153c9ec83a303ba2afc5478a31275e35d42e18c6118850e866e0853519ba46d43d68413072a19743dd8e0d0ae216fc2dd8483074116fe3548a8f179a16fc11983f11885198e35786a929f116fe32e8dc10d52132c700846308a62f922aac0b31bc2072c70280090092077c2a78e110a2234c47048dc10a6a0e5434180530d5216ec1d08aad09071ab43558555090638522aac5330c9a15543d585bf146220dc2de86f68b7f16fc2e388430ded0e867088dc10d52132c700846308a62a1c51985c71531056635686ab090502ce0ac80b3074238142ddc22f1b390e8e2a7800903be01141198c4287430564341854910fe15240ac80b30d5e1ab40d883a10a5a15b46ba82151b390e86004801726de05641d080b3067a0cac13b8d9d0012007c19e8333045a08546218d7501da0a74a2843a182b20e8431f8e1887431abc2b386ab0c290566059868300121abc35686ab03620e8c0ac85490ace14b400b936f0742185419e832b0c7e09dc2118cd70eba222c0768c5e87431abc354863b0bdd05660ac80090b76103420783a11c5a34c464543a1874605642dd840d081e198c00483a11a6218f464e43a182b216ec20683a08cc71a0c15f8e2d0d0e1ea22ddc3a302b202cc34183af00a6002433182bf0f9638b43d48da50c662f241fd80ed0b76322a3e5c6830cc60afc1d180b3075e014c004833d06561aac3d48687014a09dc3e5804526211f2e62d83fb0c5e2f223d4c6af067a0ccc35586150c3615cc14b46638cc60e8c05980090f5236946458423198a1d746be821701da312a3d4c3a30cc602cc3438423045e32c2343c0b300121d7434387a91ad208c40768c328f5302cc10f821901da30da343cc77043231ca331c3a30166198c34347138ae6187a343c42300123694658875d0d0b08746b4466382b218841d180b300a600242ddc4230b7633143ae82151af916ee2ab8535183d14fe6628cb1043232b21d1c0b3084214fc1d18e3d1b5a16ec1178e308b77190472743a3884202cc1d18c53045a36b21d1c5b90a7e1084321833d06561e2c21183a3199914fe21081590d060afc71e840d1b5a18cc5f543a381da09da1d0c0b3045e36a215fc6af0d5252020acc6830d5e1aa40ac8dc90a920afc6e685ef0c82377215fcdc107420afc2dc81591b92152400486af067a1ab419581b10ace14b400b81df04ee00243ae8d6d0166365410b80ed18750afe3438dc082b302cc1178d94816702cc6e0815918f6108c0778cb482b302cc6ca80a502b20024059853f19d64f640258053057e096c13087531b99056605986830d5e1aa42a481591b9a0e8c2f742bf9baa370419e832b1b92155c31a93610f5e1d6415f838b1bba198c53f85bb145e18f413b4663875e0fdc27f86a48a7f02cc34186af0d5214fc6e6854d0bde16ec31e8ddc8a7f041c0598dc10d06014c00486af0d5a1aa435581b10b7205646e485570a6218bc2c287ab0a7e21045418a7714fe171c51786430cc630ac92d8dd90d0a35b2331c05300121aa4265854f03aa119c3318dd48a7f02cc0ac8053075e0fdc29f85110e2637643d481a11ad91ea67ec815d1a2d1c4e05981591b9214c42ab80531b8218bc2c287ab0d06002435486ab0d0a16ec6b6875d0d0f108c65a453f82b202cc6e485310aae014c6e0862f0b0a1eac34180090d5e1ab435486ab0a7e37642dd86851ada215c92d4685a47a18741cb81af1df21f2c34386890dee2ac42de8a908b770e846e0453f8166370435786ad036214fc296856f074114fe004885682b302cc0298009036215240ac8dc10d5e1ab4420852d0ace0e820acc5490166370400486af0d5a06c41d181590c4a37442b389270a590e8e6e08ddd0c7e0e862108dd082b320fc55340b38d0600240ac8d29074215240ac853b016600f4083868300a600240d883a308b2114492c932b0ede48f40b38c43008a0fd494b870f0f51116635686a90ce90e8e08386af0d5a1aa426584671c222a0422c8a8d153221242e0852d0b1a2a521d0c159016600f4083868300a6002435484cb0746153c233853f0aae0e84708845915322a1c2e092d487434dc48d783a08a7f3814719840d08b22a1a1d1c1590a7602cc01e8683072e014c00486af0d5a1aa435581b1074614fc702840d151e211c4218a91247e2a2c2dd852d0ede18942a8861d1c621bdc92d856f1afa38dc3428ef88a7f0e8c0ac8683001214fc206862f151514fe2ab81590166014c35686a91b3a18c438943a382b214ec059803d00a61ab435486210746155c2c292d50f5a114422c91b526e214fa1d1c62102b214ec2dc80b3007a1a0c1d7805300121abc19e86ad0656) (ReplayFast.packedGroup 6 0x14341805300121ab40d88d310a9a0afc33185d3157e15c41d0840f1916324c63b8c730a6a0bea1d0c1b10166153455f81cb0002014c6e4853f1b2a35b402a904482b302cc3418009067a0ccc0d881591b9a14fc2a685fb157e36540f782991ada09fc52241598166072c1cc80010d06014c35681b100660e84716854d057e198c2e98abf1b4a15442b88d7d1c6209fc0ac43a1800200cc03d80b3039600141d084010d06014c29a9231236a1eb40f783b9057e160431094bc877314d40f780530772557c6c043b983de02cc000805303622afc2a78e3f0a66076c7ec920c87431a0c029800914ee07be0f780b3039600040d88da51b52087c2a6850e83df02cc0e5839900021a0c35681b10462085c7168d7d057e198c2bc85d28167000403d80050d0602cc02980091b7a07bc6f483fb074237b46988c7f1b32103c1188a76874302cc6de81ef1bd20014000807b07f61a0c0298009081a29dc1188d9883df00040598dbd006600143418053001206c42a483a11bda14ec206923f0ee61edc0f7825b0aaa37c41dc86212485155631292d083df02cc6de8005074237b420680010066014c29d923f0ede18742a480090d5e1ab40d8936f002e14b42b4856d1bf22f646b84001800a1a0c059833d065606c40008549039636f461f878b03de0e846f68277081a0ee46f880ed053d0ee635786ad0ace14b447b863f1bf90e8605981cb0d060afc3208dfc83df02cc00081cb1b32001434186210c660afc6f64001816600040f78c3e853f109465c41ef8166002402980051b7a37a414f8ded1b3207bc0798c7e83df18bc29a87b90f2607bc6f8875d19710a7e0598dbd000a1a0c02980091a620afc3318c7f1b32188412d8039081e4a0c3b991b5237e1eb4a3c8cb903de1d746f8822f266107be6b895730aa900060028683001206c40f7829f0002313c61d8d310a9a0afc2c08c21157e30dc31085530aaa30ca000c0010a7e160467f80010a7e0e842c08e1d03621ab435783991c7a15c4296854f1c7e114c1dc80050d06103c5f145818732001434180090d5e1ab40d88d310a9a0afc55f852d0c4215442b88c931b5a36142aac2190b4914fe1cc86af0d5a06c46e68dd10a9a15c42964001800a1a0c02981b10c5200046e6854d0cc62afc6ca825b1ada086413f8f508003154c002862900a6002429a83a10b021eb48da92830a7e1db40008d2f27b2326a29fc009099e1314265865e8003014c2a980050c5214d42c087ad236a4a0c00481b12556000467f8d310a9a2afc63b870d18e50ee600484cb24b24f6423143a180d60114004853e853f07bc1cc80050d060024357833d0d5a0ccc0d88e2d1b9234c42a68c8b157e14b46d2840f1afa15c4718829904fe085452241ef80a60e841dc81ef1b9203c466280f31b4a1e4c64541ef83de3744002862f0a62014c2aa8d6d0ab216043d787591b2a18bc2989563043232d40f480ed04f60a7c63d45558012217413d8d95000a18bc029822f1ea2098429cc0f318f507be02280090b1606c40f78abf0a9e014c00485391b6239243ae8ccf0f2603cc64b4539836207bc55f854f0996118c002840d0c5e16e434185390c861554710453980a6002426784c509961d745f184531b4233043c980f3162d07be002840d0c5e01142dc83990d06014c00486af0d5a132c0d885bb0ae214b42a781ef1b1214e46bc846308a62f8a29ccd8900d6132c1f8820919c6119c9ab41ef80d615640f782191b6214e429f8da08a7314e48da85a883df15642b8862f0a621abc35585850f5a46d49b88001279207ba2ddcd851b5a190c10c8a8a8b1701ac29fc3f101210ee60028683001230ec20683b8890709ec0f443b9a0ea2a321d0c005074230ec20686250bf616e434180090c8641d454543a1800a18942fd85b90d06014c00484830a62162c32185bb081a1ee45e483f10a7e03b41dc8c870a9e0e8464b453f951617ec19e8333053a217459282810a7d16ee29886250bf60cf419985bb01da0a7465a885d2ac635b22ddc5b9067a0cac13b8c7b08220984570458b80a6001434185bb0a9e162a1d0c3a10a71162e31285fb0b72132c6ca86431b6210345e483f10b1636822ddc045000a18942fd85b90d06002419986ab03622afc0ef8d950c86469c2068bed0c0a2c921dcc0450012077c12d8531000a014c2dd8c7b08221eec91a83b88b77011400481df04b6154c298800500a610341dc87b50b531eb49ae4483800a18942dc8dc9081a36946e485fb0d06014c265864317920fc470d84830a9e38cc2c5c4630aab114c5f0448380a61a0c5e485fb00120ccc0d88abf194635f48d3827f16490e9619983390ad215b46fc8c251ae10e8e10f805503dd0e868da87ad0f750cfe0b68e2883bb495c92f4159842e01549cb925e800b02cc02980090d5e0cf426786ad067e131419986a90d5606c43418de11b820e640e58e0503ba0014704854d0bde174c55f92451b3a15442b88d7505323854706821904fe4cc45268a430f560ed430e8a470d1207aa002c1dd04b637040598de10396381429a83950732014c00486af099e0cfc26281b10b720e8470880051c1a16a431185530f761eb43d587b50b963674321822f109e1bdc32686611c2a29740ea9244800b02cc6f081cb1c0a0e8c0ee81b10d5a1abc0598de1073215c429681d703aa))) (q (ReplayFast.packedGroup 6 0x48ea35dc35d0bc61aea555c39b018e106254ac0c719e12a46307829c95170d4c1c94a878dce1e3253cc0f319e129ae063818294bb0d7c0c14a4d870a469a522c34d27f527d6354895582e2465a497c80309c6206a493c2c306ea0c0a477c4e709ca23fa46ac4231e6d22e608788ee909b1dbc25985bc8fef10ec40744ed86a20d343fb4347834a2354433884d102a139c49788d509da0e641fc83470b32147c00f93df0dca23dc49392f1117203c414d930b06fa0a7419a83270d7a527c90593ae917323543728029002e22e2493c8d50dca145c01480170a5246dc35c83590cf6048c41b48f7873650aa426c8d50a4a147c47586e5109a187c49a801f004a03ac41a88910c0a03647c648eb902a139c49744ed91aa05641cc8029003e13b2473c23b03c123561a3851f0a2e0e642cd88270b392136354839b073a21323bed11b227645543be9090917320dc3c6812290ff13ac36d8500904f023c1fc47a782e2162a1a3c39907ee05641a381a911710d1e0ac83990052007c1a388df09db219c0d2880109ce239c372850109d213b446d882702a204dc7fe87a7201121be274849090cf1b7c2758500868f05641a388eb09d6162c28081710db616f2427c4e711cd16f647384e710010d1e31085250a3e1b0c2fe93f50c2a1f9c38383470b791e4e21a88d8868f1aa47068e3111ce18d41a345bd909e0e648cb85bd09da455c3c99132909f0e640b98e0b0f2637ba426c17310fd212642488f70b8e21ba424c5c10b86219a421c225041a42523a7c4e909251c3685b902904c63c0a342c7ff0b03139c46a453386ee49220acc533078a147c28b81590e1a166c3a785330d0a0f3c0ac870d0b0218fc87b80f1084e3d92342c1590a660f1428f85170e1a166c0ac85810e9e14cc38683990c7e43ac34290e282b314cc2c083c5003e005c1e483db02b2024241bc39d08c91f2e29e95648e9f0e64aa7470d87321c3487383e721c51c361ea83cf21e514ce1cc870d0a661d3caa790f1106e18fc21087ca8edb13a4280474f8e1a1d3c41b45338e1a213c2c088370476210c11c820b078a147c1e3803f2116018c4269139109214cc9dc913f0eda44f2424c70d078e213489c883707322122426c70d0b02213c41b8239078e422c11d8843109a22bc48cc0f11ef11db63b69262915f097cab3487f89da134a386c3990b024394427870d210a08e443f488b81e63c5a386c39921ca222c823884f0416160488a90b301e61c342078f1691270e04979488b873243944278581047621fe89183dd2229213e2c083c5003e005c048484da1760f1c85348498c82553a421c399242a002a420c0f304e920fe12e8f26906f20dc87883cb226d20de1e883c721fd1f2e89d83c722051eee85383cd216506660cc814e8f734a4c1eb83ed07c6439a3dbc4ef09a51ec61e483d51d651ebe1a692668b0316041cc87af1d623af41e38ec68f5f0e643d783d307be43923d7c39921e20f3488a47a789da1e4e4758827084610848c5476f8ede0e641cd839d0f26197c27f84fb078e37ec6fe84d28f270e643d3864b0f251e9e1cc80a68f270e642de954e8edf0e641cd839d0ede553c27e80a70c96134a3b7c4ff09f637746ed91968edb1dac9d54685884a03c47b141598b020e6424e954f0416438c1f09117047608e40059083216200fc2a18685223609fc3b686210c82446412f888302b11db61cc90e307c2445c3a7c3c50a3e145c2cd46858732438c1f09117093a553c1e28517253516062c083990d091c3607980f11e2e1c5c7b946f787ca4622343c4231ed11a163418ead079e3aba341c3db07923aea2c0c3e30b01198e16183552809198615691fe8cbf13fc27d8e171c32465a311c39928d1180e27f90fc8b9b03cc1fd45cba1de03c42dfc4231edd16f627e91968b77023c2ce45a9894224622d2c433087623da2c5c6ab09d6465a2c0c39907d20f5c871455581e63c7c005825d2175153e1f58535006648fc92b83b8807b00f42a1822128b515062d585af053914fe288851b0be5142e5e9850b0b9914ee17a827f03d514ce1e28545234914c6088810d12a9143e52b810f12990efe0348208877301441f580808747474c1be94508743542ca8442fb8a961acc94041c184ba00dc20881c1245e51e2046c40f011908c6130845683df150412e888326b507a611789d083bb14dc11283aa839700fc995415984be088491b40b3863a2eca029c22f0d0900262118b08800b015410b8456800302cc00280090fb601dc2bc81cb000201ec1998339254a4734200848528e500160ac80b303960004002805303ba18bc29881ef1b2a35b402a83a320b209ec0f48dd083df00140ac8053000202cc0e581dd0c5e2f448da87ad18c235a4118874e83bb37246d28d7d006614ec20681dd247d056605981cb0002001402981591b9a38b4019853503de36046d482bf843e156431a88ae83df05640d886ad0d5e02cc1cc82bf1c7a15c4296854f1c7e00046e68033039638b4002805300121d740f78da9199218d4028808125321ec42998c3c857f05646e680b3039638b429a83950002001402980090d521aac0d885fb0c52154c15f8d81157e153c71f83bf1c3a07bc32192a914fe2aac55487ad25d212bc30142bf82b2373405981cb1c5a14d4000805300aa41646d4415982b202cc0e583990002) (q (ReplayFast.packedGroup 6 0x20b432f89048fd70d1c0038399103a203c3f5865f8bfa197c8c68423226523be6838d05232d211e3fc8923108e06ac55594e4908f248c0cb884691d7043c48848df89d61b3a453c7f9119e0c6445348d99b5a088c62948d787021b52393c37315be128439348c986ea4e9a45ccf61291e4372454c377234d21e606282708f8f1b743e3487590ea40c41168e8890eb54f41108ea684570dcc56f42119c060844115909c90c740bc1138ea490934084110820f24c11b461bd86d0905f136448e48298442002a410c26304ba42fa40fc2211d41206e12f8da0902b03bc14e48038002353c6a184531ab91ffe07784188d9b0004005825f1b390e7619e892e853f0f441f58eac80130a7c0048e0d084e32f214fc007073237c414f8de08583001c1cc88d7103e0b047054025801653f4a8d4007873a248c0d28007004a0e7449188f70ffe1b3427384e112191ffe0038025073a248c47b83471036137c42688068ff30e743fc40258ffe200c273802511fd1ffe27184e5004a206a3c9c0ef0f251fde1ce819f12451e4e00f804d232e0cac19e800104e100961ce8923068e13ec003801f002e009435493df232e034c02646cd909a0d1a1cec39d0fdd16f6219843711b1017e02f82e48b7743f489083cd1da513b61a6920e883b097c77e439d9556056626d8814800f0e6c003815912460e7420c80c709b61fda1cec159124616940034159800e48643d3839d02b2203c21a8802873b5104a7a858a82b313b490c87a7000e0564014801f073a107425984b1241605442c58435105222e4479813719b110760ac9219000e13b41ce843902b2486400384ed0f260e761ce88df0a3e145c1cc859b0bea162a1cec82f0f4e00a400f84b30962482c4828151122a043c09b8cd90b15001e00385bd073a486400b839b004a16ec3d386cd083a1e7620b80d28d9b162c19491b68b7716f42dd839d02b212742fd89230d9a21d41cd87ff082e1e723ffc4db0ffd1fce1b2952e8d9b001c2de839d0736105ca07884922a513b62769218800f16f42dd839d2432056436680068f3b1fcc272879c8fe7203c43c88a8800f1aac24e801f002e0094276919702e20aeca2080d31092001c36d892309f21e8c38387f31192218c2e288be8fe71e743f9882f0b8a20823f9c36509b64af43f9479d89b6200a2ded2190d5616e42de86cd0f3922a61598b408b7b48641ce85250a2e17c42f986ab02b216f43d3895506be50b4277920714d516f62dc92190b7a248c01d858a8b7b4864276937b0b77486435581590b7606a42de85b9097213bc3cec03b232d16f60d1879d073a16f243cc80f0b8a200a20ec6ab09d6149428b85f10736465c20e884905751e7690c81a30dba23aa2ddd219073a1aac2928517073616ec3ce86dd0be2465c15d84171093212449488790b8a23fa3cec5bb24321aac0ac879d156253d4a0d479d873a149428b85f10f391fe60d489228f3b0e740d185bd8736105c2de45bba4321b340d1839d0b7616f629285170be6506c47745bb8a4a48641bd839d0a2e0e6c20b88fb0be10e762de81a3243216f43d385bb06b60564292851f0c320e7427784b916120d6c45485250a2e17bca1684610c6f03140c1439d8a4a147c90c85bd0c3222a41ad81710d56145c1ce89f50bde35248cf45bda43213b45cb81ab17ca0d3c1269219070a2e5c4918bd10d56056424e85fb0a4a147c28b83990b7a1fe41fd859d0c6e03240778297046e23ec2f78c908c6f15f41a782770b7213e43ce86368ff303c41a7824d179916f61a7824d070a1aac28f85170b3616f43fc80f1179b03cc5e682968b7b23ec2de4be58a4a147c30c4be18dba257a5e8cb971246136c4074bcd8a3e145c00f8017009a03d4138823524a12e5e32f8158968354b427c492f800209ca477c8ef125d2c9687e91210796452a558c39b073a415496c84669523161cab4489b8dba0d4c44d45bb8d9a27d437941598a3e145c1cc85bb02b123ee1a986dd072505660ac88e491530e6c06884188b770fe42dd83f69123059c7c9485785864c52427c35b1611211e26d84d5100d1fe61cc87f928660f2c400c3d91d5d1fe61cc90e30dee445a342c38b035506ee0dd86850db20d7c6e387ef89ae23ea342c1bb15561fba311c3851521160615792bc837706ec1c584f7035613b60b98ab08377233c3fc84ed09ee145c00b9267069e0d340f1800b0b0212fc31181ba8b03233c370819d09da16043a485a92281160646787f909da147c014801f004a1a140a7860f0b0203ac8ec8f79211642ec13e88908ff3233c0d185170052005c294839d0ff2048c23386772a562c920ddc857114e06ec43a47f98f5e233a3f7c4d909ae23fa342c6e106f62d0436884ef294116061cc839d093a5294277849289db13b44238aab0b021a143708749102a0b3c01480171556048c47b84f70a2e14a433b87ef09721fe40ac884e8ff316a416785170a5219dc01480170246188c0f0810d1f9a0b4c7cf47ef873a119a342c84711ee2aac3424581908e2aac26d84371002188c3fc83170fdd13b62c0884715561ffc1bd86e109da0e4a2c0c847115223dc2c048a9aa561ebc27388a891370dec1c94847972e10cc21b88d90c46226c4234bc9869a0e4a44dc7af0636226a5cbc433117d2c9626d84d710052c5e0009250961303148cf4ab18d56) (ReplayFast.packedGroup 6 0xcfc1ec825f061e1d6c6c043d98996118c0008d3b100609fc58c433f8996118c5178ad5061e200a17bc001067a0cac1398d5b11b2314c7108e0d05ee0fa45174005800235b46e68c3b1a86374412f8004861f08341118c3286030c0459785fd16650c06302860118190a8e3e68b208507132c262849100020cf419583330b4618fc320829904e61ef438c828305460bdc13f8a430762291a17bc0011ab6097c71e42a3800208341518d4f0016358423683cf16350a0e0008283041a353c6ad8d6108da09fc55a4283945e0ec451a42078d5a1aac2b4869c83370a643ad406580ca317c17b8e3903360a0c6fe813f040d0a0e0008d650a6e089c01883d9250a05b43d68e2923e60a0a0cdce5505ee38e40cd806518be00046b283011bfa0c3c12387da861f00046b28c5f044e364412194e0860314dc113803107b24a145c08311209d0bde0328c5f067e066c17b89d51ca90bde282819b00ca0004195833900be0b9c5ac8b4705ea0bdc6c88d370ada548c6738dfc83371a3418780070d1a06cc03280011aca1abc19e86ad06560ce40cd8e390ada14b42a3854529da394c6738e451b7209cc169825f1579066e0328c5f0336081a141c3010385066e2ab80011aca14dc0328c5f07b20a0c1138031250a05b40b387ad0f5638a468391f3247a03ec9d581c32922394c167846b08c2054425b819b024d1a3617880011aca019462f822700620ccc35583391b220c14181813f1bfa3be43a091f3275605b47298e290602121c0e193590a6e38e2241ca851486007c4e64283850601b403a8cd71bfa108c70c428380ca317c103c1611a6d01960008d65067a13141998339099636e4110820700ca01a4035806719ae0a5c6c88dfd1a6e0c0c13e82f30fee395424d84731605081e10382830a0a120c0008d651b720884195833900be0b9c2c2823914bd161635683330d560ce418283030ad234b202fc0010d5a0cac354833900bd14160008d650d5a1aa416782d3282e394a241c283040e00046b28db904420cac35686a90672120c02fc54700be505a241c9d51caa0004195833905ce297c11c8d9105ea2d1a141c20705060c060008d650d520b3c16982d11ca6436468342839c72081c180830b1bfa155c0008d650a6e36e411086a90906377401f83cb03861cec8f987770f5a072c91f858520a61144205862105063912241ce39040e0c041858dfd00020cac19c82e716b20f4470c430fa54a37f2180ce55000235946dc822106660ce41808d91047e0c14a704301800e38e41958333072636e435692a51bfa3864180863507a22c7c5eb8ba5054a19243238ad90bbe0da2180c0071c7200046b28db904420cac19983930d5a0ce470c863507a22f5c5408ba50c92191c0f9830f0fea0b9a103c2071b224a9435684c50d56132c180917509210c067148dfd0ff2120c18092af1ca9120e71481651a6d081e71480011aca081c69b84831bfa1fe4284448386660ce40f283031f1634dc0f28e29000235946dc8221098a132c72a849508e2476c11f904c840f07940008d651b720884199833909061d043a291f30ebe081c09f8e55060a158c17a8505047e29a2282c0011aca476c235868d0a0a1c740798c9c840f37f43f782071c9e109c3f547f9879e38623fbc0010d5a1aac51f8f9b1c691fbe0f28e29098a0ccc19c84cb060a12442d3816b1a0d081e0f28206890700046b28221090637f42b28bd30fd703c466b448380023594110813f1caa158c17a853b03d6120c72747a786660ce4340830524711e4e22284ad08c51dbe003827704e6025c8f1465f849a2b741be8341184600ec03685b90a2e09ca2dec00706fa0934161877b01d205dca929401005652d4a2c45a986f64c7a2d2c335064e0b922c5c22504ba2952298c007016e535a05fc007017e4932294ca5f063229c2287c5310a1d149615782b515c1147e003854d06d1145e00384b500990e6e0198e1f01010e660099288868f001ca3f8cec837706ec1a38f1f081a3c3a1a3c411082643c20ddd1391e4e103c880402992ca17144da401fa742461490f40078fee001a004c0e50706473a003c01f00121e9c4918aab0ff20e6c41a801f00121e9c49186ab02e2465c27785a903762aac2d284f90f461c1c3cd918f000e0d940c5951901aa036448a88870fe650244354009803e00243fc81ab068e197c426401f8ff2233c00f8009005212b449187f9095e06ac49a8835093a145c27c879b2306463c8bc93b7283200241cc88a702ba058453c811f084e398a28bcaab0b7900a63fc8347005206aa1cdc4d7117d00a61a3892315561fba00fc0090ff2007c1cd8029124606ac27a89f5105d00a6259876f11b5007e1cd8009003e248c259876f11c9007e014801f02a21fe427b81ab09ea05c44fa91970ff2147c1cc85290dde1a746fe8d3708e639521cdc0090ff2145c2948347035613d441b940313ea047c33b40098012211a160d11502b3109c89d4017884e455a004c017000e149428b839b068e13fc27d8159232e1aa400480ef0c8a1e4c20c85f68013001c0044159803e21b41604017800e005c0ac834709fe13ec2c583310da905660ac84d51245056600b81590f4e211a0acc80709ce243432f81591245197e0038c690b15005e00383990052005c4238347033e069427f84fb024a23bc3f588eb021e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c0bd82438f5a21148ba8df882f74b6c677828302ca346a053c22925b60c8429b86a90996155c6429285059e1eb43d5923d02f6090c16a80a71a050b561418d1e848714dc94287ad18fa108c1218c6b18ce0a0e07d80430f91090e0768ca51c5e328204bc0070366000426784c50996350c97085350aae002c69f822f075631f439f87ab18de337c91e804702f6108c6858ca9012e464a0f6d2a50279079e002813d03ce4a940f68de483cf0f541f392a51bc1066e12f8d98827b001409e86cd000a014c2be8001027a090c540413d800200142be823f00a60cac19c813d0336556c17283c114da0c64529419b800a0ccc19c8303000215f411f8053098a1aac26581e7092a0a0c5578a69153e1a2471283e71c2904f600080050afa08fc029832b0672067409e955b05ca066c10383c114a504f6000857d047e014c26283330d560ce4265830303ce125454f8aaf13a204f453441e7898a1aac2658f8b03cd0a0e3558a8506660ce41818a65098a132c24a8b5114f5066e35484cb014f11942fc405f85a6388a002c19b00ca0004357833d099e1ab419586a9014e017ca0b80051e9a1904139848305aa0a0c1d2833f082e0f6400582d31c210f661ec8a8107be0b4c6ea43d98002350c6ab83df081a29da19fc001067a0cac1398a5314560cfc1ef8dcd04be350a16ac0011a7e0b5461b8d9d044e0f62241c0072982415a1ecca5307be36521d2c283000230bc1ec88f518ad0a0e0008221045a30ba002c6a900ca1aac14180050b2a0c3e37682f783521baa002c4cb0d521ab402f94170506118c2a285a30c7e00146d08db11b3a0b546ca8c3708a60fa45ab400585ee4a9400242f780020cf419582730d5a131435584cb16020bdc8ba8585061e37946a38dbd1dc637d2187c0010a060c3c617816d1a9d0c3e12f8221145d0bde00285848507001c00086af0d5a0a0a02fc00700021abc356832b06720b9ca76805f05070bdca33852d0ada4d142b685691602163c14183a5187d0bde290951285ab000469f82d31b61081e00082071aba0b5466f420785a6491a0d0c5450d4d0666000830f1a7e31dc1318da8814f066c032833d06660684053856d0472364c078829d0c7e1ea2053c0650342066419586ad06661aa435583390996124c1828681027e081c0a582f7090618fc94d86ed0f5253b428481a701aa029c352918717b91a9649f84e11401120e03281a10332124c19c8333060a081c0a5813f0ad20cf407986ab0532120c05387448907001c19e832b000209c435786ad0a5a15140538585061e2b6217bc00700ca06840cc849306720ccc1828207029604fc2b486af067a1ab435486ab0dd618fc14c80f1014e2384296859505ee120c11085858f7a3662249c4c50996275424986a5276212440ce815289271abc35686a90d56124c0038067012206a40cf86ed029e163c2ca94d08927067c945419980ce000419586a90d560ce426584ff00be1bbc25f82e708ce010c18380fb0cf216140cc41a180ca131419983390996068496184ff00be12fc23383070606275490d849a860f01a411c8208834313141998339099606844ea820706064a9424941a186660ce418381a1054715b411c8e42834303c426584c5092a00040d080030442083c6b441a1866613140ca84cb092a068419e8333052e000407980430e3a024400186b70eb615142ca80a705451d6e00386b7067a0ccc14b832b000209c403286af0d5a1aa435586a7014e0a8c2c7852d0e8b23a443e801f10490a8e26284cf067a0ccc14b86ab09961ea41518dad0efa332c64981c11c791c7635b86ab0106029c24146a78c8217c2284d41708c506860d0815d02ca33da0d0ccdb02d634820cdc00106560ce40d0850903360b9407980011aa6369419e84cf0656131435484cb191609c48f4825d158e139c4ae419b8a120684000819b047e01a4a3a8d531b4a088400380430002354c0d6833d099e03c40798cc50146322c04a802b006e097407b80fb037a34943998059001a0e546e44509834200040cd823f28ea354c6d2822105a638cc6e4850901e203cc6628c8b1c0a1a9c0e08abf0a9638b2284c0011aa603cc645808d1c09066e0d080011aa636941108dc90e3a066c52982d305a238cc67d80432ab6349404880690a1235f20cdc71d03420004195833905ca010c048806900d6066c6f4471d8d4e06840008d5300d61d1438e82d1041233ea3a2c06b00020cac19c820905c91c760008d531b4a088435683330d560ce4952871d027e15d4181869e8e3b35f419983391c6e0c1471d41a18002091c6258d531b4a08840d08e050e8a4a946be871d0f4e38da0d0c0011aa6312c01882471b4a08846f48a9100ae066c6e4854302ce322467d8c8b034238dc7178a6683431dc4689419b8002354c6d28221067a0ccc6be87a71c6e06842b7819b1c611d161ef8dc88e3b04fc6894509808600046a9801b00d604a46f484611c360f2428447198002089410c8d3a8d9b39041f583ed1c011a9e15e86a68d1b36946ce83d11b3114166458c8307a231fa25bc225041a35f21ecc001185e097c627433f8d9a3822187c001067e0c3c6ab433f84be0974647430f84c231ba17bc4cb0002133c26292e1243a002a002c33d06660a64000832b04e6001417b830f067e38041ef8c46867f0f8c1ed8c42861f) (q (ReplayFast.packedGroup 6 0x6dc1c88341036206cc6aa87b886a300ec1a891a08feb039414b47efa03e086483047eb8636228a1a8c3510fa72044273892a8f7306cc0d8823d10a51e762f6835d213d1d2e0d981b724a51a7634e874b1f720f7c7d6474b879a0f4c7d7469d9cc639841e38e648bef14042f093f88beb0ad48be45b786220c5444b44cd82e21aa41af91a0898b14840d9852b036e0c0c18483810d3911669658762887f1bc48db44338b9e10cc36a84c3236e0c9c2db4433864646da1fec4932411032e34a874a81730df4126829d02e20d6c1a082c90596147c05c80cb00550f0621a842c8743183c36b43698ad64cca19cc1f324010b660ba8177005621b4a24413d808e1e72037c33906ee0d341c9827b04b60934074813d00de05cc2668337098e05c4a92940105ca0ba41ec81b1038e0f042de847f24660b6493591dd03520324077829700e6126c17b8369151227e42188d111a4610d47a843698866136c4a942f785ee39cc0b38f9085ef05740b08e6483ab0a741b4829680df01bc09e8377069a0e4c0ea82f704de372a17bc377069a075419c87a524521b020eac24d07fa46040ea806f06720ddc074804907b213141a683a105ee0e4a1fec06f019204f4037826f05d6152c1d083770bde03bc2a043a180de0ddc126834d1a3a0ce48d08c95067e03bc936406f86721dec1bb87a5049a0d348cc827103a601bc2ed80df259d01be1a6824d06ee347403780e30a3d01be936806f115104f61268339069a0ddc09e8d772a4a0d0216cc07100ee0a5a09ec377049a04f48c0834d06720b641a083c12466071c1718deb098e133484f85bd03aa011c07483d902fe096c1c9827b01de06a414b81250ae61f6c0398463074212bc24d85a10d9617d437586210bee358c61a925518910e863ed8377069a0e4c25e83fb0c7e47d209ec3390b7200ec3bd826f06ee093422c85110bd215140778297074210fc72187db07fa1f340d4813d0f631ee4a7d86830f623ab209ec13d150510fe22c8545087d0e861268377069a11642f580ef052e1514288852f067216e401d877b008e03a41ec83930c7a09bc2fd825b059e09ec1d0843f81e632621d0c4ff093a0e2c72187db07f61f341d082b70eae47cc0df92792632002a1d0c3a114fe29dc53e843f16811f367438863045208cc73e45f79506139c4a8445986ee0ce42dc803b049a0d3468e804701d20f642d5819b01de14ca073c29d2652039a19cc34d06720004172837707260014357833d0d5a1aa435581a903461f3422c812102321bac3e985f70fd606643f793290c86163403247ef80021abc356819b067e18fc11f884910711fae07783d903360a5a2fbc6af067a133c35485f70c7a0f6420c47d380020cf41ce82710c7a0f6222cc34d0352068c3e683390002116417347cd8672000417282e7099e1aa4339854b073a105c3e6819915ea258426a89648f9b5364a00952087570b0c2de86ad00020e741d582e68f93106425987bd899211923d6c2552751080e101829a8f53464490f47a78a8e46ea3bec0a70da51d7e34a868f00c9147e126851e8eb709348e7851f852e467c28f82708e9713bc36747458db61cfe1ac86bc8e3b463c90f471389d61b4c05386d484db4f5c90f426984d209b41a046e389d6186a366c21714791afe13080b08d4b1d2c20f40a78ade46dc2d580a68d1b01c48f3467d8b5615c4032455ba2ce0bd484d427989d209e229dc55b042a14ea04dc5ad01361022003c0072325182600394be8bf3001ca7145db800e36ca2e9c00729ed161e0038d508a73001ca594537800e2842296c0071b15142600392e28a0b001c6764503800e327a073c00701cd13160038d4c896b001c69c4499800e35ba249c00719d1120e0038d3c87b3001c4c743c1800e12d21b4c00706d10eae00387f4874b001c2e9433f800e1822199c007288d0c8600385da85ab001ca1c42bd800e5132141c007287d090e00391d083db001c9ff41e7800e4fc20eec0070931072e00392648337001c92d417b800e1b8a096c0070d7d029e003812c80cb001c296402b800e00aa02fc05f1f0a108c893405f884210947b94053808a239a002c0a700be001403280010afa08fc02986a909fe2ab426c8aa2814f00142be8001014e091c02f817b20ea1aa4541806509fe04f626c8a7c814f05ec00292a5014e03cc2c28001027a37c46ad8c931c1a066c0ee413d800204f40058c59190504f600084cf098a132c09e92e1084e03c4654413d98b2108463f40a7814e04f20cdc7ad23e652520bdc005254a0af209ec6af0d561c4a053c005254a029c2c380050afa0004053824720ea2a02053c065000a017c0538f4d00020cf419583330d5213fc079827101e20a7431e819915ae136456d40a79e9a188413d92a50afa000426784c509961a3407985050b164b841e8800a812f03ec958405f83ce04f400280971b8a4a940008d4f045214dc35686a91bca321494282cf00be1eb48da91f303961cd4228867d0a96206c70e409783ce04f400281ed012e14dc0538dbd04524a143d691f302da30ec6ca94950a71029e29b86ad098a1aac26582290642029c0bd87d31bea090c01f85370d5a1aa48da91f303961cd40e18451059e19f42a5819b1bd905ee29b86a9187e315c6429285059e1eb48da81cb08a217e2053c2290a6e1ab426286ab0996) (ReplayFast.packedGroup 6 0xbe200ac01d06f200547d58847036240e428c852b0cee0b5c4514015802a1f4c013884702450de610387d30356194c0b9820710a60d440da81b7071e0de42994653840e1bcc4298351036606c411f823d0c82210216bc2d721bd0ea642981b30362194c1d447d390a60d440da81b10fd5081e42983510fa60e3c103484790a606d41a89199036606c4329401d90a60d4412d801c875306d40d883a9004521161ac867a8f531ea48ff47d3834a1f4a144c43b0c020364144483d8662131c36a4719812a1c6210fc20f213908461088e03204a087c8354839a306463c0c493f70d8920de22284ad092920d60e985da90634264359909a905f0f1c62a482d81f20164006482585925072046c22101191f2e3e5825f1105130626184c10832379c232482186be1b0240ec5470a8a1ae23adc013001e055222cc045270910b61b284592a5d0eae0ba81ed2a4902e61be9449049a0a5c0ff875b103a02e4a928341069e473c1d58add0a5102e61be9449049a0a5c0ff875b103a07b40ba8341069e02e48e783ab10362b74410842d1042139c18c894c904329cc273894e903b0df435686ab239e1abc126829703360cac2ef87dc8eb70df419282c9059607b43ad481b86fa093414b81ff0d520d7440d81ed02ea515a40dc35d0d520df4126952524061d6a1d5c3550755205e0628cf08e271c4c26b8a8c8e271c4c408c4d5152d203e4108f0481a3034465588078bda466c9ec827490071784aaa471387161c4a133c2a504cd09a600082688bef1b942fb47fb82e6384a341c3e30d051bde1ee86f684930a9c12445538aa622c23fcc00118f11b3602a86cc88671b642194279895a09e21d0c38507411fde1ba9200812f011c04b430787ea0c1a3fac5432a951fb62a3928089330cbc24c439d80024e0a04dc4150135014e2a4805286570cac1ce47c78bb233523dcc3571b6d099e1b182668f3b0cdc7a74787802a4f323bec2c725211d2e1ae8dd689330cf424c4713a6fa031c67885288d4f13bc90887ad0ebd197e277858586a60dec2c245b78596196a2c2c6dd0efa1f1a2aec6d91b8d133626c84d51532540c26d895b018e068c6788a73085b0c64530431f88921192144c363085a0a243c3831f1985107636d871287230d742f693da871f0d7435341998192367a00ec7b90a4e14840d981b5036e06c400e8199069e427c13885b9007610741c885e30a66185c1c7888d01de04f609e8f8d04fa42821c8c34f036a06c413880c5072110760da81b70d560dec1a043918722205c0da81b1069e09c406484e511f906663dc81b5036206648c085b71195066600e87b9036a06c40cc84cd064609c420e80f30aba0ab415494c110a1157644482b5298220f2266c5b9007606d40db8533083a1332299c6a9290913362ae83550b6d10762f181b1036a1fac3e941998f72066420e88d109ce03143fd441d836a06c43ce88bb0fd613943fd41998f7206d40d8827106ba0d6c46884e70ff5007600e87b9036606d40d888cb069e1fb4299401d8f7216140d881b50fd612dc1c585190366005400e8027036e53040478005083a0664091865f0e9649fc1ae84cd250205442438468883b06dc1aa865f08391fc61c283408fdb03bc13847eb86b621e23dcc3511072008c18e885e8abb149c28c81b5036209c42ae909e8e3300dc70792368d4f178c84f42f9836641e47f690e111720be443d45b78632228a266c4cd1021161618e8852899f0dfc95044cd89c2241a262c4eb284d0dc60b98370850f13a4256850085030a1c1409070896f06cc0da83830fe90dc6355838723410d461a894c1011e23821a8c02310e2530407880f328ea06cc0da81b7096e232c1a8819f031e0a5c1b8830508390dc62908519078a166c0d981b1111a0a941b8891f095240b47838f5f04c6425c31d90ca86e3121c25e4351825e530400e80f1036606d401381b702a2053c56e8351060a1a0434c837086a30e044188351054a22321a8c93106c20d4225bc4b7119606cc184841c896f530407881b3036a06dc34084b715ba0c0c262869906fe0dc6498883106e2223225bc8cb083b0c544594351a9d24f120ccc5b7112a0c6445540238362008c1918199036e0b9417385190a560d4433a811f0fa50e462738810840f1464a6094750a42081a1a8c1990362008c19181b705ca0b9c3388015004e54da120c1b30362554c81c4207811e166a0ccc02306ea22cc18888a2827b17ec45c828104fe3d6a011c2410046009c00a81a30246146429586a90cee081c451402386a2090419586a90a4e14640db81b1004653041c982e520da1a9c08f80f3033221dc27387f080470d4412084cf06561aa42938519036e06c4011839305ca41b4353811f0722107409e84170442066463788651aae104c6a1441d8a4214642d0859d036640746dc83f30c7e16121c8c859036e06c4172906d023e0e421a8d47504820d44354885903460e4627387ec86a306cc0d883511b4a34fc1098d6886a306cc0d88719096e354a120c015036a00740db802306a20d4c2668341007601342dc80d30d8254ac20e8391036606c46aa824110a5107629085190b3a4ee404794c086a321c43dc8351072306d400e81b719020d021a8c3910f720d4407981b10fd6107478487eb8362098c13090388f731ee4a608853069a1faa3dcc393036a))) (q (ReplayFast.packedGroup 6 0x26437d40e7821a043c5af40cf870605cc2f28355049a32549c58d1d0656033c12180e901cd1f9e18e831914b11f86074877b02a91f4e26d89b28f872324a8b87f68783180406c921f0f860f023cac367055a45ec638410182021e523e8c3670f7b0d0c9d082a522f51e56039815485130ab4144478586ca0a94a74921e8f07045c23246c58e521f8436293c50d0204bc464472d871e4d4a353c5750d4d04b634c88c8813304b426d80988e47164c32446c782f61ae2353d1cd242601c4456463787021a4436b45cf889635aa219c607086510ae34c83a0885303944564099813204b21cac35b0c6d09062788241032907b6128824f2221026640981ed072a0262066c0bb019a00aa1cbc6cb014d080eaa2841883db1364496809909b20e5c10184a911c61cb40f689250d4e1ef21cbc4a1122d080e250892d1266245c3828505040622921cac4a51211080e18c88cc813304b426c812d10260264101891b06be135c47884d5034629ac48088c3023e0c6444f43618fa2501a101c813034624b42e7812d10261e0c214878504061354484835f072a1c8c95692ef0d4e10dc46e42038406114427c879b23060c649fa880306c1080e27c84d506ce0c6444e879b23061b1c2fd91bd072e1e549fa842b2742240c06a88850bc21eb410183508f2b1e6c8de9183072e0c6421593a1113a0354442938905f11e1626b84d511da1c1418c8898885304b421484d7117910a62e7812d1026200c46385fd087610a23c1c813025a1f9c396c4d711f11c162228671023e119a2e7c12d0f0a1f4c49689330b9e135448445cf90261e542e7892509de14144668315116a1a646ff85fb0e0a04bc95184af11c61104214c78308511c168bc872d0e0a10a22e7c6d9281e50b42e7817b0197182c06547d38132245a3c2c4d9025b04b44904429872e10ec21447838f0613e2070cad3090e123c89440dd81c2037401546a788761a9a391c4612aaa1acc88346778bda4e1a04cc7850e4619dc04c81970346208a04cc7850e4619dc04c87d28fcf0d7c53547d3832e20aa391c677100a1c8c04c87fc8cef19dc40987bd834623323c2c785025a1e5426a880a8f2b065c4194785825a19dc26a880b03462312096c12d035223323afc15f1cc11c8e0ce87e88cfb1b943c6439189d220da0d3c2c31b8504b61c88933025a21fc0d343918e4604b609688e3033e069427f8833072219f2391c12d11c6067c41981a5102619f427384e90e461d7c492476f8ce2466a33ec9170cfa19da3afc4390d4d1c8e49686e50a011a9e1cb875e87230a1c1c8467d8946245a1c8c391102519de33b92172a31130621a8428893f0e1420e412d825a067c419439189c2242204cc31d062a0c6442a88331026229404c88b4825b069c096887f1266069c24f86e907222332217d17700c90e4626094070fce1c1c3f985fd072e1f8c382842f01b2069c353888f10e609341c888f88983069c24f86e51249127e096850109d20dcc0d284c109c2202456f849f0cf9130609681a9034e140427484c30d4e0dcc2608723231e460c3b78adf1186105c9fa85e11225130609681a50352069c28084e909861a9c1b987850e5e1f9447c84c1082e1ff42f093f51019130609681a70a0206a44af890909820d141a588608f0b1dbc56f895f118620244348901068613023b7cadf11e11d7e9fa85fd0f091cc638284288d4f06942728812834f069c496467d8e561c0c33b43619206047c45041a789ce0694409412d8962127448b86770f2a1cc4a8c81a70cfa1a9c499812d06c213843fe43618cee1e54398835f083a0d8456f46a78cee1e54398822a8cfb069c25884b3122e127433b87950e62546409b88c1025a4f1448741a7896212cc48b849d0cee1e5439895190cfa242c46084e7034e201233ec4df09c2234c0d388188cef0e5c09b84748cbf0d3492e412982fe522c094426590861fba08dc66b00c90266678811f05860d5c08d82e50002092c04c826505ae4d92132c2c30236099401546539dc2086c84e46178bc61b64a0746098baa01922fcc311062a2d4a2e9c07123b516f6a8291708b0b3c8c4074537841e088483845318a8a1682296ceab043641e2295d12708e6402a293c253014514860b58e5e88b3039414d4235846a116228cc54b0b5a019200ac01510350eae00a83aa8a1300542c24505802a197a281c0150d4d0ff600a83fc896f005433e4493802a1d7a053c015014d107600a841c875300542de43a5802a1dba05fc015017d0e3e00a8530868f00541a34007802a001a1bcc0150c110dc600a946686a300542fc433f802a174a199c0151a190c8600a853685f3005429642d7802a142216ac0150a090af600a8502852300542494283802a0e92121c015067d090600a8332840f005419041ed802a0b520f3c0150579077600a8282836f005412141b5802a07b20d9c01503cd06c600a81dc82f700540bd412d802a04b2032c01500c900ae00a802a804709a40ef401d85221af200ac5210a3206cc00a81b11092082c00e859d0c8200540da81b1063a0c6c46588a32302008a0c9c7bd082d007600a81b30362007410a82212049063e10a82211cf5009e0af81691cdd0076120801587521f4c103801d10a60d442938521036a14ac0db81ab02e612dc1bc8015071e0d74299837106fe063c0c986170d3e) (q (ReplayFast.packedGroup 6 0x36bc569838702e61aac32786570d760d0412c8cf9124524b618c89f08ea31d44148492b855a259a494c4f301ca183c1d088ad053650c43b8491b86ba246a492c387101e22b233fc38702e61aac33f491b8586368c48d49239a2a22b2490cc4d0c3215cc3fb491f8586389a073c0e712f204444d2467f849a039433f88ac923b1aac1c280e9049a0d5431193f301be0eac0da944f0b0d246e161838112350376090811905ae0374456491b98da077434b81fb2401245e26d898a922303140e391990b4a093c17c808303f24ff246cc6a907511a260cb897a88ef1a2423b48d391921fdc1cc807324fa4c523f0c1ff010608f233fd2dd0fc1141604280f48857139c511436786ea1b9c545411d8cfe22cc8e3811c825317f46df40bf9222065c46984d711e6234c48884d70a0a233c0948bf1017e0a0e18c8b5c8253141448888cf050604a446984d715c623bc5f542839222135c282828308562fc457188d306ce135c2828a091b4e1d8c18c92bd16ba0abc0d38a8c91a723644694915862a25f2488c50509ae236448880e524f623cc5d3491380a20e6a488d37b11b3135c0d188d8921f267c2738bee921b0734123490b811e03d20a6c5fb116502fe1af8171070a13bc355869911664dac3088253051a211c42a814d017e232a484c1f315ba0a6c12a80d70d36185247cc37d24b923b630688f88bdf0d6c062919f0bde0d6c12680c50cb11fae12687ea85070df40b8835b049a03148cf86590dfe0a0c1218daa90430d9c512411da81e208437886670cda0b544594117823a045c442c0df01c600aa406c80d01be038c19f480d8536510c0fa833e825320341af86a906fa05c4062877b02522972406c37d02e2093400a8533184e037c071880c909f0df40b8835b049a031442786ff0cb2075233fc6d9110914a6294831b0cfd1bf60a681450f0e00aa30bc6fd0ef1141626b8b270c2e135c476850509b62422282c1a30a0a533a484c1a3134523b630b819d11d9241e26c8a22920b12a4501488f81e20a0644782811eba09fc7ab45b58b6a1022481c5731b25240607a8079036923fe3398121267923f604480f491f7136c4a4426985ce16e401d826883af06d4405827704ea09440e581d700c923e62c6864691ef07746b548f5aa3a03d22dac5b5068123c62fe89e8911f4304848827d1efd008e2a6802290a318cc44742df85be214232fc3750cbd23be1a1934886730df419c42d986620b621d4c35507510afe1f582be8e2f083438b48db8db210cc3c2c35903ba1af230bc61709ae2c9a30bc61711b61e14476c01f11d91e1626b8bf08c2f233c26b8b2709ae23bc46988db09ee23c436c86170e920c543c28ac891e70c545c348f191a623bc26b828917d523be46d88ed89ae2822475c2ad143d23a612782510811185e30b81aa91cf3e04849827d218d239618a8aca91c70c545cf48dd86c62372470c4d711b1237615292bc91b7135c0cb88d989b6267a469c4d7174d23460878b4e919f136426b8bee84af101c12b48cda23645141e590f691970be452e404983c6012c0248a5c918f22ec32447ef8ad612421a7c34f0586197c6d181cb029a1fbc9d34887808a010c2d28e508a5b14b411688868c6318c48a948b98c02306a09ec13d1171231659c8605183522d645a859c9187165403248c18bae4442036c06d23ad22fe0b58e648f6f1aac3db48bd89ae13545f144a5894a2a5a45dc54528a922d61da8569092d0ffe74b885d07fd218e97e8862916713bc6ff48b182c23ffa455c22f04663a82454c24f0145229e021846490c7218c30c48a580ce01ac9f14869889621a2451c1c710590f0e1f783c2911b4a9444643c387e20f0a450c2770cb217ba412c1451049223697a83a490d31a4c2db43a5848a21a411e426583960e92109c265205a41cc10990c8899753bc116888c859b42ec85e83e12149087e1a084cb059a125210ec21f043a08a4812489f801608a4107908c843f087c835489da7621242290cfa702da148244cc5111e7d225e75181651cdd2256938888f228618ac8a6488f8c4e18c48a2488d842a3a4a444cfbf1d8e056c7ff4887842a3a6a32cc2770a9a09c2265c4cb0cb20d02089caff165a044c4b843ed87da0f84757488589de507a441d28b244d21f61aa8ac290f7164c1fb48798232119243bc67308c521ce2b5849690e30b54281442b89de10aa435c4d909b62632434c5490b3521960ba8dd29097212c05e802a85e70bcc845486384a209da3f8c6ab049a1fc242cd2a5211517e642c85f916fd1b5662686d490b317e442c4861829a0514015485f838e460242cc319168d2156161830c909b17ac2ec80649097213401547ef8d361a4c42546538fde194a429c3b50b220fda428c0011e952006a1986f71002438a3e3d44b0f8d21360e593388cb7112c32d48478042113488848438bd219ea420c4a5180d20e61648532906f0edc1fc483388124eea416c5a527ce0baa415c1c7233209d43598b9090470dcc0fd8838825305c4126812901fa14ca40dd4a5181120661218644902712cc1fc480f82020a5a406c2c900551e0e2248782901717a42eb80649013529425c90ce900b2edca758b7a8ffb30349c98b928fdf08cc9cc47e98966351237fc6ad2405003600687328133026441646fd81321bfa006c09900191bee04c86fc8657) (ReplayFast.packedGroup 6 0x1941a7c0f323c24ff20fec125278619c44158c6d036a0b1c041880b03fa4ff21a5d3ad04d31a1444d8a1b0c7200a41ae88d9034613b43a682c306ea09a43b2866f0d661b9c2e286a9136e1f340e993d906962a8c59a82ab18250d2e1ba8c13182e2fec1a5810f18123394412834e84d30d74338826927851f36014827501e613843e68a928ecb0b0c52293cb244e049449388c9003647023a6c2c311c24fa44a98c6c8dff178c42f8251065e45ac2f18de3038e030443e8b91244e07740fd91708d0b1a140d544c7898e259441e46858c7200a44888df68c7351b40ce8b6b0d0a00a4a36863912fa0ddc126801501c60eac1ae8839182e1bfc0eb82011c96286a31cc765005251b41ae83750c721b9c1c94639a8da06743a6863917d22c8c00f8a068c7351b40d184e50c711ef600781228e9b226ca364639933a26d44b783c112890ff626988c1271d0d9e90f82ad1afd00a6579802907fa54ac9d6802906ce0ff42f093c32a5618e45d5874d032e13844c4474d80520ff4a9589028c7300a41b383fd0bc24f0c3a681970c711d3601483fd2a561d322c0c7630b010ff6579836712fe00a40d18a870f790e1e36c83fd06b21234065860b070d25fe4818197131a2f9a481cbb90e9a4eb23dec9e9136d1d361b387bd0e9a37dc50d81a716691ef63a6802906ce0ff4a4c87bc8e9b00a41b383fd182d1b1635c86450cda199c121441b81be510a1b3c6c50052106ca958367170a1d34272897e8e9b068c20dc36716860d9c18c841a86cf00a41b3946c8c6f0e3c20f40298052304a2e2c2c329da16748fa85690fed0dae3b88b91054105ee1ac92c10ce24f0ca9381b901ca05ea0dcd49b1a960b520bdc503115a0d6467a829b0faa05ea014c1b9033a00a20dccaf3143618dc0dc836b0b8a2e64910872f0fca4fb2362c31116d506e601489d5058606e40d185c528c61aec31cc9b709c22fea2e2c637182d0d4e27682c306a619c49e18a452796526c07d932512060a6a0dcc02913aa26cc0d1837505861b143a681b9054e2cd21a5c22b230a26e20dcc3530d5218e41a584e10b8a19c49e185b9007606e24f4c4e109ca2f7a4d9c6371365275631b89e916d6305ca31831b154526ce1248b36917b04dc6df4637913618dc9d6479586720b2c1cb95068ecb2dac342c311173118de45e802980522ee220dc31116f900a6609802915e5052e0a58586831319c4977414b8ce20484aae40299b0e1a14014818917ce052c6f9841b0c6d095612a91a88c6f4d2460b441b86fe05cc1c584f3291a0d6416192e508360b2c19c8df68837541c1a8866f0c260de20a5c6850312052c1bf8173056637cc1c586a913660d8ca9787650e9a1e5420d84e106b20b0c21f85b90c6e19c40dc4637a6922ff220dc9d502971a14279802917ce0dfc0b986a9291a0d64161936b1a82134c31b841b0296050422793c32a4e1754165806519ea15cc182441b9a8222b467c80ef0baa106a342c1890d0927a64f48a1a887f0d6421f439786b20e1433783969373305c6388b3490e313cc2ea85e705960de456982d50d66406a31bd3230c6d1e564dc879512dd140e28185d50bce21c424987918cd2173a281d507198e0d4433786130a050e5e334839705aa48043d6820103b905eea9383850d521eb414e829b066a0cec0fb84b502f6111c2334397872e1eb41484639849225ba2e2c24916510b2e2ea85e70521062657982cb0b8a065c31c8197293254bc3b1918f068606249109349173906260cb94992a5e1d8c8c780c70316062406a812f049226cc9c4879093ab0c644ea4791863227541618791119527561a1934916d926ce1a19349166d1716165802911de2fa2165cd870b8a0d7c4ea80c70d5226cc4f482cb11661d241c0817125f50b2e45982cb05aa179c20f430d86820a3418649e984922cd24eac02917cd27362f38350931b13944db463991de28722f9d1c5278500a601484e5136e17160cb8a1a8053361c6098af30716102c2e2898d0de20d94272952f0ec6463c0c585f3005226e22f9c0d506fa503ca16854b0a8217ca2e2cc1306ca273457988b30bf61714159952f0ece1f0421a8638939b2bcc4d9c3652a5e1d8c8c78adf181125961cb86d291b74c4c186404986be5044024432d865a075619a82c703a9032e36c80cb11b51efe35992b4805300a44b282b30f7d26662ff82ad21b9263e1ae824d233e0e1435580e907b2184c30883509207037c01546d7870248049d389030dad26361e08b3492fb09341c2835d002a03bc071886d233e196437f880b05aa0804526441d86b21072298d4870a6125de0da827492cf4f2c07f495d85222d52103c669040d24be49783ba92ab4ba414d495384a207724a8c2910dad253604d809f01e924fe04d80f4926b0d742f485470d811a0e341913a926743cc89b83e31d9124c61a28794925f1a344914839849a0df441c46838d0643da491c571254a0a6a479c4010ad60fe2470c1c703f64ff411f80f30ad2035c8cc4483801e03aa219c17106b61fc217ec2fd09050e1e56983870d4504e609c813713ed0ff636c84330f0a14441fe48cf919e25dc0888998919f04340878b5a917b0d4c36e920e87fb182c1fe4477894211da35dc67127a90a0e47088cf09ae22f40d18ba70506247c479447786da04e423b4657808e53ca1c3c48d0c0e)))) (q (q (ReplayFast.packedGroup 6 0x142454a88fa8a130454383447585061c144354115850619dc1418359255a19c441e8363022a2b7c26a918f0ec623745754115900e0a0a068c8030505032e2f183870196034408a847511f6136c26c8289137911d640b84d909aa0c7418a8a9912222e3208ac76910d50346065838709ee06ac0688282819703142f1838701964dec08a8283152a05be1b78adf231e1d8c26a84d9175e2374576411585062a5438340cb870e13dc0d580cb018a11ac2f1838702de0dbc23584f70de21e3425c94a506b20a0c09b8adf14d64034395918f022a1c7c381879b1f0e11d421184f882df13dc378878d0f462022065c38709ee06ac1c380c50bc6032c0b7828306b211ac48f94a5070229ac0c5c36f08d604dc5728681274e545c900416f870e03141ac85e3050611ac0a984f7152a29ac06394a50972041c1b7813715be1cac8c78ae50e421c0c3cd816f08ea13e403d83af084214ac07a8e8308763f8c17a8b9e8197241454a8282818b032c062818b0346254c38e418b8bc60e1c06280cb031614240d1871c8a1328540d1828317c21dbc4c6418b870e178c06280cb03162852248c4e7181d062e26d81a3135e09244b140cb8bc6031406580bf0346062c3d7952b09b2136c00f89c48317178c24884d90316142400f8c1c8317068c06c818a8a1314240c4801f2a19142600f884083170dbc0c5872f0fca463c3cd89b509f2136c4c6874d0312265c22089be892302fc0d1896b0192549426c80bf09de14241b7899d088a1f1c248849d01b226d2248c44509de21dc24984910b5126d60c5918f0f3613e426d843b137926762778509298925ae26c84ef0a12136c4de824912d5250e30286011441032e06285e3070e032a49cc1e722ed032e05f80cb120f54ac0d188fa920b135450640cb920e032c05f81a310fa1dbc26d893890fb068c3e940cb8346287c3e98189278624142dc887c818b0a0c0658943018a178c4ea899d181e487c3d489b5055217940648de3153d26761ac855d0cee26724eac0cb176525fe26d896a8197178c0628943019625fa4dad18f0ec6237426c8af88197032c31c89b5152a487c8c7876311ba136c4b449c989b226e626d89c0936b13644d9c4d51809267600f921f231e1d8c46e8afa931b136c26a801f1359032e27b80cb0e96200c37f497f9286178c4bf8989803e2f0a4bfc0c5019625fc54a886a92ff032c5d74943818a0e1c4a1494586b215724a1c945128523ee26c88fa9287201c38348eb8c3e159c32448078bc24f0c40187d389b613544a1471d89b21f4a383c4d909aa283a062c3870bc603149bd42a58192378a062c707054a031414180d10e3a0a24605471d89b22ed2062c0c519e21c743b4828912fd1da60628cf1175d1c761ab80bf14d6031440342a58e0e0a9438e8283152a0a2426a8bf28e3b2b3c1248bb0854b0a9405f8a950512487c8c7876311ba23aa152c2a5017e1c1654a8bae854b1c143b4871d054a0ab4475471d8e0a0dbc144871d0ec64af4475c4d515d11da638289c9177a1d8638e879b087613e2383ca150e0e1d8447589fe8ec302fc54a94af13fe1d848ff8a228ec31da43b084f9087625fe26a84d918011c1e1ab80bf14d6031c38388078bda378c40347078e0e1e8e3d182ad054a27723d1c9fd054e2762383c7050e0e135421d8a0a8e0f52bc27c87a30e0e27fc1b192bd13bd25f636c874a92a754ac14145e395fe178c4a9496f89ce2cea2f1c1a30bc5021e2c8808707f5259634d81fb0fed254e1c389530505034606485ed1bc603424a9c92b128b2a549bd492b89aa2cb2490c43b161d246e1ac8dc692071474a1b48e182ce05847cb48d99cf2057473646a78d4e4d1c67a46d98db21e3243ec43b0c020a9c5a0485f89ce2f0241ec4d5175920b60e794d2905713dc25f94b9219d16ce49085b30cbd0e1e1c384db033a065c4c5474d98e226ea344c4db12f5124630c857109210e1e26d83870d111d2e1ac874a870f065c1c385e389b625c20ccc1c703310e1e2f182830e9a0e1c0cb80c90bda378c26d85f3863a25621c3c74d032e0e1c26d8969105626ec46e860108761d9c3e085f30dfd20ae152892a8fa305049b2472d82421cb22f1c5e30e991f362f6843e8bc7178c3e6838b09ee1bc44af82828bc71f3414185e3270d0db66388b9f06da26ba3e6c7cd09b6065c3e889688f9b136c0cb89c28ecb093c99c474d89b6065c26c89c08e9719c43c692ad0de11bfe26d84d513511b9e23b8ba08d0b179470346398192179420f44cf8d2e1a440f3841e89071064201841f267e080a1a7c34f07db120c1f6893289070f6c1f383e91d650d3e76a8ec6869701d40a842698022120a0fec08b010a00aa06bd1271f0a108c89d402983fa067401480d703fa0d7406485ed233e2f8459a8a1b003e305a125c24b02d605b4735424b9f96059c76c41fd8052035c06485ed28da378c6fb40d783fa067406b4027a94e009c7c781631cbd035e6fb863904d200a40fe874b275a071c0b9835d0d520b0c1bf824b1b4631b40ee81fb099e035c9ac823e84d300a40fe8639275a065c0b9837f12361bfc37841fd805218e41a581fd069e09a49d1434f86ba071c1c9953524460cbc3349199069e202a0fec029069609a431c93a303460d740e3882b105a030434282c503f91a1641581c718da4fa4334866f04a2) (q (ReplayFast.packedGroup 6 0x31407a82d7083e1a94021836d05d509ae1678001017e11ac0808375048200241c1817306de0e84161814702824b9431b838f06da4c3413580f52ab60bb21d0c2cf000202fc235810106ea0904004875b1a2a54040158ee900e614b4266424180120e0c0b984f7097252941208e290586051c0a088f9071e094c07a82d7083e1a94021836d05d90dd608080bf08d60b3c00084f70f1a12e4a52846b04270dbc0ec410182020a0a0ccc2d5088e0dd20bdc33505862492080c2cf000213dc0ce86f108520634167800109ee067437986f1020205ec05f846b059e000427b819d0de61bc408087950706084c3ad819706b2489c6e7819882030b3c00080e502010e5e161839727a904061678001033a02fc23584f70de222b4379835907060e8433893c32a4e1dbc9ea887102020dea1d0c4f70de222b437983590706065c004819904820b0c3df41cd839a4f1c2d2437b866a0b1c16a829886f31aac35486ea86eb3ce4a8a82d483ef07dc2c8824484831d6c9e78213866a203a0dcd4f10d4a084a0a4ce970fb60fea05fc19d017d050e25794450176046401540cb869a502a05fc283059e000405f80e5032e032c066871c81c3039427989290c46183c1d088ad066a0c9c14d87d50aee47c417440cd86b21784956866f0cd2090c3d6829b0c8615b40ee40cb81ca0e0c943927b0292050c1c780c501ea090404480450086169496740bf8506032c07080bf059e000400481b9019a0dbe072838325d21164165c29723461f742b88498819b033407984f70de603940ec83f92995033627b86f301ca0b2c7c3914103b20dbc03a80cd23990dbe8a08f87070606549fc8425050a458a165c4f70906206a0dcc2cf000206e4004c0e5070605cc12683550012032468e851e8373032c07080bf059e00040dc82cb00ea4ba49a3845886db150499f42cb81ca0e0c0ca92e925720a1422c41b98196038405f84f7097212f437982cf000203941c18259032a09ac06180b705ae1a840dc90c722b21ff440282b315dd09ae0628419083e100c99f85f12aba1514090811907f60b5c774425989864ae420c80f30a820fec2a285f0817f13dc37982cf000203941c1818502e609ec27880bf250e49ec0a48143071e031412082a104d602ec47e8259091e1f6c16594b9094a0ed40fe865306d74dcc20f42cb9f0e3ca48b3909b0ab6025402d8563057b4a3c0f8425989ee1bcc12c94b903b109ae1678001017e0e3c15080c509ee121447e826a854309341aa944e84d70e3c12c8005097e47e431b812108064cfc8e1425983fa107c97683fa81c3032c167800109ee1bcc07081970e3907667c39129084645020dcc43b1815060e87e839b1da5047e5c8829681c303944568ad324261234308838304f602fc243848b092605240a1840b0a5e21dc1c780c5048200b40ec80e1297207f41fc40e195a622b4243818501c23e1c794910720ce017404a80db0e3646d437a923f105e02c42aa954681970a0c0658359059e000407284f703061bc43a5843f0d7a206c25c85d51f0e047c0ee418381960d64167800101ca0e0c96088ad0cfe060c33893c32a4e06e44388cf50eb605ec3a9836a8307032c1678001032e060c0ccd507198e19bc33481dd05aa06620c1c0e5115a0d6496084f307061acc2f385d504b2184c67a83790aee1d6c1508335030509661ac92c10d66179c2ea80e5115a0194163818301861d6c16593510b6d066667a857708b1062e03a86a68307489c17440cb86b20b3c00080e5070613dc05f92870a0605240a186f10e9610fc1c786bd0baa0774062824101961274a5c808b11e5032e07284f70de2032c7c3811fa2820336212842322c615c489440cb8706039405f9287028605241c780c5048213dc25f808b01e903161299338817711149da4087912239d2000c0c50196178c1c3828309420d3423584f7019a0dbc09b8adf0e5e136426d87e515ca1a0404383750586062c46487f727f60b941cc80730002054401081750b0e047c338818309da1bac4e08caf0175060e3d78a950ec226f208fc2c309aa136c1a6811f2a5606640d1874d1359047ea628cab0305021e25080cd06de04dc572868109b20a0c2358153010e54ac08f86e71839047e1a6837b0dc234d436886d30c16130c20b841903ce09ac68e408789b61364141846b09ee047c9b281fb0f1a1b7412c876f010d09661b78adf0e5e1f9426d846b06da270a0fdc1a31381047e1b78adf0e5e1f9426a84d9026e128423584f70972403460286dd17fe31c460340bb8f5e0b0c1a6817119e2047c6cb8d7b0176472c000865f0f1209ac12c851b259223243fb87f90c850336141890710fa0a0c27b8475019a07ec3b782bc83f7033423a887d050611ac27b81fb057b1bac27641fb85860d3435493c30ce2549c9ea85b90baa29149e582e702321f0c0fd892724fa006412c803b0cbd07ee0fc81fb0056145c20284f50665033623a89fb08ee2892043ccf1019a365c08f834d278619c4a9385d505d6077c15e8469097a0f0c043447589b221f451183638dba1e320c1c1831b1e148c2c4419986f61aac1a686dd098e506c2d982cb0da1045640b81aa8197032c06285e3070e04520b7c35714d50456141811508ea0d8c2848adf09b2463c3b188dd063a13340b78a95033225fa0b7c16f0d0a5312284c1150506) (ReplayFast.packedGroup 6 0xddc0d1828500da22d406781490fb6390c2bb8496819f3a5c424808b03bd02760678009059e00041818385013a0b0c080879503e60ce48b88f390732504c99282d90399040627b82cb013a0b3c00083970605027616780010606033c00484f702a6040404e82ca839f3e7420f40cd839e08fc11e854701e2033204ec38506b21b7414281ab02e2031c40682d51a3a094c04e88cb12160a2e497807882030c0c27b82cf00020024165838506f21b7414281ab1b2e031c1b6810101be038c14585388203031c080806901e90db60b88359070a0dec9ea83410cd2094c16a88cb01c60a6a19fc2c3069a234a0eec28504b207dc3d6806503ba0b1c47b896705d10c0e27b86f103461bfa16bc34d070a051c653824503ea0b6416b82c70bb60b5420d42d784260e1425a83410d1e0a342d442cb8de6068ca6240cf859e000427b80cf051f140c37981a3051d06461c286cb0d1e0642147c2cf0002140ca6242138c261a542d440cf89ee1bac14286f1059e00041bc80cf042606e4484896503e603c42cd824484270b0c1bb81b904b225940f9917108361eb437e41b985860a141a687bf27aa19a40dc869b085d06e61618377069a1fdc464820103fe051425a8183871e0132067c21309ee1bac14282cf0002060c06791a50b364a6c2b6856b05364c6c3ff40cf859e000427b86f106ee068c109818303720d340048147019e03c404180f3018a107c20c85db1f3a0b9c174823511060a6c8d59434819f13dc37881a3111a1ec406741b9859e00042d1881129e203c407986a51c8e06e41df85a48307084c27b86eb050a1bc40d182cf00020d340048183011e07dc12c87ad03ba01942e782c70d020b9c200823726aa0a3a0c1c21309ee1bac14286f103460b3c0008377069a002403688110596125c98e94f103061e6442442cb876a1f6c2ce8e9701e606e2109c4f7097e1bac14286f103460b3c00083790012084c04781f704b21eb41a881dd00ca16e4163865b007612041998681127e0354147c4d5141a461c26d89ac84b3023c0fb8241a3be0902109c4f7097e1bac14286f1069a0b3c0008213058617143df82590f5a0d44100869b0fed096612c85cd083d0a1628885131399084e1678001001213dc378834d06ee068c03684bf0dd62044109828506ee106c19a82c5053207f48fa8148850b4f543d686b30cd2077420b92b9083e0ed426480ef24de126a109c37726ee468c10981df04b20fec078808501e64b3c20f8f9d172109661da8285048345dc30a42138186022c20f84b707f501b694593cf066a01b496f421185aa16a20e6c3850586224c9b581f3067245c41298007295106562319545032a105a03cc08303ea01e20cac44703cd064624c8d2683070fec0b9c0f30d49051e044890c8283238446c40e582ce3f22067c4d509b62642066c2a30476047a004c009050502fe863808da6c63d82004c2cf000203940c88183011a0b0c00480cf019a36bc31080bf08d60e0c2508141219e051c0b9900d08d6459c42a847325d244a20a3c7d101ca051c1c780c50e5a0b5a0a0c2cf000203940c88183011a033400480bf08d613dc0a084bc8307073414741418306111c3358467299a14543e8891b019e03941c18d5f02820654261841901e60e3c0ff807907de084426641418ee2047a046c0bf08d65294066800909ee12e4167800101ca20240c882c3019e36bc3108383011a0504147817384f63cbc18180f304023ca435292c90006459411081ee8283039490981d8811b02fc23584f70972033400494a5228220241678001019e03941c1833902e605040a3838f018a03d479486a503fa000c49791072a9e02320c8c009019a246c1678001032e03946d780bf08d613dc35094c5299a060ca6584bd031724bc0ec417388d621549748172830723b40f3872310310336066828282ab3ffc239911482034b3c19a82530f720cfa070c335105a1262066c2cf0002039405f846b09ee00241678001019a03840ce86ee81bb524c8044009859e000407282cf0002040406e80bf08d60e0c0aa88ad032a0dbc14786a102e61e340c182830706002412c418388d613dc214417388d613dc25c94a507410556167800102020374065820b017e11ac0e6818b0f1a084c355848d15a619fc30886130d4619ac141846b0d46195468c85f108a2064427b817308160ccc9d980fb0b4e05540278463097a0f141208183059618cc176c8e317790b2e772839b2225084e141818b017e11ac167800101ba13dc08082cb0942084a165c1cd0d4253341c184bd011e0dbc1fd826b0a8245da135c5910b2e0192120cf611d56244c857418b817e11ac27b810109725294120818b03b107360f98add028e050412981cd0055090608080bf08d60b3c00094a509ee12e410940dd832e03720bdd2e905960a6a06ec2cf0002039413588ad02022b4c1678001091a184405f846b02f6184c35587fb07061dc414b832704a603749e7878704820a0a06ec2ed01ba1d42176cd191ace1a8a135c2cf0002039414182cf00020e0c135819509860dd400482ed064e0db2214d4cb097a0e86806912908e6459a176c3830012065426182ed066a0db614e87dd235a105a176c2ed256a4ae2176c36d257109ae135828282374f2c47f811a84d70dd41678001070600241358327052e01cc9678141071e))) (q (ReplayFast.packedGroup 6 0x4740668688823b03340cb89ef04b20a0c0ee828b019a07ec27b8365158a0acc3f9831508761d8c3b38b4709aa463c3e08b6315be04745b4428b83f603345a94259819a00041c389ef04b2000406685e305122dba12cc0cd03f600045a94249855a1ea2066c31905160c6412c819705060a841af8a6b019a0b3c0fd89ff177a0b1c568804904922c4405b81b706222dfc18d87e114e10b1e33b828285430c640fd883c851f1064202828e84b3136412c428fa88a12bc3c181fd106e06da146c395022e213a145c1fb122d096618c8bc103f7226c0fd4253a8fa07cc1a341fb89b2136c0fd42378ada0c22109c0f100050846224944a83ff0c94a8f41f791a2077e0868111130d077606485ed06ba467a0e7c4d903ba0a0c0e7800910062dd20eec1cf00121a220eac31913fd073e26c84db039e254c0fd41cf839a034418c8bc0839b136c0dcc319131504564a1811513c906c621b843b163906ae2d1914a83331aac1c2816f01d2263c44285b90bd20cb401d87a483230df4a11418b869a17120bdc5dd0e4505c624e83ec82df0304150414b82ea20e2000c2cf000102f605e876482931aa4460414784160ffa096c3551145046e0ba8846803b1ab400e41198b0a002a08ac94311e1040608094ab04c23bea080d063107e432a067c7ab0aa503361af855c81970d7ca0785d5064103164d688ef12c102ee4f689d711de27ca04ed007227e11bc88f4079915642f41168ec8805f1aac1c280e906aa032404e95250fe1002601780090d560b3c000838501d20a0c03c8433013b0d5412680c9016e0a8413b8659019a00aa03cc2cf000200bc27b806f01750026141802f06aa0b3c000824d27ba13dc1678001001200bc037811509b213dc1678001005e0a0c4d9806f0f9900be14184d909b600bc03c809d152a13546038945180902764e08945138501e6062809d00f200bc167800101960d5c54a80cf02dd038618e8712819f13541b28c0515d64ab416e831517160df40d38cbb0b021c4a065c4db09ee1bfc4be89c0818b01e40628a951079031603c8916817700240d5409d89b2002404e8a951209027603c802f001213dc04e80bb018a1b6451140c58e96289a05dc0090fa5027603c800909ee1b0c3e9874b144501e626c81a3005e54ac4dc402f805e0a0a036c44910f100be167800100da13dc004802f152a032c0d5402f80da0b3c00080b7001213dc0178079035605c41ab8d97018e29ac17c81ff01c60b0c27b8505053612fca5c800503160df497280b70e92218430a869b061901e61be8bc8805f01b401794a509ee00240a982cf000202dc03c81ab06ae29ac17c80e3018e141404e80e3051500be1678001016e13dc004807903560d5c53582f9018e00bc28182cf0002038c0368505105602ec04180f4817752e427b84bf0b46457411784cc805f0b3c00080b709ee002403c81ab06ae29ac17c80e3018e00bc28294b8805f0b3c00080b709ee002403c81ab06ae29ac17c80e3018e05e4036840b0176082c04181f512160a6c25f882b23461f740d88f291f0e3b7484d9167012a00bc2b18bd3015f1d0c05740bb859e000405b84f7001201e40d5835714d60be407180c700da027627b8505097e20ac2d1915d045e204203cc2cf00020ddc1a6839300db01b454a84f706f200241678001035601e404e80bb05860ddc1a680c503e60ce48b88893105a0bf4071886c818b0b0c1bb834d016e540419f86cb0d221a5c992838f009a00ac47f84b4817713dc167800100da002454a81ab00f20b0c1bb86eb0d7607cc19c835322e102761618377069a02dc06788b3025a084c308811b10c101e627b800900da2a540d582cf00020ddc1a680b7013a127405d94cb02a601e49b2836303fa120c1fc840101de4ba414b829b066a53b40cc40bb86ee0d341bc8445019e21dc08080bb018902de12980df080a02dc05140cd81c6075204ec06d00120334167800109ee2a540d5834d06ee054c03c8363139101e69b283790dd64f0c338809d0b721aec9e582e905ce00ec16f82530056038c0bd8078819b13dc004806d152a06ac167800106ee0d341bc8445019e084c0a480c50176145447f882d019a038419b81f50b0e10143db40bb842602ec2cd40c584260ddc1a6814705ae03c404180f305b203142c3802b0efa038205dc2130a060ddc97784af288a19ac24180bb02320b5424c83d882930b3c00084f7001201b454a81ab069a0ddc0678503020219cc977814909f2136426d8995088226f20a4c0090f36463c47d84d909b6047e91089828203084c0c894cd0421033e1bc86eb278619c42dc85d50076027435d93cb05d20d0408c82530056038c04181f5197d02769e185b90076549c19a81d501be038c077814a80db027403682c32972529427b8379059e0004067850311661a6437983390fee23241a681a3094a171414693cf11f2022c8ee40cfa94a0024a5784f706f20b3c00086f10dd62104a3181b880db002404e94a509ee0b3c000806d051e52e404782cf00020024a57849d09ee1bc43758841069a068c0fb825903ba1a04a35869f230e0b1c06a82e7053608dc200406da972529424e84f7094a01b41c2850309de1bcc10980cf020203c407981cf0d4a390c08f4101869a05241fc94ed0a8a0edc1628636819f404c0a48e43019d01b637886eb069a) (q (ReplayFast.packedGroup 6 0xf44189432d86f240047f883cb1ff10c4e1ee8fac85bf104c2088fae859706944c942bf8812113c0e742898c6a45b20fac4e7132506661c2940c81d31b943b6406f80e24d1a017c3550d5624740b78385005e09340cc80e9110a473c14b83610c220cb42f781f505be01cc456806f03520a2415f8bc1130625244ad89bd13420ad421a81351fcd0afe48e802f03320e140b786ab01d222148e786110bde09341aa8361065a0b7c03781a90512138c48a89848513139c03781a902de1aac1c280e9110a093414b8199005e0d5448e8361065a0b7c0fa8bc109ca2a3c1898b8880df05bc355838501d222141268297033200bc1aa891d06c20cb416f81f5239e18442f7806f1ab20afc165831305110cb61d5832c814302841a0444392464ada1c1c4e717b50de61c183dd07a23fba09cc37902722e0a220c515291110fe811829884ab0a5c12a829a887718fc375428b85160c6c136428da1a21894869428b85160c6c146433f867e10ec51d8a8e8877170c2e08a30867f2fac51b85c715510b7e1be93ee834706a40d1833f05bd10de09b8fea85bf06a400082de88670df446d442f881e4a0c9a582d883ef157c99b41df83ee077c4ba411196de043408842dd85ba16ec75c83c71d8910a62c788c283730d3c0dc8faf02ba3fc20dcc3cb07ba06e40ae8ff8803b1af48db801d1085106e2f38608851f0a3c0d2898a87ff2504a8c899a87db253c4a5831d12b224c455743d98b3a23cc2d143bf93fe262458843a1a01e3b840ad8fd087370c745de43978bd6107a1caced30846396a1b1c4932781036606c896c80130d8c0048bbe815f02bc4e58a41003e29d2057ca4912b22a9c05789d087270ddc538429185220c221c3c38112a10d9e1cc9296853f0d9c40086f7053d0e0e8008ffb078e3fca1bdc31d062e2dfa1bcc139026a28121bbc31d062a29a21bac07528750dbe2fe8b3c86db15fc19d436790020d9c1ef83c71d7d0d9e75983d321cd0d8e004860116290cee54689d1154e0f0452441ed867607b21b0c24f016a028c20388a086bf0c645b7435b89d60cbc12682510daa4542088cb6f0222269a1a9d0db292e4352150c2a12a923a8a150c7bb07c60f5c8514283833e0a0c0ce82a0869f40040ae8fc0869b0d347ca81671ced0d360b0815d1cd10d1e7e8815d201d021e043816d02d63972028c05100ae3dda16ec07b0b760f4c1ef90ee858f0a3c141c319051a000416f84e70506137c27182c7152a0b7219fc4e705050ce62cc8244866f0004379432d86aa0d042c3883501820c0a190ceb51d960f1c760430d90a22254316863522d10c0e1928fda85fb0f7c17e40298d52541c9e191c88003000401442fd8002319217cc00124090b7e0008c1485bb00045f342d98002110a16bc00109550b2e0008b9a858f00045fd42bf80022eea150c00117450a3e0008bb8851b00045b5428b8002296a144c00115490a0e00089b684db000455142598002304a0fdc00117a9073e27d84d2839b3ebc0dccfc107963ee20dbc6df0e9106c6008800f02de03aa0cbcff92a5240020bcc69903f505c60e59198823b028c0fe411788ca0fe4224834a81c3126414e40d18a8a1c52066c6ad0d5e0192065c549178d031e2a4823b0b3d02ee0198535057d02be1b2834506cd01261a78171009224cc1ef90fe80930faca7f40098c0a06c2000c00909b601244bd84db0002136402489c08003136c05782832a560004024826d033a26ec4a385fd1b7e04d418d898128c62562057c4db03720126141800902f2073402484a109522da41448b588093073c06580af009205e400480bb09b223bc5b840bb817601240bc800909b22b1a05dc0af0092073414180c7000202dc0bc8009032e0e543f5828d184e034408b81b727d607d414d84d90bf627c47158b48815f01240bc8009019a13645bc404981960334141800102f200240ee8197100602ec1418259039a200c000800902f2032c05781dd00920c5407088ef1689038614180b7018e29740db87e101c102be14181dd09ae047440181a3019a13dc0574259839a000406682831006032c0d181790012135c27b8315169602be37880ae839b05e400481cd09aa13645b241cd8506200c06581790012073412c84d511de2d8212cc283000207740bc800909aa2b020e6c0cd09aa2d9a0bcc3190197068c26c80ca81a30d6c8cf40cb9782034406580090bf1032e41e84d7019a0a0c00084f70de207345e080af818e02dc178817904f6032ca16940f14ba1544100865d08c2045c0db804f015d073614184a929460a245d240afa20e3ca44188f87012a00e405781f0836317f45874001800206740008387036207320ead1ef0c8506c60cb8001800206c426d8946800300040d889ef034607540d8c4d909b606c412c897083630964145892b0bc60c6414181a305420a3c1448b131616200c0d884a906c22c3a147c1a3051d0a862f181cf06322484393428f8bc60c64586428b84b2033414584db12e50a2e12c80cd0bc6068c18c8b1484b3136426d801f04b209b606689c284b3007c0d180010506033412c826d10060c645bc426d90062f1212cc1a30002033412c826c8513031c147426d819a2efc300843b04d9096618c828916e503360e780cc83f7218424a40cd8012033208ec31515750336066811d09b22dd208ec0cd16de) (ReplayFast.packedGroup 6 0x52607180df003a001c024893500024f7c27482870f2611141c993e307221ba4338866726da469413583b70756512c09683b10c6618b4808816522bd04b644b816d02c23fa206fc0df01c6001c089c38502da22c2071c0e3003a19dc000835d0d5213a43c98445072619c40f6809704ed038e00e8001000e067c0d293df06ba49f41cc815300ea19e41fc86710586074c17340df803a001c02489350002067c43f93df08d24d0c232831f0ce254fc0d486b301fa045c38f815303ba4ec494d801505421a0c34e80090136189c1af401d800e012449a8001034a4f7c00e856b0b3a166c06f943b25d201d49f093fd01c603f6444816302be05a473940e381be001c00e8049126a00049ef856b0b3650ec03a8369034a4f8401380f525d212ac2ce83b10c6608f4137834c81bf001c024893500024f7c00e856b0b3612ac2ce819f10fe19dc1ae86a909d20edc28080df01c603f408d85d70d8204b49df40fd875606d40a780f5039222140e583892332087a071c007000213a42808049126a4f7c00e856b0b360edc2ce819f0cee06941ae812701c606d409281c901e9038e00084e90d52046c07e825127d1037e003800109d21404024893527be00742b5859b076e167433b81a50d52037c08d8825059209449f4812681bf001c00084e90a024f7c02489350b3a067c1ae81b503ae03d40e488690d66099200ec35d01be1af4360800707f207740009531009224d49ef859b0ace0074250819f0cee06940a481270d3a044446781df0296044c27e80e282270fe40ee82a1055a10f40d281270d3a03bc0e482f702062214089414b87f20774093869d05420a6c2524149800e0fe40008049126a4f7c04f859a81c7001c1fc81dd0c9619dc35484d3129a052206fc00707f2012449a800127be166ca1e809f894200749fe409b87f207741908169220244e41e39124800f0004003835d09fe46dc07a826f01821af42dc803b09f61aa404d92d9034a134c07f85e9245a19ec2eb806508fa007417282c50f3a11e4480401d8af215b414f4007800e073c04f801d01c60eac06f824d0cee00041ae80c102de19648cf84ff0bae20cc35e4007803a038c06f8001035200ac0a585f9003a038c06f802b0296001c0e783ab00020d74126819d0cee1aa42c385db052a06c408d815309fe05020d8c01d0296027c06f824d033a19dc00093df06ba144c28d85d70d8209cc65b824b038e054c2ce841c800f073c04f801d01c60eac06f824d033a19dc00081a506ba1aa409381b10bb600ac00380ff09a610242d686c1049609ca0e7c4fb0001027e00e80e301be000433b93df095a12cc497829f126a166c28d840909f60eac000835d0d524b6425e401d8002007425684b30d1a000400e835d049e0eac0cf86a901d6027c27f84fb039d093e14f89350002007425993df0b36146c33b835d0d52006420480ef09fe13eca9281cfa5b21af208ac115026e0c0200ec00106ba12f41a081cf003a03ac0388475003a000433b835d0d5203bc27f84fb2a4a46dc2eb840909a648b422784b1016b0b740ee401d80020d740bb80b5049e09c429984ff0d7a0b6c00e41cf868211d400093df06ba1aa41978331039e02d404f865909fe13ec35e84d3245a113c33d84b108f246642d1829e839f0d0423a8269000203ac03881a90cee0cc414f82bf039e0e2215fc93500020d7435484eb0db646dc2eb885b08121b3c26984932829073e257829f0662073c334800127be24d41988677034a1aa409286630b461674258851b057d073e000829f126a19dc354867b277e194420481ce897b13fc35e44758042006c075424b8992102408282e3277d091e1358246810f0d34290824b010e189c23a44b5818212d225cc46f010d07260e484b5a3ee09a2257c35d0d7a13fc00044ab835200020b1cfbf1f22058c7324049809210040ee44a99f4a3cc42128fa8894b04440ef82ad022512860ee85a30091127621e81dc891b0594800448b93762c9421e899e890307344678111087a2c9223bcaff16a626645bb447580024f7c23a8137181511d600093df143d11ce1cd8aa688df05740b281611ccd116611d85a2883b121414f43b196de0c645de439f8a021af423084ba87271e4c3598286870b3b1c0b28e7283a7071c0e985a3252e0a7a1c1c4c9089a22a40154379876207720ead19503a90d0e09b8dbf180d098638682611dee097c78d426184ba0984825433986f60e4a18dc3590dca371a18bc33524fd0b2e0478338833b06740cf82c6853f0fec14f81dc85070e7c0ee41fb899e2d520fac5e50c9107760ee8bdd03ea0c6c5d241f5835207ea0eec1fb05960c5c0fd81dd03522e940fa86db10fe12ec3c6828283eb2f6c0fd81a503e90c5e2728bca85070c645ac41dd83f607740d48ba483bb0e2c0fd81dd05062f3c501834315b20c5c5ee84df17b61b6c3a488b6868707ec0d29387132617b41c1431786ca0d0c18b8a81055e0e343b1918f23064edca0c80d5084a109c2fd8605163e0a6c95290b086370a0c501831d062e2a020eec31b132607745ee81fb062a0c645c08b59070210741c1431b834a07ea0eec4e717b60a0c50181fb003e2c7c0ee8ad911de2f5c37285e10d890c5e1c58319116e2d640d3801f163d0c4e18d8317167d073618981cc8683067c000431386263eec1e38fb28627))))) (q (q (q (ReplayFast.packedGroup 6 0x493c00583ef1cfa0a548134341a49e409c941902e86770b6c524433382a60e6493e88568663105c197cd3108310cb60b18ed6859707cc16540c181821a4c20d4321a232087c87a431b84ca092c87c430d823204041288260860722142934301a16a421c106904885fb4204854820d208102061e2808085b30f1416c42f7878a4caa173c3c5074d0b7e1e2923e85af0f1416b41dd878a0eca03fc07f03b90b761f181dc85b715fc0ee42cd87ca0772162c3e103b90afe21c81dc854310c40ee429587be0772147c3dd03b901f603e81dc851b0fa40ee427789460772139c3d703b909be1ea81dc84d30f4c0ee426587a20772128c3cf03b9093e1e681dc84970f2c0ee421f879207720fbc3c703b907b61f581dc83c30f9c0ee41df909a4e1a0bcc4ef02f1075e365843a83a70f7421741cf80660bf20e6c05b03ed034631d80d0819715b406541cb863600020e4c67d000106e63a28000819b033419941b5863a2a320d9c31d06320c5452741b19f860b7c77741a9a68254a4024419f98162ecc57788ef1821066e5738bf917e623bc5d4417180361ef20b7c01328a505a60b581ba82c70f6c0ee414ba54a08fa09cd2a3088a2272091c2b505660ab4514411b894e077208bd1b7108a1ae208ac25f0a7a09f415c87570eaa1ed430e850a821f16d426940df90d21a4c9169435080a2182057c30d112a02bc14640c18f22106a057c8950c5218bc86b40a78ace13fc40e84fb0966166c31d86b90d8e116ca25409f8112020c015401d8042048a009c0130036024200cc3390ef614a200ac4b308c207749a081cc800f001c00093df06ba1aa40d480f3003a13fc27d91b712be1af42eb8019002a027c3c683b0813f000400e84ff12be4f7c354835d000e03cc27d86bd236e175c00c80150352069404f8271014e077425d811b262e11cc04181c7090250f48f2409f8d520d7400093df000e03cc00e84fb09fe257c35e91b70bae006400a952503520d6c04f80a7811e11ca04fc24d0c3623a45f581dd097611e426e84311656300c30288cc803354941fa85a308b202240418271039623a408d92d90975005600e800706ba000427f86bd12be46dc2f485d709f603cca92819f0d52027c0538015095a12cc33392d908c24d040ee819b081200640108151061202ba00ac09f003a001c1ae800109fe1af48db85e901e606a49ef80150366127c1ad932304e219ec0e38338802b027c1ae8001003a13fc35e91b7000e03c407981a927be477c30d943d049a00548cc8338813f0d74000801d09fe1af44af91b70bd213ec00380f32a4a0694354809f04e20c0c47481ed25b248b433d80c1011603fc17240c186ba000400e84ff0d7a46dc2f484fb000e03cca9286a912be027c13888e925b248b433d880b03da03c425d847908f615ec03488870705027e00e800706ba000427f86bd236e175c4af84fb01e2067c0d293df0d52011404f823505360304143811b0e7a037c03591e50122071ca1e40df83ba12040e381d306da0d1a060c0c1000e03c4000809f046a0a6c0ee801d06ba13fc4af84fb035206949ef934109760e7c3c681cd0916043423b40c1813e07741ae8001003a13fc4af91b70bd2175c27d819f03661b3c2498363073e054c057c1b9065a10f409c409f8002001c0d4808f013e06cc19c409f800200742588007011e03c408b401d8cee000404f84fd10fe001c07880f3033e06a40d293df06ba1aa400e80af0112020c047838303ba07b48cc827704e2014c1c980c1076217e400a861b029612a4166843d119d02be000887f015d030600084fd01e654940d2835d0d52010c09280ff00420ff2057c00701e200040cf81a9015e001c0788001033e06a41df8015067102be00081a527be02ba00ec00110fe05a400e8001013e13f443f800701e6067c0d293df0d52022404781dd2682037c0608163087204540878c07141a2fd42fe8342822b3ee47df83c91f5d037e09380ff03da466200ec001013e13f443f800701e6037c00e8115008605a4041817082d3001c0788001022f067c0d481a527be11cc08b80af86720c7400a80ae822f2ecc4ff81171785058e4d889471386045e09b8128822b00743388468803b001c079809f000213f406f887f033e06949ef835d28a60074234866d0d6609d413b81e10106072a06fd52506ba1aa4010844907f9027e00080070a0213a404f808f03ba4d04aa740c197d613745ff409f800206940d4819f10fe4f7c003895f013e11cc0788339002a030419d831d01af13845d640c187da0c74147409f800206a404dc78d0a51021e1b785ff117100760608089011601141cc827103ba4d042d184b5049a0734196861b02be045406b400780024f7c1ae800710fe067c0248935003a038c04f84692686119418f953f0d66026c07781c9010d026e00e8001000e027c23284692a7e1acc338831f2686037c0cf81a527be03d40da8163022e01d40ee82a10d3a026c3198b6f021a26ea0b1c677003a0004003809f035211a4338934327be067c43f8163004d021e00093df0e3e221430d80868293199c67040e387b2012204fc14901c600740008007033e21fc33b93df095604b40b193c30ce2118c223880b11e6027a0b1c5290bf20ec40a5824d285207cc1be843e8297052c0b182ad15fd058e57e89eb07822d320a5c319077d) (q (ReplayFast.packedGroup 6 0x1548b086cc806300c41118080837f104c0adc26315c5055e17c90f8822304442a285950b2e0c040ab8239254a073c127815b037e48940e641bf8222165c0ab92a5047215140ad81cf049e0c042ca81bf05ae1b2c0e6c1cd0c4e13fc12c41cd86c63b320dfc5490222002c2a3859702ae4a9411c828b04160e2439c87c5049e0c04297864d05a6199422887de82af0c042a48111001615142a385950b2e144410581bf21ea453c847803f27561ccc30e81cd256e0bbc7658f7d17b2055c1b681da839b04442a281bf0a8e453c2a4800b041643d401f93ab0e66187484785950b2e44640318c45056e28f41e941bf837e16542cb8511066e4adc1d24157839a3b345ec82dd22aa055c89d4343a0fa43dc0e68f64866f1524088800b0a8a151c10583370e8247cc1d590a4866f04442cb820b056f429483890b1043e018c3d08ef92176498c7f382f1218a121c68c41bf841614bc2a3854502221524005825f037e1cdc3ac8733261218742888597047a4adc1808595056e223c15c86272236311484842b78fba35cc36586c304f60adc1c58343066e41f4841821f09fe422a1a1cc45223e447417a85630d1506fe1d5954d037d0c062a48111001615142a385950b2e14441058343047a4adc8a990fd2126431c89083ab04be018c39984570c3a0c048ab43d384f635cc8a643438222165c11c92a50685073e0e790a486870d0c87e43ab807e1cd49d590c304be453a1c4c00b07564eac145436d8d961f72127c24f21e23abc13990e2849f0db416e824f22290db675d821f1d8d056e0ad90f486c70f4c87b4301988a09ec6b942f99d9e0b7489e41cf9d42093c858415ba232093c76541118a8a151c2ca859707c204445f581cf04b2058c20681f702b60a0c1f182590d6e1e4c5ff41cf86da0f842ca859702222fac2a381cf06020be4079838885f303cc17c43018a92151445d830d15ed0be612c830105f1073e2cb83e10b2a09641b681cf047213fc1e341cf86da0f842ca859702222fac12c85490a8a08f407984ff06c6073a1b6c3e10b2a165c0888beb04b215142a383df0d6e1e4c97583e501e613fc1b643e581e606ea1efc5970b2a223217cc25909fe3ac417c827717fe1e4c60541cfa1d2444c12884ff2201056e89284ff226104462ca83e10a8a15242a385970a22056c12c841f0816082c07780f30222058c0e781f707be3aac1e38e8d1cb64a9408a8e9a87bf03cc07783df09fe39647428ebd022a0eee9528e948223107c079953902223a7473f825f15ed044612c841f01e655541468111060309a414683c709fe4392088c259077647943c9835d05d604447d884ff1f6d056e2a2859507c2096420f85470b2e14440798301077647949d8879306ba0f8c7fa8fb502b63ad21f1c163052a3b9427f8ed687c3165c15f43df89fe03cc0c64301860207dc1348eb4860343a414a8ec085fb0bf40fb830087bb191c037829e87b7023c9f241b98ce206e21ecc9db142623bc50c415f84a2058c7568e612762057c73840d981b224f21ebd4e722f90f5687e8ed3059a452a1e9c24f052a446a0fdc6df03f50f4676b826922490f3e562878d15d50f3657184e315f10f2e1a294d486df0afc8ab860106dd0f1e1e383c983ee09a475c43c79d8a0a54877428b85164474767824f21f1028605084d2878b0a54146910087831474288853f022d0ee6a1e9294876714f42a190f48757002ca6f803f1d5d0a2e14590ed04d23ada145c29505150e9e270839f89ce30121c4c389220e450414a8edc87130e2487e828d1d710e260b182dd1da50e161919200870745048838295051e07dc76e915d249e44a21b6d11306c71044789435fa6d2472c2d08323047248021adc63f0b4506360c690a721760a54751434d8b2a329a1a1ced3049e4482144c63305110d061919302862718cc0e7415586fa0934919409d813a0554238846d1ff10be608d82f886230c4c531831114a10be61418eb085cf3dec1628f6485af43ec88f824f1da10a2e76181f71d9d081e103873e84db257430388d684673d1c14f41d78ed60d220c6c18d051a058c74e418d9d420b748524071800e2262000c0711cfa00040b6902c81634a740ee4071a04e075c005818d000240b407880f31e823bd404a8039081e08cc310842320520fcc1a0902f0ee61dd431791bf0f2e40c481c80b105ae096c228845300e108ce005818d0846074c81483f3205d075e2358212831b002c000902d02c6409a0c5d53f0e9d01c67ce90348003075c136902907e239f4000807102ce05847cc8fd7031a4b32000cf4103ae000481790270a6a09b481483f11cfa00cc119800b07721c2c8da82f708a2062c2a7423383ae09b481483f11cfa0004119902e84db00041d7829f042600041d7829f03ae023c00083af053e11ac813800b205e09b47a0805d18ea03cc77a426d88d6000481780ed1dea31d403190190eba0d320ebc001205e002c14790268003000473e83f5068640a481381f700150006000800a8317103c77a816702c23e649638fd6800340e427f835b207209641a1902904d2062c10590270066015c04084210e161c248198001236a48f40eb90370ac207742358435265a0b9a0c5d22b06b640e414580010de6062c17c826c86b70d0c814835b204d0d760bf93e086b718840e790310c760d3621090328687) (ReplayFast.packedGroup 6 0xae47f8813b0ea907560d48621043e00e40ea800b0f1608ec022924f04b64a5c8418f711ff2025413e813b0eaa0ae20eac0390352188412e8f2d0a861cdc39d87590eee0ae41d68281082618ec0ed41a9809209bc03581a903aa465411f8646835309bc024806b01e203cc23b8419254a06a489791950992130c202849508b2119445380fb0055040692781010416135407484ed096218fc11f84eb0ad6055c95284ef00fb063424784f120fe3ac4881807d084a08c47b380ef1e1d123e2358ec72116044c3e7848f227d13c614a8ed9084a0bbc72c407f80fe1f2a277d10107c644e2080c4d501d213b4258863f047e15ac2d08549020203cc07792a5053600947ac8a4889db135407484b1070513ae07484d50f4e151c22686750ca24ec424a407f80fe00fc75844e980163d24212906489ab15ac0d2952908ea151c2d092a5249e47bc26a823c89b74ee423a44d9a25a44cc31590b889af159c10744d5a68611d41718170899f146c2888cf5070e4752266c3990971124e7fb81f720110dbe107856d0ace0a6c249813d06de2ce2263c07b28f607b41d040af815e0a6c09e8b38895f0a1c8f3431b863612bc14781f7225512be8768265221910ae85290a904ca428a1f2d0b10496429218dd147063644721a4c6290c6a42b2170cfb904963eba11fc23f05c20f9211fc4af06920e2c024842b0d660d24204838b254a4adc89794b1120611149a192a3299208fcaad44af86920e2c25744c5881e1c6225fd13721763de4618908a88570d241c5842b087618f42578475009203c495284598536069422c8f590963046c1cf44afa682012222cc96f12e110ae1a4838b009201c495b434988120e2c2b585450c824ee41a4924f2a5211d48f793b1001e12e424a81a501fd0f961c5826e82b30e2c127838b04de0564078838b0446017a0acc0f1071644547bc826f04460562170c64100e2083a050c0f10446028488a81591ef10286078857d07ca088c0d280f30812001408d8459085610e421d84af073e4d0c23a88a504f2129422280430cf203ec3cf82e128d61be4430804d01410e7e0d2839f135112be2b4856d04f20a6c1408b2c88570694079842b041e168c258844500e20224913816917c5116611181a5034603cc4d88bb3062a0c645ca8b69095a0b4c10785a308b2302ca1280711bc60c341568ab6895b10ec24843498c8246920b4c169036109be13784ac854f0a9c25742d7883e106432084c3083906060ce8366821f438c872811b021e0a1c1508be2821f438c87281e121ce428c11190eb0c5a043c169827925d5043e872824f0236113487181e121ce36ec6de8641039a0b5c9a1827908ea129422288a5008603ec0c0879f0df2043a16bcbe3082203cc785424f849e0b5c12783491d6207dc75e4349849e09a414a90e485f30d243b5853a820309d408042d180160b447df426f85f2078413742f985f209440b190e685f30be4879434381323fc217cc21f222d033e87b90f521e609bc95283430c3a033a137c4ad04de0b148714025831a009417c94da897b512c12b44b582ee4672215c44d041e0b4c3f742b78856251a0abc157056e3b6c14a910489671134a6344b1841e0b4c43942a7854e09440b190a2854f42c410f90a48247048c51682a7148112be85990bb03ee429a256c4ad21e2439413290fe895b12b488a824b226d12b60fb828f224512a600581f7208d0c06a589294858f0c04163428385060b1a253c7e9058d07ee0fd82c6836f06dc16343e387c60b1a252d543058d062e0c582c684db09b416344a38e9e0b1a1c9c393058d029e05382c6802b005416344a1aa7e0b1a074c0e9058d127e30182c68927237c163439187220b1a245d151058d120626282c688fb219c1634287850e0b1a23dc7c9058d09e613c82c688f31b8c16344778bee0b1a23ac793058d11c643f82c688c75504163445baa660b1a22bcb55058d113e61682c6889b13a41634449895a0b1a21fc4b3058d10f625882c688771b9416344398dbe0b1a218c4eb058d10be36d82c6883b1404163440989fa0b1a15fc2bf05422faa038c0710a7d0ff616388d70b5625721a9d34f0d9d0a261a982890c62452a1f6c4fb058d06660cc82c687d74ccc4aa43e998a2495c01843e7a4fa3ee21f2cf5d216242f4213822321810f862b3885b22ee18621efc56704810f4e43782c6834b069416343ab858e13a42bb857909350e96797816d2ab10e2e27f82c687133fc47fc824b20010dc614c806f052d0db62a2837086c7204c163436181e23a5a05ec0bd06c10d6e31490dc841f168c088859a831f063c1078000831f08b40c7420f841e089c747433785d64d342de43219bbe42c4190821521050c868588221045a08bc0058ebb073a445a188c8eb0c890b1e0d182c6853b2e4414e42459dca454c1349130809708f4122804b28410c06226874e819b164c320863f04ae033217cc28d02c639fc1068e90856f0adc0ab4101820206ec5714087810e231211bc5a10e1e08da16bc28d04a2058c75642d38b4604448d242b7851a058c75b428b8836541a141c3f50a0203cc261841884c708e467e425984b2058c16290bc84b342940f090a884470d6c088929a821f028408741b383660c4210bca31050628ca0edd24f039b0734190816304a243a20e6d139220207dc8924055842e))) (q (ReplayFast.packedGroup 6 0x55e11682211cfd04fe35b92a70c8d04ee087838b0ad6083c3228f5301ea41a49468140826b04d40fb82951d3d04d674e8269214504c685b81f72155046e25d810f821e04c408d81a307620e2c09a81399d5618cc7694135887e0694093838b026a18cc0724135887e0694093838b02ce3eaa08dc1a3023504c621f81310267069409341318716043c77281671fa9046e1c594710a51043e047810b834614a2084c63503a503fe695841e81b7042c07f826904e644e406d81088217036c07f9119051a0f44084c38b048903fe06d8ec11d9609441e8838b1dc902ae0d68109015602a437d873b0389036e06d80ff0716042c76582dd2271042e1e2832c82030a5c18840ff81b60f8c8a940db81b63ad488493b102c23fd207ec645041d036e75a802503da0e2c8a940d581aa09941478fac81ab3eec0fb8fb2819f05ac7e340c787ca42f2056c9b1128e22f44e140a1a6ce0df412a409383460c2419c4087965e2c3415a8a4680bf111407f404180ea12e2012c05f0082009404380f1249e02b2043c05f004a021c7b38f79052a3962043c041273a093a02fc04100be021c2b580a105de024a050c041249e021e02f8025049e03c47b8821f1ec9017e020802502c60a3402f824f273a395a02fc25102c6010401280f1249e3d8a020c0250092010402f816303c203c47b4405f8082012401280f105cd010602480251232012401280f11f060a3c7b3402581420094137806b019e021c212919522b60a3c88140258142493c0678087004a108c8724025854e0284012805f018e033c043804103ee12a410680b31115017e067808701aa15ac2b3805e819f021c06d80cf0ad6159c16040cf81b6021c85d90f1004a028402080c7001603f4067911481fb036c92780a081b7010404390f1014209bc95b81e501aa12fc30e87ab217644dc10c85590a6a15c489d862b0b05033e2aa95668143035405080250092093c2b580f5019e136c1ae91ee819f0124a94824e814312e402493b1049d021e06a8087009203d40498163051a057c0128049049e02840b28e7081270094024824f01ea024c08980a18ad6544426d92c68127012412793b101f9021e05080870446087c0508087012605ac9278fb88127021c050816b01b5021e050802500820354021810104de096403580910416042c09f80fb0056024c06782c52292158c82e8185269a4adc2219195089a133c0439144819f010c137806b01f600ac04980910416010406a80251b8243cc2ac905d030a4d3495b9195089a122406784b500e1042e050813b01420404162848c8203493c0b281011fe2087c7fc410180860094aad8111033a0694913934d234a09e2050c02502c60944050924f084a135c87540a183c2058c137806b084a46548854041804a010405081010216058c0f08251210241ec2b586b709b60694087816b1f41043e021922702ca3f7a085c025020241f4162821f211a420c2b586b709b606940b58fa30086489c0b28fe08203040483e82dd1d2504060b1828d1d21028605092a504dd036e7d782c51f810286012856d041d010602088590082028414780db254a425206dc04101420a5492783ba8167150c12e84c481430104952907e80830094137824f054e036c059907f0f6615b411c807d207e167c08581a3008222ec20f81cd03760c340508acd0a4a0702059c0db049e0a9c137802503ee42143d9856d047201f42cf810b0346010402185471176107c0dd82610165036e12782a704de0094878908b0f6615b411c807d0952167c08581a30082010c2c285471176107c0dd80b388d2085c2928acc815b3d9c7b981f71ef1028678f8f0f03ee3c5a012c02501e606f40508159070501fe03f813102660af203fc1af0df60cac3a3871b03e204d406d407d80d24c1a012c0250352093c0809528804b02840d482d703b603cc226824f083a15ac320863f196645dc27792a527621254012820b0852193c03e8156804b02840d482d701de076c226841d0c7e03cc1278641254a3d64277818d0c721884695802500fe13a2050c1a9015a082c05081bd01e602cc31c8d2b254a0092059c0a1037a03cc09c81d4814302b410581a90afa0674127811b04ee02cc0b1821f01421284087823102ca065a087c24f0316556c0b58fb8814306a412780f305ae0282059c1a9049e03cc16b8277015a082c0d281a30166043c12880a1049e062caad822382d63eba059c277016502b60d481a5033a02b40b1825104460b5c0de8277021e08fc25084ad136108fe13b811b049e08c40b28fee84634d342328bf4844702b409cc28d02c603cc127822300ea04e43af8e70844747bc0d44139835203cc12784d506b902b605680f30352093c2b580ef03aa076c22680e9083a12c4111864102720654952829b050245dc32784291491076e079824f2a5206a20eac1a9049e15ac0d284d50202476ca8893e101f902b60de82a7015a3c5410f8f0c837b06a416b81db01ea040435b40ad83520b5c0ed80f50c42075403482350472002ca288091006e097413d804305721d5c37a91f30e6a06f47b28faf012a043405641db835203c412781010ba507560d4811b01ea075483e8f6500b600b401b800b04764a5c09dc1651fe1016e13e809500b6188409d800b04ba1f2c41d90f50c7643da09dc27d0f1608ec022825b252e) (q (ReplayFast.packedGroup 6 0x1c978810f033a011c029854901963f4c0f1804b0999011e00392f10ace0714107401d808e007406941c5821e0674238844f0d5214a41d885f9011e08f40f991fb03f211e481585b1034a07140e581ff097204b408986c10c66117c15d84d283970e640a88c8d0421071609393bf09721b040a883290206512a0e0c05f07a506f649b84e5139d06de2708a98823b03cc078811c836b03cc045830303f906ae0da81a3035606be2cc8528835706dc21e81b5035610e40de808f07b622040d741bd834606d429441b78872191c30581b5034634040db85f8836b067423e81b5011e06f4047859909020f0c14f41bd887210c41a6826c836b11f421e81ab090210e40d281b50a22164c0bd854b0a9a177c0de820503820cdc68c41c1aa0a122a0dec647053e06bc0ddd51d268d06d621c843104da06c60d18338835f0f7407a41ad887a4ba20d5c1a3087210c40d5859304da166419c41ab887219220d4c8e515a1065e18c897a831b3cd40b58f84830b0dcc364822a83030d94410416f8ada22ec2d041638772072c180415b840e46e209fd121225a0a3c8774135852a0a3c77041319d7207b488740f9a0120a3c80740d58ace4bda063c4931ff902a645f8ec6813331448d987f480ff10fc2314059889a10f420e404f8ae2090200ac015113d00de1c5804f006d00f6582803d009f0e2c05481f7051e44b201ecb05071600de24f81ab229500560ad82fd051e099481d400d887e01fc04c838b00b2003420c84c9006e013c034820908ce112400a8235042600642058451007a02a624f90ef04ca443a027c43f034601fc04c8339006e03c42248181001a016420c8403071602a402781fb05220e046b98317052d02be4dd82b312d1013e21f844903460e2c03f803701e2026405483390302003402c84190806013c30f856f0611013e2248037001a01641c58099087e060407881a300fe0ce405480af03ea1a941098621003209ec30684332592557418d8209009e031c00c815b031a07bc79540c78352065a057c61b204610ca054c29b0c8e04f459c833b09b2452c0fb910e813300dc078843f0892003402c84190992107c2dc807f071606740d183ed0b46151431d86390bc21684387856d0d9e0a6c05484670cba0efc0d2819d0346539c09e80af138e026435887d7231e546459840afa18e06d485c40a9806e10fc02c800d083e1514224870f034a068c0b78163067100de01b807f80b20e2c224843f0d1a061407a4059889210fc02c8c2901de0e2ca94807f01523d1c05740a980b210fc1c5844907da0034a9484af00ea001407985b9082a00ec82a947b0742131c04dc28f1d7101fe7a3864680b303cc01bc38b00b500b609a81ce803306bc063400d887e0e2c01b807f01e206d4224807f0136011410981ad008600b421f838b003204fc07980f1030200dc22880a901aa003414785431eea3c647fd840f012a016407c8617075900360d6842b21ce3fbc7b18f0b00b203e4a4a8095001902a60d1833900fe026c21f84490302068c11b88ff0a51026e1c581a3013601fc21f838b0032112409f80f301e200dc0548131036216842b381b51eee109489941b583ee16fa0d8c18d225a07dc343418d851e099487741318bbe231a054c43f07160064054807f089204fc01b81310a8a06340d7c42b03ee0a3c85a418d889201fc21f838b003200dc048806902621d4c10980a90a8a04fc0ad82a11519056e11282fc826304fc07980f10c924dbc10980ab0262056c12f82a115c5056e78881f71e3504c612e810d15c6103c874812188463daa055c0ab02620436208815a81573c040fb8f02815302a493993810c9102a632385310c8901fe01b838b087e01fc1e3409994960aa41578ab880ff10fc1c58449003254a40c640378716006401b843f08920634a94838b006e016e21f80b4806f10fc2248019071604fc07980f10302004c0d28037012208240168045042606b402d897702320ecc5718969036204340e287331e4a02ac03f8f7100c23cea03fc0a90686104c05480992005016e090843f0892060401b8209069e016c2a28cfc80b710fc01b8091089200641c5813f01e603c40c0812102161e3402d8f7b222e01740cb90bc80b710fc2a285a1110e521a01bc0190716112421f806900fe04fc07980f10c9219142b385a10a9222ec109811915c652dc0c58f0d1eca41f401b820d00b5062e0c581bf1e2a3bacab38efe831744647be9567211d01fe034804f087e112400c838b027e03cc07881810242062c85e8fe71eba3c148529071216218ec04a80390aca0a0403f418b824210fc224818101e203cc00c838b027e013c03481970a8a18ec2d082810aa2424c24f90091f023c9404a818a832f40047bd8f2121e6445c8468565012a09f40c5c03900fd04fe035813e8243068c294857d00320e2c323843f0892065c0c0818b02420244035849f0357092c89041a99e4a239c2c54121801e048409f815d05c1065e1c580190afa112421f818d8466191a0c5c43f23fa0e2200cc38b034610fc0c58019177a063416d8a70831b10fc0c5838b035500660d18473034600142d190c71c2e452c15a82b3055a0cec00c8a38831710fc0d18473093a06d45d3418580d612ba0b3c2e905d60d543c5416382be0c24900837f06cd057e18382350ada0d7a0acc43b1039) (ReplayFast.packedGroup 6 0x18ec20f805a80370de414d801905022cc200cc1f70842108c7b6401589ca2822007c08f0b320122004c20b0002029c28a8009053e06b40714009841600040538e9680030004004804f0219000600a820b000201dc0078009009e00b411681570442002c0fb8e808003082c000400f8416003c000c5a303460002007c00f04160024027807701b6190405a400f8b72082c007854900ee16842b3838b0c89003e065804f00120a7c086820b270e03fc1c58f42800301e41bd8009009e003c00c801b00020a7a00cc009009e0a7c00c8001819608b4113800080370df474b818f03220a642a485690931003e004800f0996024c03c804f045a086c011400f86f600240278363041600548fa94510036003c294809985864da4a7683570249024e004804f041635cc921829e80f3002402783f90716082c004804f00f200641cd83fb26ea032c09c887480f30e6c0498099099601e475080cb10510266210862d1d3d024e7548221045e08547458edf01963a6200cc20b1d2e4dfc0c740158012013c14f4009833a0064004820b0122068c0d5801500d30c741df400984160064048804f00d20fdc1c580930d020054105801900d203cc20c84c32906068c19c88d708e6040415a82ab00122c3458a818513c5024e00a820b00d20e2c0d1833908ae186c2398101056a0aac588409182360092034c20b0b46082c04f83f501e61064261841d263a47d400a8019083e024c105840309860f840338153070e068c37685ed0d6a0ccc29440198416013c0348019004a01dc04f931d01e64c6c20c40778b1a164c090401980d2082c1fa800d0b4618e43c58163034a004c286801880d3013c034843d006d01a6012804f07ed008e837842120ed00560d1820b0672082c00a8085022202dc0fe808b06fa0b2403480232a7501a603b884901e608040d1837d016e0054027820b00ee0fdc21e840b083e10640f3841b09921464034809103321bb41098473041614a408082cf0562089404c910e8123477c1c5848a80d307f416481a3033a0fdc21e820b001a1dc40828133172201a41498003063a08841148bb3086e27fa034c37d1565005610580770026009401e811b002a08d4034838f0412107c20c84c90756146400cc2eb02150056105804f00ee006400a8045012205cc0d18155067101de04f807701e20a6c151856d06fa038203bc24305aa0f7a027c20b00ee046409d80d9009e15e4424404f822e01dc20f820b023204ec06c841b1092106420284c904164ba43ed843d0092051c027808b02f1051e02c88b3061d04ee2b5836a823301dc08b811907de0b5a08cc07701b2107c866884880ef045c03b80f3023201dc079804880ef068c03b412180ca24e42ce4077822e0fbc2b5924f01920364105812100ca45dc2d785ab027601dc42e83a3102904ee927818e82430fbc92785470a8a164c25384171966116c090818e805700ac0bc88250dda05fc14281268243101410592e900ee1f6c061802b02f2209416486ed02fe4f5409340d9841603642b5854900ca100c197917681b3045c10581a3024206740a78007034a032409d8397028e01141988639270e4fac261884d096e03c41da8575041621741bd83090dae4d3418e80091782063427380d8829f05cc024413b8192107c1cb884d096e15e41b0829a8243045c1f88119887a4ba409d4117841604840e88119022d04ee1c586528243046401292a50716087208dc00d097504662b5924f254a082c01293950a92063a08bd2a51d2d04460ba8182821b0fe41274101a18e0d6c86a40ab8ad6083a053c5152735028e271899e813f1514a9d40838976009202dc0a7087e54a404180a7001a10fc31f801d01a2016c029823901e603c40018275015a02ac07490fd0316431a041c10d014e003408883ed087e18fc0d1801d01a24d9405186b7010608ec07980f10006027c4bb826d0352046413080ab03ee0482055c11904be02aa051c0a7001a10fc31f81a500b630a47a991db27fa23d204fc00d07da18fc0418239047603cc078809f009a04042d282eb014619ac2d884288203117423084bd2a0a2e44080410d803a034431f80a7087e4a3405a8f4501e603c40018275015a03a479281bf21f903a60868f1303ee3c72056d153226207dc88940a7804a16640d5801d0bf606940ce80a7015a034e2738aac814f068c0d2831d0097217c4c540478942119200ec567000e4bc4227801d0c7e056c8db8329008e029c0254047808e001c978801d0c7e159c0ad844f0236012e0d78024808f001c978801d0c7e46dc19183250d72159c0ad8159089e016407482870b42045c327804723fa04ea023c0b504720c142fc402989ca2faa00ec567041e001c978844f003a023c8f595070a5100762b3820f005210f4238844d034a1aa49bb801d07f218541db85b10a2e2194a25844509124c9c25c401d808e159c1078029087a06742388007047a00741de80f4803b10f40d2801d09724b4ca8e928b260a053a023c567041e00a421e819d08e211340d2800725e21aa4a83835106b219c48f585b1047a21941de80f52a3a195c8e5814f097100a62b3820f000e4bc4023950706a20d648dc867123d616c4047802907160694204879d05ca195c1fc806f01e900a68dc838b2a0e0b8c8dc819d09720fe4204802902ea0d2a023c567041e)))) (q (q (ReplayFast.packedGroup 6 0xcc19c4037800606740168017003600dc13c8445009a07f401c905e809b03eca2240378006023c0d18037028a0ce201bc19d000600b40d18017003607f482f803707a600e6349869b0072101c43d80648073000c002840909a60cf408e4037800606940459227011e001421d84c90896047419a83271b1e14a2019c003000a1024016801700360b1c251849703fa132434d80cd07ed00b600b838b004b0014769401b800605dc0ba81fd1881005e0b0807b021a005c1c58032802f000c21f843d033a06941c58399244e0392006c017001a3aec0b69114802f0e2c890400d800a0e2c01083210006023c002801708fe006c006911a802f0c8400b91150006023c54b816508ea0674234934d1ff1006e2a38003000a023c23f8017152e006c2b4936d0fda193c320806d00ca095c0fe401b8006067488a8085011e09e454f816b07ce027200bc00307ee438c88a808b011e0014228845308aa44747dc847f223600343d381a50382489c04e8a9e801b000c0478005216212ac21d86b32232189c2394003804a0034012838b0006006ca94801680370f5409a8130800700941c58017090a000a00cc00d01e9005e012838b000a02d2006c38b000b00340128017001a00148a09551000a00348a081a5033a00940458056800b0034012808b034a067400c804f01e6006c0b5800480430fdc012401b809a3eaa00bc3f3006d003600b8055001a0fd400b914b21fa386470b8039087a022c042808f033a03cc1f681511e4a0084081802d0826134c205942f22a5005e0798017001a0fd4078801a807303c401c404d9f6e3f440848ef08073005c0198061001a0fd40458085011e0674079804d0036431c8a590fd1f023c942ab802d0816104c8a980390f02077409b81e88073452c86392f90e0230c4a4a90930016153458b85730c8e01c2016c095007214d486382df0ee61de48df870128f21afca4a825b22a61d4c005401b88463e247b08eed02123dba00bc00d07e20fd489090b921de44b4084801a801b000c006805b00be07dc09f8f4520a200b408d80f1041603cc00b402d8006003402f805b03ee04fc243802d00ce01f484440678006121c016800d00b6017c0fb813f1e8a414414381a5226a019c31090b9041a01ac899863b015a103408a80f11eed00b6016800280d707dc0018f4520a2083491382f91f79019e0fb90b9027e000c10785a309ae15442b6820b011244cc844922704fe0bd40f581d71f79017e001800d0b96016e87e8003001a4484863805b0496452c7a2800b01e63c9402a91210496452c12e84132ace02b4849854504c5003603384850019016e00191210496452c7a2800b0a86555c863822104ba1c6402ac0f11f0100de01280f1011606940ce81d9006e013c02a405782d6013c7e4405582d63f2446a8fbc809f4d341439226808b03cc07783951d8900de0b28032803300641fb8002803703cc78e4019800600cc1f980f302ca00168a0910722ba433c0848f28800700140788005000647f400c924f0c8d00660028003004a47f40d1830b0156006411a829b027a0c2400d914b21aa45bc31682ec80370014012800306160c2400d8d9b160d006e147834905d9006600180ab000a01ac8fe81a30032082406e8347051e0d242394019800602ac0a54013aa0a0a72006c4af0105000e002801300360244078820b047603cc0018017001a0b4c1b74017a1de448485c8f7701663c72009c00500660a1c0d28017027e42e489090ef004a03cc0788f1d1eee103c0ae8fbd060e143484480130e2e08ec8284017804a001401b80f301e2011400b863b083e02b402a8239046a05bc0278f2521fa06fc00540178032005c7c040558c8a159c02a85490476168202ac0ad083e09d40278f812126002c86388af21f9013e0fb80e92085011600280f3004a00dc22681a50b460b4c044849b0992017c20c82bf01b900160028045059a07b487e404581363b4a002c0451da63b84002856b078d00160228ee11da60f247629529008a3b4c1e48ec505de0114770820f000a18ec7738ed3084a396a002c0451dc2013c769802507923b1462e800500aa4f4c02280fd1dc10156769820f07923b146848644809f011476983c7008a3b841078ed323de54a417782871cb61094773863b083e0d740a0404582c200ce8048ff7009e01e4205805b1fda0a0c73c8033008a082c2cc83a507de3ff402b842107d2020480b8fdd0e12032c30e8fe5188a09ec1f0404580b63fb40278079050639e418990150126013c03c805b050639e40198fed00b2108402a80451ff9016e0278295018e493c73c4047887e011a027c0b7009e016a05bd00f1de604247f6404f809e403a02dc0f301f2403c73c805b0066102c918934b05b101e602d8fed00f200940798ef3016e0fcc084900e816f016c0788f3d08463ff203cc05b00f203e492780c680f33fb41f883f51ffa403c21186351e7a074c0768ef280b739e414a8fed062640541d2843d00b601e2049d375202d01e673c900f053e02ec022405b87de3ff42109017003a0342027c6351fd901169748fe4808710fc007403d80ea49f2016c0450086068c044803d067214a40af83852395008e1c784152575006e01b826e801b00341d7801b01690036078800c80370e2c012400d804a0ebc01b8083004a03cc00682390036) (q (ReplayFast.packedGroup 6 0x441c5918f23064fd401f886924422e3a01fc00300020a2c4298a9a8073008c21780070c42068c0cd40238022006c001862100b2008c3c68bf48047000c02c800500122fdc21f807f008e0d8c47980490cd60b8c97481df047a4bb2010c011033a283431081a5033a0adc001819d000e06e40c483d88023006c00485b9007606940ce80030022283421f802b007e10240b88021142e1aa4359802304050086004819d072624b2008c6210012068c0d2819d0006008421f802b081200fc0b88039072611d4222854b05f60f4c24a83b523aa19e404b8011011603d4241804901d61bb41299372807f00ac001843f001211ec232846901e6111c3599417009100e6001843f034a05c4a1d8003011e1f9a015c003087e06940028059008e05c4a1d4021834a049c00d8621034600840158bf701ce001c57382b3033610bc7d5402b800610f4015847106322d92015c003087a00ac18c8b6680570d140d28127000604a42fa831908de023c52b4021834a000c4d289ab087a001c23880c48037006c010802b06322d8a015c1a509ce00ac18c89788057000c21f8365001216e40d2844d00b24d0c23a84450cba0bec92084950fae04bc33c8097231e061c045812a804306940ce84e7063224ea00dc1a50036139c18e8959000610fc00485b900760694047804906c626c41b683b7089a47e420281428037139c01b40098006008421e843f007e2fd40018021087e067401f8a0d003600e4015802d001a139c01f8003003600841c580050012043c8dc843f15da0a9454c403f89c200e2015c0210716000c08791b9005600e60d181a51316006c01081a5000626ec1c5828907de4e1c20f800b015e03bc0464037834a26a201ac1a50067068c4c5402d89c22ffa013c4e71831009659d83a916e90086001841f01e604340128027004100ae0d1885e804f068c22d91770006107c07988f3005a0d4400d80270dda012413580250186105c26893872572069406f84b3244e00aa018c1a5033a047c4a4402b8346069429082ed03520acc02540278006107c07988f3004a0124086845b0186105c2028cb30036068c01383b700121674538802b06ed009e9c38003083e03cc0248d2b005a0094479810d0036068ca1d92e906ba01d4013800923d62a9ca5694bb06e2048a016c0250006107c079810d034a049c016803100660104a1d403380060edc412838e8063068c0d9402d8006107c0798049270e030ca10841709a24ae48bb81a304d600b406f85f8805b0434974823c804b000c20f80f3009223cc659917700360694253846523d60094135401b834a000c00d843f083e54ec25381930092166403b80258cd6193c04b8171072250ea00dc003083e4e1c310840b00360e2c322864902f651c42b380ff272a002c16c878f0e22002c0778003008a02fc0288031266a3d5200dc01b0006107c079810d004350ec1ba835d0971006e0d18003083e030c079841709a24ae421e80490b3201dc06f8338802f1474000807080270acc096400d826e10b2005c02d003600cc089800b006e003407880f300260594030800305e6422c7bc8f1f0042159404a935e802700b400d8033001600dc00b8025002600340018f3b1fc20174213856517a640143a3877f03ba11ac04e86cb01424b9a00dc00b006e005c0128013005a003401c801b0006021401f90bb21163efc2b28063033a03c40798f791e3e2f4c13e8095006a1d1c2e4877f01ee52740ee403f800605ac7d28fa30aca018c0ce80f11e66109c5e98fc50e8e1dfc0ee846b08da054c06786cb05fe0954973401b833a03ec001808b010a023c82f927d034a19e491381c103460b0c34c86ed000e1aea005c02d0006209c0278073009a15b401b8013005a005c00d800d28a24c2c3b8819d00aa0e64a8b87f90152002c001805321e20b442a1803f03861cec3bb8c5109ba0bda029c1a302d6033c7d2846d00b6014a02ac02d2636051408681b50005013e0268037002600b400181130066023c042808b054651440ce81a300be015402b931d094a0b1c0d28099009d017e089805b81e202e202bc003005a044c0478033006e004c02a8057263a151404f844108e2069419f81bd026e400a02bc1a500a6255c25584e71541015624b809d00a728d454e82b314dd013e093850f1f7e05947c8404d800600b41fb4037805a000c1fb8037007300b40864037802e00e401b80070416004c016801b00060214045839d00a603c40798355009a013c140805503fa20d402b831f273e059a02bc013041600e42a4931d0346069401680fb038200cc04e808680ab001c05e404f8ace218a026c355053600bc06a919e807300dc10580170026000c005881f010a03c407988bb0072093413891f5068100e610594510a6d00de0d1820b00260c7401c8473006e005c012802d0006367475090bb010a022c0b58fa5033a069420480fb244e49f40fe8445096a530a01cc31d0416004c239802d006600de1588ad080673f9c0b290ba804315940584013805a04340198003000a023c042808b033a069407980f100264d3421d802d0042190416b8169121d004e01681a3000606ac00b801b036214a401b8039002602742838069153d00e629482c324fe0a040348a48802711048e08577162e4b240094037800600b431f83f68067000c04781a3006e) (ReplayFast.packedGroup 5 0x4002800d83460694a614005801a0c5418c831d0022001400081a5002e13941eb8bf0800b003400281a30006001c3768058801b00040018005087a11c427384e517dd0016002801500220d140d186ed000e002418e8319062a006400b8d82800b000c002800d003600741d2401b8006006c00ec43f074d006e002819d1f9e00f4086400d863200540088009000e006400684e1079d006600381a3033d005600a82f10022004c355800900020c64248800d2a32463c3b183cd07960ab4273801a802b0084009c43100020674001800708e210bc21f83c10026054c00a91b90f0a16ac1a94015800a06940938140802710bc0028471000e10c400081a511ae007414f806f03760062008c001005100260ce81a5128e067400a80018002068c0088bc109ce0022008c013001200040d180d680170ebc211800a801300d4000c027001200042f08023006e137c00840278006000401181a5063a010c4ac400180460004012c1a51375008e000802300121784009802c8047000c0128023004e16641d3843f0801009e000802680470004011802500560c7427381b6805700242f285d1000610fc02488f300ee06840ca866b00550096001808f063a034a011c31d09ce2aa2008c1a5138100060088001034a008c26f89c0804711441d34021862a06945d084e71301004600180090bce004418a8021086211c421783fd087a2e52010c31506320c7431080010022001c0d294e70012068c0ce819f0302005c1c6876309c2065c4ac89471386260441180c0802f067415982ad13be28e457d8ac51596069c55b4011800206940038011001a13844b44011834a0674270894680030044000800700260674506800d15d5004e0048003087e052420d88f3000a03cc3598202800300441cf801308d6000c31080090002546400683190e521c9418e801715f217645568b75011e071c3358246803700945d04017800610fc0d284690406041c05280c929ce05f44b44001800610fc0048001040603cc024854500350006001843f001206742a5801b011e274c0008017014e340200dc003087e00242dc819d06c623cc024836901ea029406489e1235a099c1f589e6802706940ce84e7128e000c21f84e7001216e40d29519001a1ca44b487d90192490432e82028023008400d8011004630141c58409000618840d1806d002619ac37686ab0072021404580f101e6212c24140398012000c2dc803b11e614648fc8c0e8027080c23a80f301920e3c0868af100ea004a010c0230716004400480030d6600840a48203051603cc4794021800e008401c87630fe62baa01cc0390042008c21780090d66))) (q (ReplayFast.packedGroup 3 0x2f8a003c001001900160d28007000a00ca003c005000206940518005034a005400580090002004c3f98969000e268400889c4802700140d2801500161d8c8c180130022270a009c015000a002400081a5280e268a005c005034a002c00989c10016001400081a5033a005c3b1918f09c60ffa00bc005034a005400487f30cc200644b4400b8012005400281a500161fcc4b48017049200660cb802f12e1005e0d28005000610f423889c08017000c21e84710012000400281a5002a1d8c8c791bd19a2002c00b89a1006205342604017800a00040d280a2802b00140124011801217f4a03918d086a1f8c0058730800b) (q (ReplayFast.packedGroup 1 0x140d2831d063200244ac8a5f0392034a004c005001e000a000c001000e000c00281ab001206944e18315003e26044b882cb0be5000600084e109ca) (ReplayFast.packedGroup 0 0xc000843f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40070 : (runProg 6 (evenMask 217) (s40070,get4 s40070 0) p40070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h39 h46 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4152,(R Z7371 u104 104),(R u1 Z3 1)⟩,⟨Z980,Z5270,Z980,Z980⟩,⟨(R (R Z1870 u98 98) u104 104),Z5848,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u39 Z2797 39),(R Z6604 u104 104),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z164 u8 8),Z4386,(R Z7591 u98 98),(R Z164 u8 8)⟩,⟨Z1158,(R (R Z5379 u60 60) u124 124),Z1158,Z1158⟩,⟨Z2221,(R Z6070 u104 104),Z2221,Z2221⟩,⟨Z2999,Z6797,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4651,(R Z7749 u98 98),(R u65 Z446 65)⟩,⟨Z1406,Z5522,Z1406,Z1406⟩,⟨(R (R Z2482 u104 104) u110 110),Z6218,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3328,(R (R Z6972 u88 88) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z5135 u60 60) u124 124),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1592 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2649 u60 60),Z6432,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3651,(R (R Z7151 u64 64) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4196,Z7495,(R u65 Z28 65)⟩,⟨(R u28 Z1000 28),Z5309,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u39 Z1983 39),Z5956,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2840,Z6640,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z239 65),Z4455,(R Z7629 u64 64),(R u65 Z239 65)⟩,⟨Z1200,Z5406,Z1200,Z1200⟩,⟨(R u12 Z2249 12),Z6104,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3048 u124 124),(R (R Z6821 u88 88) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z505,(R (R Z4699 u60 60) u124 124),(R (R Z7775 u64 64) u104 104),Z505⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5550,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2514 113),Z6268,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,(R Z7010 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u80 Z813 80),Z5163,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1729,(R (R Z5705 u60 60) u124 124),Z1729,Z1729⟩,⟨(R Z2678 u124 124),(R Z6468 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3763,(R Z7217 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4276,(R Z7525 u98 98),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),Z5329,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2047,(R Z5998 u104 104),Z2047,Z2047⟩,⟨Z2877,Z6682,Z2877,Z2877⟩⟩,⟨⟨(R u72 Z285 72),Z4527,(R (R Z7663 u88 88) u104 104),(R u72 Z285 72)⟩,⟨(R u29 Z1255 29),Z5436,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2318 109),Z6144,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3209 u110 110),Z6851,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z550,Z5064,(R (R Z7802 u64 64) u104 104),Z550⟩,⟨(R u93 Z1499 93),Z5589,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2531 49),(R Z6362 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,(R Z7083 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z906,(R (R Z5190 u60 60) u124 124),Z906,Z906⟩,⟨Z1815,(R (R Z5750 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2748,(R (R Z6540 u98 98) u104 104),Z2748,Z2748⟩,⟨Z3829,(R Z7266 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4327,Z7546,(R u1 Z103 1)⟩,⟨Z1111,Z5350,Z1111,Z1111⟩,⟨Z2178,Z6030,Z2178,Z2178⟩,⟨Z2953,(R Z6754 u98 98),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4578 u60 60) u124 124),(R (R Z7687 u64 64) u88 88),(R u72 Z331 72)⟩,⟨Z1352,Z5477,Z1352,Z1352⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6182,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3299,(R Z6873 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5095,Z7825,(R u28 (R u12 Z573 12) 28)⟩,⟨Z1553,Z5634,Z1553,Z1553⟩,⟨(R u49 Z2589 49),Z6396,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3613,(R (R Z7117 u64 64) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z933,Z5220,Z933,Z933⟩,⟨Z1832,Z5798,Z1832,Z1832⟩,⟨Z2774,(R Z6572 u104 104),Z2774,Z2774⟩,⟨Z3882,(R Z7324 u104 104),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4167,(R (R Z7376 u64 64) u104 104),(R u1 Z11 1)⟩,⟨Z988,(R (R Z5282 u60 60) u124 124),Z988,Z988⟩,⟨(R Z1920 u103 103),(R (R Z5854 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2817,(R Z6612 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z179 72),Z4406,(R Z7604 u64 64),(R u72 Z179 72)⟩,⟨Z1172,Z5385,Z1172,Z1172⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨Z3018,Z6801,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4663 u60 60) u124 124),(R Z7754 u98 98),(R u12 Z460 12)⟩,⟨(R Z1410 u92 92),Z5531,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2494 49),Z6238,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3351,(R (R Z6981 u64 64) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5143,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1604,Z5678,Z1604,Z1604⟩,⟨(R Z2653 u60 60),Z6440,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3689,(R Z7162 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4220,(R Z7503 u88 88),(R u65 Z32 65)⟩,⟨(R u28 Z1004 28),Z5313,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),Z5966,(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,⟨Z2846,(R Z6652 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z256,Z4464,(R (R Z7646 u88 88) u98 98),Z256⟩,⟨Z1206,Z5413,Z1206,Z1206⟩,⟨(R u12 Z2260 12),Z6116,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6825 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z509 u76 76),Z4716,(R Z7781 u64 64),(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),Z5567,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2518 113),Z6276,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R Z7021 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5175 u60 60) u124 124),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1735,Z5732,Z1735,Z1735⟩,⟨(R u49 Z2682 49),(R Z6476 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3774,(R Z7234 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4288,Z7533,(R u65 Z67 65)⟩,⟨Z1042,(R (R Z5337 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u109 Z2116 109),Z6006,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6692,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z289 72),Z4540,(R Z7667 u88 88),(R u72 Z289 72)⟩,⟨(R u93 Z1292 93),Z5445,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2322 109),Z6152,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6857 u104 104),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z556,Z5071,(R Z7806 u104 104),Z556⟩,⟨(R u29 Z1505 29),Z5596,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),(R Z6370 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,Z7088,Z3506,Z3506⟩⟩,⟨⟨Z921,Z5194,Z921,Z921⟩,⟨Z1820,Z5757,Z1820,Z1820⟩,⟨Z2755,(R Z6548 u98 98),Z2755,Z2755⟩,⟨Z3854,(R (R Z7271 u64 64) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4347,Z7553,(R u65 Z117 65)⟩,⟨Z1128,(R (R Z5360 u60 60) u124 124),Z1128,Z1128⟩,⟨(R (R Z2188 u98 98) u110 110),Z6038,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z2979,Z6759,Z2979,Z2979⟩⟩,⟨⟨Z343,Z4586,(R Z7736 u98 98),Z343⟩,⟨(R Z1356 u92 92),Z5490,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2409 109),(R Z6194 u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3306,Z6887,Z3306,Z3306⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5099 u60 60) u124 124),Z7833,(R u12 Z580 12)⟩,⟨(R u29 Z1564 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),(R Z6404 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R Z7131 u98 98),Z3618,Z3618⟩⟩,⟨⟨Z957,Z5234,Z957,Z957⟩,⟨Z1836,Z5810,Z1836,Z1836⟩,⟨Z2778,Z6580,Z2778,Z2778⟩,⟨Z4123,(R Z7336 u88 88),Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4178 u60 60) u124 124),Z7388,(R u65 Z20 65)⟩,⟨Z992,Z5298,Z992,Z992⟩,⟨Z1940,(R (R Z5861 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2828,(R Z6620 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4412 u60 60) u124 124),(R Z7608 u104 104),(R Z191 u76 76)⟩,⟨Z1192,Z5389,Z1192,Z1192⟩,⟨Z2236,Z6086,Z2236,Z2236⟩,⟨Z3038,(R Z6808 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z475 12),Z4672,(R Z7761 u98 98),(R u12 Z475 12)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z5539 u60 60) u124 124),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u113 Z2506 113),(R Z6246 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z6996 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z757 80),Z5150,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1648 80),Z5693,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2664,(R Z6448 u64 64),Z2664,Z2664⟩,⟨Z3719,(R Z7180 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4242 u60 60) u124 124),(R Z7507 u88 88),(R u1 Z38 1)⟩,⟨Z1008,Z5318,Z1008,Z1008⟩,⟨(R u39 Z2031 39),Z5978,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2853,Z6660,Z2853,Z2853⟩⟩,⟨⟨(R Z270 u8 8),Z4492,(R (R Z7652 u88 88) u104 104),(R Z270 u8 8)⟩,⟨Z1214,Z5417,Z1214,Z1214⟩,⟨Z2273,(R Z6124 u88 88),Z2273,Z2273⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6841 u98 98),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4726 u60 60) u124 124),(R Z7790 u64 64),(R u12 Z513 12)⟩,⟨(R u93 Z1491 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2523 49),Z6286,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R Z7041 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5180 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1770 39),Z5739,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2719 113),(R Z6484 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3799,(R Z7250 u98 98),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4298,(R Z7538 u64 64),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z5341,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R Z6706 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z293,Z4546,(R Z7673 u88 88),Z293⟩,⟨(R u28 Z1321 28),(R (R Z5461 u60 60) u124 124),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2326 109),Z6162,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,(R Z6861 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z560 u76 76),Z5078,(R Z7810 u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1529 93),Z5603,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2575,Z6378,Z2575,Z2575⟩,⟨Z3542,Z7092,Z3542,Z3542⟩⟩,⟨⟨Z925,(R (R Z5205 u60 60) u124 124),Z925,Z925⟩,⟨Z1824,(R (R Z5776 u60 60) u124 124),Z1824,Z1824⟩,⟨Z2763,(R Z6556 u98 98),Z2763,Z2763⟩,⟨Z3861,(R Z7282 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4358 u60 60) u124 124),(R (R Z7570 u88 88) u104 104),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),(R (R Z5370 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2199,Z6050,Z2199,Z2199⟩,⟨Z2991,(R Z6769 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4599,(R (R Z7741 u98 98) u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1360,Z5497,Z1360,Z1360⟩,⟨(R u109 Z2421 109),(R Z6202 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3315 u124 124),(R Z6916 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5112 u60 60) u124 124),Z7844,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z5648,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2613 113),Z6416,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,(R Z7137 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z962,Z5245,Z962,Z962⟩,⟨Z1853,(R (R Z5815 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2782,Z6588,Z2782,Z2782⟩,⟨Z4130,(R (R Z7354 u98 98) u104 104),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4183,(R Z7489 u88 88),(R u65 Z24 65)⟩,⟨Z996,Z5302,Z996,Z996⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R Z5869 u60 60) u124 124),(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨(R Z2836 u103 103),(R (R Z6628 u64 64) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z4435,Z7615,(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z5401,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2240,Z6094,Z2240,Z2240⟩,⟨Z3044,Z6814,Z3044,Z3044⟩⟩,⟨⟨Z495,(R (R Z4684 u60 60) u124 124),(R Z7771 u104 104),Z495⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5544,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2510 113),Z6258,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,Z7003,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z806 80),Z5158,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5699 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2673,(R Z6460 u88 88),Z2673,Z2673⟩,⟨Z3756,(R Z7203 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4254,(R (R Z7511 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5324 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u39 Z2036 39),(R Z5990 u98 98),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2864 u64 64),(R Z6672 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z281,Z4516,(R (R Z7659 u64 64) u88 88),Z281⟩,⟨(R Z1224 u8 8),Z5429,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6136,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3205 u110 110),(R (R Z6847 u64 64) u98 98),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u12 Z522 12),Z5058,(R Z7798 u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1495 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2527 49),Z6350,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3493,Z7054,Z3493,Z3493⟩⟩,⟨⟨Z883,Z5186,Z883,Z883⟩,⟨Z1811,(R (R Z5744 u60 60) u124 124),Z1811,Z1811⟩,⟨Z2734,(R (R Z6492 u64 64) u88 88),Z2734,Z2734⟩,⟨Z3816,(R Z7257 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4306,(R Z7542 u104 104),(R u1 Z99 1)⟩,⟨Z1091,Z5346,Z1091,Z1091⟩,⟨Z2156,Z6022,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z6741,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4556,(R Z7680 u88 88),(R u39 Z320 39)⟩,⟨Z1341,(R (R Z5470 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6170,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3292,Z6865,Z3292,Z3292⟩⟩,⟨⟨Z564,(R (R Z5085 u60 60) u124 124),(R (R Z7817 u64 64) u104 104),Z564⟩,⟨(R u93 Z1533 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3547,Z7100,Z3547,Z3547⟩⟩,⟨⟨Z929,Z5211,Z929,Z929⟩,⟨Z1828,Z5785,Z1828,Z1828⟩,⟨Z2770,(R Z6564 u98 98),Z2770,Z2770⟩,⟨Z3874,Z7311,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z139,Z4364,(R (R Z7577 u64 64) u88 88),Z139⟩,⟨(R Z1147 u88 88),Z5375,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2217,(R Z6062 u98 98),Z2217,Z2217⟩,⟨(R Z2995 u124 124),(R Z6778 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4611 u60 60) u124 124),(R (R Z7745 u98 98) u104 104),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z5506 u60 60) u124 124),Z1380,Z1380⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6210,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3319,(R Z6951 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z671,Z5121,Z671,Z671⟩,⟨(R u93 Z1582 93),Z5652,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2617 113),Z6424,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3641,(R Z7145 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z970,Z5253,Z970,Z970⟩,⟨(R (R Z1866 u98 98) u104 104),Z5842,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2786,Z6596,Z2786,Z2786⟩,⟨Z4144,(R Z7362 u104 104),Z4144,Z4144⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4156,(R Z7372 u104 104),(R u1 Z5 1)⟩,⟨Z981,(R (R Z5274 u60 60) u124 124),Z981,Z981⟩,⟨(R u109 Z1905 109),Z5849,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u39 Z2801 39),(R Z6606 u104 104),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u72 Z173 72),Z4388,(R Z7597 u104 104),(R u72 Z173 72)⟩,⟨Z1160,Z5380,Z1160,Z1160⟩,⟨Z2223,(R Z6072 u104 104),Z2223,Z2223⟩,⟨Z3011,(R Z6798 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z447 65),Z4659,(R Z7750 u98 98),(R u65 Z447 65)⟩,⟨(R Z1407 u92 92),Z5526,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2490 49),Z6224,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,(R Z6973 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z722 u110 110),Z5136,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1593 93),Z5674,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2650 u60 60),Z6434,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3680,Z7152,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4211,Z7497,(R u65 Z29 65)⟩,⟨Z1001,(R (R Z5310 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u39 Z1984 39),Z5958,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2841,Z6644,Z2841,Z2841⟩⟩,⟨⟨Z244,(R (R Z4458 u60 60) u124 124),(R (R Z7643 u88 88) u98 98),Z244⟩,⟨Z1202,(R (R Z5409 u60 60) u124 124),Z1202,Z1202⟩,⟨(R u12 Z2251 12),Z6106,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3049 u124 124),(R Z6822 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4700 u60 60) u124 124),Z7776,(R Z506 u76 76)⟩,⟨(R u93 Z1484 93),Z5554,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z6270,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,(R Z7011 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5164,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1730,Z5712,Z1730,Z1730⟩,⟨(R Z2679 u124 124),(R Z6470 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3764,(R Z7219 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4277,(R (R Z7530 u64 64) u98 98),(R u65 Z63 65)⟩,⟨(R Z1039 u92 92),Z5330,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2056 u8 8),(R Z6000 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6684,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z286 72),Z4531,(R (R Z7664 u88 88) u104 104),(R u72 Z286 72)⟩,⟨(R u93 Z1281 93),Z5439,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2319 109),Z6146,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z6853,Z3211,Z3211⟩⟩,⟨⟨Z551,Z5066,(R Z7803 u104 104),Z551⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2532 49),(R Z6364 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R Z7085 u98 98),Z3501,Z3501⟩⟩,⟨⟨Z907,(R (R Z5191 u60 60) u124 124),Z907,Z907⟩,⟨(R Z1817 u103 103),(R (R Z5751 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2749,(R Z6542 u98 98),Z2749,Z2749⟩,⟨Z3830,(R Z7267 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4328,Z7547,(R u1 Z104 1)⟩,⟨Z1114,Z5352,Z1114,Z1114⟩,⟨(R (R Z2183 u98 98) u110 110),Z6032,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z2965,Z6755,Z2965,Z2965⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4579 u60 60) u124 124),(R (R Z7733 u98 98) u104 104),(R u72 Z332 72)⟩,⟨Z1353,(R (R Z5478 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6184,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3300,Z6876,Z3300,Z3300⟩⟩,⟨⟨(R u12 Z574 12),Z5096,(R Z7829 u64 64),(R u12 Z574 12)⟩,⟨(R u29 Z1555 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2590 49),(R Z6398 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3614,(R Z7128 u98 98),Z3614,Z3614⟩⟩,⟨⟨Z934,Z5224,Z934,Z934⟩,⟨Z1833,(R (R Z5799 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2775,Z6574,Z2775,Z2775⟩,⟨Z3884,Z7325,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4171,Z7379,(R u1 Z12 1)⟩,⟨Z989,Z5294,Z989,Z989⟩,⟨Z1924,(R (R Z5857 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2818,(R Z6614 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z180 72),Z4408,(R Z7605 u104 104),(R u72 Z180 72)⟩,⟨Z1186,Z5386,Z1186,Z1186⟩,⟨Z2231,Z6080,Z2231,Z2231⟩,⟨(R Z3021 u60 60),Z6802,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z466,Z4667,(R Z7755 u98 98),Z466⟩,⟨(R Z1411 u92 92),Z5532,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2495 49),Z6240,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,(R Z6992 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5145 u60 60) u124 124),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1606,(R (R Z5690 u60 60) u124 124),Z1606,Z1606⟩,⟨(R Z2654 u60 60),Z6442,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3690,Z7165,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4227,(R (R Z7504 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z1005,Z5314,Z1005,Z1005⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),Z5968,(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,⟨Z2847,Z6654,Z2847,Z2847⟩⟩,⟨⟨Z267,Z4470,(R (R Z7647 u88 88) u98 98),Z267⟩,⟨Z1208,Z5414,Z1208,Z1208⟩,⟨(R Z2263 u60 60),Z6118,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z510,(R (R Z4722 u60 60) u124 124),Z7784,Z510⟩,⟨(R u93 Z1488 93),Z5568,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),Z6278,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,(R Z7026 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5176,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1736,Z5733,Z1736,Z1736⟩,⟨(R u113 Z2708 113),(R Z6478 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3793,(R (R Z7237 u64 64) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4292,Z7534,(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z5338,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),Z6008,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z6694,Z2893,Z2893⟩⟩,⟨⟨Z290,(R (R Z4542 u60 60) u124 124),(R Z7668 u88 88),Z290⟩,⟨(R u93 Z1293 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2323 109),Z6154,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,(R Z6858 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z557,Z5074,(R (R Z7807 u64 64) u104 104),Z557⟩,⟨(R u29 Z1508 29),Z5597,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),(R Z6372 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3527,Z7089,Z3527,Z3527⟩⟩,⟨⟨Z922,Z5197,Z922,Z922⟩,⟨Z1821,(R (R Z5758 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2756,(R Z6550 u98 98),Z2756,Z2756⟩,⟨Z3855,Z7274,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4348,(R Z7556 u64 64),(R u65 Z118 65)⟩,⟨Z1131,Z5361,Z1131,Z1131⟩,⟨Z2189,Z6040,Z2189,Z2189⟩,⟨Z2982,Z6760,Z2982,Z2982⟩⟩,⟨⟨(R Z352 u103 103),Z4588,(R Z7737 u98 98),(R Z352 u103 103)⟩,⟨(R Z1357 u92 92),(R (R Z5491 u60 60) u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2411 109),(R Z6196 u98 98),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3311 u124 124),(R Z6893 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5100,Z7835,(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1565 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),(R Z6410 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,(R Z7132 u98 98),Z3619,Z3619⟩⟩,⟨⟨Z958,Z5236,Z958,Z958⟩,⟨Z1837,(R (R Z5811 u60 60) u124 124),Z1837,Z1837⟩,⟨Z2779,Z6582,Z2779,Z2779⟩,⟨Z4124,(R Z7337 u88 88),Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4179 u60 60) u124 124),Z7390,(R u65 Z21 65)⟩,⟨Z993,Z5299,Z993,Z993⟩,⟨Z1943,(R (R Z5863 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2831,(R Z6622 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z194,Z4420,(R (R Z7611 u64 64) u104 104),Z194⟩,⟨Z1193,Z5398,Z1193,Z1193⟩,⟨Z2237,Z6088,Z2237,Z2237⟩,⟨Z3041,(R Z6810 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z478,Z4679,(R (R Z7762 u64 64) u98 98),Z478⟩,⟨(R u28 Z1418 28),Z5540,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u113 Z2507 113),(R Z6248 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R (R Z7000 u64 64) u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5154 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5694,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2666,(R (R Z6454 u88 88) u98 98),Z2666,Z2666⟩,⟨Z3722,Z7181,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4243 u60 60) u124 124),(R Z7508 u88 88),(R u1 Z39 1)⟩,⟨(R u28 Z1009 28),Z5320,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u39 Z2032 39),Z5980,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2856,Z6664,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4502 u60 60) u124 124),(R Z7653 u88 88),(R u72 Z275 72)⟩,⟨Z1216,Z5422,Z1216,Z1216⟩,⟨Z2279,(R Z6130 u98 98),Z2279,Z2279⟩,⟨Z3195,(R Z6842 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4727 u60 60) u124 124),(R Z7793 u64 64),(R u12 Z515 12)⟩,⟨(R u93 Z1492 93),Z5576,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2524 49),Z6288,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R Z7045 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5181,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R Z5740 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2720 113),(R Z6486 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3800,(R Z7251 u98 98),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4302 u60 60) u124 124),(R Z7539 u104 104),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z5342,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2150,Z6016,Z2150,Z2150⟩,⟨(R u113 Z2928 113),(R Z6708 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z298,Z4547,(R Z7674 u88 88),Z298⟩,⟨(R u28 Z1322 28),Z5464,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6164,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3260,(R (R Z6862 u64 64) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z561 u76 76),Z5079,(R (R Z7811 u64 64) u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1530 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2576 49),Z6380,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3543,Z7093,Z3543,Z3543⟩⟩,⟨⟨Z926,Z5206,Z926,Z926⟩,⟨Z1825,Z5779,Z1825,Z1825⟩,⟨Z2764,(R Z6558 u98 98),Z2764,Z2764⟩,⟨Z3866,Z7285,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4359 u60 60) u124 124),(R Z7571 u88 88),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),Z5371,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨Z2992,(R Z6771 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4600,(R (R Z7742 u98 98) u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u28 Z1368 28),(R (R Z5500 u60 60) u124 124),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2424 109),(R Z6204 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3316 u124 124),(R Z6931 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5114,Z7846,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z5649,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2614 113),(R Z6418 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,Z7138,Z3635,Z3635⟩⟩,⟨⟨Z967,Z5246,Z967,Z967⟩,⟨Z1854,Z5839,Z1854,Z1854⟩,⟨Z2783,Z6590,Z2783,Z2783⟩,⟨Z4132,(R Z7356 u98 98),Z4132,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4184,Z7492,(R u65 Z25 65)⟩,⟨(R u28 Z997 28),(R (R Z5304 u60 60) u124 124),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5870 u60 60) u124 124),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2837 u103 103),Z6632,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z4436,(R Z7617 u64 64),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z5402,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2241,(R Z6098 u64 64),Z2241,Z2241⟩,⟨Z3045,(R Z6817 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z502,Z4687,(R Z7772 u104 104),Z502⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5545,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u113 Z2511 113),Z6260,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3384,Z7004,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z807 80),Z5159,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2675 u124 124),(R (R Z6462 u88 88) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3758,Z7206,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4256,(R Z7522 u98 98),(R u1 Z43 1)⟩,⟨Z1031,Z5325,Z1031,Z1031⟩,⟨(R u39 Z2038 39),(R Z5992 u98 98),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2867,Z6674,Z2867,Z2867⟩⟩,⟨⟨Z282,Z4518,(R (R Z7660 u88 88) u104 104),Z282⟩,⟨(R Z1225 u8 8),Z5431,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6138 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3206,(R Z6848 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z524,Z5060,(R Z7799 u104 104),Z524⟩,⟨(R u93 Z1496 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2528 49),Z6352,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,(R Z7060 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z894,(R (R Z5187 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1812 u103 103),Z5745,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2736,(R Z6534 u98 98),Z2736,Z2736⟩,⟨Z3817,Z7259,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4314,(R Z7543 u104 104),(R u1 Z100 1)⟩,⟨Z1095,Z5347,Z1095,Z1095⟩,⟨Z2165,Z6024,Z2165,Z2165⟩,⟨Z2942,(R Z6747 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z321 u8 8),Z4568,(R (R Z7681 u64 64) u88 88),(R Z321 u8 8)⟩,⟨Z1342,Z5471,Z1342,Z1342⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6172,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3293,Z6866,Z3293,Z3293⟩⟩,⟨⟨(R u12 Z567 12),Z5086,Z7819,(R u12 Z567 12)⟩,⟨(R u93 Z1534 93),Z5618,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2586 49),Z6388,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3550,(R Z7106 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z930,Z5216,Z930,Z930⟩,⟨Z1829,(R (R Z5786 u60 60) u124 124),Z1829,Z1829⟩,⟨Z2771,(R (R Z6566 u64 64) u98 98),Z2771,Z2771⟩,⟨Z3875,(R Z7312 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,Z4374,(R Z7588 u98 98),Z141⟩,⟨Z1148,Z5376,Z1148,Z1148⟩,⟨Z2218,(R Z6064 u98 98),Z2218,Z2218⟩,⟨(R Z2996 u124 124),Z6793,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4612 u60 60) u124 124),(R (R Z7746 u98 98) u104 104),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z5507 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u80 Z2468 80),Z6212,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3320,Z6952,Z3320,Z3320⟩⟩,⟨⟨(R u46 Z689 46),(R (R Z5124 u60 60) u124 124),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u93 Z1583 93),Z5657,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2626,Z6426,Z2626,Z2626⟩,⟨Z3642,(R Z7146 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z971,(R (R Z5255 u60 60) u124 124),Z971,Z971⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5844 u60 60) u124 124),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2787,(R Z6598 u64 64),Z2787,Z2787⟩,⟨Z4146,Z7364,Z4146,Z4146⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4163,(R Z7373 u104 104),(R u1 Z6 1)⟩,⟨Z985,Z5279,Z985,Z985⟩,⟨(R u109 Z1906 109),(R (R Z5850 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2807 39),(R Z6608 u104 104),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z174 72),Z4395,Z7598,(R u72 Z174 72)⟩,⟨Z1165,Z5381,Z1165,Z1165⟩,⟨Z2224,Z6074,Z2224,Z2224⟩,⟨Z3012,Z6799,Z3012,Z3012⟩⟩,⟨⟨Z455,Z4660,(R Z7751 u98 98),Z455⟩,⟨(R Z1408 u92 92),Z5528,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2492 49),(R Z6230 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,(R (R Z6974 u88 88) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z724,Z5139,Z724,Z724⟩,⟨(R u93 Z1594 93),Z5675,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2651,Z6436,Z2651,Z2651⟩,⟨Z3684,Z7154,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4214,(R Z7500 u64 64),(R u65 Z30 65)⟩,⟨Z1002,(R (R Z5311 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u39 Z1987 39),Z5960,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2843,Z6648,Z2843,Z2843⟩⟩,⟨⟨Z247,(R (R Z4459 u60 60) u124 124),(R (R (R Z7644 u88 88) u98 98) u104 104),Z247⟩,⟨Z1203,Z5410,Z1203,Z1203⟩,⟨(R u12 Z2255 12),Z6108,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3050 u124 124),(R Z6823 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4711 u60 60) u124 124),Z7777,(R Z507 u76 76)⟩,⟨(R u93 Z1485 93),Z5555,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),Z6272,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3452,(R (R Z7015 u64 64) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5172,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1733,(R (R Z5714 u60 60) u124 124),Z1733,Z1733⟩,⟨(R Z2680 u124 124),(R Z6472 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3765,(R (R Z7230 u88 88) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4278,(R Z7531 u104 104),(R u65 Z64 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5331,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z2110 109),Z6002,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6688 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z287 72),Z4535,(R (R Z7665 u88 88) u104 104),(R u72 Z287 72)⟩,⟨(R u93 Z1286 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2320 109),Z6148,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6855 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z554,Z5068,(R Z7804 u104 104),Z554⟩,⟨(R u29 Z1503 29),Z5594,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2549 113),Z6366,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3503,Z7086,Z3503,Z3503⟩⟩,⟨⟨Z908,Z5192,Z908,Z908⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨Z2750,(R Z6544 u98 98),Z2750,Z2750⟩,⟨Z3847,(R Z7268 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4334,Z7548,(R u65 Z115 65)⟩,⟨Z1117,Z5353,Z1117,Z1117⟩,⟨(R (R Z2184 u98 98) u110 110),Z6034,(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R Z2970 u60 60),(R Z6756 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4580 u60 60) u124 124),(R Z7734 u98 98),(R u72 Z334 72)⟩,⟨(R Z1354 u92 92),Z5480,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z6186 u88 88),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3304,(R Z6877 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5097,(R Z7831 u64 64),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1556 29),Z5636,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),(R Z6400 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3615,(R (R Z7129 u98 98) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z936,Z5231,Z936,Z936⟩,⟨Z1834,Z5800,Z1834,Z1834⟩,⟨Z2776,Z6576,Z2776,Z2776⟩,⟨Z3885,(R Z7331 u64 64),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4175,(R Z7382 u64 64),(R u1 Z18 1)⟩,⟨Z990,(R (R Z5295 u60 60) u124 124),Z990,Z990⟩,⟨Z1936,Z5859,Z1936,Z1936⟩,⟨Z2820,(R Z6616 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z183,(R (R Z4410 u60 60) u124 124),(R Z7606 u104 104),Z183⟩,⟨Z1187,(R (R Z5387 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2233,Z6082,Z2233,Z2233⟩,⟨(R Z3023 u60 60),(R Z6805 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z471 12),Z4668,(R Z7756 u98 98),(R u12 Z471 12)⟩,⟨Z1412,Z5536,Z1412,Z1412⟩,⟨(R u49 Z2497 49),Z6242,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3353,(R (R Z6993 u98 98) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z755 80),Z5146,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5691,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2660,Z6444,Z2660,Z2660⟩,⟨Z3691,(R Z7169 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,Z4228,(R Z7505 u88 88),Z35⟩,⟨(R u28 Z1006 28),Z5316,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z5974,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,⟨Z2850,Z6656,Z2850,Z2850⟩⟩,⟨⟨(R Z268 u8 8),Z4474,(R (R Z7648 u88 88) u98 98),(R Z268 u8 8)⟩,⟨Z1210,(R (R Z5415 u60 60) u124 124),Z1210,Z1210⟩,⟨Z2269,Z6120,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6839 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4723 u60 60) u124 124),(R Z7786 u64 64),(R Z511 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2521 113),Z6280,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,Z7029,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5177,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R (R Z5735 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2713 113),(R Z6480 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3794,(R Z7248 u98 98),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4296,Z7535,(R Z87 u98 98)⟩,⟨(R u93 Z1070 93),Z5339,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),Z6010,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6696,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z291,(R (R Z4543 u60 60) u124 124),(R Z7669 u88 88),Z291⟩,⟨Z1304,Z5455,Z1304,Z1304⟩,⟨(R u109 Z2324 109),Z6156,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3245,(R Z6859 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z558,Z5075,(R Z7808 u104 104),Z558⟩,⟨(R u93 Z1527 93),Z5599,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2555 113),Z6374,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3528,Z7090,Z3528,Z3528⟩⟩,⟨⟨Z923,Z5198,Z923,Z923⟩,⟨Z1822,Z5759,Z1822,Z1822⟩,⟨Z2757,(R Z6552 u98 98),Z2757,Z2757⟩,⟨Z3856,Z7275,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4352,Z7559,(R u65 Z125 65)⟩,⟨Z1139,Z5363,Z1139,Z1139⟩,⟨Z2197,Z6046,Z2197,Z2197⟩,⟨Z2989,(R Z6763 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z380 72),Z4595,(R Z7738 u98 98),(R u72 Z380 72)⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R u109 Z2412 109),Z6198,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3312 u124 124),(R Z6900 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5104,(R Z7836 u64 64),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1566 29),Z5646,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2605 113),(R Z6412 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,(R Z7133 u98 98),Z3620,Z3620⟩⟩,⟨⟨Z959,Z5243,Z959,Z959⟩,⟨Z1838,Z5813,Z1838,Z1838⟩,⟨Z2780,Z6584,Z2780,Z2780⟩,⟨Z4126,(R (R Z7342 u64 64) u88 88),Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4180 u60 60) u124 124),(R Z7391 u64 64),(R u65 Z22 65)⟩,⟨(R u28 Z994 28),(R (R Z5300 u60 60) u124 124),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1960,(R (R Z5866 u60 60) u124 124),Z1960,Z1960⟩,⟨(R Z2834 u103 103),(R Z6624 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),Z4422,Z7612,(R u1 Z195 1)⟩,⟨Z1194,Z5399,Z1194,Z1194⟩,⟨Z2238,Z6090,Z2238,Z2238⟩,⟨Z3042,Z6811,Z3042,Z3042⟩⟩,⟨⟨Z491,Z4680,(R Z7769 u104 104),Z491⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5541,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u113 Z2508 113),(R Z6254 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R Z7001 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z776,Z5155,Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5695 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2667,(R (R Z6456 u88 88) u98 98),Z2667,Z2667⟩,⟨Z3724,Z7183,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4244 u60 60) u124 124),(R Z7509 u88 88),(R u1 Z40 1)⟩,⟨Z1018,Z5321,Z1018,Z1018⟩,⟨(R u39 Z2033 39),(R Z5982 u88 88),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2859,Z6666,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4503 u60 60) u124 124),(R Z7654 u88 88),(R u72 Z276 72)⟩,⟨Z1219,Z5425,Z1219,Z1219⟩,⟨(R Z2289 u124 124),(R Z6132 u98 98),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3199,(R Z6843 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4728 u60 60) u124 124),(R Z7796 u64 64),(R u12 Z518 12)⟩,⟨(R u93 Z1493 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2525 49),(R Z6290 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,Z7049,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5183,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,Z5741,Z1799,Z1799⟩,⟨(R u113 Z2726 113),(R Z6488 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3811,(R Z7252 u98 98),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4303 u60 60) u124 124),(R Z7540 u104 104),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z5343,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨(R u113 Z2933 113),(R Z6712 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,Z4548,(R (R Z7677 u64 64) u88 88),Z300⟩,⟨(R u28 Z1323 28),Z5466,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z6166 u64 64),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3261,Z6863,Z3261,Z3261⟩⟩,⟨⟨(R Z562 u76 76),Z5081,(R Z7813 u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1531 93),Z5608,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),Z6382,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3545,(R Z7094 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z927,Z5208,Z927,Z927⟩,⟨Z1826,(R (R Z5780 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2768,(R Z6560 u98 98),Z2768,Z2768⟩,⟨Z3868,(R Z7286 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4360 u60 60) u124 124),(R Z7572 u88 88),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),Z5372,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2211 u41 41) u47 47),(R Z6054 u88 88),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R Z2993 u124 124),Z6772,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4604,(R (R Z7743 u98 98) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u28 Z1369 28),Z5501,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R Z2433 u103 103),Z6206,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3317,(R Z6947 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5116,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2615 113),(R Z6420 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3637,Z7139,Z3637,Z3637⟩⟩,⟨⟨Z968,Z5248,Z968,Z968⟩,⟨Z1864,(R (R Z5840 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2784,Z6592,Z2784,Z2784⟩,⟨Z4134,(R Z7357 u98 98),Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4188,(R Z7493 u104 104),(R u65 Z26 65)⟩,⟨(R u28 Z998 28),Z5306,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R Z5872 u60 60) u124 124),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R Z2838 u103 103),Z6636,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4443,(R Z7622 u64 64),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z5404,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2242,(R Z6100 u64 64),Z2242,Z2242⟩,⟨(R Z3046 u124 124),(R (R Z6819 u88 88) u98 98),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z503,Z4688,(R Z7773 u104 104),Z503⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5547,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u113 Z2512 113),(R Z6262 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,(R Z7008 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5160,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5701,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2676 u124 124),(R (R Z6464 u88 88) u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3761,(R Z7207 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4258,(R (R Z7523 u98 98) u104 104),(R u1 Z44 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5327,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2042,Z5994,Z2042,Z2042⟩,⟨Z2868,Z6676,Z2868,Z2868⟩⟩,⟨⟨Z283,Z4519,(R (R Z7661 u88 88) u104 104),Z283⟩,⟨(R Z1226 u8 8),Z5433,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6140 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3207 u110 110),Z6849,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z531,Z5062,(R Z7800 u104 104),Z531⟩,⟨(R u93 Z1497 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2529 49),(R Z6354 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R Z7067 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z904,Z5188,Z904,Z904⟩,⟨(R Z1813 u103 103),(R (R Z5747 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2742,(R Z6536 u98 98),Z2742,Z2742⟩,⟨Z3823,(R Z7264 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4316,(R Z7544 u104 104),(R u1 Z101 1)⟩,⟨Z1107,Z5348,Z1107,Z1107⟩,⟨Z2166,(R Z6026 u64 64),Z2166,Z2166⟩,⟨Z2946,Z6748,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z328 72),Z4575,(R (R Z7684 u64 64) u88 88),(R u72 Z328 72)⟩,⟨Z1343,Z5474,Z1343,Z1343⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6178,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3294,(R Z6868 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5089,(R Z7822 u64 64),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1535 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2587 49),Z6392,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,(R (R Z7110 u88 88) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z931,Z5218,Z931,Z931⟩,⟨Z1830,(R (R Z5787 u60 60) u124 124),Z1830,Z1830⟩,⟨Z2772,(R (R Z6568 u64 64) u98 98),Z2772,Z2772⟩,⟨Z3880,(R Z7319 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4382,(R (R Z7589 u98 98) u104 104),(R u12 Z150 12)⟩,⟨Z1154,Z5377,Z1154,Z1154⟩,⟨Z2219,Z6066,Z2219,Z2219⟩,⟨Z2997,(R Z6794 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),Z4614,(R (R (R Z7747 u64 64) u98 98) u104 104),(R u65 Z440 65)⟩,⟨Z1402,Z5510,Z1402,Z1402⟩,⟨(R u80 Z2471 80),Z6214,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3325,(R Z6958 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5129,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z5658,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,Z6428,Z2628,Z2628⟩,⟨Z3644,(R Z7147 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z972,Z5264,Z972,Z972⟩,⟨(R Z1868 u98 98),Z5846,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u39 Z2795 39),(R Z6600 u64 64),(R u39 Z2795 39),(R u39 Z2795 39)⟩,⟨Z4147,(R Z7369 u64 64),Z4147,Z4147⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4164,(R Z7375 u104 104),(R u1 Z8 1)⟩,⟨Z986,Z5280,Z986,Z986⟩,⟨(R u109 Z1917 109),(R (R Z5851 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2815,(R Z6610 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z177,Z4400,Z7599,Z177⟩,⟨Z1167,Z5383,Z1167,Z1167⟩,⟨Z2225,Z6076,Z2225,Z2225⟩,⟨Z3015,Z6800,Z3015,Z3015⟩⟩,⟨⟨Z459,(R (R Z4662 u60 60) u124 124),(R (R Z7753 u64 64) u98 98),Z459⟩,⟨(R Z1409 u92 92),(R (R Z5529 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2493 49),(R Z6232 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3339,(R Z6975 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5141,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2652 u60 60),Z6438,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3688,(R Z7157 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,(R (R Z7502 u88 88) u98 98),(R u65 Z31 65)⟩,⟨(R u28 Z1003 28),Z5312,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u39 Z1996 39),Z5962,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2844,(R Z6650 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z255,(R (R Z4460 u60 60) u124 124),(R (R Z7645 u88 88) u98 98),Z255⟩,⟨Z1205,(R (R Z5412 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u12 Z2257 12),Z6114,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3051,(R Z6824 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4712 u60 60) u124 124),Z7778,(R Z508 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),Z6274,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,Z7017,Z3460,Z3460⟩⟩,⟨⟨(R u80 Z819 80),Z5174,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1734,(R (R Z5722 u60 60) u124 124),Z1734,Z1734⟩,⟨Z2681,(R Z6474 u88 88),Z2681,Z2681⟩,⟨Z3767,(R Z7231 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4280,Z7532,(R u65 Z66 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5334,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z2115 109),Z6004,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6690,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z288 72),Z4539,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u72 Z288 72)⟩,⟨(R u93 Z1287 93),Z5441,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),Z6150,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6856 u104 104),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z555,(R (R Z5070 u60 60) u124 124),(R Z7805 u104 104),Z555⟩,⟨(R u29 Z1504 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2550 113),Z6368,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,(R Z7087 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z920,Z5193,Z920,Z920⟩,⟨Z1819,Z5754,Z1819,Z1819⟩,⟨Z2754,(R Z6546 u98 98),Z2754,Z2754⟩,⟨Z3850,(R Z7270 u104 104),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4336,(R Z7551 u64 64),(R u65 Z116 65)⟩,⟨Z1119,Z5357,Z1119,Z1119⟩,⟨(R (R Z2187 u98 98) u110 110),Z6036,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z2978,Z6757,Z2978,Z2978⟩⟩,⟨⟨Z340,Z4584,(R Z7735 u98 98),Z340⟩,⟨(R Z1355 u92 92),Z5488,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u46 (R u45 Z2339 45) 46),(R Z6188 u88 88),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3305,(R Z6880 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5098,(R Z7832 u64 64),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1557 29),Z5637,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2602 113),(R Z6402 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3617,(R Z7130 u98 98),Z3617,Z3617⟩⟩,⟨⟨Z953,Z5233,Z953,Z953⟩,⟨Z1835,(R (R Z5808 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2777,Z6578,Z2777,Z2777⟩,⟨Z3886,(R (R Z7335 u88 88) u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4176,(R Z7387 u64 64),(R u65 Z19 65)⟩,⟨(R u28 Z991 28),Z5296,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1937,(R (R Z5860 u60 60) u124 124),Z1937,Z1937⟩,⟨Z2822,(R Z6618 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4411 u60 60) u124 124),(R Z7607 u104 104),(R u72 Z186 72)⟩,⟨Z1190,Z5388,Z1190,Z1190⟩,⟨Z2235,Z6084,Z2235,Z2235⟩,⟨Z3037,(R Z6806 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z472 12),Z4671,(R (R Z7758 u64 64) u98 98),(R u12 Z472 12)⟩,⟨(R u28 Z1414 28),Z5538,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2505 49),Z6244,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R Z6994 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z756 80),Z5148,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1642 80),Z5692,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2661,(R Z6446 u64 64),Z2661,Z2661⟩,⟨Z3696,(R Z7176 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4240,(R Z7506 u88 88),(R u1 Z36 1)⟩,⟨(R u28 Z1007 28),Z5317,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),Z5976,(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,⟨Z2852,Z6658,Z2852,Z2852⟩⟩,⟨⟨(R Z269 u8 8),Z4476,(R (R (R Z7651 u64 64) u88 88) u98 98),(R Z269 u8 8)⟩,⟨Z1212,(R (R Z5416 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2270,(R Z6122 u88 88),Z2270,Z2270⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6840 u98 98) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,(R (R Z4724 u60 60) u124 124),Z7789,Z512⟩,⟨(R u93 Z1490 93),Z5573,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,Z6284,Z2522,Z2522⟩,⟨Z3465,Z7039,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5179,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨(R u113 Z2714 113),(R Z6482 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3795,(R (R Z7249 u98 98) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z88,Z4297,Z7537,Z88⟩,⟨(R u93 Z1076 93),Z5340,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2133,Z6012,Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R Z6700 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z292,(R (R Z4544 u60 60) u124 124),(R (R Z7672 u64 64) u88 88),Z292⟩,⟨Z1307,Z5458,Z1307,Z1307⟩,⟨(R u109 Z2325 109),Z6160,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R Z6860 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z559 u76 76),Z5077,(R Z7809 u104 104),(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),Z5601,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),Z6376,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,Z7091,Z3540,Z3540⟩⟩,⟨⟨Z924,Z5199,Z924,Z924⟩,⟨Z1823,(R (R Z5771 u60 60) u124 124),Z1823,Z1823⟩,⟨Z2762,(R Z6554 u98 98),Z2762,Z2762⟩,⟨Z3857,(R Z7277 u64 64),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4356,(R Z7569 u88 88),(R u65 Z126 65)⟩,⟨Z1140,Z5367,Z1140,Z1140⟩,⟨Z2198,Z6048,Z2198,Z2198⟩,⟨Z2990,(R Z6767 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4596,(R (R Z7740 u64 64) u98 98),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1359 u92 92),(R (R Z5496 u60 60) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2420 109),Z6200,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3313 u124 124),(R Z6909 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5110,(R Z7839 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2612 113),Z6414,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,(R (R Z7136 u64 64) u98 98),Z3632,Z3632⟩⟩,⟨⟨Z960,(R (R Z5244 u60 60) u124 124),Z960,Z960⟩,⟨Z1852,(R (R Z5814 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2781,Z6586,Z2781,Z2781⟩,⟨Z4128,(R Z7353 u98 98),Z4128,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4182,(R Z7394 u64 64),(R u65 Z23 65)⟩,⟨Z995,Z5301,Z995,Z995⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R Z5867 u60 60) u124 124),(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨Z2835,(R (R Z6626 u64 64) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z221 65),Z4426,Z7614,(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R Z5400 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2239,Z6092,Z2239,Z2239⟩,⟨Z3043,Z6812,Z3043,Z3043⟩⟩,⟨⟨Z492,(R (R Z4683 u60 60) u124 124),(R Z7770 u104 104),Z492⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5542,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u113 Z2509 113),(R Z6256 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3378,Z7002,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5156,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5697,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2670,(R Z6458 u88 88),Z2670,Z2670⟩,⟨Z3729,(R Z7187 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4253,(R Z7510 u88 88),(R u1 Z41 1)⟩,⟨Z1019,Z5323,Z1019,Z1019⟩,⟨(R u39 Z2035 39),(R Z5984 u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2861 u64 64),Z6668,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4504 u60 60) u124 124),(R Z7655 u88 88),(R u72 Z277 72)⟩,⟨(R Z1222 u8 8),(R (R Z5428 u60 60) u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2290 u76 76),Z6134,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3202,(R Z6845 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u12 Z519 12),Z5057,(R Z7797 u104 104),(R u12 Z519 12)⟩,⟨(R u93 Z1494 93),Z5580,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),(R Z6292 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3491,(R Z7052 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5184 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,Z5742,Z1800,Z1800⟩,⟨Z2731,(R (R Z6490 u64 64) u88 88),Z2731,Z2731⟩,⟨Z3813,(R (R Z7256 u64 64) u98 98),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4304 u60 60) u124 124),(R Z7541 u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1088 93),Z5345,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u46 Z2154 46),Z6020,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u113 Z2934 113),(R Z6738 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4553,(R Z7678 u88 88),(R u39 Z315 39)⟩,⟨Z1327,Z5468,Z1327,Z1327⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z6168 u64 64),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3263,Z6864,Z3263,Z3263⟩⟩,⟨⟨(R Z563 u76 76),Z5082,(R (R Z7814 u64 64) u104 104),(R Z563 u76 76)⟩,⟨(R u93 Z1532 93),Z5610,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2578 49),Z6384,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3546,(R Z7099 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z928,Z5209,Z928,Z928⟩,⟨Z1827,(R (R Z5783 u60 60) u124 124),Z1827,Z1827⟩,⟨Z2769,(R Z6562 u98 98),Z2769,Z2769⟩,⟨Z3873,(R Z7308 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4362,(R Z7574 u88 88),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),Z5373,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z6056 u88 88),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R Z2994 u124 124),Z6774,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z406,Z4608,(R (R Z7744 u98 98) u104 104),Z406⟩,⟨(R u28 Z1370 28),(R (R Z5503 u60 60) u124 124),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2435,Z6208,Z2435,Z2435⟩,⟨Z3318,Z6950,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5118,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),Z6422,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3639,(R Z7144 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z969,Z5249,Z969,Z969⟩,⟨(R (R Z1865 u98 98) u104 104),Z5841,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2785,Z6594,Z2785,Z2785⟩,⟨Z4140,(R (R Z7361 u64 64) u98 98),Z4140,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4192,Z7494,(R u65 Z27 65)⟩,⟨Z999,(R (R Z5307 u60 60) u124 124),Z999,Z999⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),Z5954,(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨(R Z2839 u103 103),Z6638,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z4447,Z7625,(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R (R Z5405 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u12 Z2246 12),Z6102,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3047 u124 124),(R Z6820 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z504,(R (R Z4698 u60 60) u124 124),(R Z7774 u104 104),Z504⟩,⟨(R u29 Z1470 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2513 113),(R Z6264 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3427,(R Z7009 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5162 u60 60) u124 124),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1723,(R (R Z5702 u60 60) u124 124),Z1723,Z1723⟩,⟨Z2677,(R Z6466 u88 88),Z2677,Z2677⟩,⟨Z3762,Z7208,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4273,(R Z7524 u98 98),(R u1 Z45 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5328,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2044,Z5996,Z2044,Z2044⟩,⟨Z2871,Z6680,Z2871,Z2871⟩⟩,⟨⟨(R u72 Z284 72),Z4520,(R (R Z7662 u88 88) u104 104),(R u72 Z284 72)⟩,⟨(R Z1227 u8 8),Z5434,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6142,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3208 u110 110),Z6850,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z538,Z5063,(R Z7801 u104 104),Z538⟩,⟨(R u93 Z1498 93),Z5587,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2530 49),(R Z6356 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,Z7082,Z3498,Z3498⟩⟩,⟨⟨Z905,Z5189,Z905,Z905⟩,⟨(R Z1814 u103 103),Z5749,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2743,(R (R Z6538 u98 98) u104 104),Z2743,Z2743⟩,⟨Z3826,(R Z7265 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4326,(R (R Z7545 u64 64) u104 104),(R u1 Z102 1)⟩,⟨Z1108,(R (R Z5349 u60 60) u124 124),Z1108,Z1108⟩,⟨Z2172,(R Z6028 u64 64),Z2172,Z2172⟩,⟨Z2952,(R Z6752 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z329 72),Z4576,(R (R Z7686 u64 64) u88 88),(R u72 Z329 72)⟩,⟨Z1350,Z5476,Z1350,Z1350⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6180,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3298,Z6870,Z3298,Z3298⟩⟩,⟨⟨(R u12 Z569 12),Z5093,Z7823,(R u12 Z569 12)⟩,⟨(R u93 Z1536 93),Z5632,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2588 49),Z6394,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3594,(R Z7111 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z932,(R (R Z5219 u60 60) u124 124),Z932,Z932⟩,⟨Z1831,Z5797,Z1831,Z1831⟩,⟨Z2773,(R Z6570 u104 104),Z2773,Z2773⟩,⟨Z3881,(R Z7322 u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4384,(R Z7590 u98 98),(R u12 Z156 12)⟩,⟨Z1155,Z5378,Z1155,Z1155⟩,⟨Z2220,Z6068,Z2220,Z2220⟩,⟨(R Z2998 u124 124),(R Z6796 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4616,(R Z7748 u98 98),(R u65 Z441 65)⟩,⟨Z1405,(R (R Z5518 u60 60) u124 124),Z1405,Z1405⟩,⟨(R u80 Z2480 80),Z6216,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3327,(R Z6963 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z708 80),Z5133,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2647,Z6430,Z2647,Z2647⟩,⟨Z3649,(R Z7148 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z979,(R (R Z5265 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1869 u104 104),(R (R Z5847 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2796,(R Z6602 u104 104),Z2796,Z2796⟩,⟨Z4148,(R Z7370 u104 104),Z4148,Z4148⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40070 ok40070)
