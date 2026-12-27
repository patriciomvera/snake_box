import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s13320 : Store4 := (node (node (node (node (node (lf 57349) (lf 112713566560397) (lf 3277079) (lf 1044942876092203076)) (node (lf 13758472331) (lf 1826971) (lf 3187075) (lf 13758472331)) (node (lf 125356406513796) (lf 16040960235) (lf 7527091332868290822190) (lf 125356406513796)) (node (lf 31339772796951) (lf 16577650871) (lf 698136016963354636) (lf 31339772796951))) (node (node (lf 4630814725) (lf 7449698319) (lf 3326247) (lf 1098992668690514000)) (node (lf 1155209) (lf 1990891) (lf 138550008840236) (lf 1155209)) (node (lf 1417261) (lf 139104127590573) (lf 9298122879135705120814) (lf 1417261)) (node (lf 12416639157) (lf 140753999036600) (lf 698140415144149006) (lf 12416639157))) (node (node (lf 1543626759) (lf 64327403610133) (lf 3227973) (lf 7674584199774221926408)) (node (lf 1237015) (lf 16443613413) (lf 2080894) (lf 1237015)) (node (lf 7449468967) (lf 140753462198504) (lf 9298122883533751631926) (lf 7449468967)) (node (lf 9224227824150015983770) (lf 210015244730478) (lf 1062934734143586324) (lf 9224227824150015983770))) (node (node (lf 145136138895364) (lf 135804116066455) (lf 3375457) (lf 8560226089090658467876)) (node (lf 1269907) (lf 16577798375) (lf 9371756731943835041836) (lf 1269907)) (node (lf 12282388627) (lf 16980549845) (lf 698136016694919176) (lf 12282388627)) (node (lf 1630279) (lf 3350935) (lf 1071946881670430756) (lf 1630279)))) (node (node (node (lf 1106053) (lf 130306960629957) (lf 3359007) (lf 1107993270875504708)) (node (lf 1171471) (lf 9224371956932425629850) (lf 3416479) (lf 1171471)) (node (lf 1324114368627269638) (lf 13429720636300764741676) (lf 9371765740242601426990) (lf 1324114368627269638)) (node (lf 65424633258007) (lf 17249001717) (lf 747682759690207244) (lf 65424633258007))) (node (node (lf 13221568645) (lf 663629) (lf 3309873) (lf 129752774836312)) (node (lf 114358739894408) (lf 7852597349) (lf 1425454) (lf 114358739894408)) (node (lf 3020201997) (lf 16040943791) (lf 139650057355316) (lf 3020201997)) (node (lf 172631513251882) (lf 2072827) (lf 891797947900542990) (lf 172631513251882))) (node (node (lf 4765048839) (lf 990909030104334484) (lf 3162439) (lf 7674584203072756809742)) (node (lf 10256777044238822162438) (lf 16443547813) (lf 138552693194836) (lf 10256777044238822162438)) (node (lf 855780147877691534) (lf 16577896691) (lf 139651667968076) (lf 855780147877691534)) (node (lf 12819292335) (lf 9445881521099733975230) (lf 936833944711200790) (lf 12819292335))) (node (node (lf 17716813830) (lf 1108003719927611542) (lf 3539297) (lf 1153022670817132582)) (node (lf 2342934) (lf 16040911047) (lf 116559775957036) (lf 2342934)) (node (lf 31339638464533) (lf 16443416757) (lf 747682759421771784) (lf 31339638464533)) (node (lf 126458200121478) (lf 3178761) (lf 936839992360697894) (lf 126458200121478)))) (node (node (node (lf 872488965) (lf 8707800064226900869260) (lf 3195173) (lf 1062958374113345606)) (node (lf 11745222795) (lf 17114587351) (lf 3383707) (lf 11745222795)) (node (lf 126455515504774) (lf 130307900154029) (lf 138550143057966) (lf 126455515504774)) (node (lf 7010591510958326464662) (lf 17249001657) (lf 936833944040112140) (lf 7010591510958326464662))) (node (node (lf 11074183301) (lf 16309199059) (lf 3506491) (lf 1108013062084804712)) (node (lf 1220629) (lf 7315693637) (lf 139649654702126) (lf 1220629)) (node (lf 130303739076749) (lf 1144045712696983726) (lf 112162400469046) (lf 130303739076749)) (node (lf 1548443) (lf 208915598884980) (lf 1062934733740933134) (lf 1548443))) (node (node (lf 13355786375) (lf 1761367) (lf 3457359) (lf 7674584207470803320854)) (node (lf 963870385950048390) (lf 7986815079) (lf 95669054717996) (lf 963870385950048390)) (node (lf 1071961176664227982) (lf 68727329415253) (lf 139652339056726) (lf 1071961176664227982)) (node (lf 1613893) (lf 17249067261) (lf 747687708499165220) (lf 1613893))) (node (node (lf 1006739467) (lf 190223699558474) (lf 3342697) (lf 140749837107256)) (node (lf 1315106069726666756) (lf 15503777959) (lf 7822338316140471222316) (lf 1315106069726666756)) (node (lf 134702591025317) (lf 17114783987) (lf 936833943771676680) (lf 134702591025317)) (node (lf 15772262603) (lf 3293449) (lf 1071947981182058534) (lf 15772262603)))) (node (node (node (lf 1409392645) (lf 5436432399) (lf 3162407) (lf 140750777180230)) (node (lf 14026924173) (lf 942187) (lf 95669054717996) (lf 14026924173)) (node (lf 11745468587) (lf 16980484301) (lf 9298077843139431333934) (lf 11745468587)) (node (lf 9076653869361651826838) (lf 17248886969) (lf 1071941932861472780) (lf 9076653869361651826838))) (node (node (lf 1006706695) (lf 1744981) (lf 3506497) (lf 1099009161364930670)) (node (lf 10182981059645083369476) (lf 6778560549) (lf 1671244) (lf 10182981059645083369476)) (node (lf 1062952877763674252) (lf 17248936169) (lf 9371864823832450269238) (lf 1062952877763674252)) (node (lf 1466539) (lf 9445872513900345000124) (lf 747682760227078164) (lf 1466539))) (node (node (lf 11208417415) (lf 65426915254295) (lf 3342681) (lf 1153022670682914852)) (node (lf 1220745) (lf 7449927719) (lf 9297942734051098345516) (lf 1220745)) (node (lf 11289920813158069854226) (lf 16443662549) (lf 9371900864724097204300) (lf 11289920813158069854226)) (node (lf 1459221260487139332) (lf 3195139) (lf 90168208588836) (lf 1459221260487139332))) (node (node (lf 3020005387) (lf 2056413) (lf 3309933) (lf 936857580050448454)) (node (lf 125906229502117) (lf 24160051300) (lf 9371900847131911159852) (lf 125906229502117)) (node (lf 9002857885867424759956) (lf 17114783959) (lf 1071941932593037320) (lf 9002857885867424759956)) (node (lf 44535388872717) (lf 3244301) (lf 140749837656120) (lf 44535388872717))))) (node (node (node (node (lf 155653) (lf 130306155323589) (lf 3375389) (lf 1062957274601717828)) (node (lf 11610988677) (lf 1728715) (lf 3219847) (lf 11610988677)) (node (lf 1026919682631049348) (lf 9224444023324234301610) (lf 7822239238048180518958) (lf 1026919682631049348)) (node (lf 31339772698647) (lf 140204310421687) (lf 698139315498287116) (lf 31339772698647))) (node (node (lf 9463472261) (lf 7449665551) (lf 3178801) (lf 1107999867945271376)) (node (lf 14026907785) (lf 133056612319460) (lf 139649520484396) (lf 14026907785)) (node (lf 3020251149) (lf 1957999) (lf 9371909855430677545006) (lf 3020251149)) (node (lf 12416639157) (lf 140753864818872) (lf 738675560569667598) (lf 12416639157))) (node (node (lf 2617368583) (lf 117112149942421) (lf 3260741) (lf 1153022668803866632)) (node (lf 3691175955) (lf 15906676933) (lf 116561923440716) (lf 3691175955)) (node (lf 7449468943) (lf 130857723298000) (lf 9372080996614564446262) (lf 7449468943)) (node (lf 12685058221) (lf 141304358953199) (lf 1071941933398343700) (lf 12685058221))) (node (node (lf 145136138895364) (lf 1108007568553951430) (lf 3408225) (lf 8781587017975575740452)) (node (lf 1269899) (lf 15638257863) (lf 100067101294636) (lf 1269899)) (node (lf 16308953267) (lf 16980549813) (lf 698139315229851656) (lf 16308953267)) (node (lf 1468229559387742214) (lf 3482023) (lf 140748495478820) (lf 1468229559387742214)))) (node (node (node (lf 1204363) (lf 130305886822541) (lf 3408159) (lf 140750642962500)) (node (lf 3154239499) (lf 14832804045) (lf 3506557) (lf 3154239499)) (node (lf 1324114369164140550) (lf 16980484331) (lf 112161863598126) (lf 1324114369164140550)) (node (lf 65424633159703) (lf 16577896681) (lf 828747552983023628) (lf 65424633159703))) (node (node (lf 10000375941) (lf 1712333) (lf 3195187) (lf 130852286480472)) (node (lf 1543675923) (lf 7047258181) (lf 116559910174766) (lf 1543675923)) (node (lf 7315234853) (lf 17114718439) (lf 9298113875234985246772) (lf 7315234853)) (node (lf 1564861) (lf 2089211) (lf 936833944174329870) (lf 1564861))) (node (node (lf 9597689991) (lf 1098999269653364884) (lf 3260743) (lf 1153022669206519822)) (node (lf 14429642899) (lf 15369543845) (lf 139652204838996) (lf 14429642899)) (node (lf 1071961176664260774) (lf 16577880243) (lf 138552693194836) (lf 1071961176664260774)) (node (lf 17114325175) (lf 9445881521099197104318) (lf 1044920335768289302) (lf 17114325175))) (node (node (lf 17716813828) (lf 1108007568553853078) (lf 3178857) (lf 1153029269094957112)) (node (lf 2342926) (lf 16040911015) (lf 117659287601196) (lf 2342926)) (node (lf 64325255864341) (lf 139104664461525) (lf 828747552714588168) (lf 64325255864341)) (node (lf 126458200121478) (lf 3211529) (lf 91269867700262) (lf 126458200121478)))) (node (node (node (lf 1409359877) (lf 8707854109071898132620) (lf 3227941) (lf 1071965573368102982)) (node (lf 11745222791) (lf 2883672) (lf 3408255) (lf 11745222791)) (node (lf 126456052375686) (lf 16980484325) (lf 139649654702126) (lf 126456052375686)) (node (lf 9076653869361651925158) (lf 16577798329) (lf 85221547114508) (lf 9076653869361651925158))) (node (node (lf 13221666949) (lf 14295916691) (lf 3350935) (lf 140753058881640)) (node (lf 5704425491) (lf 7315693605) (lf 1474612) (lf 5704425491)) (node (lf 846771849111306380) (lf 16040960233) (lf 139650191573046) (lf 846771849111306380)) (node (lf 1564851) (lf 208915598884972) (lf 1071941932995690510) (lf 1564851))) (node (node (lf 10134610055) (lf 48934106587159) (lf 3490135) (lf 1153022669743390742)) (node (lf 1237141) (lf 7047274567) (lf 7527055302971760164908) (lf 1237141)) (node (lf 385069) (lf 68727329169461) (lf 139654889193596) (lf 385069)) (node (lf 1459221260487196741) (lf 2105599) (lf 882795697320525860) (lf 1459221260487196741))) (node (node (lf 2885787659) (lf 1827037) (lf 3178861) (lf 1153051259327840312)) (node (lf 1315106070263537668) (lf 197919140266084) (lf 9298077842039919706156) (lf 1315106070263537668)) (node (lf 134702322458773) (lf 16577880279) (lf 85221278679048) (lf 134702322458773)) (node (lf 13758980235) (lf 3326217) (lf 1107976778201088038) (lf 13758980235)))) (node (node (node (lf 2483134469) (lf 7449747527) (lf 3227943) (lf 1044949473161969744)) (node (lf 1171593) (lf 1892581) (lf 1409068) (lf 1171593)) (node (lf 15772000427) (lf 16980484269) (lf 7896161322331974303790) (lf 15772000427)) (node (lf 1515577) (lf 140753999134952) (lf 1098963530625744908) (lf 1515577))) (node (node (lf 1543577607) (lf 64327135158293) (lf 3522881) (lf 1108016360619688046)) (node (lf 12147925139) (lf 15906709733) (lf 1736788) (lf 12147925139)) (node (lf 1062952877763625100) (lf 16040927441) (lf 7896161326730020814902) (lf 1062952877763625100)) (node (lf 1466523) (lf 9445872513899808129212) (lf 882790749048438804) (lf 1466523))) (node (node (lf 13355901063) (lf 65426780905495) (lf 3359067) (lf 7674728330355460833316)) (node (lf 1515669) (lf 7986798663) (lf 9371729710346070769708) (lf 1515669)) (node (lf 12282405043) (lf 16443662517) (lf 9372081008709192351820) (lf 12282405043)) (node (lf 125358017388676) (lf 3219847) (lf 1044925283906158628) (lf 125358017388676))) (node (node (lf 3020005381) (lf 1810587) (lf 3285391) (lf 1107999865461997648)) (node (lf 98967590576260) (lf 1908967) (lf 9372080991117006307372) (lf 98967590576260)) (node (lf 9002839869819446395028) (lf 17114783927) (lf 1098963530357309448) (lf 9002839869819446395028)) (node (lf 59928820162573) (lf 3277077) (lf 140754334187576) (lf 59928820162573))))) (node (node (node (node (lf 90119) (lf 114912724033677) (lf 3391773) (lf 1071964473856475204)) (node (lf 13758734477) (lf 1728667) (lf 3375485) (lf 13758734477)) (node (lf 1368103) (lf 1941613) (lf 7896026214343152943150) (lf 1368103)) (node (lf 65424767508519) (lf 140204310323383) (lf 698140415009931276) (lf 65424767508519))) (node (node (lf 10000343173) (lf 1504262754050588686) (lf 3211569) (lf 140751448268880)) (node (lf 1712269) (lf 1876069) (lf 98967723868206) (lf 1712269)) (node (lf 7315234859) (lf 8523735087) (lf 9297978767246163886132) (lf 7315234859)) (node (lf 1515703) (lf 1024123) (lf 747682759824424974) (lf 1515703))) (node (node (lf 2617434119) (lf 121510330671253) (lf 3293509) (lf 7674584201973245181964)) (node (lf 5838659603) (lf 15906676901) (lf 117661435084876) (lf 5838659603)) (node (lf 61026049777679) (lf 140753462198480) (lf 116561923440716) (lf 61026049777679)) (node (lf 16980091061) (lf 9445881521099734106334) (lf 747682760361295894) (lf 16980091061))) (node (node (lf 145136138895364) (lf 999917328870719638) (lf 3490145) (lf 9076734923155465437220)) (node (lf 2326548) (lf 15638257831) (lf 9371765739143089799212) (lf 2326548)) (node (lf 1482805) (lf 16443547861) (lf 698140414741495816) (lf 1482805)) (node (lf 15436792007) (lf 3514795) (lf 882796796832153638) (lf 15436792007)))) (node (node (node (lf 80273610948740) (lf 8707854109071898132676) (lf 3473695) (lf 936857584546742342)) (node (lf 122891) (lf 16980353237) (lf 3539325) (lf 122891)) (node (lf 100617059360903) (lf 15906726093) (lf 116559910174766) (lf 100617059360903)) (node (lf 135802102669479) (lf 16577896633) (lf 882790748511567884) (lf 135802102669479))) (node (node (lf 11074117765) (lf 5839167571) (lf 3211577) (lf 1062977065811017832)) (node (lf 3422740499) (lf 7047258149) (lf 117659421818926) (lf 3422740499)) (node (lf 7315234829) (lf 16040911023) (lf 9298122882434240004148) (lf 7315234829)) (node (lf 1548467) (lf 2056435) (lf 85221681332238) (lf 1548467))) (node (node (lf 10134560903) (lf 1098995421161226388) (lf 3293511) (lf 7674584206371291693076)) (node (lf 14429642887) (lf 1892455) (lf 139654889193596) (lf 14429642887)) (node (lf 1071952929991475342) (lf 9224480056519836713138) (lf 139652204838996) (lf 1071952929991475342)) (node (lf 17114325167) (lf 9408965512754617893054) (lf 1062934734277804054) (lf 17114325167))) (node (node (lf 1122439) (lf 5973401685) (lf 3211625) (lf 1153030368606601272)) (node (lf 1351717) (lf 16577781959) (lf 138550008840236) (lf 1351717)) (node (lf 64324987297813) (lf 2023543) (lf 882790748243132424) (lf 64324987297813)) (node (lf 630859) (lf 3227913) (lf 1044926383417786406) (lf 630859)))) (node (node (node (lf 2483101701) (lf 8707854107422429315212) (lf 3309861) (lf 1098987171132375110)) (node (lf 95667109314694) (lf 2883664) (lf 3506559) (lf 95667109314694)) (node (lf 1035927981531652230) (lf 15906676941) (lf 7822338317239982850094) (lf 1035927981531652230)) (node (lf 9076653869361651925142) (lf 17248985321) (lf 1044920335097200652) (lf 9076653869361651925142))) (node (node (lf 13221798021) (lf 16309215443) (lf 3375425) (lf 1071986464089030764)) (node (lf 5704425477) (lf 7852564549) (lf 112162266251316) (lf 5704425477)) (node (lf 1062952877763674276) (lf 17248936173) (lf 7822338321638029361206) (lf 1062952877763674276)) (node (lf 1564843) (lf 9445872513900345131228) (lf 1130534357884059662) (lf 1564843))) (node (node (lf 11208351879) (lf 65426915254343) (lf 3178841) (lf 7674593222366639472676)) (node (lf 1237129) (lf 7047274535) (lf 7822203208151649861676) (lf 1237129)) (node (lf 20401471532) (lf 13724904574675183108148) (lf 7896161338824648720460) (lf 20401471532)) (node (lf 1459212463857246212) (lf 2105597) (lf 891802896575283236) (lf 1459212463857246212))) (node (node (lf 7453250302387237781643) (lf 1810643) (lf 3195245) (lf 1153052358839484472)) (node (lf 10773348927599370608644) (lf 197919140266084) (lf 9371864818334892130348) (lf 10773348927599370608644)) (node (lf 6936804533563976614036) (lf 16577880247) (lf 1044920334828765192) (lf 6936804533563976614036)) (node (lf 1679437) (lf 3178765) (lf 1044936279022436408) (lf 1679437)))) (node (node (node (lf 4630618117) (lf 5436399631) (lf 3260711) (lf 1062963871671484496)) (node (lf 14026924169) (lf 1990885) (lf 112161729380396) (lf 14026924169)) (node (lf 11745452171) (lf 15906480301) (lf 9298113871936450363438) (lf 11745452171)) (node (lf 3825655861) (lf 1153056760913526968) (lf 1107970729880502284) (lf 3825655861))) (node (node (lf 2617319431) (lf 64327403610181) (lf 3178821) (lf 140753461534830)) (node (lf 14295408787) (lf 15638241477) (lf 1753174) (lf 14295408787)) (node (lf 1433647) (lf 17248919785) (lf 9298113876334496874550) (lf 1433647)) (node (lf 1400987) (lf 9335178535360133824700) (lf 891797948303196180) (lf 1400987))) (node (node (lf 13356032135) (lf 12618104419557713788950) (lf 3391835) (lf 7674737337554715590692)) (node (lf 1515657) (lf 7986798631) (lf 98967589650476) (lf 1515657)) (node (lf 12148170899) (lf 139104664576213) (lf 9372081013107238862932) (lf 12148170899)) (node (lf 125358554259588) (lf 3260675) (lf 1062939682415673380) (lf 125358554259588))) (node (node (lf 5167751181) (lf 1827027) (lf 3277173) (lf 5167751181)) (node (lf 125356406571173) (lf 1908965) (lf 98967723868206) (lf 125356406571173)) (node (lf 9002857885867424645268) (lf 16577781975) (lf 1107970729612066824) (lf 9002857885867424645268)) (node (lf 59928551661581) (lf 3162391) (lf 891820488761327684) (lf 59928551661581))))) (node (node (node (node (lf 1161938600137375748) (lf 130306155323533) (lf 3490077) (lf 1098986071620747332)) (node (lf 918828891447050372) (lf 1663131) (lf 3391869) (lf 918828891447050372)) (node (lf 1324087980348203014) (lf 68726792233005) (lf 9297978763947629002798) (lf 1324087980348203014)) (node (lf 65424767508503) (lf 9372058511608756486326) (lf 738675560435449868) (lf 65424767508503))) (node (node (lf 11074084997) (lf 1712209) (lf 3244337) (lf 127553751547992)) (node (lf 1712265) (lf 7315726437) (lf 100067235512366) (lf 1712265)) (node (lf 59926403964941) (lf 17114718443) (lf 112162266251316) (lf 59926403964941)) (node (lf 1515701) (lf 1040507) (lf 882790748645785614) (lf 1515701))) (node (node (lf 4764917767) (lf 1098999269653364932) (lf 3342661) (lf 1153022669072302092)) (node (lf 5838921751) (lf 16443547845) (lf 139651667968076) (lf 5838921751)) (node (lf 131403384938639) (lf 140753462165712) (lf 138552156323916) (lf 131403384938639)) (node (lf 16980091053) (lf 9445881521099734106302) (lf 891797948437413910) (lf 16980091053))) (node (node (lf 145136138895364) (lf 1108007568553951382) (lf 3514795) (lf 1153035864822644772)) (node (lf 2326540) (lf 16577847527) (lf 112161729380396) (lf 2326540)) (node (lf 31339638579221) (lf 16443547829) (lf 738675560167014408) (lf 31339638579221)) (node (lf 15436669062) (lf 3547567) (lf 891803996086911014) (lf 15436669062)))) (node (node (node (lf 1089541) (lf 8117504253868195217548) (lf 3490079) (lf 1044943975603830854)) (node (lf 385039) (lf 16980353229) (lf 3359103) (lf 385039)) (node (lf 127005875364007) (lf 15906726061) (lf 117659421818926) (lf 127005875364007)) (node (lf 135801968320663) (lf 17249001705) (lf 891797947766325260) (lf 135801968320663))) (node (node (lf 13221601413) (lf 14430150867) (lf 3359035) (lf 1071984265065775208)) (node (lf 7748434236364146507923) (lf 7852630117) (lf 138550143057966) (lf 7748434236364146507923)) (node (lf 59926403915789) (lf 17114718383) (lf 9372080995515052818484) (lf 59926403915789)) (node (lf 1548459) (lf 2056427) (lf 1044920335231418382) (lf 1548459))) (node (node (lf 11208302727) (lf 1098999269653250196) (lf 3342663) (lf 1153022669609173012)) (node (lf 14429905047) (lf 7449944167) (lf 6715398563727063498796) (lf 14429905047)) (node (lf 1071961176664260750) (lf 2007157) (lf 138552827412566) (lf 1071961176664260750)) (node (lf 2621496) (lf 17249067261) (lf 1071941933532561430) (lf 2621496))) (node (node (lf 1122437) (lf 189121973370964) (lf 3309929) (lf 1153035866164822072)) (node (lf 1315079681447600132) (lf 16577781927) (lf 139649520484396) (lf 1315079681447600132)) (node (lf 101716973625493) (lf 69826975031351) (lf 891797947497889800) (lf 101716973625493)) (node (lf 876619) (lf 3260681) (lf 1062940781927301158) (lf 876619)))) (node (node (node (lf 4630585349) (lf 8707854109071898083468) (lf 3326245) (lf 1107994370387132486)) (node (lf 1171597) (lf 843877) (lf 3539327) (lf 1171597)) (node (lf 1400875) (lf 15906676909) (lf 7896125293534955274286) (lf 1400875)) (node (lf 9076626847213796245654) (lf 16443580601) (lf 1062934733606715404) (lf 9076626847213796245654))) (node (node (lf 1105927) (lf 14430134419) (lf 3408193) (lf 1099008061853302892)) (node (lf 5704687637) (lf 7852564517) (lf 138550545711156) (lf 5704687637)) (node (lf 1062944631225090188) (lf 16040960209) (lf 9298077847537477845046) (lf 1062944631225090188)) (node (lf 1564827) (lf 9445872513900345131196) (lf 140747891392526) (lf 1564827))) (node (node (lf 13355835527) (lf 48934106488855) (lf 3277145) (lf 7674674287159932289060)) (node (lf 1515671) (lf 7449927751) (lf 7895990184446622285868) (lf 1515671)) (node (lf 3691421747) (lf 16980549875) (lf 9298113888429124780108) (lf 3691421747)) (node (lf 1459221259950268420) (lf 3162371) (lf 1130512369127571492) (lf 1459221259950268420))) (node (node (lf 1155085) (lf 1810635) (lf 3244397) (lf 1153055657374416952)) (node (lf 99517413499013) (lf 24160051302) (lf 9298113870836938735660) (lf 99517413499013)) (node (lf 9002857885867424759972) (lf 17114783975) (lf 1062934733338279944) (lf 9002857885867424759972)) (node (lf 59928820162629) (lf 3195149) (lf 1062950677531951160) (lf 59928820162629)))) (node (node (node (lf 4630683653) (lf 7449747471) (lf 3309863) (lf 1071971070926241872)) (node (lf 1712271) (lf 1990887) (lf 116559775957036) (lf 1712271)) (node (lf 15772016811) (lf 139104127590605) (lf 9371900848231422787630) (lf 15772016811)) (node (lf 171527639580724) (lf 140753999134904) (lf 140747891376140) (lf 171527639580724))) (node (node (lf 4764803079) (lf 48933972254741) (lf 3195205) (lf 140753864188020)) (node (lf 14295670933) (lf 15638241445) (lf 2064508) (lf 14295670933)) (node (lf 3154436111) (lf 15906709713) (lf 9371900852629469298742) (lf 3154436111)) (node (lf 2056347) (lf 210015244730486) (lf 1044920335634071572) (lf 2056347))) (node (node (lf 1122313) (lf 135804653068487) (lf 3318163) (lf 936838888352776228)) (node (lf 101165137297544) (lf 6912794663) (lf 7527082324569524437036) (lf 101165137297544)) (node (lf 16308936883) (lf 16980549861) (lf 698134917183275016) (lf 16308936883)) (node (lf 1026937276964839556) (lf 3285391) (lf 1062939680268189732) (lf 1026937276964839556))) (node (node (lf 9887797121270128132100) (lf 1827019) (lf 3252619) (lf 9887797121270128132100)) (node (lf 125355869642884) (lf 7449976939) (lf 100067235512366) (lf 125355869642884)) (node (lf 1499191) (lf 16577781943) (lf 140747891343368) (lf 1499191)) (node (lf 130305886871749) (lf 3211543) (lf 936856485035114564) (lf 130305886871749))))))
set_option maxRecDepth 524288 in
private def p13320 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e1ee800687730f5c003410b8092042a1dbc3ad0da904be159812e87530ea41dd40af81c202ba1a6c3ad06990eae1d583c4876b0eac1e4430387560f2a152c3af060509861d483b884b70ea41db420587520ed20ccc3a90779063e02c818e82770bb41304045840a076a001c44901aa1124022804f0ca2000c02386a10cb9000e20e8002826f04dc0d7813a808b10743288655008a000e32f865104b6112400186570d0e195416a81830dce1084219845908e21af417a865b054a1b1411c826f04a209640cc86648d0f1124343825a8d9701440f346b1803e190234fc2e903cd1a1e02886a08ccf0b0c388464d83921a1a12dc44901b2096a23dc1410d95096e12d841d81ba1122200c2910d61096e32680030cba0b4c32b865f04b61954333841c84b7197400186570cbe19341698449009e199c32880ab04ae096c0f1866508960bbc23d84010e161c62333c0d50891107632882570839063e0c7869e8cc3061c37c464185561bea122c2450db1112622486408c9310cc1f980008893000400183f3086611c4224829705f1191615486dc88ff095c0f1447585aa1c320c6c2ef0319112617b8002885f0fcc36b82f287e30fc40aa845f0851098602d82608847120c23a4419825a0ac40fe871a87b310640aa4399812a093e09e81548017002c04a4069892210bc0d440038cc2093c00180570c920144320805d0caa00dc00083f108be107c333870c8007093c330800301ba1984127800301ae01a432a8003006e1944320865d05be197c12b81e3089212041f480db0c9a0236009806680d3000c01b805900aa1944320864908fe004c055806900c5000e32e8003009e013401b865505be195c211865080d30fac24183d9011a001a001c6570cba000c02c86550cbe01a4383425b84b6061c37a40038cba194432086570cbe1c1c0c3800284d7060c085424f8cc2105c12741978702065a127c26b0c8219841cc80d50c8909361268275049d01a602480688c8b194432e86450caa195c0c182df008e197c12b81e3089611ec20080c901561bf2322c65d0ca20b94089817f0c891bae1c082688c8b011c06c80a10136197c32686450c92095c055801901920ffc24183d90dd5108e0c1865f04ae1c5c0f14419884610621fec48107f901a612a870500d11c6e17f83088e3302ac064418b83161bcc38bc10b0e0b1c142264715807a019a389c2bb0e2300bc10581da85b70dc4151400385b6000a0c2c3eb00c501ae21f8062800700fc12b81e30892112c240847b07d210040318003019101a616e8184800301a4000806a831b0634089426b8cc2105c135426184c207a2333c2dd0e0d11fe06d864c87330e64333443f88fe10fa387c017078509ae135866082170b7c085444f8306042c22784188e1b04fc0844663827a0252227c48107d201a2135c65d0e1a195416f865f007e01a41f983f10866117c227841f04aa078c08581090cca09440bf813d0282198c13582a08e1b197401f865f00d20fcc219844f04aa1994172870d0e1e194212ac2db04aa078a387c18f02251c3632e803f00d20fcc219844f0de61c1e38386648e1705fc08947098066037a383c38f0ccd1c1622f841e85430b9c1c382a106611c0e0a0810887870ad411e81d884d70f0c333426984d209f4135470180ba1a8237fc22f04cd0b1e1a482c705451bf606c864c8df708fc0ec46f9808e096c37ac6f30dea032237bc18b0dcd1bd6372844a8de70b6c12d81e28de311bc377c0670ddb117c1f8419985da01440f44197832e06cc0cc46eb808201c400346e982121b3e36780668dcf0b54022810a883b02ac0c1810b01921074372c47b080105f602b81e682f705f40d6817a8dc719f4074469580ba1a5213cc27904e6072c1e446e186f61ab236fc02d01f51b7616982f48db70b2c08146d984860a2236bc43308e104be00d812f01e11b56118834c830b061408546d38092078a23ec47b08f91b4617582a28d9f10ec1f446cd80ca1046208847f89060faa213c47f084d1b2e17981090d9310ec23544238902108a363c44909020fa2362c02903b903d634980f48d87118c14946c18902112235fc2ab03ad1af615582f486d7023c075435d86d60d741514307860e0eca35dc46508ce10e235cc293048203921ddc28f07751ade1d483b907760d2416082a287b7001c1ed83d88d6b0eac1b883c904fa0d32359c2950782123c23046b1839a0f32357c2ad01e11ab60e583c688af0a2c10943df87be115c13743cd87560f32355c03500191aa635482f48b6b16d42d982888d531a9423646a7859600d40ed444588be1112352c4830821105e17181e687c30f8420b407581c601d2351c47b08ad1a76178814a88131a74204440d8646053a1f1c3e308191a8617881e68d3f0bbc089469d8922118234dc44107f311fc1fc43fb88f60fea23bc47f08ed1a661d483ba8d2f120c21f469585e2044a228c40508c50f8e1f1845088a7119c2294693888a117c20a43c787560f1a348c43f090611b2347c11902951a361f2848a8d17046409c43b1874a0ec2342c685039d1a2621b84058912101212ec22d04b91a1e0ad81c18232070c0e04685890e10da21dc48108310f9e1f3843a8d0708bc12544878912121a340c4350cff1244204467d892a103e233840e891f1244247440780ee04e21f2c3e5080d) (ReplayFast.packedGroup 6 0xa9c169842e85ff003c34f812d0c1e0bfc1f5842502aa04f439f86c90b510bfe153828701c20a0413d828501c61a5c352812f089a1aac2fe81fd03ad006e23f86d4800b022c39b800f05fe0acc00d84150dda117c211800f0566006c20a86ed08260fe4096869b0daa001403f81fb0b561be4306445f8676022a211c03f00c10b6613d828505b10bfe096808b036206f409c828701c209ec07182ff0d56085424e833903fa182a17fc3390bc50b360fe845e856311e422281d6811706f4045813d0e6e06c409c82cd001e0bfc211855f0052009c2c6868b0b0e0ac42d94423825a055421284230d4a106409783cd879a00d40148566879b15b401385d285ff0a1c13d85990af204b41e642cd811604f417f82cc8b6703c4214c6d908250bfe0458737006204f417f431582aa1bbc21442ff81c60384355800107d60fb434b842702aa04b42c6858305621bd42c942cd8d16055404ec6870851022e166809d05fe159c0d881bd02721cdc045868b01c600041f6842709ea02542d142ff85660c5404e81b1037a04e439b82cd01160bfc345812f082611dc213830909ea07ec2d985710d7f027c2b045b3862a06c40de81390e6e0b3404582ff0d160acc097841308ee0c240fd842709ea10540aa81410b661bb407180950e6e003c030803f0d4216a22d9c5a5013e17a218ac1b1037a04e439b82cd01161a2c0d881bd0272038c3a18498813b06c40de81390e6e0b34045868b062a161c159802905fe003c078841308ee0c2439d809d0b02050c24c431584f60a1c39b8029042a06c40de8139059a022c17f868b062a0acc097841308ee109c20c83090e7613d404e85a689eb050c0aa431580520c542e9408b8d160a1c13d85990bc2022c2bc83cd8052085418a860481171664007812f082610541fc808a862b07f424e408b8dda022c04f86c90b65022e2cc828704f6084c30f81fb050e0a0413d828501c6134c03f808b012a16d2166c1b1037a04e414380e104f6038c3558215059a18142cc81fd025a127216cc0b7049213c2166c27b050e038c07086ab042a1cdc013800f036206f409c83cd0b1a157c15882d90b12044416682e5062a16521e6c0e3025a1afc0fe84d3079a02543a043cd89a60a040db811105de0f3419284f48d7f04b42b687450bca044417882e50bfa180401f82a70d7d1d160a0849885b3038c0a082d9007a042420f86ed012a1b242c04743828602542c0468b8e861a2c2cb4743825204b42ee47418e82050c09f85f08e830a1c140827b050a16940a085b48e7f038c04a473d8bca04fc2d346e981c6025409e86e88e771cec0fd81f70b191cee2c881fd0bfd1ce619d862c8e6f0384071800c8d1704ac2c34315804e1a2c2af42c180fa039a123c30d062a0a8a0b9c2c30582091a081c17302051cd6189830b0545114622882948e6703ac0a8c4090525040e1648102829b05440da814c8e630cbc0e683028e5f0b1407f471d81621c72206c089081903f616280fc8e5b0dec1da472b874e0e942a9472987a60cbc370472786c60982187c317061e0a8a1a9c35307611c9605f824a8e47123c1e04721846602ba38fc30507651c761a781788e370c6c34c43e3863a021409c422587c6089238cc3bf0cfa03aa176c2ed03c91c5e03b830502711c4619283c08e170dbc1df445388a612521fdc24b048e00cc1fd46c781820db40ca4067807a0b7c03386c703c51c1e15c801a8e0b0afc01380fe81a30b7c084400b82fe04f4029800b01a11c0e00a86cd05591bf634384148df3015c34f43f780aa0fda217c42f0da91bd600986fa81df05a407746c585961b12208c2b702da018420880f282df00c40b742ad855a006a0efc2cb006a077a378c47f00c91b9e000847f8dda11fa36cc42702a91b5e1698015055a1992354c2ad059e1aa400d46d580221b2601c80648d8b00d40ee46bf80220b3c332469b80ce0fac352801a8d2307d40eb468b85e611bc343c6ed0001199637882f2857b0af4022c02f0089197e16c870283d7032412881ea82df0afc0b781008cbb07d432dc2b903ad195e171817c828b0b64008814488930ae42244655817e05e2328c1f1054905160a286e88baf0bc4088401b803604a4078449185920402244c15b03920652241c1c30d15032e06580ae890304fc254447f88de0bda0ecc2b901e21a4c0ec445d85960402225c2cb01fd0f7e023825707be112a07dc02701f510c60288416842f0b542184211842209dc10b401f803e117223dc31d06850fde0a383f6886710cc20e4047808e11fa23ac2930776118a238c2ef0221119e0b183b688cb047c151445f856201c400e812d00fe1a6c0eb445d847e0752218c43108550bd615482f4883b007420e445b857a076a22cc4ff018e143a17cc29703ad0bde17c829705ed07a602881e8889b17542eb8288889307e40eb44338d221af2218c6c90d790aae35e82ab003e11b434b81d88857010c23a442185aa042220ec1f90d7d0fee16181da87ef0bac08843f387f6001a0f4c2e303d10f7616a847a87af00f4386418b8092062a135c04904d50c1e1d28306877f0e9c1df43b3874a0eca1e0c3a707810f2e2338464879310cc1f943c588be11321ddc489077509c6248827082b3120c0ac43bd89060fda1dcc481077109c622d82708777117413841a9886206a20acc42b02b1)) (q (ReplayFast.packedGroup 6 0x38c00680290b1a00942c180d7031a167416881d481af00942c18587036206ec2c5817502d212ca04dc0ef003e025407080e301da035c2c8861b0136175c006813d004e000c21482ac8137035c30f801f0c1a088c04d85aa81af007c06b801f012a03bc0768029037a06c409986a1050e09ec10780f703ae07e427341d78bfa086c30240ed81ae03b4014809f01c2038c006802503ae04a42ed85e1059e10ca0ebc5950b32160c16781d5855608fc2c940ef803e02540de81b705ca044404d814e81db16440948002813f03bc2c64095813e03b404a801f000a07540eb8741066607ac10182ad082a1114014841d0e79080e2d7813f0bd907ae2e8813f0b45075e0db81bd029212a20eac1b7037a05242c484810b0106161e782608053038407180290019051e0de81b7079903be09485d281db007c06bc0e101c6027204fc09b003d025600f80e101c6025404ec027001902562f48591003e06f40d881b70266000c094809b029216ac09f849880c30cd4312401f813e080c00f8061012a001419e8624812b051c0c280d70406027c00f8061000a025404e81f90b1e03bc07b409d8bfa086c1998604812b051c0c2809f0406007c0308005050e0384140827b050a038c355833301ee02542268613025202740764095850e0a0413d828501c600fc10d821d0bc216d4094809500ca04f41f840f781ee163a0c2c0e101c60b64355839681af035c0a3c01f0406027c2248060822b0ccc30940ed81c613d40aa86630b51035e04f8203003e018406b80ed0b1d03de10d859881df0874166858081db001410d842281af03bc06b81b1037a03b4099849a81af027c101801f00c20014143828104f60a1406b844d0436040a06bc09f050e038413d80e301ad03be00083eb0252004404f80050406007c03080f7022a086c077810386661782077c21b0d2e048400880e101c61aac199860503ae0ad431c810301de170a08ac6970252048407080e30baa1aac2fe81d7056a185408185bd01df01e407740f7813e007c14380e104f6038c01f85d501af1aac10784b880c3038407185950aea186c3078011007e018406b81290bb61aac3008079001a00c42df818501df1a5c1ed80b303a9035e2ca85750c36183c030803f00220a1c070827b01c6035c2ed86ab041e1804273800d006203dc2df8527016e018c21f81d481af018401f801101c6086c032869b0c5e0fac14b83bd08be16bc3748095028e17b2030c03f0022038407181f90c021aac2ed812900ca0fb4213821d073216ba00fc203056e105c2ba801f0b2a038c07086ab0bb604a400680330b7e003c03085cb00020fac35280ef01ae17d2030c2f103d601840bf83ed022a109c127401f8406027c20b85750c02038c070800d001e165430d84130bb600c42df81f900020fac34b801f0c4d07ae01d80ab00c60fa41fe81ea88f30cd4319446d86ae0d32224c005085f0cf42bf442386661662209c7070d26112215bc417013e080c07080e30b2a15d430d85ed002200f415b86010d56176c054869b052e1ba215bc03d002207e403283eb07d21a5c21d81d7052e0f5c08482b70b5d0bde008814482fb00f40a2c6cf0cbd027e10184130aea027c17b817d0b2a16bc31781450d4217b20a2c0390289027e101841305ee06f40db860f013e080c20982f70c5e038c11180950b5d104e19f800487f317c42f383dd844616921e6c14b0e7d0e5e00880170b19027e04f814e85ef0cdc00242d9802a00442c341038062040a161c43b07ae16ba0bec1bd036e038c04a869d02f90ade09e873e84071b9c10142b38b0e163c01f86d68407080c2b942a780920f72101c00501c2038c10186e70abe15b435585670d5215e419a857e842b085417582e70be5085631d82ef0be1080e101846d05ed080e07080e30d2e1a9435882f708de1bb4000855f0ac61c1c2b380310019074618086d081eb0b0c07a412f81ee04ca07ac20303b5022e0e882d901ea075a002c0050e6e04bc2bb80250b82009c2ee868b0116180c00781d9047e18a2097c005036206f409c87370116180c0078597025e1774018800107d61a5c2e0860304f60a143148249003e08fc03e84e8825f1c1c20a86ed042a18b409784230c21085638384150dda1b5403286a90b6200f431a873f028e17ba097c707082a1bb436a86570b61022e2cb80350d16022a030c03b00c1022e0148577006a177401985c1001e00041f586a501e20ab407782b70c5a17dc1cb8636800b1cdc03781b1037a04e439b808b000a0a9c217869f0ade08540fe83cd056604bc352846d06761b742ba4215800a022c39b81b1037a04e4153842f025a003c10a83cd025e104c1fc86bf08bf01c403f4215850e09ec0e8821509cd10be09681b1037a04e4143827b042615c419cc1fb09cd0bfe19c857e854f003c143827b0abe00a40138025042a163434585870b060a9c2ca833b0e76160c2c6827b050a164c124823f09e10a9e3578415088a19042c940058e6e003c002842f0b2a0a9c22f86fd05fd117e00780e101c61aac018858d0b06164c3208649088d10be04580050672167a17fc68b01e2161a166c03f01c602540a3845f0b1100160458737001e001417f803f059a10bc2d7873f028e17b422fc2df0dd110be01f82a705a61992166c03f001e10bc1668601006a176c366812e885f) (q (ReplayFast.packedGroup 6 0x1a5c04dc6fb0c4d0186028860100bb0ae400b80e300ca03c41f581210d2e1a4404340518cce0012013c0e30b4e168c10580258262021a00dc03d0012003c3744013803e00dc028801b00aa014c0098027004a16242f385c500220b4c03283e90d82011c2f54025803e006c02a801300a2009c029803705aa0174008858f0b0a00942cc82a7089e0aa42c5838d0b35017600f803700ca0fa421d84210282007c02a805301dd009e00f80370b2a17b417b862e80270014180801f0036014c02a8051006e009c02e8093002501760288005048e0a8c16283170136126c03e84b8804f0b9c013860f0b1e179c2e3861700221b3c37b4027804a004437885ed0b96062c31840258b0a16240c5859c8027001419a801f0036014c02a8051006e186401280110b2a16142c482d3089e004c2c54025803e014400d805500a6001419a8619004e17b42e580250c4d009e14f8005066a0c0400f8037050206dc16980650dda11bc19882f3076a0aa41a4863e80370144013860f0b1e006c2d4402780a2007c01b805d05a6018402c80a1002201941f486ed0d8211bc01385a1008e16b2013c01f00b2001410e8223004e172419b85ce804f0b4c01b80050de6011c01380c3066e18aa061c105042a0b4c00285ff0c3e188c18082c705ea1882050c2d30b0a00041f486c1008e164a030c00500c200442c08223043a166419b859080c3007c01b8005050e0a0413d828500ca0fa421d80610b4a197c2da83350b6d018600f803700ca0fa421d821d000a10ac1fc83370bd1017600285af044611e4317405b8b46088c2f04051803e017c02b80a9003e01740288037000a0cdc02d85ed0ba21c0c2c4405b803e00dc02d862f0bc21c0c2cc405b85b2007c01b814480a3007c0048005058a03fc090805700be0184054404d805a0b1409880fe80970284036801e800b012c30180050012041c30e81bd0362029409c849b08961a2a025c005009601542d8805d0c22041c30e82230c6a01341698738809b0014025805d0c2201542d8804f0aee005c01b8065044618d4376846f020e187419d86bd0c59012e002804b0aee005c02885ef0aee1844026862880a317bc0258577002e001401b81070c3a015c02d85b10b9a04fc03283e9014a030c0388596809b00dc16f80250b9a014c2d886cf07ad012e2f78005037a0a040db82850096014402685b1029218442e6862904ca04fc12b850e800b001408380a50c39041e08485b102e204242d881070b2e06f40b7802f036e06340c185ee831b0384071805d001905be0b785dd0c060ae4010822704f60a1c10681090b62041c2cb80e3031a15dc01c806501e20fac0908697010e00ac2e086f50c5106360de81b101c6008c09a808681e30ae401086cd01e105be083859701c2038c016800d02de1844084821d0b6105be02b85b102de17bc0de81b703070524240416f82de015402e85b102e30874308416f81c603840838597026700b40064109820e025c2cb410780ee041c2d88133021215dc08385b100ee0014008803d00ca0fa4360843b00ae014c30885cd05be042c06381e2826717bc02a801e8213041c2d8807700960012083c077020e15dc10e861100a20012083c089044e01dc02f80a8818710ec08380c3077103de30f865f0bd103be30980ed8b9e17c4012862a81b71a040e740d7813a087c05cc21d0c25027e02e85d6813b0a1c140827b050a16ac2da821b0b5101860d881bd0272007c02e8057006e0cdc030874100220c5204dc2b30b29018600f80370b12019c2cc4029803e06f40d8855f0052158402a8061013604e42bb812d05fe15a40de81b70af2052c3a2409b885e0182045c3330af1019e0a083d90cbd018600f80290ac2015c2b780550ad20b7c02985650abe15d403081410af2019c2b8818b086615f42b682e701160c04163857b05520bcc235843b04d615ac1c8857e8117019c2b8855f050e06f40d8827b027215dc109812d0671019e01486be80c3158402a8569006e015c2b782df0212106c21380670aee002403040298abe007c00480290ade01742b4813f011615d4215841b084e019c2bb806180c20552045c01f005215bc02e805b036e02240de81490ad204fc04e85650abe01c401b80090362022c03082bb093204cc04d8100813b15942b481b7037615ac0c88183094d026e0b2816f02e215cc2b1857b048202ac04ac01907e602e2045c01f005215bc02e8569027e06dc04481bd0292157c0d881390aee04b424c4067825a0552014c0290ae50186090808a80530224054808f003e00a42b480590aca0a0414281e104ca018403382570abe06f40d881390aee04b4275408b82521cbc2b34067837a02240db8337029d018600f80590aca095c140828503c209942874029803e0b7c01b870d083e10ec10e8223078a11ac2b8857904aa15f419d85750c8a15ec1c4857e804b095c03340138026036c2c1401f803e029c012809b00c20012013c2d30d79009607180e1001a027c0128095003e00a404d83f7013a06f40d880270266022c20e844707c20ab42d1821d0ba9027e04a809b05d6079a045c027013e126a012c005050e09ec00f8029041e026c199809d037a03840d880e30c0207e400e800d004e009409985db0b7e04a415c808a813b026c002809d0666165204ec095003e0384071809d01c2) (ReplayFast.packedGroup 6 0x1c8c230415d8d8a0842065c23702ba032a0a8c4050581050e063805582a203a2029c05300aa050a0f3c295081203aa080c48f0cfe04640e48100826b0d6409a4191851a064207ec04b01fa1b7c1084137880a121c07383b300ee04da0f1c32106be096a0f0c3690ca9062e0e4818a83b30dcc1be830e83af0de437f4137860a04da0eac36d04d107060ba868d06a506ee2498497012f05ac04b4003851a000a093c12700d106de147831f03330d7c102419186c20812086c10d029106361ac83b6831719fc24781050372040204fc381019e065c04f826882eb02dc0724035806a11720b5c405090e03940b583b0826b0d94151402d827204d40168490805700b40158174831300a42014185864602240a64107820e0f020c1c3bf031203a20bec14f02920bac089417b838a0d8c0c241058cfe123c082417783961cb20b8c175059205e2018c177058a00c20b7c28f063206620a5c32b078d04c61938130828f1a240e74145846a0dcc1ad80c28287056c0c841418e16031c371413f809e044a099c23d0cd5018618b806081f307ec1d9406782b603e432683ad02b619340e483af00cd04c61868650822b0da405f817a82230f5418d8014821f0c7409b410986320ea2083c097092d04161df86c701d1040e08c81cd065e003c05082ef0d1d04061e0840d01d503fe2438405038600bc07383b303721c5a07cc1c301f20d9c0bb40f7890a1234078c029012d03be1b382fd074503b61e986e081c303840ae81c080b3016408840d780960932068c0c101bd030e0af834c806305dc0bc803101fd02e60af835b0d6902961bc840081370e1404d40a18296053c02a8112813b03e409b409b87060a8a04cc11b0ca1025e1f381ce812b02c41a7824c8117031c0744087817e0932035c37500b9019e1518065021e064a032c37506fe0a8a030c1c301f2046409a405d86520cb4151405b874e1aca02bc02103b1010e021870c802b071400a404980920342028c2bf0201012e01a844a807b00d436d40398cfe123c1df80e906da03041334037839e1a24160402f880a121c072871d076100a633f848f01d2061c1df402780e20252012c26d04b9007e139827d00370da4392401586c6096a009c379073d003e0e6832f078d00261bb82da800b07fc104828880070d841304001800a000402580030ac2003c2b88009043e022a004c04b0002003c2b880030ac2002410e856e80130004025857500061584014800501c600240c68569027e085c215856d0836082c213808702420552004c57500520024017856d042e1a842b4400f809600040528028800700040258097005100060028013067e000c00080050036007c012804d0baa00540078613004e17f402e8039012e16a2013c00501c2038c105800d010e00dc02a812100ca16a41f681430db1009600d8005009a007c00185e7007a001400985d5002a01941f4843b0049007e00080e301c2003400d8013000a1c4c000818d006e015c199804d004e007c2ff80f7002e1b3a013c0e30bc2181400a80f100ca04841f580870d2e197200fc0e3003e048404381f5004e197c20f86ed00ca087c00b85a6804f17442f2801500d6196a00fc0670ba203c42f2401b8036000c00f8037000a004c02f858f002201941f4843b015201542f380258cbe045200dc01f00be015c05440038026000c00d8011000a0cf42cf4003800a000400d8025002a005c0288003012e08740134051809a0012012c015002e038c07a83970ba6081c012401b807e000400280e30036003c02880f5040e026404381210262016c07885a704461812028c00f0036078404b809d01ae088c30f401b800a004c199803f00ca0fa421d801f000a004c028801b00b2018416b833d0c79018601f806507d21b040f180610b9e095c31540618446168412b85ac80a300fc03283e90d8210ec00f805500a601440f180610cbe171412b85ea80c3007c02a805301d9014616b82df0be1006e0f083f90e820342000c009002606f40db800105ca003c00d8009012e007a007c01306660012000c00f0002001400983330012179c2f8814707b9003e000800500260cfc1998105001e00240a3809d007a041403283e90876197c05c80f68003002400f8013000200f4171802d005600bc0078009000a0aec028806100ca0fa421d865f0666170a030c03d000a02341f583e90d2e10ec32f80610dea0ccc3154061805a001415c810280a300f400285bb0ba602340be841107d21814303843b06020a8c1a4860905ba0f5c37485a68003004c00082e3002600141998009003e06f40db80970037053c08840018012007c016802b005e003c2f285b90ba20ae400083eb0d2e1bec2f5401380261b9c0288601002e02842f6809b0c1e018416f803d00ca006c16183e880c31b9c05085ed007a004c0028061009a176a04dc6e7014217b401e801300a2180400b800501c6026c004805700c216bc03285db07d60fa409886970876021c38681f505f1026e373801301c2038c04d81330bb5026e00980a10dce17b401e80510c02005c03283eb0d2e0ae4030802b013616fa050c6e70026014430080a1031a00ac01685bf0bb60ae4000862707d61a5c37a40a1800a038c30780a10bb604c40168087040e186c04b821d0b5d028601f80510c02018401585bf057200fc00b806507d6)))) (q (q (ReplayFast.packedGroup 6 0x7141b180150346056c018418383060642081c35707560cac15140ed87a60cbc0768102825708a409541958962054c251419389ca054c2844183825a0c4c185806480b30e840ca819305f60162033c18901ee060c09283b28003019c0df800081270244049800c8003068c000409d862e02720e9c3cf03a5022e1ea808a80670f4c019402d822200b2085c3cf021506861e981a081330f4404c4001838600020f4c19b03a100fe01f81bc83cb05141b382a283a3121c38f81d083c3102c33f8405090e1184005413386ca04ca095c08f03cd00462498011092903661a3834505f60c3a066c22f05220de409583d301b2098c066869e83bf14bc0ba855c83bb13fc0ce84fc83b70c6c0de409788c6025c23441d7881619fc21a816a83ab14a405b854c81e311840788468819f19fc24780e9077e03041b682690d2a04fa031c0cf00c50666117828b0035029619780a4805b0f540e3831b005a011a085c32f02161cc4139800f06ee0dc406487350331074e0d88008819300240f1400781921b94003416b82d6073a0e8c405040500be0ad802e836b08a40f6836b011e0c941124183874e19fc247818300d10626201848502f701441d9416381960624073404b879e012a07cc40308c2121407380f90529045617d8734815b0a341ae820481330dec0bb827d013209e4370832b064e1cd40cc82a28133058c236408b828a00541b181a70e6a0df41cf404b82f600540e2836304ea09cc189830b015a00240d9834d01160eaa019c1a7006604541b482cb073e002407183270132012a01fc12d06260c2c1be803e835b031c06d41a5864e042a0d0c32b010d065e1e0821f01d5063e1a2835700b906161b6812c805b04640164159869a0edc13a82830426077a09ac0ab00820ee2096c28d06c20f540de8313061609841cd81ad05f60edc1514035806a084206bc0d70e0204b2086c3d301da06941bd8327065604d41cf408d879e04341b0808c829f07240dc816301e5042e1e8810a81330c4404c40678346019a0a4c1a703c1013e0278292821f0214087409f834a027a096c1a5025904fe0758185078104ee0e780cb086a10e403b867f079603ac14a8089044e02a2099c1db049104b6067819682570a440eb410d86ee0dc439a81bc82170c2c085830304e609fc34c81af0549042e0d581b50d3209dc15240f581361ab2079c14f03a2052206dc0db01d1038e01986a7022903861d283ba81b30a441d540d385c20d2c15140ad84c209cc00483b4814702b40c0815907fe0322046c003037a06b40d586b5078e022e1958734804f039401380e6810f0a441bc83aa80a706740e7402b8aa614a40e0854c8003072408c815b0c9a0384071800100560034029810c80d71c4433e836a80c70684244405f82b201a201dc67f091e03a401d83be80af07143934051825a039a021c1cd0085013e35d81ce809b08a414a40498cfe022a023c1c70636096a022c1c70e35010e197814e807703040ea403386d2021a011c2070581008634283b2803b08ac18e8344802f10dc21c8011880a121c1e5800b8d720ec2002c393071e00143218023071e0e4c00b80050c8610c433682fd0ce20e2c33b802105c20044027800a80230f7c16f82d70cd219d409f806b08e1002e33482df07bd00161c783930016194c01d801d0c8e0044031838f072619c40058653000a19b412b8017071619dc17e83ef0d460084137401d871e0e4c002866d002e0af43378057071e0e4c00b86710016194c002866d04ae0e2c33b82fd0042007422a86c100a2011c33482d707ee19d2002c38f0726005c02f800b0ca61c2422d81f500760bf4002866f008a03d432b86470ce6192c008807100c60fac1de812d00fd00161c782e107160e4c17e80170016017c384845b044e00cc0ee85f90bf6001410080490489001600b82fd071e0e2c1c9805f00161c240ee82e108b600cc121828b0bf217ec02180050093097c0f2404385fa0b8410982ed03e200fe1b982a28067017c38481dd05161a0c0f24021847209040ee80330c9d002e1c9838f001604ec336400b871e0e4c0c7866907260e3c01083e908761b04028825105be0e4c1c7804302160124005864a804300fc04680d30c9d007612b826e802f0e3c1c9866b0ce20e2c33b801d0c861c3c22383c9002e1c5433480630076063c329401d87260e2c1c786770cd60ad4338813305c2007433780210c8e07e40e9843d0d82013405186cb0cd9028e10d867500a219a41fb8057843a192a028c2df0da5013612881e90cda095c011c0d50ca500861c78393071619ac338802300a219cc33b804d0cb200841e1844707c20ad40798677009a036432c4051871e0e4c00e866f071619dc33582b50ce204cc0fb81d30882110c23b847d01460c2414c835502ca015c028865880af0e3c1c583930ce204cc33580570147048409587050cb100761c9838b071e19dc33582b5067e0cec3398675003a028c323401d83fa0074158841882db09b41494133826619da06cc16d01b2193a104c3190379078e0e683c6837b0f540c841b1838e078a000c1bd00020c140d8813883d707ac14940d7819e1baa05fc0bf06d2035c08a41478a9e09b42a54115834e0452065c14701cd02ee05d80ca840f1a341834203805e039c0dc840683ff12ec13684bc83f70a0c13b824a83d7) (ReplayFast.packedGroup 6 0x7401280090053127c011c02302e90026004802909f21354017812b09e100be07a84f703ae0daa014c00902ea070420184050cfe10dc231805302da00a4251836b00f100a633f836b00cd002601484f9008600bc08f84f7012e0a541138008805305d40e08405086e118c029816d00c6012a012c00709b9007601d803100d2007426182c10047100c202867f08c601ea00ec0250052054c28a801d0046026428e4025804a132c3948037004614d201bc02f0e5214f2012c17f033a00840128037005e155a034c15300d200c425580b3099200460c48097002101ee0ae8294802f014c00b843480d300c403481530a1901a611584cb00ab010c08f8009865e032c1e9800905760322010c1570041013e003804f00aa0a4c0cd80c108c2118c20280e501ce02c40b381690246037c03480fb0bb100c60ba81c10806101433f843708c6054c0758053052a05b401880670096065403cc0790a42053c283407981320134280404b80960134263406780c6144c07a851080c70124025c02f0e52023a024c0b3099900ee00384b28063123c0ac402f808606bc01d4021833a0082014c1530a3d007626a8503003a1452012c4f90a7e156400ec19d006d002e0638024800f002c0b2800702a60072005c165000e002c014826d017e13a2014c165000e00bc00e4007817e001a013c67f004e03aa00ac3d30e61001e00381c5034e0d8c045801507aa012c014825b00660c2c1d180d3006100ee19783d10212078a014c1c507aa0d8c130827504b60e740618114802f03c4008c1610529001e00384e9000e00ec014801103c2005c07481cf0182066c27783bf06da061c24484e2805307340d383d3001e02e4077837708ca00a2020c2930e6601542318405090e0394073802707620ecc05a8071055e08ec09a80e108e607bc0f683088077001c2764009865e0f4c1a24007800e0a4c2318487080a05ec0044029839a0f4c39480a08013001c1498463080a039405880e700f201ec230867f02ca069c399804f01d2022402080ab001200a40cf83db085900a607884cc80130f4c021800f037206bc08f81710011001e00384bf034e00a40c4867f091e03a42a6806703160efc09f82590a761c0401d402984da062425e84c100c6033a003c007014a051a003c1cd0046001c0d383d3014a1ca405c800f01de0ddc00484650262155429a80490311001e0b2826d002e07841d2818901d2073c075804100520224245804307ca045c0348181000d00a61d283b107660d44092802880c70e04031407d8d2a01f4089408f8a8602942a04081823a02440f9808100e901f6177826880af04640e1812e80670a7414d838680270d141a382fb048d002e00f812b00161314005801f0256022c00980e3098601ac2ad81e106d5002e00f800b006601ac2a84033806607fc017400b80ae007c0cc8059002601f4035836b081619fc0a98405090e118400584f880fb01ac0a984fa80bf01ac2ae40598456041a017c08f0e65004e1e980128053028c034401f894a00760d3807d0052070c017805f00b2007400f815b0292147c28d817703a2124c20583bf00730964074401f834e14240938504803b027c2848503003a007c11780390a01016603e8029005e069c0e181d10926102c21b80e900b2073a02fc05f02ee09b4043c4a7013e12b202fc1c3034e004400b81cf03a2102c0748059830e0efc2584039807203e2017c07d0052069c01983d300260164255802f0a0a09b40bb402f895a09b40a14029817e01f404381a70052017c26a851f0a360504281815b031219fc247810501d20efc0d58259005e1b0a02fc3a500be135c26d826d045a1ccc0f5822108e9017e28783a504da05b4027805508c2118c06380c5090e067c1d883b3085a0d44092805e8053027c01484d50a3e019c2814029813a136c26780f101ee005c0e783b10052100c35c409d832a019c25340878066069c1e9801300b2021c255405987a6056c1bd81cb00b1021e256826d02da015423180c7080a121c0bd84ce80fb01f408884ae80fb02fc03e4013834e06840098087064e079203ec4af06c607140b7808b002a012c03e85130282027426781510a0101f628b852309ae141403e816282ef070c149804f03d2118a013c041004e03920b0c67f02bb123c0cb4159843e0f02003c0e700f2039400c8006829f0a440bb4107810a0c740ae810e813b124c231870b02da140a00ec08503860f8c04e81b902360074191810707810076042822b063a0844087801d08f60bec1c7839502b20a8a0a5c405090e05ea012c36f0e16114c012412783860744249870b09fd015e1ea828f00ad00d61158085063a00d408740cb87a60cbc1a34021874a06240108127019503f611580fc8213068c177814c81eb0a3c1ea8319040a0d5c08481ab036e0694004814b054502f60b080bd0e4102ce1ea828f063208ac0db818f040901961ea81c9037a000c1858313029e06bc032818d01e5026e1e881a501ea026a003c0b3000d057e0d981b902be03ca0d1c1a5001e1cc413986b6802b0f5400a40ad87aa060a04dc1a507a202b41ae83130e6a026c23340a1865e003c1bb80a082ef0f4c0bb4107820e07a42494191833a06b2081c2e90e020532013c0ab004d03d614d832b01e900be0d1802e808b069402280470362074c1398102802b)) (q (ReplayFast.packedGroup 5 0xa5423084630cfe101407480e701ca01c400c807f026a0fd2006c01d004a0032014c2290a4d009611484b88043066c06e813a801b000c08c81e7052a0224230846308d219fc20283e701d2039c07281cf018201dc058819b01be01bc053802100ea0032010c28304ee04cc0fd401d803a0054008c2290021005614a8463002a12fa00ec1db000500560018405090e04dc07283b10d4e0252009c101019d003e18e810f001e0214241400f806a03f2005c08300ad00261ea8044800f048400140058a5614b4297800b0a49000e001808903ce03ac205867f086a001400380090452139a004c40502960b040a98519003e05d40298515015a1402003c08901d619fc21a840f0816079c0038009001e05ac009822909e5004e08584a30052061438c400f8452137a004c1cf080a039c072800702960b0409184b502ea014c0b381a9074e00242ad8557021a14da004c10b07aa15640c18538800b0224075840b080a19fc21a840f03ce089c0028009004a05ac0ba84a10412127a004c40501ce01dc0e780e5000e052c0a9812300a204a400f817500a6059c0d483a7001e065418c851d021a141a002c1f5011203ac205840501ca19fc21a81cf01ce0064207813d001200940b5816702aa10941de807f00e60012004c08901d619fc21a81cf0816101407280e7081e052c091800902ce00160d483a70009003e108803d0bbd001600280488013001c05984b6800b0f4c115832f001e0dc40094003801200740018005002a04ac00f8031009a11a404b83e709b2014c04d84ce802b139c0a9801f09a60234086851900421402002c003003a0014008812b005e144a002c003003a001400440118a1601ac2a44005825a0f5401f836d03060a840088015052a089c02683d5030604b41a38005033a14c200ac46108d2123c1f383bf00a6064a008c007003e00dc0da8526800700240018043023e0cbc00a83d304fa09cc06482fd02e60d02001c01d0012000c019801109ce013404b84a0802300c42a380110a9100ce00384dd000e149c018c2c104521142001c28d025a0f540de836100ca00fc0198003035606bc079823107f50076004801d006200e400380cd021a00ec0a984eb0322138a01dc1dd08b2036a01cc007003e054c26e40318456015400ec009003a00c201bc15309c100c6104819500d600be00f8017010e007c2688511009e06ec0c483bf0cfe00e200ec00904560204006840508c60a54201867f01d603a421b848f000e082400e81970aa214a406b80530a65007614a829304a61cac10c8270801b039407380b100ee02a4036806f01aa003405e8233015e06cc0dc817c8013) (q (ReplayFast.packedGroup 4 0x1c002801506d6118c20280e5003e008c05b851c800b00240014001800600440078011001a00740018013044e0084002800b0002018400b814501760174049814d01b21c0401380ff081603a4060826903b20e3c1a140278452151a00bc01703fe05da00bc229028e009c2ad80f105250016009801d0052001406b8017038200ac06b80cf01f2151200bc553002e009a002c01d000a07fc1494027845214da002c00700460012009c01d0006001c0f382950112118423184690cfe10141f380e901ce03940e780c1015601dc058819b005a02a403680230026070c00080610906057c0bc835b00ba0c3c0a6810305de01f40a3867b0cc219e2009c0070046118c20284610006077c00980048047118c20280e508c219fc0748487012e0ec40178241004d0016231840508c2000c0ef800500461322016c0a7005900be04b8040805b0a5423483e7039e066c231840501ca02c4230867f01a203a2002c52f0202001200ec02d00050046006801100b2000a008c011052a1184231867f080a039400e802f06d6007a017c0b7012e017c28e401d852a118c20280e700ee039400181c707aa044418d8047036204e41ab811b05460bec1a0832300b60752006c00d003a089c006800300370a2c042831d006a115c141801a803b07d4003801983ce) (ReplayFast.packedGroup 1 0x8005000601640038001000a07d40018019044e006a002c00301da009414a84610cfe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13320 : (runProg 5 (evenMask 217) (s13320,get4 s13320 0) p13320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  intro h8 h20 h24 h36 h60 h64 h76 h80 h84 h100 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4273 u20 20) u36 36) u84 84) u100 100)
  have u81 := (R (R (R (R Z4274 u20 20) u36 36) u84 84) u100 100)
  have u33 := (R (R (R (R Z4275 u20 20) u36 36) u84 84) u100 100)
  have u97 := (R (R (R (R Z4276 u20 20) u36 36) u84 84) u100 100)
  have u72 := (R (R (R (R (R Z4789 u8 8) u20 20) u36 36) u84 84) u100 100)
  have u39 := (R (R (R (R (R Z5374 u20 20) u36 36) u84 84) u100 100) u103 103)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u14 := (R (R (R (R (R Z5078 u20 20) u36 36) u78 78) u84 84) u100 100)
  have u15 := (R (R (R (R (R Z5198 u20 20) u36 36) u79 79) u84 84) u100 100)
  have u32 := (R (R (R (R (R Z5363 u20 20) u36 36) u84 84) u96 96) u100 100)
  have u48 := (R (R (R (R (R Z5377 u20 20) u36 36) u84 84) u100 100) u112 112)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u30 := (R u32 (R u29 (R u14 Z1503 14) 29) 32)
  have u31 := (R u32 (R u29 (R u15 Z1556 15) 29) 32)
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u39 Z2384 39) 45) 48)
  have good : Claims4 f s13320 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1957,Z3427,Z6546⟩,⟨(R u72 Z277 72),(R u109 Z2321 109),Z3866,(R u72 Z277 72)⟩,⟨(R (R Z933 u81 81) u84 84),(R u113 Z2708 113),Z5523,(R (R Z933 u81 81) u84 84)⟩,⟨Z1363,(R u124 Z3035 124),Z6030,Z1363⟩⟩,⟨⟨(R u1 Z45 1),(R u39 Z1993 39),Z3506,Z6618⟩,⟨(R u80 (R u72 Z390 72) 80),(R u113 Z2515 113),(R (R Z5325 u20 20) u84 84),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1095,Z2778,Z5575,Z1095⟩,⟨(R u76 Z1442 76),(R u124 (R Z3103 u108 108) 124),Z6106,(R u76 Z1442 76)⟩⟩,⟨⟨(R u1 Z99 1),Z2152,Z3635,Z6798⟩,⟨Z512,(R u113 Z2553 113),(R (R (R (R Z5381 u20 20) u36 36) u84 84) u100 100),Z512⟩,⟨(R u24 Z1155 24),(R u120 (R Z2888 u88 88) 120),Z5696,(R u24 Z1155 24)⟩,⟨(R u93 Z1499 93),(R (R (R Z3235 u31 31) u47 47) u64 64),Z6214,(R u93 Z1499 93)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z2235,Z3758,Z7540⟩,⟨(R u109 (R u93 Z663 93) 109),(R u113 Z2603 113),Z5442,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1292 93),(R u124 Z2984 124),Z5958,(R u93 Z1292 93)⟩,⟨Z1765,Z3328,Z6386,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1967,Z3460,Z6562⟩,⟨Z300,(R u109 Z2328 109),Z3875,Z300⟩,⟨(R (R Z959 u17 17) u20 20),(R Z2757 u56 56),Z5531,(R (R Z959 u17 17) u20 20)⟩,⟨Z1376,(R u124 Z3079 124),Z6050,Z1376⟩⟩,⟨⟨(R u65 Z65 65),(R u48 (R u39 Z2032 39) 48),Z3550,(R Z6634 u108 108)⟩,⟨(R (R u72 Z402 72) u88 88),(R u49 Z2524 49),(R (R (R (R Z5330 u20 20) u36 36) u84 84) u100 100),(R (R u72 Z402 72) u88 88)⟩,⟨(R u24 Z1107 24),(R u120 Z2817 120),(R (R Z5616 u36 36) u100 100),(R u24 Z1107 24)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31),(R u109 (R u93 Z3141 93) 109),Z6134,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31)⟩⟩,⟨⟨(R u1 Z104 1),(R Z2184 u108 108),Z3642,Z7087⟩,⟨(R Z536 u12 12),(R u113 Z2557 113),(R (R Z5401 u20 20) u84 84),(R Z536 u12 12)⟩,⟨(R Z1195 u88 88),(R u113 Z2921 113),(R (R Z5760 u36 36) u100 100),(R Z1195 u88 88)⟩,⟨(R u93 Z1590 93),Z3260,Z6262,(R u93 Z1590 93)⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R Z2239 u108 108),Z3764,(R Z7587 u64 64)⟩,⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R u113 Z2613 113),(R (R Z5466 u36 36) u100 100),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1321,(R u124 Z2988 124),Z5978,Z1321⟩,⟨(R (R Z1815 u97 97) u100 100),Z3351,Z6418,(R (R Z1815 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1973,Z3489,Z6582⟩,⟨(R u72 Z329 72),(R u109 Z2420 109),Z3881,(R u72 Z329 72)⟩,⟨(R (R Z985 u81 81) u84 84),Z2770,(R (R Z5549 u36 36) u100 100),(R (R Z985 u81 81) u84 84)⟩,⟨Z1407,(R u124 Z3085 124),Z6070,Z1407⟩⟩,⟨⟨(R u65 Z69 65),(R u109 Z2115 109),Z3595,Z6666⟩,⟨Z459,(R u49 Z2528 49),(R (R Z5339 u20 20) u84 84),Z459⟩,⟨Z1140,(R Z2839 u103 103),(R (R Z5663 u36 36) u100 100),Z1140⟩,⟨(R u93 Z1487 93),(R (R (R Z3181 u30 30) u46 46) u64 64),Z6150,(R u93 Z1487 93)⟩⟩,⟨⟨(R u65 Z118 65),Z2189,Z3684,Z7312⟩,⟨(R Z564 u79 79),(R u49 Z2577 49),(R (R Z5421 u36 36) u100 100),(R Z564 u79 79)⟩,⟨(R Z1199 u88 88),Z2952,(R (R Z5778 u36 36) u100 100),(R Z1199 u88 88)⟩,⟨Z1712,(R u120 Z3292 120),Z6350,Z1712⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),Z3800,(R (R Z7717 u64 64) u108 108)⟩,⟨(R (R Z906 u17 17) u20 20),(R u113 Z2617 113),Z5474,(R (R Z906 u17 17) u20 20)⟩,⟨Z1348,(R u124 Z3026 124),Z5998,Z1348⟩,⟨(R u109 Z1905 109),Z3357,Z6434,(R u109 Z1905 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u39 Z1981 39),Z3498,(R Z6598 u64 64)⟩,⟨(R u72 Z383 72),(R u49 Z2499 49),(R (R Z5313 u20 20) u84 84),(R u72 Z383 72)⟩,⟨(R u93 Z1070 93),(R u120 Z2774 120),Z5557,(R u93 Z1070 93)⟩,⟨Z1411,(R u124 Z3096 124),Z6086,Z1411⟩⟩,⟨⟨(R u1 Z89 1),Z2136,Z3618,Z6690⟩,⟨(R Z483 u12 12),(R u49 Z2532 49),(R (R (R (R Z5373 u20 20) u36 36) u84 84) u100 100),(R Z483 u12 12)⟩,⟨(R Z1145 u88 88),(R u120 Z2871 120),Z5679,(R Z1145 u88 88)⟩,⟨(R u93 Z1493 93),Z3207,Z6182,(R u93 Z1493 93)⟩⟩,⟨⟨(R u65 Z128 65),Z2199,Z3732,(R Z7521 u64 64)⟩,⟨(R u80 (R u76 Z602 76) 80),(R u49 Z2588 49),Z5429,(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1278 u17 17),(R u124 Z2975 124),Z5801,(R Z1278 u17 17)⟩,⟨(R (R Z1736 u33 33) u36 36),Z3319,(R Z6375 u108 108),(R (R Z1736 u33 33) u36 36)⟩⟩,⟨⟨(R u14 Z255 14),(R u109 Z2316 109),Z3816,(R Z7769 u108 108)⟩,⟨Z927,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z5493,Z927⟩,⟨Z1356,(R u124 Z3031 124),Z6014,Z1356⟩,⟨Z1937,Z3375,(R Z6530 u64 64),Z1937⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1962,Z3451,Z6550⟩,⟨(R u72 Z285 72),(R u109 Z2322 109),Z3868,(R u72 Z285 72)⟩,⟨(R Z934 u81 81),Z2731,Z5525,(R Z934 u81 81)⟩,⟨Z1368,Z3038,Z6034,Z1368⟩⟩,⟨⟨(R u65 Z62 65),(R u39 Z1996 39),Z3545,Z6622⟩,⟨(R u72 Z392 72),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5326 u20 20) u84 84),(R u72 Z392 72)⟩,⟨(R u24 Z1098 24),Z2787,Z5576,(R u24 Z1098 24)⟩,⟨(R u124 Z1443 124),(R u124 (R Z3104 u108 108) 124),Z6114,(R u124 Z1443 124)⟩⟩,⟨⟨(R u1 Z100 1),Z2171,Z3637,(R Z6838 u64 64)⟩,⟨(R u15 Z524 15),(R u113 Z2554 113),(R (R Z5383 u20 20) u84 84),(R u15 Z524 15)⟩,⟨(R u24 Z1158 24),(R u120 (R Z2889 u88 88) 120),Z5707,(R u24 Z1158 24)⟩,⟨(R u93 Z1531 93),Z3242,Z6218,(R u93 Z1531 93)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z2236 u108 108),Z3759,Z7542⟩,⟨(R u109 (R u93 Z664 93) 109),(R u113 Z2604 113),(R (R Z5444 u36 36) u100 100),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1293 93),(R u124 Z2985 124),Z5962,(R u93 Z1293 93)⟩,⟨(R (R Z1789 u33 33) u36 36),Z3335,(R Z6398 u64 64),(R (R Z1789 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1969,Z3462,(R Z6566 u64 64)⟩,⟨(R u15 Z314 15),(R u109 Z2360 109),Z3878,(R u15 Z314 15)⟩,⟨(R (R Z960 u17 17) u20 20),(R u120 Z2762 120),(R (R Z5542 u36 36) u100 100),(R (R Z960 u17 17) u20 20)⟩,⟨Z1380,(R u124 Z3080 124),Z6058,Z1380⟩⟩,⟨⟨(R u65 Z66 65),(R u120 (R u72 Z2072 72) 120),Z3555,(R Z6638 u108 108)⟩,⟨(R u1 Z408 1),(R u49 Z2525 49),(R (R Z5333 u20 20) u84 84),(R u1 Z408 1)⟩,⟨(R u24 Z1108 24),(R u120 Z2818 120),Z5636,(R u24 Z1108 24)⟩,⟨(R u93 Z1484 93),(R u109 (R u93 Z3147 93) 109),Z6138,(R u93 Z1484 93)⟩⟩,⟨⟨(R u65 Z115 65),(R Z2185 u108 108),Z3647,(R Z7127 u64 64)⟩,⟨(R u76 Z542 76),(R u113 Z2558 113),(R (R Z5402 u20 20) u84 84),(R u76 Z542 76)⟩,⟨(R Z1196 u88 88),(R u113 Z2934 113),(R (R Z5772 u36 36) u100 100),(R Z1196 u88 88)⟩,⟨(R u93 Z1592 93),Z3261,Z6270,(R u93 Z1592 93)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R Z2240 u108 108),Z3793,(R Z7696 u64 64)⟩,⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R u113 Z2614 113),(R (R Z5467 u36 36) u100 100),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1323,Z2989,Z5986,Z1323⟩,⟨(R (R Z1817 u97 97) u103 103),Z3352,(R Z6422 u108 108),(R (R Z1817 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1974,Z3491,Z6586⟩,⟨(R u72 Z332 72),(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64),Z3882,(R u72 Z332 72)⟩,⟨(R (R Z986 u81 81) u84 84),(R u120 Z2771 120),(R (R Z5550 u36 36) u100 100),(R (R Z986 u81 81) u84 84)⟩,⟨Z1408,(R u124 Z3087 124),(R Z6074 u108 108),Z1408⟩⟩,⟨⟨(R u65 Z70 65),(R u109 Z2116 109),Z3613,(R Z6670 u64 64)⟩,⟨(R u14 Z466 14),(R u49 Z2529 49),(R (R (R (R Z5342 u20 20) u36 36) u84 84) u100 100),(R u14 Z466 14)⟩,⟨(R Z1142 u88 88),(R u120 Z2867 120),(R (R Z5671 u36 36) u100 100),(R Z1142 u88 88)⟩,⟨(R u93 Z1489 93),(R (R (R Z3182 u30 30) u46 46) u64 64),Z6154,(R u93 Z1489 93)⟩⟩,⟨⟨(R u65 Z125 65),Z2193,Z3722,(R Z7352 u64 64)⟩,⟨(R u80 (R u76 Z592 76) 80),(R u49 Z2578 49),Z5422,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u32 (R u24 Z1203 24) 32),Z2965,(R (R Z5788 u36 36) u100 100),(R u32 (R u24 Z1203 24) 32)⟩,⟨(R (R Z1733 u33 33) u36 36),(R u124 (R u120 Z3295 120) 124),Z6362,(R (R Z1733 u33 33) u36 36)⟩⟩,⟨⟨(R u1 Z200 1),(R u109 Z2313 109),Z3810,(R Z7726 u64 64)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R (R Z2651 u20 20) u36 36) u56 56),Z5479,(R (R Z907 u17 17) u20 20)⟩,⟨Z1353,(R u124 Z3028 124),(R Z6002 u108 108),Z1353⟩,⟨(R u109 Z1906 109),Z3359,Z6442,(R u109 Z1906 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u39 Z1983 39),Z3501,Z6606⟩,⟨(R u80 (R u72 Z384 72) 80),(R u113 Z2506 113),(R (R (R (R Z5317 u20 20) u36 36) u84 84) u100 100),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1077 93),(R u120 Z2775 120),Z5566,(R u93 Z1077 93)⟩,⟨Z1413,(R u124 (R Z3099 u108 108) 124),Z6090,Z1413⟩⟩,⟨⟨(R u1 Z90 1),Z2146,Z3619,Z6694⟩,⟨(R u76 Z488 76),(R u113 Z2549 113),(R (R (R (R Z5375 u20 20) u36 36) u84 84) u100 100),(R u76 Z488 76)⟩,⟨(R Z1147 u88 88),(R u120 Z2872 120),Z5687,(R Z1147 u88 88)⟩,⟨(R u93 Z1494 93),Z3208,Z6194,(R u93 Z1494 93)⟩⟩,⟨⟨(R u65 Z129 65),Z2209,Z3733,Z7523⟩,⟨(R u80 (R u76 Z603 76) 80),(R u49 Z2589 49),Z5430,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1281 93),(R u124 Z2976 124),Z5816,(R u93 Z1281 93)⟩,⟨(R (R Z1761 u97 97) u100 100),Z3320,Z6378,(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨(R u14 Z264 14),(R u109 Z2317 109),Z3823,(R Z7801 u108 108)⟩,⟨(R (R Z930 u81 81) u84 84),(R u124 (R u120 Z2659 120) 124),Z5508,(R (R Z930 u81 81) u84 84)⟩,⟨Z1357,(R u124 Z3032 124),Z6018,Z1357⟩,⟨Z1940,Z3417,(R Z6532 u64 64),Z1940⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1963,Z3452,Z6554⟩,⟨(R u72 Z289 72),(R u109 Z2324 109),Z3873,(R u72 Z289 72)⟩,⟨Z936,Z2734,Z5526,Z936⟩,⟨Z1369,Z3043,Z6038,Z1369⟩⟩,⟨⟨(R u65 Z63 65),(R (R u39 Z2001 39) u47 47),Z3546,(R Z6626 u64 64)⟩,⟨(R u80 (R u72 Z394 72) 80),Z2522,(R (R Z5327 u20 20) u84 84),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u24 Z1099 24),(R u39 Z2807 39),Z5596,(R u24 Z1099 24)⟩,⟨(R u124 (R u76 Z1449 76) 124),(R u45 (R u29 Z3115 29) 45),Z6118,(R u124 (R u76 Z1449 76) 124)⟩⟩,⟨⟨(R u1 Z102 1),Z2180,Z3639,Z6951⟩,⟨(R u15 Z525 15),(R u113 Z2555 113),(R (R Z5384 u20 20) u84 84),(R u15 Z525 15)⟩,⟨Z1167,(R u120 (R Z2890 u88 88) 120),(R (R Z5754 u36 36) u100 100),Z1167⟩,⟨(R u93 Z1533 93),Z3258,Z6242,(R u93 Z1533 93)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z2237 u108 108),Z3762,Z7544⟩,⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R u113 Z2605 113),Z5453,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1307,(R u124 Z2986 124),Z5966,Z1307⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z3337,Z6410,(R (R (R Z1812 u97 97) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1971,Z3464,Z6570⟩,⟨(R u39 (R u15 Z315 15) 39),(R u109 Z2361 109),Z3879,(R u39 (R u15 Z315 15) 39)⟩,⟨Z979,(R u120 Z2763 120),(R (R Z5544 u36 36) u100 100),Z979⟩,⟨Z1395,(R u124 Z3082 124),Z6062,Z1395⟩⟩,⟨⟨(R u65 Z67 65),(R u45 Z2084 45),Z3582,Z6654⟩,⟨(R u1 Z420 1),(R u49 Z2526 49),(R (R Z5334 u20 20) u84 84),(R u1 Z420 1)⟩,⟨(R u24 Z1111 24),(R u120 Z2820 120),Z5641,(R u24 Z1111 24)⟩,⟨(R u93 Z1485 93),(R u109 (R u93 Z3150 93) 109),(R Z6142 u108 108),(R u93 Z1485 93)⟩⟩,⟨⟨(R u65 Z116 65),(R Z2186 u108 108),Z3649,Z7207⟩,⟨(R u76 Z547 76),Z2575,(R (R Z5417 u20 20) u84 84),(R u76 Z547 76)⟩,⟨(R Z1197 u88 88),Z2942,(R (R Z5773 u36 36) u100 100),(R Z1197 u88 88)⟩,⟨(R u93 Z1594 93),Z3263,Z6274,(R u93 Z1594 93)⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),(R u48 Z2243 48),Z3794,(R Z7704 u64 64)⟩,⟨Z883,(R u113 Z2615 113),(R (R Z5471 u36 36) u100 100),Z883⟩,⟨Z1327,Z2999,Z5990,Z1327⟩,⟨(R u45 (R u39 Z1873 39) 45),Z3353,Z6426,(R u45 (R u39 Z1873 39) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1975,Z3495,Z6590⟩,⟨(R (R Z352 u79 79) u103 103),(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64),Z3885,(R (R Z352 u79 79) u103 103)⟩,⟨(R Z988 u81 81),(R u120 Z2772 120),Z5552,(R Z988 u81 81)⟩,⟨Z1409,(R u124 Z3089 124),Z6078,Z1409⟩⟩,⟨⟨(R u65 Z71 65),(R u109 Z2121 109),Z3614,Z6674⟩,⟨(R u14 Z477 14),(R u49 Z2530 49),(R (R Z5343 u20 20) u84 84),(R u14 Z477 14)⟩,⟨(R Z1143 u88 88),(R u120 Z2868 120),Z5673,(R Z1143 u88 88)⟩,⟨(R u93 Z1490 93),Z3205,Z6156,(R u93 Z1490 93)⟩⟩,⟨⟨(R u65 Z126 65),Z2197,Z3725,Z7493⟩,⟨(R u80 (R u76 Z596 76) 80),(R u49 Z2579 49),Z5424,(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z2970 u60 60),Z5796,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R (R Z1734 u33 33) u36 36),(R u124 (R u120 Z3301 120) 124),Z6366,(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨Z244,(R u109 Z2314 109),Z3811,(R Z7729 u64 64)⟩,⟨(R Z908 u17 17),(R (R (R Z2652 u20 20) u36 36) u60 60),Z5480,(R Z908 u17 17)⟩,⟨Z1354,(R u124 Z3029 124),Z6006,Z1354⟩,⟨Z1924,Z3372,Z6510,Z1924⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u39 Z1984 39),Z3503,Z6610⟩,⟨(R u72 Z386 72),(R u113 Z2508 113),(R (R Z5318 u20 20) u84 84),(R u72 Z386 72)⟩,⟨(R u93 Z1082 93),(R u120 Z2776 120),Z5570,(R u93 Z1082 93)⟩,⟨(R u32 Z1414 32),(R u124 Z3100 124),Z6094,(R u32 Z1414 32)⟩⟩,⟨⟨(R u1 Z91 1),Z2150,Z3632,(R Z6698 u64 64)⟩,⟨(R u76 Z489 76),(R u113 Z2551 113),(R (R (R (R Z5376 u20 20) u36 36) u84 84) u100 100),(R u76 Z489 76)⟩,⟨Z1148,(R u120 Z2877 120),Z5691,Z1148⟩,⟨(R u93 Z1496 93),Z3209,Z6198,(R u93 Z1496 93)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2212 u47 47),Z3735,Z7531⟩,⟨(R u80 (R u76 Z608 76) 80),(R u49 Z2590 49),(R (R Z5433 u36 36) u100 100),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1286 93),Z2978,Z5852,(R u93 Z1286 93)⟩,⟨(R (R Z1762 u97 97) u100 100),Z3323,Z6382,(R (R Z1762 u97 97) u100 100)⟩⟩,⟨⟨(R u14 Z267 14),(R u109 Z2318 109),Z3847,(R u14 Z267 14)⟩,⟨(R (R Z931 u81 81) u84 84),(R u124 (R u120 Z2665 120) 124),(R (R Z5511 u36 36) u100 100),(R (R Z931 u81 81) u84 84)⟩,⟨Z1359,(R u124 Z3033 124),Z6022,Z1359⟩,⟨Z1943,Z3422,Z6534,Z1943⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z1966,Z3456,Z6558⟩,⟨(R Z298 u78 78),(R u109 Z2326 109),Z3874,(R Z298 u78 78)⟩,⟨(R (R Z957 u17 17) u20 20),Z2754,Z5530,(R (R Z957 u17 17) u20 20)⟩,⟨Z1370,Z3051,Z6046,Z1370⟩⟩,⟨⟨(R u65 Z64 65),Z2030,Z3547,(R Z6630 u108 108)⟩,⟨(R u80 (R u72 Z397 72) 80),(R u49 Z2523 49),(R (R Z5328 u20 20) u84 84),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1105,(R u120 Z2815 120),(R (R Z5608 u36 36) u100 100),Z1105⟩,⟨(R u124 (R u76 Z1455 76) 124),(R u45 (R u29 Z3121 29) 45),Z6130,(R u124 (R u76 Z1455 76) 124)⟩⟩,⟨⟨(R u1 Z103 1),(R Z2183 u108 108),Z3641,(R Z6991 u64 64)⟩,⟨(R u15 Z531 15),(R u113 Z2556 113),(R (R Z5389 u20 20) u84 84),(R u15 Z531 15)⟩,⟨Z1193,(R u120 (R Z2891 u88 88) 120),(R (R Z5759 u36 36) u100 100),Z1193⟩,⟨(R u93 Z1535 93),Z3259,Z6258,(R u93 Z1535 93)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z2238 u108 108),Z3763,(R Z7545 u64 64)⟩,⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R u113 Z2612 113),(R (R Z5464 u36 36) u100 100),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1310,(R u124 Z2987 124),Z5974,Z1310⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z3339,Z6414,(R (R (R Z1814 u97 97) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨Z35,Z1972,Z3465,Z6578⟩,⟨(R u39 (R u15 Z320 15) 39),(R u109 Z2363 109),Z3880,(R u39 (R u15 Z320 15) 39)⟩,⟨Z980,(R u120 Z2764 120),(R (R Z5545 u36 36) u100 100),Z980⟩,⟨Z1406,(R u124 Z3083 124),Z6066,Z1406⟩⟩,⟨⟨(R u65 Z68 65),(R u109 Z2110 109),Z3589,Z6658⟩,⟨Z455,(R u49 Z2527 49),(R (R Z5338 u20 20) u84 84),Z455⟩,⟨Z1114,(R u120 Z2822 120),Z5652,Z1114⟩,⟨(R u93 Z1486 93),(R u109 (R u93 Z3151 93) 109),Z6146,(R u93 Z1486 93)⟩⟩,⟨⟨(R u65 Z117 65),(R Z2188 u108 108),Z3651,(R Z7247 u64 64)⟩,⟨(R u76 Z548 76),(R u49 Z2576 49),Z5419,(R u76 Z548 76)⟩,⟨(R Z1198 u88 88),Z2946,(R (R Z5777 u36 36) u100 100),(R Z1198 u88 88)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R u124 Z3291 124),Z6278,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),(R (R (R Z2266 u12 12) u36 36) u60 60),Z3799,(R Z7711 u64 64)⟩,⟨(R (R Z904 u17 17) u20 20),(R u113 Z2616 113),(R (R Z5472 u36 36) u100 100),(R (R Z904 u17 17) u20 20)⟩,⟨Z1347,Z3018,Z5994,Z1347⟩,⟨(R u45 (R u39 Z1885 39) 45),Z3355,Z6430,(R u45 (R u39 Z1885 39) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1976,Z3496,Z6594⟩,⟨(R u80 (R u72 Z381 72) 80),(R u49 Z2490 49),Z3886,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1042,(R u120 Z2773 120),Z5553,Z1042⟩,⟨Z1410,(R u124 Z3093 124),Z6082,Z1410⟩⟩,⟨⟨Z88,(R u109 Z2122 109),Z3615,Z6678⟩,⟨(R u14 Z478 14),(R u49 Z2531 49),(R (R Z5350 u20 20) u84 84),(R u14 Z478 14)⟩,⟨(R Z1144 u88 88),(R u120 Z2869 120),Z5678,(R Z1144 u88 88)⟩,⟨(R u93 Z1491 93),Z3206,(R Z6166 u64 64),(R u93 Z1491 93)⟩⟩,⟨⟨(R u65 Z127 65),Z2198,Z3729,Z7514⟩,⟨(R u80 (R u76 Z597 76) 80),(R u49 Z2587 49),Z5425,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1255 29),(R u124 Z2973 124),Z5800,(R u29 Z1255 29)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3317,Z6368,(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨Z247,(R u109 Z2315 109),Z3813,(R Z7731 u64 64)⟩,⟨Z926,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z5492,Z926⟩,⟨Z1355,(R u124 Z3030 124),Z6010,Z1355⟩,⟨Z1936,Z3373,Z6514,Z1936⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u39 Z1987 39),Z3505,Z6614⟩,⟨(R u80 (R u72 Z388 72) 80),(R u113 Z2512 113),(R (R Z5320 u20 20) u84 84),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1083 93),Z2777,Z5571,(R u93 Z1083 93)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R u124 (R Z3101 u108 108) 124),(R Z6098 u64 64),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z92 1),Z2151,Z3633,(R Z6706 u64 64)⟩,⟨(R u76 Z501 76),(R u113 Z2552 113),(R (R (R (R Z5380 u20 20) u36 36) u84 84) u100 100),(R u76 Z501 76)⟩,⟨(R u24 Z1154 24),(R u120 Z2878 120),Z5692,(R u24 Z1154 24)⟩,⟨(R u93 Z1498 93),(R (R (R Z3234 u31 31) u47 47) u64 64),Z6210,(R u93 Z1498 93)⟩⟩,⟨⟨Z141,Z2232,Z3756,(R Z7539 u108 108)⟩,⟨(R (R u76 Z615 76) u108 108),(R u49 Z2591 49),Z5434,(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1287 93),(R u124 Z2983 124),Z5954,(R u93 Z1287 93)⟩,⟨(R Z1763 u97 97),Z3324,Z6383,(R Z1763 u97 97)⟩⟩,⟨⟨(R Z270 u8 8),(R u109 Z2319 109),Z3854,(R Z270 u8 8)⟩,⟨(R (R Z932 u81 81) u84 84),(R u49 Z2682 49),(R (R Z5522 u36 36) u100 100),(R (R Z932 u81 81) u84 84)⟩,⟨Z1360,(R u124 Z3034 124),(R Z6026 u64 64),Z1360⟩,⟨Z1956,Z3424,Z6538,Z1956⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13320 ok13320)
