import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s30719 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 61026184060943) (lf 98966515908636) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 9298167931624653324364) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 936845484885409800) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112709673787531) (lf 10603749406) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 131951999451166) (lf 16308953267) (lf 16308953267)) (node (lf 12544200348022960848916) (lf 135250333057032) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727597867061) (lf 6125057700878335901710) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256777044238822162438) (lf 1117002666804314147) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 109962840309806) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 91269867438118) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 8707655927592038826022) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 819750800901554310) (lf 94567664025616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 116560447045686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1130537660177088582) (lf 16443613413) (lf 16443613413)) (lf 3457327))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 7010555477762724118670) (lf 9150503880653881835548) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681615) (lf 136353669906516) (lf 16040681615) (lf 16040681615)) (node (lf 132507192058031) (lf 1107993268392067080) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171471) (lf 13087637548) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 7379562415175108132908) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038151) (lf 882790748511567884) (lf 14967038151) (lf 14967038151)) (node (lf 139104664330421) (lf 96760781733908) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282651873420) (lf 1008922871206674499) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 9298239972726016966702) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 138000520904752) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 1044931877552980016) (lf 3219847) (lf 3219847))) (node (node (lf 3288637449) (lf 7527091316375616405520) (lf 3288637449) (lf 3288637449)) (node (lf 14430036103) (lf 7896125303430559924288) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 1130537662727225452) (lf 16577798375) (lf 16577798375)) (lf 3547567))) (node (node (node (lf 107763146522757) (lf 864770297789153296) (lf 107763146522757) (lf 107763146522757)) (node (lf 62125695688721) (lf 136349911810076) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750363153) (lf 138554572243056) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194641) (lf 7674485122781442850828) (lf 7584194641) (lf 7584194641))) (node (node (lf 26939175854089) (lf 1008905279020490804) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 8855355984270085161004) (lf 135801968418983) (lf 135801968418983)) (node (lf 1745097) (lf 85221681070094) (lf 1745097) (lf 1745097)) (node (lf 1117028513516142806) (lf 747687701855387684) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1843357) (lf 15033172035) (lf 1843357) (lf 1843357)) (node (lf 4362592311) (lf 7527172400960118521908) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 138001863180344) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 936856480001851448) (lf 3375377) (lf 3375377))) (node (node (lf 11745468587) (lf 112159850332176) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 9150593972437638709312) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 78069083783176) (lf 136905372803301) (lf 136905372803301)) (lf 3440973))) (node (node (node (lf 4899086345) (lf 918841536836894748) (lf 4899086345) (lf 4899086345)) (node (lf 132503030849681) (lf 109961766567966) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178579145) (lf 10402332680) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587504) (lf 8707610877302113878028) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 114910844559503) (lf 954868679756505152) (lf 114910844559503) (lf 114910844559503)) (node (lf 8120705081) (lf 8264952088618760306734) (lf 8120705081) (lf 8120705081)) (node (lf 1810635) (lf 138004279394326) (lf 1810635) (lf 1810635)) (node (lf 8121032761) (lf 1044925280483213348) (lf 8121032761) (lf 8121032761))) (node (node (lf 1351717) (lf 6715317483540607893520) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 9150593965840568942644) (lf 12953575601) (lf 12953575601)) (node (lf 1925283) (lf 1130517868833275972) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 8560226107782356140102) (lf 3359007) (lf 3359007))) (node (node (lf 97318390292645) (lf 8264852999531353325596) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 123158724870216) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 891802890870751240) (lf 68727060930637) (lf 68727060930637)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 7822284264148849655836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 131955086458956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 1098975073886666760) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112710479126669) (lf 864785697394393132) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579221) (lf 7084333445201925619756) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916741) (lf 738675560435449868) (lf 14295916741) (lf 14295916741)) (node (lf 112434676557187077582389332) (lf 747675607227482126) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1286299) (lf 954875276826345539) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 9298077843139431333934) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 1130512369261789222) (lf 6241820701) (lf 6241820701)) (node (lf 8389599329) (lf 882796790993584166) (lf 8389599329) (lf 8389599329))) (node (node (lf 8486322024707295297670) (lf 7822203192758487072784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 9298167919530025418806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1062963871671484496) (lf 16443547813) (lf 16443547813)) (lf 3473717))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715618958) (lf 8855392004271011168284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 999913480043151502) (lf 131955757547606) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1080995317913796782) (lf 1107994367903711240) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731956871) (lf 1008901984982138926) (lf 9731956871) (lf 9731956871)) (node (lf 134152566751396) (lf 8265006130714777223212) (lf 134152566751396) (lf 134152566751396)) (node (lf 14430150857) (lf 936833944040112140) (lf 14430150857) (lf 14430150857)) (node (lf 9150688575524852891828) (lf 1044949469739221012) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551960982613777399830) (lf 1135023667417153620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 138550143057966) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 1130512369932877872) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 1107982273275691056) (lf 3449251) (lf 3449251))) (node (node (lf 7046733833) (lf 8265006115321614434320) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453701) (lf 112163071557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 747674506507681800) (lf 16040911047) (lf 16040911047)) (lf 3260741))) (node (node (node (lf 2617319431) (lf 1008885487811190800) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605713) (lf 8264916051025648255006) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716465226405969936) (lf 137998104625160) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7583965233) (lf 936825693675880460) (lf 7583965233) (lf 7583965233))) (node (node (lf 44531361882121) (lf 12080144436) (lf 44531361882121) (lf 44531361882121)) (node (lf 135252682399922) (lf 116559775957036) (lf 135252682399922) (lf 135252682399922)) (node (lf 2040009) (lf 1062934733740933134) (lf 2040009) (lf 2040009)) (node (lf 1117028512710705334) (lf 792723698129174564) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1843345) (lf 1135039055815114819) (lf 1843345) (lf 1843345)) (node (lf 4228309023) (lf 8855337974269622157364) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 127553751547960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 1044949469739221048) (lf 3490065) (lf 3490065))) (node (node (lf 15772016811) (lf 117657408552976) (lf 15772016811) (lf 15772016811)) (node (lf 14027399365) (lf 131954281152576) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664621465828) (lf 108856348934152) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178833))) (node (node (node (lf 11476787339) (lf 1080971123422527516) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607889) (lf 8855355976573503766558) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353681) (lf 108862053597192) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085497268139327664) (lf 9002803818478277361676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 936845489248256140) (lf 1080969474624847936) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 516147) (lf 8264961095818015064110) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 792723704772952100) (lf 1827019) (lf 1827019)) (node (lf 16712130793) (lf 7674728330355460833316) (lf 16712130793) (lf 16712130793))) (node (node (lf 125906229502117) (lf 9150287701274697891856) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1130533261996294212) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 9003056051943247773766) (lf 3490079) (lf 3490079))) (node (node (lf 130304007577765) (lf 7895981168451274506268) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 138551887888456) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 1098968476816801800) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 97318524510375) (lf 105563585773596) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027415751) (lf 117661971955796) (lf 14027415751) (lf 14027415751)) (node (lf 9298240007367613317292) (lf 127550328602632) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552835717) (lf 918841537910636588) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 9297942734051098345516) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 792710503452598284) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 7674638246268285353998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286173) (lf 1080976068271767619) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 8265105211006091182126) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 1130531060959739942) (lf 15101305045) (lf 15101305045)) (node (lf 8389402689) (lf 1071947978161717286) (lf 8389402689) (lf 8389402689))) (node (node (lf 7046750245) (lf 9297942718657935556624) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 138550679928886) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1130533264412213352) (lf 7047274567) (lf 7047274567)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622125) (lf 117658213859356) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978770662473870) (lf 9150666047623862812768) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946257) (lf 1107999865461932040) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480967) (lf 11677491246) (lf 10671480967) (lf 10671480967)) (node (lf 31339772796967) (lf 105564659515436) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843415) (lf 1062934733606715404) (lf 1843415) (lf 1843415)) (node (lf 66528440148023) (lf 891803990382395414) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12953313437) (lf 14362001475) (lf 12953313437) (lf 12953313437)) (node (lf 16980123837) (lf 7379562419573154644020) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 1130531061630828592) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 7674737344151785357360) (lf 3211529) (lf 3211529))) (node (node (lf 7046897673) (lf 7527172381168909221904) (lf 7046897673) (lf 7046897673)) (node (lf 44535120453641) (lf 9150539929242110165056) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1044912086343319560) (lf 15503777959) (lf 15503777959)) (lf 3211591))) (node (node (node (lf 2617434119) (lf 10939924496) (lf 2617434119) (lf 2617434119)) (node (lf 7583834161) (lf 8264952079822667284510) (lf 7583834161) (lf 7583834161)) (node (lf 15101206733) (lf 16844488712) (lf 15101206733) (lf 15101206733)) (node (lf 132507192074449) (lf 738667308461096972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82209907429028706310520840) (lf 900827140072210486) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 3825655861) (lf 8855446056262632734764) (lf 3825655861) (lf 3825655861)) (node (lf 1007709) (lf 1098963530759962638) (lf 1007709) (lf 1007709)) (node (lf 66528440393833) (lf 8560081973902582349860) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 303139) (lf 16107724912) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 8855355988668131672116) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 130852286480440) (lf 1876163) (lf 1876163)) (node (lf 3277079) (lf 8560181070686570725444) (lf 3277079) (lf 3277079))) (node (node (lf 59926672416805) (lf 123154966773776) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747652) (lf 8265060189303468556360) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117024664621449416) (lf 3758276616) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3424597))) (node (node (node (lf 24740957888523) (lf 10469531676) (lf 24740957888523) (lf 24740957888523)) (node (lf 1080969475564880016) (lf 116558836432926) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430150867) (lf 127553751547912) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 7674728317161321299980) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801122323) (lf 1135012667535679552) (lf 46732801122323) (lf 46732801122323)) (node (lf 1007659) (lf 7896071250339426730030) (lf 1007659) (lf 1007659)) (node (lf 2056403) (lf 882795697320525860) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 8707800041680603316260) (lf 2072827) (lf 2072827))) (node (node (lf 1026919682161262724) (lf 6420241635954756255760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1130538759554515012) (lf 7852630117) (lf 7852630117)) (node (lf 3457321) (lf 9076843033735778336848) (lf 3457321) (lf 3457321))) (node (node (lf 8707709976289488486564) (lf 94568469331996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 9150539935839179931724) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 891803990382395400) (lf 139104127639757) (lf 139104127639757)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3309943) (lf 1597575) (lf 1597575)) (node (lf 131403519221903) (lf 7822338307344378200092) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845521) (lf 123159530176596) (lf 16040845521) (lf 16040845521)) (node (lf 1648378493627318318) (lf 891820483057057800) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7527046280383705464964) (lf 1116987273641484332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 9297969755648862617644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672326) (lf 76969572261900) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641205941) (lf 9076734911060837531662) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164998020038606868) (lf 1135019269370642508) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 9150593962542034059310) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1130534359494672422) (lf 16980353237) (lf 16980353237)) (node (lf 7584096321) (lf 8707908129171172032550) (lf 7584096321) (lf 7584096321))) (node (node (lf 3825524745) (lf 9150395787665754980368) (lf 3825524745) (lf 3825524745)) (node (lf 12027736550504384708614) (lf 8855337980866691924032) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 1108013062084804712) (lf 7449927719) (lf 7449927719)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 783715955024183312) (lf 4630814725) (lf 4630814725)) (node (lf 3288719377) (lf 9150666010240467468316) (lf 3288719377) (lf 3288719377)) (node (lf 62128917192781) (lf 136354475212896) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 6051171644292049518604) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187857) (lf 864790088998453300) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 109962706092076) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239497) (lf 747682759824424974) (lf 15101239497) (lf 15101239497)) (node (lf 136905775538359) (lf 936857579513495574) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12953313425) (lf 1117015860944044099) (lf 12953313425) (lf 12953313425)) (node (lf 12684992669) (lf 8855301945472603127860) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 1130534360165761072) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 9002947953457562779696) (lf 3244301) (lf 3244301))) (node (node (lf 10920940896786848186376) (lf 7822338300747308433424) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57729259970569) (lf 9150548936441364922432) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 78066802081800) (lf 8121032777) (lf 8121032777)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 783712100156727324) (lf 13355835527) (lf 13355835527)) (node (lf 97318524526737) (lf 7896071241543333707806) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027399313) (lf 91269867290632) (lf 14027399313) (lf 14027399313)) (node (lf 132507057856689) (lf 8781388846397831544844) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956877) (lf 900827140743299136) (lf 9731956877) (lf 9731956877)) (node (lf 8120639543) (lf 9150666019036560490540) (lf 8120639543) (lf 8120639543)) (node (lf 680011) (lf 138004279394324) (lf 680011) (lf 680011)) (node (lf 66528440295481) (lf 9076590807967389319204) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351843) (lf 16644595832) (lf 1351843) (lf 1351843)) (node (lf 864796144030826654) (lf 8855392017465150701620) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892547) (lf 138005219033144) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 8707800059272789360708) (lf 3440925) (lf 3440925))) (node (node (lf 90673421238059478307651620) (lf 138548129792016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 116561655005256) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 127550328324104) (lf 15906726091) (lf 15906726091)) (lf 3408215))) (node (node (node (lf 42334217707533) (lf 1008893184392585246) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282405043) (lf 9298167906335885885470) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 130852286480392) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 9002947933666353479692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645083369476) (lf 13087801408) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 105564793733166) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1062939682415673380) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389566573) (lf 792724797640802342) (lf 8389566573) (lf 8389566573))) (node (node (lf 88859811120685952352403462) (lf 7527046280379342618640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 9150503894947532996662) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 1062958374113345606) (lf 15906709733) (lf 15906709733)) (lf 3457325)) (node (node (lf 8707709976289488437388) (lf 9297942725255005323292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 9150548943038434689100) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 1107976775717404680) (lf 132507057823917) (lf 132507057823917)) (lf 3342691))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 61026049810447) (lf 8264961085922410414108) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 123158993305676) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 1044931877552914440) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049483) (lf 13087522846) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 9298275992726942973982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879316) (lf 138005219033096) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528305913909) (lf 6493992582353198022670) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 1135017070347386952) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 7822338317239982850094) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 137999849816102) (lf 6510321693) (lf 6510321693)) (node (lf 1139548160517701820) (lf 8781442903887011250214) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1035927981531652258) (lf 7084333429808762830864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747322053) (lf 117659958689846) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933)) (lf 3506479))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651750) (lf 9298077833243826683932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 138552693194836) (lf 14966907023) (lf 14966907023)) (node (lf 16175194287) (lf 936857579513495560) (lf 16175194287) (lf 16175194287))) (node (node (lf 25840603766799) (lf 864786796906020910) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366241173668) (lf 7527136367765052981292) (lf 103366241173668) (lf 103366241173668)) (node (lf 16577650887) (lf 1130511268005314572) (lf 16577650887) (lf 16577650887)) (node (lf 9298276040563618513108) (lf 1044931877552914452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 1080980466318344259) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 131953073193006) (lf 8389107765) (lf 8389107765)) (node (lf 9298167940976408625308) (lf 882802294390292528) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3227907) (lf 1062946276330897456) (lf 3227907) (lf 3227907))) (node (node (lf 7046832165) (lf 9150404794865009737744) (lf 7046832165) (lf 7046832165)) (node (lf 15503777927) (lf 8265060184905422045248) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 639588113840177160) (lf 15638257863) (lf 15638257863)) (lf 3178821))) (node (node (node (lf 1105927) (lf 900827137522073616) (lf 1105927) (lf 1105927)) (node (lf 4362477613) (lf 138548935098396) (lf 4362477613) (lf 4362477613)) (node (lf 62127843385361) (lf 138555109113976) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194609) (lf 8559928838321111941132) (lf 7584194609) (lf 7584194609))) (node (node (lf 44531361898505) (lf 1116991674574110772) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 112161729380396) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040021) (lf 936833944174329870) (lf 2040021) (lf 2040021)) (node (lf 1117028513516142774) (lf 7674593222366639472676) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 12953297041) (lf 15033983072) (lf 12953297041) (lf 12953297041)) (node (lf 4362592303) (lf 7822320306140008218676) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 108862053597240) (lf 827459) (lf 827459)) (node (lf 3408145) (lf 1044942872669356088) (lf 3408145) (lf 3408145))) (node (node (lf 11611234443) (lf 9150539902853831098384) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 9298167925027583557696) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899593) (lf 936826793187459080) (lf 136904835899593) (lf 136904835899593)) (lf 3457357))) (node (node (node (lf 9740205138888510980100) (lf 954870333855924252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751766673) (lf 7822338308443889827870) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353741) (lf 16844783624) (lf 132506252353741) (lf 132506252353741)) (node (lf 8892402629997261095088) (lf 792710503989641228) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456909) (lf 1008911880586788928) (lf 11879456909) (lf 11879456909)) (node (lf 499763) (lf 98967723868206) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 129752774836246) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164280) (lf 1062939679261130788) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3557138469) (lf 7526974222785304559632) (lf 3557138469) (lf 3557138469)) (node (lf 12953559217) (lf 9298167918430513791028) (lf 12953559217) (lf 12953559217)) (node (lf 1990851) (lf 1044942876092203076) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 8707800060372300988486) (lf 3408159) (lf 3408159))) (node (node (lf 130304007577771) (lf 9150296715071022415900) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 9298239987019668127816) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 936838887815544840) (lf 68727060930605) (lf 68727060930605)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 91277957880799342247591950) (lf 7896071240443822080028) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 9298276018015710412876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 107756703383560) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552868493) (lf 900827139401121836) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 7527055302971760164908) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 1130493675819008012) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 7674593210272011567118) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1302683) (lf 1008918477656555596) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 112161863598126) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 936839992360697894) (lf 8389369933) (lf 8389369933)) (node (lf 8389599297) (lf 936839987327336486) (lf 8389599297) (lf 8389599297))) (node (node (lf 3288653861) (lf 8264925050528321617936) (lf 3288653861) (lf 3288653861)) (node (lf 8412634141899923931268) (lf 123157516910646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1071971070926241872) (lf 15369543845) (lf 15369543845)) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 9298113862040845713436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074081079438) (lf 9298276023513268551766) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974385) (lf 1044949469739221000) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 1008913530592428078) (lf 11745239183) (lf 11745239183)) (node (lf 1098981675319574692) (lf 8855301941074556616748) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711868629) (lf 1130517865075179532) (lf 16711868629) (lf 16711868629)) (node (lf 9298262528114529304756) (lf 792723697592205334) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777399822) (lf 14227767363) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 7527091336166825705524) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 936845489918836784) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 7305793455477668479024) (lf 3482023) (lf 3482023))) (node (node (lf 3825606665) (lf 8855301925681393827856) (lf 3825606665) (lf 3825606665)) (node (lf 57729259987013) (lf 7896161332227578953792) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 792710503452475400) (lf 16040911015) (lf 16040911015)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 1080943082922860560) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446957) (lf 9150359766565317345310) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078722576) (lf 85221680726024) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192107241) (lf 1044912086343385100) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398541) (lf 13087703092) (lf 44533509398541) (lf 44533509398541)) (node (lf 135252212596902) (lf 8265105209906579554348) (lf 135252212596902) (lf 135252212596902)) (node (lf 1117015867253227720) (lf 1130533258372415502) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1112522164304265398) (lf 7231916400593078714404) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1843393) (lf 1135039060579942512) (lf 1843393) (lf 1843393)) (node (lf 4228243487) (lf 9150485879449511854132) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 138004279394360) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 1098992666072973368) (lf 3522833) (lf 3522833))) (node (node (lf 8633859947400709554314) (lf 8855446040869469945872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 9298276011418640646208) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 114354578161672) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211601))) (node (node (node (lf 13624270987) (lf 1116999920441557020) (lf 13624270987) (lf 13624270987)) (node (lf 864788446912544912) (lf 9150503881753393463326) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8855446076609772716176) (lf 138001997414408) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1990771) (lf 936825693676175372) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 1080969471201927232) (lf 1543675923) (lf 1543675923)) (node (lf 516139) (lf 9150404811357684154414) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 792723702625468452) (lf 2056415) (lf 2056415)) (node (lf 16712114409) (lf 7674737337554715590692) (lf 16712114409) (lf 16712114409))) (node (node (lf 810742502000967812) (lf 85771570872336) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 9298276004821570879540) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1071964473856475204) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 9076843028238220197958) (lf 3522847) (lf 3522847))) (node (node (lf 130304007577741) (lf 8264916049926136627228) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 7896161338824648720460) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 792724797103849480) (lf 139104396091627) (lf 139104396091627)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 105015240155303) (lf 7527172387765978988572) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415695) (lf 8855446078252865290324) (lf 14027415695) (lf 14027415695)) (node (lf 1957999) (lf 129749620293640) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 1008900885470511148) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 792718755963994124) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028069) (lf 8560081961807954444302) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 33537050976269) (lf 1080976073842098252) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150015983770) (lf 8855401021365870575662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 1062940781927301158) (lf 15101305037) (lf 15101305037)) (node (lf 8121098337) (lf 1098969576328593446) (lf 8121098337) (lf 8121098337))) (node (node (lf 3825606695) (lf 95667175669776) (lf 3825606695) (lf 3825606695)) (node (lf 12027664485213765386246) (lf 7527172407557188288576) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 1071984265065775208) (lf 7047274535) (lf 7047274535)) (lf 3473723))) (node (node (node (lf 2483134469) (lf 711647908310794256) (lf 2483134469) (lf 2483134469)) (node (lf 26941189365777) (lf 9150593952646429409308) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 9298240000213807661152) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 1062977062656868360) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 13087653934) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 7527172396562072010796) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711868617) (lf 1130533258238197772) (lf 16711868617) (lf 16711868617)) (node (lf 13798705064518622167126) (lf 891820483057057814) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 1302673) (lf 14362894422) (lf 1302673) (lf 1302673)) (node (lf 12685058221) (lf 7527136372163099492404) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 1062946279485440048) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 8560181059691454447664) (lf 3326217) (lf 3326217))) (node (node (lf 10920724719606016802824) (lf 8265042144118633463824) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729259986953) (lf 9298113881832055013440) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1062926485121237000) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975))) (node (node (node (lf 4764917767) (lf 9664225296) (lf 4764917767) (lf 4764917767)) (node (lf 7583703057) (lf 98966650126366) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 10402054152) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074417) (lf 7674584201973245181964) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10035389090457605750796) (lf 1116992774085738550) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 66524279136309) (lf 9150593961442522431532) (lf 66524279136309) (lf 66524279136309)) (node (lf 778323) (lf 96767425511444) (lf 778323) (lf 778323)) (node (lf 66528440393785) (lf 8707655926492527198244) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 319523) (lf 1135043453861691459) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 9150503893848021368884) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 138004682096696) (lf 1876131) (lf 1876131)) (node (lf 3326231) (lf 9002902928456405270596) (lf 3326231) (lf 3326231))) (node (node (lf 59926672416781) (lf 9150666003643397701648) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 8855355999663247949896) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 107756703105032) (lf 7449976939) (lf 7449976939)) (lf 3473749))) (node (node (node (lf 42333143932939) (lf 13087506460) (lf 42333143932939) (lf 42333143932939)) (node (lf 1080969475564863632) (lf 8855401012569777553438) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16309215443) (lf 138004279394312) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 7674737324360576057356) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 1135014321366990912) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 8265006131814288850990) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 891802896575283236) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 8781587017975575740452) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113556504708) (lf 6715389541134645952528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1130517868967493702) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 8781713142954398154832) (lf 3375405) (lf 3375405))) (node (node (lf 8707655931444491223180) (lf 7822203199355556839452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 116561923440716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 936839987327189000) (lf 139104127639725) (lf 139104127639725)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3342711) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 7896125283639350624284) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730767) (lf 9150666041026793046100) (lf 16040730767) (lf 16040730767)) (node (lf 16175194347) (lf 936856480001851400) (lf 16175194347) (lf 16175194347))) (node (node (lf 7527046286980976582794) (lf 1135014320024813612) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025196665124454420) (lf 98967589650476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12617996332616565440534) (lf 85221546852364) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905641074869) (lf 792723697592205332) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020038606860) (lf 13691543628) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 9298167915131978907694) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1130537658029604902) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 882802288551723056) (lf 3162371) (lf 3162371))) (node (node (lf 7046897703) (lf 9297969740255699828752) (lf 7046897703) (lf 7046897703)) (node (lf 14430052551) (lf 9150485886046581620800) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 1130538761970434152) (lf 7986798663) (lf 7986798663)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 810737552788455440) (lf 11074117765) (lf 11074117765)) (node (lf 7583703087) (lf 9298239962830412316700) (lf 7583703087) (lf 7583703087)) (node (lf 53331750395921) (lf 138553498501216) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584210993) (lf 6124958620587021942796) (lf 7584210993) (lf 7584210993))) (node (node (lf 9346855575561) (lf 918833285130903604) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 7822338316140471222316) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950549) (lf 1130494775464869902) (lf 16711950549) (lf 16711950549)) (node (lf 136905775440055) (lf 1044943972181000214) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15100797073) (lf 1135030262339436640) (lf 15100797073) (lf 15100797073)) (node (lf 16980091053) (lf 9150449850652492824628) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 1098975076504469552) (lf 1843421) (lf 1843421)) (node (lf 3162383) (lf 8781695110963702595632) (lf 3162383) (lf 3162383))) (node (node (lf 1400875) (lf 8265060158517142978576) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9298122889031309770816) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 738668406630367240) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424585))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849709) (lf 8265006123018195828766) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 137999849668616) (lf 16175079633) (lf 16175079633)) (node (lf 132507057660081) (lf 6494001588452941152268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 97316511015053) (lf 918839888039215168) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362543157) (lf 131952938975276) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 96767425511446) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121131113) (lf 882795691481956388) (lf 8121131113) (lf 8121131113))) (node (node (lf 1368227) (lf 16912769148) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 116560312827956) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 891820488761327684) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 9002947964452679057476) (lf 3473693) (lf 3473693))) (node (node (lf 90673421184014633310388236) (lf 6346391615862070296604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1925323) (lf 8265105225299742343240) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 747687700647411720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599))) (node (node (node (lf 42334217805837) (lf 1008913529518686238) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 123155906297886) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 138004682096648) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9076734909961325903884) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 918844280247222307) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 7527172397661583638574) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 792724804284579878) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 7231916401692590342182) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059360903) (lf 7822194185559232315408) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926090784102505085681668) (lf 112162400469046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 1130533262130511942) (lf 16443580645) (lf 16443580645)) (lf 3506477)) (node (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 117661435084876) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 96760781733896) (lf 139104396091597) (lf 139104396091597)) (lf 3178857))))) (node (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 61026049777679) (lf 100066027552796) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 9150666036628746534988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1062946276330831880) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743109) (lf 783720904101576748) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 136350046027806) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 698136016963354636) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329169461) (lf 7674584203072756809742) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 13422362691) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 8265060175009817395246) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 882796796832153638) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 9002803832771928522790) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1035923583015338118) (lf 7379481334988652527632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342661) (lf 8855446061760190873654) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 1044949473161969744) (lf 15906676901) (lf 15906676901)) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781442908838841073806) (lf 112160655638556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040648847) (lf 8855446079352376918102) (lf 16040648847) (lf 16040648847)) (node (lf 16040943791) (lf 1044943972181000200) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961376916589078724614) (lf 864786790463569966) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1098981675319574692) (lf 7822284272944942678060) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164807) (lf 891797947766325260) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513076) (lf 936857579513495572) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 34636696838159) (lf 1117009263874179139) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094009373) (lf 9298276001523035996206) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 1130511270421233712) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 1071953475719856176) (lf 3260675) (lf 3260675))) (node (node (lf 3825508361) (lf 100065222246416) (lf 3825508361) (lf 3825508361)) (node (lf 8486466154191170060422) (lf 8855355995265201438784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 76967156219912) (lf 15638257831) (lf 15638257831)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 918841536031588368) (lf 1006706695) (lf 1006706695)) (node (lf 3288702993) (lf 7527046288075924013086) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192721) (lf 10402881544) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722499121) (lf 9002650696090946486284) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398543) (lf 1116991671687995444) (lf 44533509398543) (lf 44533509398543)) (node (lf 104465887019174) (lf 7896161321232462676012) (lf 104465887019174) (lf 104465887019174)) (node (lf 1843401) (lf 1044920335231418382) (lf 1843401) (lf 1843401)) (node (lf 1117028513516011702) (lf 8560036937906308562980) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 15100780689) (lf 1117024657037197379) (lf 15100780689) (lf 15100780689)) (node (lf 4362592287) (lf 7896107282434980642868) (lf 4362592287) (lf 4362592287)) (node (lf 843811) (lf 138001997414456) (lf 843811) (lf 843811)) (node (lf 3440913) (lf 936857579513495608) (lf 3440913) (lf 3440913))) (node (node (lf 15772000427) (lf 9298113855443775946768) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 123158187999296) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 1044913185854963720) (lf 136905372803273) (lf 136905372803273)) (lf 3490125))) (node (node (node (lf 1006739467) (lf 1008892084880695324) (lf 1006739467) (lf 1006739467)) (node (lf 132504104607917) (lf 7896125284738862252062) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579089) (lf 107762541953032) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 7674638245168773726220) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 114910844559501) (lf 1008911876090257472) (lf 114910844559501) (lf 114910844559501)) (node (lf 499755) (lf 7084369475098456277038) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 138004682096662) (lf 1810587) (lf 1810587)) (node (lf 136905775554793) (lf 1071946878650089508) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3020201989) (lf 7822122127965194256400) (lf 3020201989) (lf 3020201989)) (node (lf 106115624304816) (lf 123157382692916) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 1130531062973005892) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 9002947965552190685254) (lf 3440927) (lf 3440927))) (node (node (lf 130303739125925) (lf 86871887822876) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 131954818023496) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 1044925280483049480) (lf 62129722466349) (lf 62129722466349)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 8265006121918684200988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 136353133035596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 108856349229064) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95118293049477) (lf 918828887084204067) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 8264925065921484406828) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804037) (lf 747682759690207244) (lf 14832804037) (lf 14832804037)) (node (lf 136905641320629) (lf 8560036925811680657422) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269907) (lf 1008918473160097859) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 8265096203806836424750) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 1130517866820010022) (lf 6241755165) (lf 6241755165)) (node (lf 8389533793) (lf 1044926379994841126) (lf 8389533793) (lf 8389533793))) (node (node (lf 3825524773) (lf 8855220860888101011472) (lf 3825524773) (lf 3825524773)) (node (lf 8412670170696942895236) (lf 131953610063926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1107999867945271376) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 116558702215196) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159822) (lf 136353804124246) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856946281) (lf 1062963868517138440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480971) (lf 1080971124630487086) (lf 10671480971) (lf 10671480971)) (node (lf 134153036538020) (lf 9150449846254446313516) (lf 134153036538020) (lf 134153036538020)) (node (lf 1761493) (lf 1044920335097200652) (lf 1761493) (lf 1761493)) (node (lf 9298276040562678857908) (lf 936838887815544854) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 999903581552459918) (lf 14228676692) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 8264961099116549947444) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 1130517867491098672) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 7674728336952530599984) (lf 3514795) (lf 3514795))) (node (node (lf 7046897713) (lf 9150449830861283524624) (lf 7046897713) (lf 7046897713)) (node (lf 40136939708425) (lf 8265096213702441074752) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 76969572139016) (lf 16577781959) (lf 16577781959)) (lf 3342661))) (node (node (node (lf 1543626759) (lf 1080971122617221136) (lf 1543626759) (lf 1543626759)) (node (lf 62125695672337) (lf 94568603549726) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461164236816) (lf 137998238859272) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107217) (lf 6125057699778824273932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44533509398537) (lf 864791194952532022) (lf 44533509398537) (lf 44533509398537)) (node (lf 135252682399910) (lf 8855401020266358947884) (lf 135252682399910) (lf 135252682399910)) (node (lf 778333) (lf 1071941932995690510) (lf 778333) (lf 778333)) (node (lf 2039929) (lf 7305703376888051138596) (lf 2039929) (lf 2039929))) (node (node (lf 15101075601) (lf 16107462768) (lf 15101075601) (lf 15101075601)) (node (lf 12953575607) (lf 109963242962996) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 129752774836280) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 1062977062656868408) (lf 3178773) (lf 3178773))) (node (node (lf 1417261) (lf 9150593946049359642640) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 136352327729216) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 127550328307720) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244369))) (node (node (node (lf 7453250302387237781643) (lf 1135014318951071772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080961229026328720) (lf 112160789856286) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 114359611817992) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1044912086343680012) (lf 7986913395) (lf 7986913395))) (node (node (lf 115460667555987) (lf 1116998268757762112) (lf 115460667555987) (lf 115460667555987)) (node (lf 1007679) (lf 100067235512366) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 1130500274499485732) (lf 1826971) (lf 1826971)) (node (lf 136905708437736) (lf 8560181053094384680996) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1026919682631049378) (lf 9150296708473952649232) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 136351522422836) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 8707908152260916215888) (lf 3326247) (lf 3326247))) (node (node (lf 130303739076749) (lf 9150359765465805717532) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 8265096220299510841420) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 91263223513096) (lf 132507057873101) (lf 132507057873101)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3211639) (lf 1204359) (lf 1204359)) (node (lf 97318524477583) (lf 8265042150715703230492) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730823) (lf 9150593983432754987092) (lf 16040730823) (lf 16040730823)) (node (lf 1648379043718709350) (lf 134148203675656) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 6346382602072256233604) (lf 1080958479508570156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93089501971846011145191444) (lf 7084360466799689891884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 792710508485935116) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 936826793187803150) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 51129237020685) (lf 1117004865827602499) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1130533259983028262) (lf 16980386013) (lf 16980386013)) (node (lf 8121098305) (lf 8560226090190170095654) (lf 8121098305) (lf 8121098305))) (node (node (lf 3288653833) (lf 7822230214356251344912) (lf 3288653833) (lf 3288653833)) (node (lf 12027736542807803314182) (lf 7896107289032050409536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 1130534363923857512) (lf 7986864231) (lf 7986864231)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 774708755769425936) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688749) (lf 9298167905236374257692) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395977) (lf 131956428636256) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211049) (lf 1099005860212703240) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745353871) (lf 819754099167117364) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508519) (lf 8265042159511796252716) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761481) (lf 1071941932861472780) (lf 1761481) (lf 1761481)) (node (lf 13798705064518622167094) (lf 936856480001851414) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 1581215) (lf 1080987066810892384) (lf 1581215) (lf 1581215)) (node (lf 12685058205) (lf 7822284277342989189172) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1130533260654116912) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 8560226095687728234544) (lf 3178765) (lf 3178765))) (node (node (lf 10920940896786848202788) (lf 8855337954478412857360) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729796874309) (lf 116561118134336) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1098955282677071880) (lf 1908841) (lf 1908841)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446929) (lf 8264961087021922041886) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027432081) (lf 16844505096) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 8560027917512914272268) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10035389090457605750792) (lf 12215148598) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362543159) (lf 9298167914032467279916) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 16844783636) (lf 778315) (lf 778315)) (node (lf 8121147497) (lf 8781442902787499622436) (lf 8121147497) (lf 8121147497))) (node (node (lf 352291) (lf 16644333688) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 112162266251316) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 134148203675675) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 9076689904751377694788) (lf 3375389) (lf 3375389))) (node (node (lf 59926403915789) (lf 131951059927056) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328511995280900106) (lf 112163608428616) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7315742795) (lf 108856348950536) (lf 7315742795) (lf 7315742795)) (lf 3539285))) (node (node (node (lf 24740957921293) (lf 783713199668355102) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 117658348077086) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 129752774836232) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 8560226075896518934540) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122309) (lf 12886237248) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564861) (lf 8855301942174068244526) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1130517866685792292) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 9002947946860493013028) (lf 2056427) (lf 2056427))) (node (node (lf 1368103) (lf 7084324422609508073488) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1044943975603830854) (lf 7852564549) (lf 7852564549)) (lf 3391789)) (node (node (lf 8707709976289488486540) (lf 8264925057125391384604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 8265105227498765598796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091621) (lf 1044926379994693640) (lf 139104396091621) (lf 139104396091621)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 8265060165114212745244) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 131955623329876) (lf 16040681671) (lf 16040681671)) (node (lf 132507192090799) (lf 1044942872669356040) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7527046286980775231620) (lf 11544059948) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 8264961094718503436332) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248672278) (lf 76974068793356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461525) (lf 936838887815544852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663780156267462668) (lf 13690830915) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 123156980039726) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 96760781733915) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 891809487940681776) (lf 3187075) (lf 3187075))) (node (node (lf 7046750217) (lf 98965710602256) (lf 7046750217) (lf 7046750217)) (node (lf 15503794375) (lf 109964048269376) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 1071986464089030764) (lf 6912794663) (lf 6912794663)) (lf 3473729))) (node (node (node (lf 13221601413) (lf 819734300642795536) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622097) (lf 131951865233436) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843418129) (lf 9298276037806919712880) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194665) (lf 6493893502061884063756) (lf 7584194665) (lf 7584194665))) (node (node (lf 26939175854093) (lf 1008905279020367907) (lf 26939175854093) (lf 26939175854093)) (node (lf 93694038668630720082395158) (lf 7896125292435443646508) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843413) (lf 792718756098211854) (lf 1843413) (lf 1843413)) (node (lf 136905775308983) (lf 1044949469739221014) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286289) (lf 15033172003) (lf 1286289) (lf 1286289)) (node (lf 16980091037) (lf 9298023803242437673012) (lf 16980091037) (lf 16980091037)) (node (lf 1843409) (lf 1107982275759226928) (lf 1843409) (lf 1843409)) (node (lf 3211535) (lf 9003056039848619868208) (lf 3211535) (lf 3211535))) (node (node (lf 3154485291) (lf 8855355968876922372112) (lf 3154485291) (lf 3154485291)) (node (lf 12101424440460528091144) (lf 117660629778496) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136905372803303) (lf 747675606019325960) (lf 136905372803303) (lf 136905372803303)) (lf 3162443))) (node (node (node (lf 108862792384647) (lf 900827138327379996) (lf 108862792384647) (lf 108862792384647)) (node (lf 106114751783057) (lf 105563719991326) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101206673) (lf 96767425511432) (lf 15101206673) (lf 15101206673)) (node (lf 132506789224625) (lf 747674507715854348) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456911) (lf 918839882200670272) (lf 11879456911) (lf 11879456911)) (node (lf 66524816023605) (lf 136350985551916) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827037) (lf 16844783638) (lf 1827037) (lf 1827037)) (node (lf 8121131065) (lf 891802890870915108) (lf 8121131065) (lf 8121131065))) (node (node (lf 1400995) (lf 16912449603) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 117659824472116) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 1130512371275055172) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 9076734940747651481668) (lf 3490077) (lf 3490077))) (node (node (lf 90673421238059478307651596) (lf 7526983236581629083676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 117661166649416) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 792723697592205320) (lf 1941613) (lf 1941613)) (lf 3539287))) (node (node (node (lf 81000834017446539126980612) (lf 1080971123556745246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 9150666011339979096094) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 134150821412872) (lf 64327135043605) (lf 64327135043605)) (node (lf 64329148440629) (lf 78069083848718) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 47830836371463) (lf 918844288233209928) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 8265042160611307880494) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1130500274633703462) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703836) (lf 7674638259462424887334) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 127005875364007) (lf 8264916043329066860560) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 8265096208204882935862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1071965573368102982) (lf 15638241477) (lf 15638241477)) (lf 3359023)) (node (node (lf 26941189316623) (lf 7527082315773431414812) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 8855446073854818779212) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 882802288551657480) (lf 139104396091565) (lf 139104396091565)) (lf 3211625))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91276186993368266130636814) (lf 7527136358968959959068) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 9298239989218691383372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 1071953475719790600) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112709673787525) (lf 878297596391964716) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579237) (lf 138549069316126) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509764628) (lf 1130481581190922252) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 64328208916533) (lf 6494001589552452780046) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 253979) (lf 13423370312) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 8855355985369596788782) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1130511269750145062) (lf 8389369941) (lf 8389369941)) (node (lf 8389599345) (lf 9076590809066900946982) (lf 8389599345) (lf 8389599345))) (node (node (lf 1035927981061849222) (lf 7527055287578597376016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 9150593966940080570422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1130531063778312272) (lf 16443547845) (lf 16443547845)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651726) (lf 8265096193911231774748) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159878) (lf 123159664394326) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 1098987168514752520) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448974183116652550) (lf 1008901980485435427) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134153036538034) (lf 7896071249239915102252) (lf 134153036538034) (lf 134153036538034)) (node (lf 1108007568553951430) (lf 1130512367516958732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618382004) (lf 1044943972181000212) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551816850382935736334) (lf 1135023662652096579) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 136351119769646) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 891809493645049904) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 1098975073886732336) (lf 3293443) (lf 3293443))) (node (node (lf 7046897701) (lf 7379562399781945344016) (lf 7046897701) (lf 7046897701)) (node (lf 1646665) (lf 9150503900445091135552) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 738667307118723080) (lf 16577847527) (lf 16577847527)) (lf 3227973))) (node (node (node (lf 1543577607) (lf 1008895936393117712) (lf 1543577607) (lf 1543577607)) (node (lf 7583703085) (lf 7895981169550786134046) (lf 7583703085) (lf 7583703085)) (node (lf 12396716473473078755400) (lf 85221546491912) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584161841) (lf 76969572204556) (lf 7584161841) (lf 7584161841))) (node (node (lf 26939175837705) (lf 12080930868) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974220161190) (lf 8265096202707324796972) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040033) (lf 1130531059349127182) (lf 2040033) (lf 2040033)) (node (lf 9150697582724241866934) (lf 8707610890496253411364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1581201) (lf 1135039058432458864) (lf 1581201) (lf 1581201)) (node (lf 4228309039) (lf 8265042163909842763828) (lf 4228309039) (lf 4228309039)) (node (lf 942187) (lf 138002668585016) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 1044943972181000248) (lf 3457297) (lf 3457297))) (node (node (lf 11745452171) (lf 116557896908816) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 9150666030031676768320) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 1098956382188716040) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539277))) (node (node (node (lf 9597722763) (lf 1008895937198424092) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833297) (lf 8265060166213724373022) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178546321) (lf 138001863180296) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367650955440) (lf 8560081960708442816524) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14027202705) (lf 1008913531800387648) (lf 14027202705) (lf 14027202705)) (node (lf 1007677) (lf 7896026214343152943150) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 16712130805) (lf 1098968476816965668) (lf 16712130805) (lf 16712130805))) (node (node (lf 99517413499013) (lf 8264843985735028801552) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9150666023434607001652) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1062957274601717828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 9076734941847163109446) (lf 3473695) (lf 3473695))) (node (node (lf 97318390243469) (lf 7527046286976412385308) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 136352864600136) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1062939679260966920) (lf 68726792233005) (lf 68726792233005)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 9298023790048298139676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 138552156323916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 114354578456584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112710479093893) (lf 918828892922937388) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 9150368781461153497132) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443416773) (lf 1130494775330652172) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576213) (lf 792711603501269006) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269899) (lf 1008918479804039244) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 116559910174766) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 1044926383417786406) (lf 8389369885) (lf 8389369885)) (node (lf 8389533761) (lf 1062940778772758566) (lf 8389533761) (lf 8389533761))) (node (node (lf 2617548809) (lf 9150368766067990708240) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172895966150788) (lf 136351656640566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1062977065811017832) (lf 7449944167) (lf 7449944167)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 3288719405) (lf 8855401011470265925660) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065127054) (lf 138552827412566) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584211053) (lf 1098992666072973320) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745222795) (lf 11678277678) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 9298023798844391161900) (lf 1499191) (lf 1499191)) (node (lf 16711950551) (lf 1130531059214909452) (lf 16711950551) (lf 16711950551)) (node (lf 2023543) (lf 792724797103849494) (lf 2023543) (lf 2023543))) (node (node (lf 1302685) (lf 1135024766928781398) (lf 1302685) (lf 1302685)) (node (lf 12953559197) (lf 100067638165556) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 1044931880975925296) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 8560172052492199690288) (lf 3178761) (lf 3178761))) (node (node (lf 7046832137) (lf 105562780467216) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874311) (lf 8855392024062220468288) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 936825693675814920) (lf 16577781927) (lf 16577781927)) (lf 3162439))) (node (node (node (lf 4764852231) (lf 1135014318145765392) (lf 4764852231) (lf 4764852231)) (node (lf 4362477585) (lf 95668115193886) (lf 4362477585) (lf 4362477585)) (node (lf 14027432137) (lf 10402037768) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107185) (lf 6493992581253686394892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10035244958226898321416) (lf 864791188510081078) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737953558581) (lf 117659287601196) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 1130534357884059662) (lf 761931) (lf 761931)) (node (lf 8121147509) (lf 7674638258362913259556) (lf 8121147509) (lf 8121147509))) (node (node (lf 1008911880251736208) (lf 16107044931) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12953575599) (lf 8265060178308352278580) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 138004547862584) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 7674737355146901635140) (lf 3277077) (lf 3277077))) (node (node (lf 26941055082509) (lf 9298167898639304491024) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 138551351017536) (lf 15638077641) (lf 15638077641)) (node (lf 1117024664621465800) (lf 91262015422472) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391829))) (node (node (node (lf 1155085) (lf 10940022812) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320592) (lf 8265096195010743402526) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704933395) (lf 138002668584968) (lf 5704933395) (lf 5704933395)) (node (lf 16577896691) (lf 1062926485121597452) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509587) (lf 1135012670153392192) (lf 46731190509587) (lf 46731190509587)) (node (lf 417835) (lf 7379562416274619760686) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 90170355810340) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 8560226089090658467876) (lf 1024123) (lf 1024123))) (node (node (lf 1026915284114751620) (lf 86871082516496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 138550545711156) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1130537660042870852) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 9003056057440805912656) (lf 3424553) (lf 3424553))) (node (node (lf 6936768500368374268044) (lf 9297933718055750565916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 8855392030659290234956) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 882796790993436680) (lf 132507057873069) (lf 132507057873069)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 131403519221927) (lf 109961632350236) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 9298167936022699835476) (lf 14027382927) (lf 14027382927)) (node (lf 13503521126143666995246) (lf 135247849521160) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7526974222789667537028) (lf 1080971124496269356) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337380) (lf 8264952087519248678956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 1130500272888872972) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028021) (lf 9002947934765865107470) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478020865789331144716) (lf 1117004870861127756) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 8855446057362144362542) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1071947981182058534) (lf 14832804045) (lf 14832804045)) (node (lf 8120967233) (lf 8707800042780114944038) (lf 8120967233) (lf 8120967233))) (node (node (lf 7046832167) (lf 8264952072126085890064) (lf 7046832167) (lf 7046832167)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 1130537662458789992) (lf 7449927751) (lf 7449927751)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 878296495001272336) (lf 4630683653) (lf 4630683653)) (node (lf 4362477615) (lf 123155772080156) (lf 4362477615) (lf 4362477615)) (node (lf 44535388905489) (lf 9298276029010826690656) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913457) (lf 1108013059601661960) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6420178585566483398790) (lf 864790095440904244) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508503) (lf 8855337969871575646252) (lf 65424767508503) (lf 65424767508503)) (node (lf 2040023) (lf 1130534357749841932) (lf 2040023) (lf 2040023)) (node (lf 113038991888536552793096246) (lf 1044942872669356054) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1843359) (lf 1080987068958376032) (lf 1843359) (lf 1843359)) (node (lf 16980091061) (lf 8265006135112823734324) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 1071953478740197424) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195149) (lf 8707800048277673082928) (lf 3195149) (lf 3195149))) (node (node (lf 10920940896786848202760) (lf 109960827043856) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 44535120437257) (lf 8265105220901695832128) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121098345) (lf 1107962482066030600) (lf 8121098345) (lf 8121098345)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 774708756574732316) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 100066161770526) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948553) (lf 90170355646472) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 8707601870102859120652) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389090457605734408) (lf 900825483422752832) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524816023607) (lf 123156845821996) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007711) (lf 127553751547924) (lf 1007711) (lf 1007711)) (node (lf 8121147449) (lf 9002803831672416895012) (lf 8121147449) (lf 8121147449))) (node (node (lf 417827) (lf 16643981379) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 8265096207105371308084) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 138005084799032) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 8560226106682844512324) (lf 3391773) (lf 3391773))) (node (node (lf 90671650296583557193433100) (lf 136349106503696) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 8265096218100487585864) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 114354578178056) (lf 16040960235) (lf 16040960235)) (lf 3359063))) (node (node (node (lf 42333143965709) (lf 864777994370547742) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 9150593953745941037086) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 138004547862536) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 8707800028486463782924) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 12885450816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548467) (lf 9298023799943902789678) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 9076734923155465437220) (lf 2072701) (lf 2072701))) (node (node (lf 3691372583) (lf 7379472327789397770256) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1130531063107223622) (lf 6778560549) (lf 6778560549)) (lf 3440941)) (node (node (lf 8707709974640019669132) (lf 9150368772665060474908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 8855401037858544992332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 1062940778772611080) (lf 132507057823949) (lf 132507057823949)) (lf 3309923)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 8855355975473992138780) (lf 131404458745999) (lf 131404458745999)) (node (lf 13624729743) (lf 9298276022413756923988) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 1098986069003108360) (lf 16175194343) (lf 16175194343))) (node (node (lf 7527046286980976582788) (lf 11543273516) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702322573477) (lf 100067101294636) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134471) (lf 137998104985612) (lf 14430134471) (lf 14430134471)) (node (lf 139104664461493) (lf 91263223513108) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12684861581) (lf 13691805772) (lf 12684861581) (lf 12684861581)) (node (lf 4094074925) (lf 9150666020136072118318) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 96767425577008) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 936845484885475376) (lf 3195139) (lf 3195139))) (node (node (lf 3825606693) (lf 7379517363785671557136) (lf 3825606693) (lf 3825606693)) (node (lf 15503909063) (lf 7822338327135587500096) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 1130534364192292972) (lf 16040927463) (lf 16040927463)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 864780748316999696) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 9298275991627431346204) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 136355548954736) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 639588116658765836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898509) (lf 1008905283517022260) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 8265060173910305767468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711852233) (lf 1130500273023090702) (lf 16711852233) (lf 16711852233)) (node (lf 135805189939383) (lf 6494001601647080685604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1581213) (lf 15033720928) (lf 1581213) (lf 1581213)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 107762541953080) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 891820483057057848) (lf 3244303) (lf 3244303))) (node (node (lf 3020251147) (lf 9150503874056812068880) (lf 3020251147) (lf 3020251147)) (node (lf 13490512069) (lf 8855446067257749012544) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 792711602964119560) (lf 132506789404873) (lf 132506789404873)) (lf 3391821))) (node (node (node (lf 1140924423) (lf 918823944650850332) (lf 1140924423) (lf 1140924423)) (node (lf 132504104607919) (lf 8265042151815214858270) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948497) (lf 138000520839176) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 7674593209172499939340) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026940559) (lf 918841539252813888) (lf 14026940559) (lf 14026940559)) (node (lf 8120639541) (lf 138550008840236) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 138001997414422) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 936838887815708708) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 8855446060660679245876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 936856485035114564) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 9076843027138708570180) (lf 3522845) (lf 3522845))) (node (node (lf 90673421238059478307602444) (lf 7895918118056491204636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 9298167929425630068808) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 90163711868936) (lf 59930564993069) (lf 59930564993069)) (lf 3359067))) (node (node (node (lf 95117487743115) (lf 1134993975838007326) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 9298239963929923944478) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879364) (lf 138005084798984) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 1044913185855029262) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 1080973874818842696) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 8855337970971087274030) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 91263223513115) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 8560081975002093977638) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127005875298439) (lf 8855211853688846254096) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 9150539923744552026166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445)) (lf 3408175)) (node (node (lf 61026184060967) (lf 8264952078723155656732) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 9150593979034708475980) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 891809487940616200) (lf 132507057627309) (lf 132507057627309)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p30719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x677780010ae2017c40c86188583168c2b482c1205a1aca40cc5a30ad20f1c2e646198c3215c602f85690dd63bd476f85710aea3bc477483cd0a86394c742880d83323b0a2a1c36f007a40ca2a0c5430a8214fc24b82cd056e1edc81586b68d671acc77846198c320e5235ac1fb0c2d1ace2b98ee88c333bac80f8ecf009620320c3c3d70859017e76f81ab1d9e066476186b300be061c67a8eea830f16940ad8187055e405c77986190b2e1edc3f388190d9a1ba43758ef71dea19b435a45e98ba617a2359c39500be169480f8ecf202e3bcc406902d1dd20d9c1b883c70e7e40341d285cd1dee3bd424a85790b2a19b477885d30d9e2404359480da02e3bcc2d2815b030a07ec77590290c32165c4068ef09d0b031c05d8ecf1d0a40de10a8fc6a06b15642ad8024a067100c1c550258afa40927e5c52f09f11cfe1b885a1078e3f2a30cd0171de6151e2cb8fea858719cc18942c18cb21722108c2c105860c4a000ceef04221cfc76f86e91dee1b342bc819903563b0c767815b0b4a061c0c290170cb20abc0fd82151de6172c7428595008a000477583c11dd200bc03187330f2e203c40d86b50a8e1862818c79710351cfe108873f205140ae3f38818a05315e42e486591d9e407e0d58ede8f5f056c0c34211872a40ac3d782111de23b7c2d1815b030a07ec77b81ab1d9e405c10a8ef31d0a01148148ee9078215f480f50298b2a174c01780630e661e5c4079028a03f168c2e58261136d33d62d18371078e170e25b83a48423168c1b88cf51dbe06640d58ec31d9e056c0c38185202e1af435c8211074a170c80f8566a05f1cc4031502d8b460f042be85cc8f5f40ac2d18371078e0e9480684a31dea40b477b473f8b4a0e5676181991dbd00060258369033206ac7618ecf02b6061480b81fb042a3bcc7428597072a1ebc3d98821102e1cbc39f80630002029a406c5d3101940ae778902b1dbd40b63678be68c2b174c30a4fed8f623fb280cc04b2032018a815ceeb00960da40cc81ab1d863b3c0ad85a5030a405c0fd8ef30ba6165c1ca880d8f6e1f9c40690298c5e185a813c5d70c1540961e085c68fe71fcc30350238e921d8a810c1c90625407e1ed85da9fcf3f9c3d2501d86ba26b280dc02b1d39406639987970f723fb280bc2171f8d403e80785baa02b002400c8587091e0e32809c4e9080940462ae8628a01f3fac7f087fa8fe71574351439386d20e4a156c2cd055a04023dac36f0fe50ab615687b4859b166c24b839685970b2c17f82cca01b15ec37585cca0171a8c13e86108ea3205c39f42ad90161d42154c2ad05ee0aa27d1c05b1f451ace2a486b30fea208c40a500995322cf41938a9495330c7418b831915311ab60ac803b02d51a9e1eb84288c231ab42a786a68c1b18442a6860ca00f20ac3bcc8110ef1401634086831765400e0de820ca003162c0b9406780ce02527ffc0791ced3ff61a982c49ff7152c2a686288f8f1d2c1f887a10f8d3fe603c8a1c9fef019c05b46c980ce0262362c6c50aae1b22288c36f0a22144c1c7478d903e1e320e1c1f103f2070c04b4ff580ce025a7f9c10f0212025a7f8c15d038600927f7c0170acd3fb62ce8feb86d20e527f4c36900aa0e5a409c80b102536de13c8312938b056c2d585669337032c0668db6932b27144cd867f13292716340868313893f9e41187309fcb3f843e44fe38f5e208439747d1903e1f4240ec59f0b911ca6394881c86fb0d9c1be4fe190421eba7efc4e509ee101a7edc6f31fb53f761b3856f076a0df27edc67109f13f663508700813f14c4096409b8136002c04f4fd78876034a7eac5170706101a267c5c508c219a21fbc69d0d1e159a1f8c3f1099e0fda24ec49d0fb61d927e9cc350e0e30e27e8cbc5186a1c3c61d47038a3a1c0a390c6f10e021c0c33785810acd1c7e00387210e3d3f3e2be83869f9b15fc2e54fcb89460e92248c48b092213e27e4c535029d3f1e0ad85a50309086e034821b016d3f1614083129f8709e4163449f893e13e2667c36f199d3f061b78159007e0092150c29f05420c4a667c38f089e0e32403c821100d33366678ccd09f13efe2c5803f07151eae3f387aa9f7b19bc363406d821e01b2109c21304220c4a7dcc51307ae11442034fb5882e3ee23b0cfb50ec13eee1a78fae9f731054113418982b606227dbc0b5044d3ed641887e89f6707041134fb182b616c40c44faf865a0d927d6c7a70e73205c39c474f8e9e03e27d5c80b0e9d200e40b88029f53145419b8fa78de21c0a7d2c8230f493e8e2d881868faf20c43eb4fa18e921faa3bac8270ee91f6e39487da9f3f3e6c52e813f13c93e6e09a8f9a9f3b1e1c40f87589f3704bc5084f998f4a208c3fe48298f0e207c41445d18382088a2e7c5cf0a9617427cbc30704553e560ae815f06253e0e0e081f4956f3e0c4da8249156d3e4e17c82229f231bc419d86050e091cae395874701a51d5e3cd8749904e1d5a396c72d0e913e3e3cd8785904e1e127c6c37306ea13e27c5c46d09053e2613c8f8783820ccc1894f85820a143c08c4f83849609544bb47f38b0e0e3238ec71d0fe615223c0c8110f011df6418877c904b209c4124f818f323dfe41887608ed31fbc3b4475d8e5a1d727bec10500ea046c7bdc0d31ef31d5c41387429eef0414281831b02313dd62ed830d09f1) (ReplayFast.packedGroup 6 0x1ec82ac0f30239414e3e1875aa0a316240b64fd780f6179c6d98e57034a39ba758c57f02d937c60b6816b0a9600240c24dcf80f2028c119812b1fae01463a3876680930124028805500a6373a028c0491be201446ea4049808e01240258eb08fef015c3fb504f8efe0832825c43d20953bbe32885ca854311f47774069801601a415081708cef015c33b504d807605ba825c56906f9107e2c5841e9deb00240b8473b8dd6171a398c67305051cbe3ec8498894300f41c443938b1600fc1c740a580c61cc43978fe10e763fac1c980a50a8a3bd224fc55d0a9a1aa2070c21501c1107e01f86b287fb128424f43cb8afa0f2c01e83fc8583107c1605049875a3faa823c3cb0b9541161ec85daa087168c2e5504184f20b22070c0e104d90f061e0838aa07f16c40c2503d8b2e012c01480c91fc73fac7f18062a07716240b8503984f20d4c164503786663e0a7e5c57f02dd11c62388fcaa067145c35b50318b4a15fc3d7818502e21db40b7502b8b1605c2814c30103e940962c5816ea03f079c0b7440f8a5e061a204c40909c2103a80dcec307ae137421347f7843a16ac0c44677843a1fda23bc4770cee03b280bc68b0acd40061a683649fdb00d41f38fec8f231de43c84fed88921f2c3e48fa51fc21d3a7eec39108553f6613c82a29f9f16bc0c244e789ce13bc2164fcd89da13dc2144fbf8a6604b27d8cf990b753eb62b98065006a074c03e8fad06f93e8e2cf85790c9617227c8cead08912076329881c9f130f5c2024f7d8c8211227bac51508f13bde2b5863f0b753bd607d871e9de719247f28448904300d44104ef186ca0bdc1624eef8aea0dfa775c53306aa04b2391c723014d2d0e148847d16853ba613d80ec9dbf168437285709d9f056c012481190223b8476081971d911c8e3a887229d870f5c2034ead8f9a1e9a418c76b09b51d3e3a7837c904f1bac24948238b520e92410c3e71fb9207e37486eb0cf2159a40bc4e709de10a2408c8111da2064c7624811833606b475f47f9842e1fde2d581848fc713743f147ef8a5a1a9a3f3c5b107491f962d183a48fc7138421447e1864a3df22a0c0530a811f1637a8f7487fb0dbc1fe478f8c661e3a166c36905991e863788fd88233041408c4127820e049a095c10702551bee37786fa8237041408d411d820a047208bc105022d0dee1b3837a87030d9c1c04129820e04a20bcc15302f10e5e1b4839687330da41cc476b8f421daa3afc7a10ebd1d2e3d0874a8f2f1fbc3e247338f2e1cca393c7e70e4d1ede3f387b68f8720443e1477190221dc23a3c8110e8d1eee40f87ba8f0f207c3c3476f903e1dba3c9c8270f251c9641387248f7f209c3df479590621e523e6c8170f991cde411873687ab20841ea471b90421c6a2a4c7f90a911f7e3fb854889b71f9426d47bd8fc6136a3cac7df09b51e4e3f084da87ab1ef41ea42f38f2a0bca3c8c79305e51c963c882f2800f1c9400347238e46001a38dc71b000d1c9e39380069d3b0564800409f8216027a381c6f10e053a161b78fce8e0316947e6421b80ae086a076c10d01d919e63798678839705740e5418582b606120c1c15b03050486084812082e705640b9417182b205c20b6c15902d905be0ac816e8303056c0c0438986de0e221c7c36f071d176e37a85da8dff1bc438046fd8de21bfa23cc6f10df90e961b883a48507057c141437586ea11e20b5c15902d504b6085812c8e0b1bc4382438b86de0e2a1c3c36f070d394e02b90369bc7016c7d84cf586de3efa5a5c51d1f210ff61fe838a83f300942ac818483e707cc17c81f8968b1384216481b8c46199a2a1c5830a851db61a98f888ea71e5c3b646b787ae102a080c66d092e0aec08086b720621d4a40ac4ef094d00060008de303623b7a3fac5330f9f0f5c21346d3904e1f3a2e1c123029d16563ab835e86ff0d9c1bf442f8b223faa211c0af00490e3637c8c3c8583108c27c40019dbe000476181991bc50006160838d1dde168c00083a706e2016c2e142c19bc63bbc1c6805b1dbe168c00083a706e20e9424a873f1dee3ab415b8047203e3b3c1609017205a173c8068ef31dd2196477a83671de219b436980058b2a00121cac6d7171d0e366f18395085e002400c8eeb00020e9c77783ad1dd215f4261838c885f0e547758eef0dd61fd46f1442b885613a421747f59dea3b7c0008eef075a3ba42be8e9d05520a440d58ecf03323b0c2d28001074e3bbc7e385cb04c201844ce473b90421cea3c7c1d30ae60fac2f443959bc63bac1ca8eef0b4a00041d385cd0afa3ba41d68de2855b20c43c782f2800b174c35b88151036208c3cb87f50ea61524002810080030004156805b072a378a480c5a320490ab600082ad1ddd20362aa85c88ae319bc36045478ae2151a405c5790bae192c305474f8a7e3faa156cde31dd63ab44808edf079a132425a84c11dd2203480d8edf06d2010c2d28e9d01d61d3c77b8497056e0ab23a7ce9d1dbe2d2c5a287a91dea202c148847d0e9d2d2e74e8b451dea15d423e837e968b15ec33786a90d461b1c13c8337054524067568de31dd63b7c4068edf0b4a403477a8e9d05520a4448086e9096e3bdc24b8b4492031b745a540018002378a40cc15b1f451e9619681ee8d670dbc1c646199fd615c605387510f6515a63d2882300aa3fb202fc57b0b99)) (q (ReplayFast.packedGroup 6 0x20160d78d848cd70684335480186ba2aaa3e2c3cf0b8d19ae335878f83561e3a3d5c47d15751e3e0ca8d008cd706ac319859f018e07f417d830d03ea04340878677030a33bc7e0866b0c3a1c041d38cc11a7e1c761f58fac8cd719dc2cf8011021a0bec184810f1f8215fc75889c5198234fc15383eb0d1a3eb41d385cc8c6718cc0d58c9b1aa2139427b81fd09da13cc3e2830d0606221c1118633034206bc0d58cf3081a089c013800f00220bec0fa80c70cd61c741f58a8a8e3b074c05589788cd719ac6b185730f1e0fac1d688050f560df2335c59706d2074c2e985a519de34fc2bf85730f1e0fac2b38801111a19ac38e4cf3807e33ba319c1fd0c660ddc666cccd19e3067c6304633988e074c17d830d03ea0c0c443822718f218cc2e981fb09ee13942068c650f1e0fac4008807015625e430b8597061a0c0c6238c6901963ed46364ccd98ca00fc62b4cb599420eb46508ca5076e105c6544a8b9ab6105c8684887910e2a2c65a4cb999e20eb46794cb598ae433c0d781850b4a33da545c887219e06840d181850b4a31c2443c88718f206540d78d171f8e364a443c4e509ee043c0868fc1081a07f401382fb061a07d44438c47032a32340c285a5035e32b2443c63303a6221c1f585730f1e2a2c560880503fe08e43d5897906fa32d462c83b708be342a65ac1850b4a117c331488798ca065468281850b4a06bc6b1423b89460b220fec2fb061a07d486a823b05f60c340fa810d0606043c8658ccd197207f4111815b114200920feccb921a604340878887196a07f46ce81ff1a2607e60ad81f883fb221c86984f7021a13b408783e907d607f46b58d8b084e07fc1b88ecf1a1507f627b810d09da043c0fe815b004a0dc42184d6b821a043c08580b708be116486380250aa622541c58d6aa18f0dbc44b8d6b8c6635aa65ac887021a043c0858cb1196a18cc0ff8201191a32140ad80b7004a0dbc44b845f21a132e665c90c719613336865823b05f60c340fa84f7021a0c0c272810f081610341b7802502b6088c82381fd110e32e48668cb09973073c0e98cf883fb32e410081fd1a2d32e627b84ed09ca13cc65c81ff1999411e087810b208d432e11d82fb061a07d427b810d06061394087810b1a66324c69b8ce921b20754205840d06de00940ad822319f6221c1028cbd208f115405b423b85f60c340fa84f7021a1394087823b1a66324c8658ce921b2102c206836f004a056c67d855b0aa606446978651208d436667481d5021a043c86983eb1a460dbc01290d782b633ec0c78c5ca1970bec18681f521a943261d68c5c84770bec18681f50606432486590db044208ea866cc8d190a32240fe81d1110d08ee86484f7021a139408790d903a6221c11d90d5219a437401288950ca2102c86b50dd89ee13b41b888970ca210a286ac10d021e435286dd0cb05f60c340fa90c909ee139420d840b21ae4366646818b032e32247e58caca1af043408781d321a643441f48fc11a16062c00050d582de05642a88024a1a70434087888f11220092868d0d107d20f9465050d199520fac6af50cfa19e062c0d08c58a19f339c0ca8c56a19b43340d1819719cd433667b818b1a1d432e17d830d03ea4324086810f1a26432c01281592199432e17d830d03ea432468990cb219b062c67c50cb8aa205ba864c10d021e056c01285512192432c0b78cf8a197068463a50c989ca13dc1b7840d2192074444890cd2196068c65650cb89ca13dc1b7840d03a222448668ca107ca432c65450cd83a20dbc1f583e91abe068c6b190cb8ca2190c44b50c98aa20dbc86481d311220fac0b78cf0a19305bc6444887821a043c44388850049431e0e88c888f43146419b87a08bef01ec08d45ed8bda17dc2b350c5867a14848558fa70d164302861c36f06e61012860c5f50bd6159a85fc6910d3e159a85ec527177942ee2ab854b0d5142e62fd840ca16f140c85a47f187ae077c202474b81a61d2c3f842e5848a018406b41df8b0e1acc047812083b7077c17281da902b14bc40a8430830f114c0c350b5864a01d408d4f578a522972715cf571c560eb47b050278c9a409a859c3a9076e3832858c51b0d2a42ae19e86fea0fb148483e4229863208c4855422584520c0411250af8156188c1308226a15b08bc855c1bd03b942a62fd840495ff3c9c8288ec8930b26144da825d15fd2616134825f1309429e3848be8a14b16240b750a38b5e060a850c685053103b623a80eca13f0e84353509d86623e9a84dc0570301426611a81bd0bca01ec0ee5097903210aa84ac787052d0a7618f816305be0a72036c3dd00d9424e03781d6a12316140b750118aae4042847c67506e942362c2816ca1171da43c1508982ee081a414c829052d421e123816303b242161778296a10716242c28704a10306f411a81dca0ff179c28586faa0fb0cf47d3507b88be188c055842c87470e8c21550798d2e1bfa2fcc5f90bde159a837c1610bba07da042c33b20dd01fe042807f004941de13c82a6a0eb0f8423f50738b061aca838c5150dfd1e363c68764a0df1454831506d8b56060a835c18f1dfd1f563af87d4a0d307bc2c28170a0cf0e7c2b3506585fe0a9a831c5fd1f4d41862d386c0a0bf0c1c0f8505d860207c21f9c4d507e5416e3e8847ea0b30d3c1135053a0a60fba82bc31f0a0a) (ReplayFast.packedGroup 6 0x356c7e081ef12fe35f42eb864b0b3e1ce4304497f89ee13b430984268e9f011c402804703421d3a47dc64911291d3e0238d3d008e1e3c3a7888d8356350a3a7c0f7008e234477980f7008e23440d5804b021e04347e080291a7e40bc7d2874e86f7202c21340ef89ee043408484e5021e32b46388d851aea00a446883b106d2012c446897f039e33dc7e0840707a2358c50988fb00e2335c8178fa50e3e03bc1bd497f995a31c46c28d7511a2223402583b1005213dc086810909ca043c0d08cf702b23f0420383d11ac6284c55988fd004a059c66b8b4101e6018c7f3837a911b043408783e7111a358a3c7c0470f5a1e3c69149178d1619e23c7c78f10320c0c184873f05911e3e3c78c591912011a3c7c78f008d236634586fe81ef011c3d680f718e2245c18688d90606105c1138195207e343a48bc7ad01ee31c40238cad11b20434087888d1b2635d42cb8c71018e00a46b183ad00963f8a446cfc115810f161e4891681ef03dc46c84f709da0f142d18430878b03dc46c80270cae15e46ce83c50b952006014802f194103de08782fb061a03dc0f780270cae2364181810b01be02dc68b822281ef009c32b857911b2011c1868303100233cc22780f7111a411c11185a50b9503de46c802701ee2004679844f0cae011c18683031ad6088c1138ecf01be105c3808451134e32d465c81cf12fa25d438c897e934f2adc4d34d6b85f60c0c1b28d6a9d9f0bec18183649b3b13dc27684309b1706ac6804d6b99e6009c32b804708aa35ac6c58975046a26aa6c5c231047e25fa6b5c9711ad62632679c0270cae0bec272860d19e61bfa6b5c24b1305357e0d08d3d835633ba679c3cf004e195c2bc860b0aaa1cea07bc6570af20fec305855501ed336e62c8c8983263182400c04711b2009c2bc8657188e200430686090aaa113c2e5480198f2195c2bc830d0606200464482230af2195c6448c5903fe318417d830306ca18ec1ae8af499130bec18485a50b923ac434b82a6900331e432b8c57039e318417d830306ca18ec40048d999b634f401385d70c9a15e4304859f11b20e9c39cc2fb09ca1ce2016c02d0052322246cc0270af2409c22780270bae19342bc860919e6056c2cf804705f613942e386ff0c120bec181868b06ca159c44588d9049623fa679c59f19e534f63d680471a4734ec6384cdb8f5a011c66d8d231a7706ac6a44d2385f60c340f780270c9a175c2cf8cf31a2f0f3c3804cf3861a0c0c314841b0441336e3d6802705f60c340f78c710b3e161432683cf0b95334e1d38cdb075a334c6ba4cdb874e358c669c59f0b951cd620a8ccd07720ecc39a4ccd98d20eac6324a8b95160ee41dd8d5e951731b41da8c648f5b011c0d787ac922f123c1c348df8aba183a468c0cd018e32a2446c0c1018e321240fc2fb02120c0c08580df0a7a0d940a747c589ee13b421347ad808e06b463047ab8346315a39ac4151ab519ae2eb89c4808f011c6978c5d0362347a237c58307920fec1c540479926009c27b810d09ca043c0238735004a0dbc1b88d231a4e11bc695840707523174064804b0f56192c3358d368f57324c1b78d2307ce157c2bc82fb0606139430389130dfe1bac48b871506ca237a237c10f021a011c39a802508de009c32b83711a4e0dbc691855f0af20c3417d830309ca0c241e781fd0e761ba437f8d3d1a3e18240f78701219233ec16382b511a11ce639d86fe8e6b056486b8ce88c671a5437f446f821a043c81a404798ba011c691800f0022324c01384f709da11bc69580c9076e18cc1e38d2700961cd42cf84268e6b15e418484f30cd634dc2eb881f1f4519ae31c8fec8c6731740238d23004e11bc69583b719260f9c7ef8bd488df15e432b83cf0b96347c2d2819919f50e062aa860e83fb15e432b87c481ef0f3417d84e50cae0fec39d86ff0c19009e0fe8381004e348c023c03f19d231740d28d1e804f0e046498d3303fa0bec18681f509ee13941bb857307d6103423781d519d2334c62e8377004e042427284f301ee18cc1be87ad0e6605b42c48d3b092611f450c8075008d18ce1dc8eb11a5d03de62e82fb061203dc1dc83ad1a5e349c2d18633054d03de1428cd318ba009c1be87a90f5a3eac399804700ea03dc0758cda808f018c0238cda88df139427b8377081a0e046498d3307d615cc0fe802705f60c340fa8c5d08de347c0d881991a5e33ec2d2863315660df43d68733078e0f3c6938d2b009603240314633874e4032237ccd306ee13942798d3b09261eaa1c0c38108de31d22eac0a11f9911be1c083d5835635321c0c2fb061a07d40fe86330cd6311c0e9802709ee13941c0840b18da0fa4065897901d233340e983e9019619142b983d5074e221a1eacab3084a0ea463443818cd60bec18681f503fa18cc6228c4703a6009c27b810302121394085843319e60ddc1b3857307d6103444689e7148a14f420d8abf189614a4281853700ca02f43f4807d0e6a1ce420a87a718d20e04545871b08de1e542ea83d499e707f43358ccc9517013c20d8c4a8e7715ec39d48879f220df2335c66b100b06ac64d466b8c6607f43358805110e2a2c0d7841b19892a2e0d78a8b1ac600fc560c1a119ed2a2e06383ad0e39221e20a81af1ae9201627b84e5081619ac0e982fb061a07d444388050c8a19a4560488787d2))) (q (q (ReplayFast.packedGroup 6 0x33ea1bdc1950332347a0fec03303f6000c0048fcb0af2006427b84ed06f63e8c2e681fd078e109a1bdc1590af20c2427986eb0cf2159c2f784c9039d07ee01d86bc806707ec0198c5c83f707ec6af8ce883f706940d08d1e808b011401341eb807e0f02032c1eb07fe026a022c4f705f61394184804500ca16141e081e9007600fc0b68407054e11bc1ea837b03f511be32c86370dd620321eac74f18e231640cd8c6083f713dc022806507820024276846e81c333140d88cc080cb011427b84ed00920dec0708c610e6e019463840e1808a01241bd84f709da038403287c481c30114024837b09ee13b439180658e3a0f1c21440499002315c62c818d18c10116073865b008a314c62780eb00ca31c42bc83cf0b96202c1ea85cf0e3a16342d08c7d18d21b3462c804902023202032c0450212318432d84f709da1cdc0cd86e1078207a401d8c590012311c07087f918f218d403284c9096e1f9c218406595b2274c03a8a38808b196c3e58585078207a401d8009007e05b413681fb04e60bec18482a710161d3c07087f90f1e352469f8c9b1aa233041dc80bb00ca01142a38d430c6a0f0c4c2478f836232b46628d9301760194022878f074e0f0c2a38d748f1f13dc276878f08611d3e3a787ac90170f3c37585ce8f971f2c1e7871d100320040d2819919cd2006680818f19dd1f2e39187c59a9206a4677472383621c8a3d6cd49033a34023c7c303061206c40cc8d0f047716c440c805b04760e923a8cd75075a358a3a7c1b10332343a39bc1a70362315a391cc71034a33da38ec6590b4a073a35ec58503da05ba31bc6590af2182a1eac6590af2410a1e0c1e92121009e0138d8907820f541e78d8e87ab31d40d88d4c87830f0469983d518e90f0663a8d4d0782344c0138d89036206946c78cf90cba1c022a2c57f0cba172a1e2c5870789029618682fb0212043c04b809b007607c2013c0a5004e13b427b84330851029663a8027014a33e421984f709da06840c78d331a26016c237c7f90859009e0528cf9004e32c4087810b0c6e34cc06d846f00b202dc10a85451a2511be0138cb10c6e34cc06d80a519f210cc35e8c7500ae11ba35ec4f709da043c08580b70432109a31bc0a5004e32c4219830d05f608b40f880d90c3313dc08484e5021e026c04a803d08090e660508428814b31d40528d13004e32c4219861903ce065469940a5886613dc27680a500ae0e6230cc03b09ee0424272810f013a409420240a5804e32c401d8159086613dc08684ed021e00941b88429004e32c4087803b0866139427b810d1f82101406c8ff2804f10cc03780a519921864689805706f6009a30cc3c118e91756260839286f7085402b87f906f515160c78c7488df063c68940a598ea028421984f700de13b423780a500060e6602d8428814b028421984f709da10b42378029017e01940378399042e01140928d7919c60da4052446f9a260f060cc8d4c873310cc27b84e508160e9c1d883bb076e35e46c78d670afa0f047428009004e208c32984ab12010e16756837c86f713dc2768125084d08062dd8f991041055e0c8800082ab27440a8c9af0e2e275a092c05b207d044e0898125017602fc6364125988e030c6544113989632140648cc28207042402ec10b029d00c600180311896015c62c8c8918b900c662e8003006231a402d8cda806331740198391014213dc276842900ba3174018820118f207ec836811318e216ac1c88c4701ee040c6328ccd024a1c7463a85d70c51044e001800900320c3417d8fcb06f607d2081cc5d0006002418682fb08de07d4812803399e2315a018c00301ee311c02e8c53020605ec0898043006600c2092cc650c9a194463a8c71199a1c72019cc5306d20194021830d060642bc22c8455014e1cf409280330e3e03ac6274033806600d462b8cf518c904961c8854502a2186462b8cf50e0204566668c7080630da4032810b189e03ac01880a70e7a1d4438f87b30a8a20cc41e80ff0731044e1c885d482070e4405084f709da10a4219800318a60da46238065188a03dc021853d189e03ac018872302060424085815502ae21644538875022604542948537024a0ab43f4405d8722028402e800286f7175c18183090af23e8c4e286b90591073e2bc85ca81ef03dc0e780bd0182311a0e7c0f70006073c6238c8500ae065464641cf81ee031c62580f7018e032c40f8c6c81ef324c07b8cbd0176317207bcc5d0192207c69540ef8c6e23fa03ec371084d011e35e82c8805b188c111400381ee000c636878f008e13dc27684270852065433b8d0a8007009c02387ad01ee1e3c077857909ee0c3408682fb09da043c00183df00fa234401684270852192c40581ef1f82334c33b81cf07ce065468241cf994a4064646402d821a043c0168fc1100101f600183df008e1eb407b878f01de009c27b830d021a0bec276810f188e0f9c6328fc103de0dea001c027008e1eb407b878f01de13dc08684e5021e1d3c6238c690196073c62b8fc1080e31943e2880b039a19241d4803508923fb43e580030e6e01f20e7c74f0f1e03dc27b84ed084e0bec186816103de311c02381cf004e1eb407b878f01de15e4086810f0c96167c4058fdf06de172c1c288fb00491d3e01380470f5a03dc3c780ef0af20c3408682fb021e1d3c1d383b1076e) (ReplayFast.packedGroup 6 0x20140a74d8f83ae35e60b082a89a7b02d40c342b18dee3f4437b8c9b00a20ac43858d79049e34f26bcc109066609e41a9876d188a0a8c49f894318721bcc37a858918f134f612d8be11716018416a8dfa8563093c02880b90e1634f41998279127e250c61c8d0b0562053a69ec31d146e2e2c16a8d3d0682165269ec25b0f961c8c0378c030bfe40da416c859029d06de416875d0e45014637b8fd1063a06dc13c805119ce1c2c58e8ad718720d0c0de8d3d0eaa1dcc3cf8c69066a35e46014d3d963a3dfc3be87f114f60d544028175040e02847df4051836e09e437b83331a7a31143d682a30b120564127870b1936250c58e8be1180630e40308437056229ec05180510fe134f658e8333036e09e418e86f7047a1c2c64d893f12862f8451b8c391a160ac453d80a30fe21d8c3b387490e8e1f2c391806f18060a8c15385ff02ce1a6c3598061081210cc06a47f19a7e1c7625b8c268563042c1aa82c918da08a637a81c5062506de18e86f70dde334c0db8ce70e16326c58e8b8b15ae30e40de82b1066a04bc53d80a305721d043b98c691806147c090806f01a608a40eb84330bba0584154869b0fe10ae60838f7f0efa0ae415642b195ae06f418e86ef0f3e28dc3aa87490eba041469e877d0f360bcc38e85e706be02840518c03056229ec22983d7041214cc309842c9a6714bc0c3479f95ae31f451b41b799a60c7437b833319362c745c58be1047a06dc51b87ad180610dc0978a7b01460b54030835f0f3e03520dbcb1d1716334c18e81b71a66028c53d4d33963a08f45c58cd3063a0b540bb81b706be02843cd87490a661f2c39180bf1806114c3538de31e1506de11e82d502ee01841af87990f361e743be87490e8e1dc4107872301aa06dc3098c03086616d4699471d863a1bbc3aa87490eba1df43cd871c8f5b024c3d64d8b93c2028c4fa4d5f80de357a6c4c27d0d1a0a9a6c2c33306260a8c0b38ff09afb05a434c82a89af30a8c28f816121260482395c72b0ecd35d65248c7d13c134be5468c7d13e902c66978a9c815b02c40564d6b9f0204a2685c6991a1506e603085b90371359e05c814e9ac70d2c0954d5f866a1eb2211c0b30845356e086827b1f0d35465df870709922f026a6ce8f21363be26a4c20702ea0b126a1c161054534fe051834b196934f603a8c7d1a7708a469bc7790eb534ce2ff865e9a5f31f45014d2b94061c8c5bb4d2793ea1c8c5824d2382ce3fd268fcf230df23c9a68bc6a3054d32e628b8cb89a270cd462281210546023c8524d0f8bb6159a685c333054d34160378228815b02b40124cf9847a095458b4cf782ee0b5477c49358e1e24d249bc27d0cf124d649a89370acd33ce1ed85da8573081c15c812699e30c4c0dd81dc8f3f1cb43cf4cef8446336c113461989ca13dc30c840a99d30d141a08a5499cf08f41248a8c99c700ec7e54cd38686334a66dc0570f5d335e2e2866699a70d045744ccd84fa0c4a664ca270e462fb2662cb19014629da638c54f0a961b1a155cc710555330e28d812080fb0dcc03e415782ae3c5a660cf8106bd32f601e838e8ceb19d42b34cb987061012634c5e718d132d6295812a99630d140954cad889e3f52652c339012607d2650c1c50bb5326e61d8bc50992324e3858c38991b00ec80f4c8981fe14ac0944c858e46300a63ec50f216931e62b38c6d18eb05f41634c71860e07da636c6b90d76159a634c07903b9319630d861f0acd318633d869b0df6141c60c4c5d88ae199a62cc52f0859315e0e081f08c3b1874310856680d3043c0344c538696373a221c44320952a2e1d48fec903f0d3c40f47358e6a2a2a0efc58703bd313e0259048988f147485c4c45866a0a9a5a0c3b12079229e19285f6900314b445347f3866e20023e5c3290fe5039628987ca80cb039403242a1806e0a8256cc32720fd2b062bf8170859b014c16648598a66216255bc03f2049269e29090aa8fcf016c3f34985807e3a724bfd08503ad17de28685f6920314342ca85f691f70cdc35082a691a31ae435d85ec914f0f5c228842c911b0c64124835e83bf0e1c28f81de90eb142485a47238a1a1c8a42cc357016a04b2252c5ad094a0e9224ec49d025120f6095805180a20352419c24d0fc1207e12f8f9306c920161aa82c490031a5c37e47f38a1e046a3e5c3d708a2102a3e2c50d00ee0fce06987410e863dfc3df83f302551eb628f81208f571814381478f9efe1fa429b474f8bfe1cde22986b68e4701dc08d471d868208c40de835f05e60ac4103440187f2100427c44718a2e0f5c238446f8b4211ba35ec6bd0e3a06bc0ce8e868e3b3a4c0ca8e8c8d7b36f46df81971b890116086810f008917be25186c48a8f16043f944f3873a2f82276c44f0d4d0dee2ff809683fb00647f7404582b200ec01240338cde159a018c56f06f900a60138045006600a40188c5d18e207ec3d54033805200cc0d881af1a3d00ce69d8d2e805313dc17d84ed09ca15e401981fb000600c40fe85a106f6016c02b80290bae192c7d181cf0dca1bfc303844f085100a601981fb006200a469b81ab1aa100a601981fb0062000c1bd805b0a8e07f427980288a8f223469344f38b4215e41d3846f8dd21732014c597006607ec018846f0052000c02180f71fc511be4028c9283fb00cc0fd803103fa16941bdc37b1b16)) (q (ReplayFast.packedGroup 6 0xcfc61d8b8b1ba229ec7e98b1d0c2605dc0518239041e1e0c3b487f09ba300cc1a68351171636146e88a7b163a05dc05182391d0d37460198351069a2e2c6c2833f014229ec58e817704723c0c09f8c35146e18e43178efd0f8a300c2278be100c205a26c2c36100673f7c0198bc499f70ccc3d6447784b63f421bdc3ab1c4500ce01982571d2105fe70b8dd1057637b20b4c23902ee37aa070c82f0df501a61bd81ee806703847ef909108ee2bcc47188e7066602e411c8cfb04f2361452d814f014604246228229054605a4034817f00660b22034c1850b4a412c0348e929b0b3fbc6a8c2791a1706142d782c899f72bcc11c81832136169474980a31f7e296a23bcfdf2122407c7ef909115e603840bb82391df20b645e0847714b6406475744779fbe4244579817701c208e477c82d91782238c4738cfb08ee005400480ac99f73c1c15b8eae88ef03847ef909115e608e467d8cfd11c6239c1998d51062608a46c28d0b08ee159c7e882a30b42169c0f286609aa33f7c579823911c6239c61d827d21261b942d08f050df23c042fc85791aa2172a849cef91dfe06c46f5509181c23a4619983649c7b36fc71e80c91d2142168258c63035a31ca83fc4dd09c210c2749cdbf1d263a3a825cc5f1a4206c4698504995d20b6479486b1102a2c42823c6b11e51410e6df8dab017e380281fc4f50861409e6df8d4d1d2706c47494fed9bd63a1c05d8e5a9b8b3714690406980d202da6e2ccfd0332317a6ddce871b7e06647474cc58146331452a8cd182ee0b6477c4c4b873614bc21340e198763fc4132903f02b6409c13c8e7d059216bc0c2801900ae03822e4cdbb1b82069c6e240e184f20ccc0708c4b0b9205a42bd82a49897038413c833318961b941148029163a29ec37c80a319a1038613c833301c208a47e98c4b84f23fb2070cb1d14f6028c0708c4a9cff3f4c25b8e7ea07f3f8c813d0271fe2099481ecfd3187540d61ba84f8a04f39f47f88265096e409a817c7cb1ef2033a813c22d1cff2c745c5834702ee30d473f902580c2321273fcc2714f634fc29580a30ece20f43c08639041d39f609a8ff09b7336e473e81b11cfd326e0308c9b172d407e7f18b70a03303fc25b8bb69fe33f7c5e240ad8a6602b409641b78a1e0ca42ee85ff0df606dc5d14fef80ae3efa7f6cd0b18d93f9e0b382a29fc709e416245778142110e3118226807315dc01c84429fbf0d6c0284fad84b607041ab8fac9f8341b47e04fcd8126147c35b4fc19bc6426c2154cf984f2342c3b686f319f120ae4158b889f6f1c8c85a8abe9f5b188c7db4f81866e3a72756c275054535e62fe87f299f309e43b683530dea31e2028c0511f021a5c67c89a70d2e2b5c51b807504920cdc3f986ff0bba3ab46a1c75b0ef235e40ed4cf99f020cdc028869719f21484154812103da1c1267cc0511f0228dc34b8b4b18060c6c391875b0f8601dc3d087f3183217742fe8c35087a0fc41bc8c8589922f82211c69707e70cdc15341278d2e269a02ec5ff03e50146093827900ba0cd415180511876148409081fb20f9049e02e805107e6049c78b43a38c4e009421183a289e710f45fa4127866a30ec29089a71d3a41f4090812f0d221a7c2ee85fd00de33a449f8943171630e453d8ad71806187486082d70632092444687990f361e747bf87750e8e07740ed81270376058405084f3044e30c617f82a289e7196c21584f314ef10dc1724127824e034c07f8437184e12d45f044d7824e04ac07f8525184e0e6c21343f380ba0cd466984d719f232142908121025e01bc3d0907d0bba350c5c38c31163229dc6628c1507e62ffc3d68ad3063206f47e0908087e710f428283f29a87135c6a14c85990a135e669805d00a204bc7d68ce71716135c61c4fc185721dca26bcb1d15ae29ec16b84d69f5b30ec7d1c5fd20f9135e18c81bd111a1e6415ccf7f01460ae426b812a990b01446424f999f1a1c827c9c2d718713e462ca87229d5b147428c8eac80bb017478bcc391a871c5461a4c85986e1c54619405d80a23c5c05c8c8504f2350c02e8c3b187228dc56b83371d3a01d4124809b029e042c402821305c2398a7c3c061019d3c5e3788c3a9a87321413c824f1e2e3e0419b88fb1d3a28dc58e8ad706363ab403a81bd0eb61de46a181d69e2f321413c80b906663e0437885fd0dfa1a4434f8f169f03014461d405d817201743b64f17829e042c402835506260b242d781c503fa0612642cb8b00a20d046428c3b066e3a7461c8a3715ae300c16b831b04922402642c341066630e451b8c8505ae0c6c3a4879b1de7093c1af4ecf86be223418d89ea9d5b0c6c664872310ea2afa74ec5fb0e05373e18d8722990b30ec51b85fd0e060c6c642482b82ee2c6a28dcafd0146297a028c0510dee3f42158c39b085501466e7833505621bdc64d805104f23114151867b0b122f8456b851b209a048228dc51f0a36300c3e1882b15b1014602882b11b9e1bdc64d812f19d2188c74e8be098c3076c6308d789d3b2b5c1248b8b128624fc19a831d05aa01841af879b0f3a1efc3a3851b024201bc06b8433086e023c601451b8a3e146c6018c190bce01e4689c43706f20fc2047c3350a3e04840478d1305fe0c1c13d8423045710ac40c822a9b9f014405c882c9b3b188c22986669a7b14cc3118d3c9b27) (ReplayFast.packedGroup 6 0x1ae019824d05720cdc03587a10dfa1bfc2ee851d19922b5a126c033151a361458b824d00ea0ae419b806b0f421bf458685dd1a8621d26c2c2b9066e01ac3d086fd1d3a177458e8d8519930c9403a8233037a33247c3cd3703b90ae651b8fdf05713c0e22990329dff01d4740c1bd03ad38ee35b84051b1f00f403342b980d600cc15c8bc315e62aa41938c7d00ea08cc0de875b0ef2363a15ccb1d065601ac01981351c760a9c209827915ae0c940de8c3b05721e7a71dc32b045a3c0a634cf17178901ae0358ff095b309ac3324a5f864e2b648038c68830f14cc0c3406b826a01aa106c347171501ae106806a90f71774381420d9b0a2c7434f86910d420cac209887b14f628dc05181bd04660c9403a8c351832142443a87e10eaa1d6c3be8779041a18c40ee487b9d3a38ec51b8e9d082606f411986f1064a01d466487550eb61df43a3877903ba075c2ee8fa709ba13842728f951dfe21ec5338a7714be3a040508c6508ae10b277fc0a31d03081c0c780ce9c7728dc1a68413037a08cc1928cc905731d5453d82b9171533261928875199136fe1b08e629b1734dc0eb4d8580662b5a687c0a3215608cc5244c31834e3bfa070c75f01c101ae05c803300d609b41958c3106c901ae09a806a94ab01d4817406b94aa0cac7ec806a8b9336fc74781a51d05104e1a58a7a80d7295419582a304fa057c01985c901422c745c59091068e05dc84d80b918623a0471d8365082602dc00f806b1a1e10948664d0f971602846c58d0f1f0e05dc0508fd7219e2f840308da91b7235d42e685a31b093f5e0508433082e034c6c28d74882705dc0af83471b16028400c8059219a42941eb83db0826433c351860f09823e1c51b8c031fae2b5a867c5810af6197a866c6130caa193c3298c65041e36e42c3877f00c20f442048749142a2f443b48bdea14b362c6878f871b0a29ea7c3cbdf1d5a3e1a6c2cd85084e10cc74680d29b0b0d1c292812b1b0a1d8a687c30702be115c2608d0f2016160432f4ead95aa01d451a4e8d946e01d456b4d0f8cb2194c2bd85bf1a1d38ee52a85c9163a2e2c84d81770dd613246dc806117c136e66f68ddb034e37d26baca4900ea27822e4ca55065635d458e8b8b1b7a060c2d2854b0b9236e403082a304fa38ec35184c117c138ee25b84c917b603fc52f4dbd82ee38ec6de4e81826a29541958fd91d013a26229842d0c3e159c2f6858708093a061958a551aea02e4019806f21222c745c58d8b019e3a240058009016e3a02744c06f0066424458e8b8b1b16033c05c8067012a004c740c1811c7705dc74481a51d01362e61d87431b0b1d243cf4d759b1604140198b1d1716028c1a38a7914921bbc6ba8329037a1d5475682ac986329541958c3094ab04d452a4d0b96362a3486585e71609295652a8589006605bc00580090076429414f8d0b1fc5295605c8589006605bc0058009016e00ec55b81610cf6060405c8a5504da424471d8d850bba432a71dd0ab171605dc7448e3b0cba3a32865cb1b13ea2a3469790c980ea431e3ad877903b542e60648dc09d1b05dc74681b11b7942ae6c580a314f235d452483291d171d6c03a81bd0ef2075a71dce3b1d1603246de50a581720d341a88181016e0d8452ad0911fda29544fa8a8d00ea398c0cc8daa94ab42447f6817714aa028c6dd4d8596362a34697875f105e2b646c28b04a12308e41228a8ca0d716bc37650658d621276236852b09393fde7fb80091fe92efe1278253177d3c167828ed120d6380a82ec0a101a53c16782819d03523afa824c4571c2d409e2998f8c806700cc02880331789407e183829f03e14066264846a9fdf02ec6fd4f3b849e08e45794f2581463532788c34f06c93c1e82e83649e0b37740c88dea80670ccc0198e43869e1f1612b83648e8330e416c8b8a8d7f16ac3144033826a00ca28dc3330d3e180c37e403394f600cc19987ab1c86146c132822d06c204fc58e834b014624fc5c58943186a300c51b8279087a01dc3e280d30bba1d0437e909d1efe139469f8229184e42fc35f82c89c8729ec157851b1e0e060c84d81810b4a004c004803306661eac13280b9027e3c1451b8097163a30d46018c3900ee028c2db8e429e0f146c58e8265186a00cc19987ab180610f40bb80a3069208b409f8f05146e30e43e282d90c5e3c44785841b1d113c1634b87f303d20aa228dc51b14f5381e0c1906d0b4a381c79281b11e75146e28d833306ca0d345c5451b855e146c01981751bc6060c83690a3213616946688eaf204e028c8248b190d2e1bb2668c5fd0cc1146e019851b1d5e3c1458e8cd118713c1601983330d2e3c0e83283649d5f08e41298b168a3704fc19980b90bfa1c0c1b2830103e207d40b38ff5163a0abc0bb851a8ed30ca439140338ed23f7c019834f17893a4e0d581af032a3c32748c06106f2382c6f7c1931bdd1da67ef876917893a1e1948f849c2f0e742154d8588a610223b4c033069a1da40ba8d8506a2060c84d85a514f62c740518239204d1da6019834d0ed22e2a6e8c5ff0fe3114c33247698ed200cc1a88d851ba21fc41a6851b16391e0e2fc8cf30acd146e11c8e87198a3be40b4806103621e0c28d4dd182ee2c723f8c0331b0a1da41a680a1163a05dc11c8d4d05b230e40b4806103622f843c1c5c51dfd1da60198351069a)))) (q (q (q (ReplayFast.packedGroup 6 0xc8c0b1824500ea1d6c3ac80e10ef21e1c2f1897f170a23ec415c25f1e211e26013817f20a2006c33d8789219e23ec4158b6315aa2f0c13b8163063e0d041af8f8f052d20ae01388fb0cf62bf451b832316bd1e2633d834f06ca08b412f882b04ee0b446498ad51d5a30cc0b1831f052e1e243a3877903b6190431e800105ca3b841e78bde992719ec1a7836504be28dc5dfc82b06460b445afc27715ae058c5df8c7c9057009c5b189ff16be2a5c03a85e301c1006e0bf867b004e02e4848801b04d623ec3528ef9105611dc0588b710e92334c3cd8ece88ef009c0bb8ae104ee300200dc47706c2172409a801a8e63058c745401b82fe009c5c586a515fa30ec13b867b004e30040bb8d031a02006c3988313037633fc20982f386461bbc13b82f30eba1e7a00dc1770172006c006801502d6025405b8e5d1b7a028c6ba4c0186462a346978163177f42543ac45c9836e2e2a23bc17f2122009c1b286a5171606dc77c817715c22a344fa816300ea3b243568dbe836f009c1688b6482ff02e40bf814f198a070401388fb036e2d8c51a8b8917860c84127834106be1e6c3a48723180211dc35585ff1fa106de01388fb038206dc23b83570382042c3558d210b02324c18986730b9106de33d8027045a2efc12786ab036e2832662c02702fe1a9433d8c6099371f2c037840898c33cec61d802711f62c741068b8b004e2d9419186ef04ee05dc67f8bc506be1e643cd8a37055a1d243c288250a1e06ec3e582970df601bc83746a58306155c2a586a491f723ec59682db16e123ee16882d5166d05fe721813502fd0a667ce829882ff05fc1b2826511f52bf60138b648d4b172435248fb845a39fc61d417f8cf6009c180835106c205fc75786ab0bba30ec5c588fb03de01bc51b80e18a1e0ca407087ca91f702e40fd903b001600240c080b71fda13bc0bb82d115c11aae0fa81f1007640ea2e4c4c30d5505fe013817f0bfe07d40f88091207505fe01380b902fe2c7411c85c9001600240c080b7198a36ea2e4c239017240ec0f78ff5012e004c0c08cc50b9105fe05c802702fe07bc0fa903b0016002401f8181016e2bf47f684ef1c7a195c0cd81991c0505fe373817f001200f401d818111f62bf626184c904722c1457e8e91161905fe05c8027012e40ec009818102fe23ee3758f0482ff0604013903b11f61bac11c881115d206840bf48fb804e40ec0c086eb11f52ff600e800f012d23ee0cf881091cf00ec1514741971630e43588c268d4339ac70780bb1d29183618c81d889df398c7f78e8e845710c41cd846a80d70c640ee4027804e3fc2019c01f00220252013c13f09de01ac1a78027066e1bc40198ad1045609e447d86a115ae28dc7468c19064a21d43ad87790c1a17740148cf08c1b00cc2778ad1004e0cdc3818a3715ae306443a875b0ef23a3461a860d1806179473781a503b51a8613c8e8889af0cdc35085190e0908ae473803309de04fc09a8027066e01ac3d0822b0e82147438186010be21bfc3488a7b15ae24fc4a18b8b183228dc1a4856700c221d45f0875507ae18942278f7f09ae20360508e168e8301ac1a78027066e0d9401980b901363fe456b8c351872300c3a085b70bca39b47378bfd0af220325fec60b0c6e161473681a91ca108ae01387a1006613bc568813f00d60d3c19b8ad7127e250c60c8a371d1a183443a83250a3a1c0c2f8875b0dfe177485f87470ef2189c06b80cf03ba10cc05081bb0455239e277813f204a00cc01383370d2e1bfc28e87a115a2183656b8c351832300c51b88751ef23182277c06b069e009c19b825f06c90f6622b85bf073a0f42047c517081a13bc2494027987639f4013405198fe1be463b402780d6023c1a982790172009c0a78c4500a2042419a88e711c6408463c8c92804f01ac833825f1fa6023c1958279004e0a9c346869900d60d4c13c860d20420f6403581c90ac2157c01485dd0c4a176a306c353127e250c63c4027a0ce01ac12f808f065600cc3068ad71936009c2f185e717f9326e1a98279204224fc4a18c79054d318621e807901ad1d7e1a0835e811f1d7c0288c9b011d1f1e2bf857b0551023e3af902f0ebe3f4403590670ebe08b405c882d00d6188c028803315522f0c47188e709862eb4630808f17461f1c2648b9698c3114c22b8ba30f8e2e5a3afc75f00d6419c12f903c8ebf30ec035906704be04fc116875e905f2adc204475f80662b5c746879f186a0c9c3ad875f0bc61de44178c60a19f093c866c2451551425e84b82248d8f15742aa86c6a157091456950a5848a2b52835c5bd20d5419e8338ff0838f071c03642bd8f1a0af283cc5850c1131e613c86990d1a31e2810c6f52041189631286270acd419e035904d86563c42666c6f31999410e01d82a895a309141298ad0a0670cdc83c4ff99ff227ac03b8abea05f324c61d4e3da08638f405d80c31cc93fe603a8ff8a00f11d427c4d498efa35227efc2a71b0a3f6c35143db885a10ac1ed90669faf242c48780249d13361482682a29b0b0a8c2c482a68f8f01e42f3843706f21f1c06b406b80d63fc26a1c3db0c1d324e6498bc489b31efc36983ef09b211fa673c3d708a610b430d8e88849b339c1268af280d704fc0354cc980f2179c0ed4b178b8a118432f42b98b8a197a035c06b146d093611e82331551) (ReplayFast.packedGroup 6 0x14740ed878d12fd342e5b28ad702c63404764463998da18e25abc67f16ad3406828908d0df9243e19886f10e06427437e809b09ca4144349868b1f2a395c31785e51cb2243c312463982fa0b2a032c6f1004e02e403a8d010bba42340148e511f2a026c032803311521e2400085570c7218947724d018e061bf404d90511ca133fe198900099e309dc14c4cd386620d92662c3310c6533060378120994b0c5c18c8a968f5b0ce43d64c9386922e2a392c1bd063e1c92644c5ff1949316619186fa845714bc1158c58851b1dd4392828d03b1236619d88d898c30b3c6604c4786760c4a619c5870d51305e2c2860685330c8414c874e9827007400b80b698031a0c60b420b8c26082a047c3210e9e3e740474bbf8bfa1aac37e4b8984ae3eea5c2c277052d2d1626e8b4496fb177433d86fa963719a420d86608f570cec3d54b198eae1d3a319c5190c650a660798298961b17ec23b4afd8bf611e2568c341171529561b783730066311a454c51d115127d62958c268f1b19ec3c648ab8bba4272454c6010d2611e23c4c51d0e061bfc2f88601202d1a960518075037a1a943a1878901a618e461a47f18b46159a3cfc51d0bf61cda3c8c51d0bf60f5c71d46958d2a11e23c4c1bd0f12413a245c48b08f11e362ee84788f1301d43a486a509a242d2144c28f05121e440eb4443863e110a398c343178917de8408d370bed1a9619281050e921dd4392811705170a2c0eb45c9843209ba28bc3411119110e3aa875b055a1de4143c2ef050e075a19fc17b044109c613f8312841b07c40bfc03b1581006e00d8c3a81c30bac0eb401b841a05fc00d8257146e08b456b8c7d0eb21e1c3ad877900ea0ca401380e11fa5006e106801b069a0d9418a832d146e2b447e9802715ae01d463e875b0eb21de43c380e196ca058c07081d70bc61be4177829b01e6130c609420d9876006c1a6817f04be0d94196820d004e2bf4138824515ad08361068a36841f2d9416f8c38841b097c1a6836505f20cb457e82df041a2b4c855816301c217742f3847717fd0836194850f041a01840d581a50362083c63e87cb1f6e2ad406484610b8a3cd2107c0610a1e1d6c3bc844301422b5c7468be10fc2076c2e284330bba19a2106c57715ae091452a417f826a30ec0bf8a368417083c175820a82ff05fc57e8b1d1fa612dc19f87551efe29ec69f8c26840715fc0f9417f804e05fc116826504062d8c58d8a3515aa0c840b1820d0ee61dec7bf875d216a133409a8a791a1e358a101c17f04ca080c51b42f38bba1022101c22d15fa0ca458e8ad70e6231f20bfc01b069a009c101909102fe2d8c58d8a3515aa0c840b181bd041a1dcc09a836514f2343c17b834b1a9105fe09a820302fe4244013827115f905fe101801b069a0d9417b909115fa0b7c179817f16310bce848841315ae1e7c53d81bd0eaa028c6a4420d82c63bfa0bfcafd115222ac546817f02c6177468584530cca19a4164861b0b8231b2101c01b069a3eba00dc0b90406006c416408f81e6428200dc01b004e0cb41b182f300360d8c1968027011e27fc50189eb05a209140b18ec920a2423468f408f80360d8c196820315fa083454e824502c6023c07085dd0bce2ddc23bc6230fe1083600d836315fa0834168832d004e09c656b8e8d04e1083600d8245065a2b5a101ca3700360c541018afd163a0834817802711f63cec5e2835f0f361d2419fc74f09863062101c01b004e0cb41b1820305e72d8c5c482d10a2d080e00d832d21220d8c013820313fe27d450189eb068e0b440de8d1d05e5080e00d832d0b9204141b18afd1716424419f878d068e080a19fd091004e0cfc23b86a51df11d3e190850901e6046228bcb63214a2b54756827182c606de73186ad1d9102c61a48c88803702c405c814f10b2006a058cc3b00360d3c1b28257045a20ac04780b115f9038603a90c718f902c656b8163146e2b5c5df807518fa1be4863408f804e2cb45018b85153a02c42f181632191006e61d802701c223ec79d80b90036023c5968a0316e20c8c669835f0f361d240588d2b1f0a1f2c079806f16fa145c0db874f04e106de68f870f0bfe2e12047c02701c223ec79d80b90036023c1358f270df206dc0bfc02702fe2b82047c02701c223ec79d80b900361e24138808f02ee02e40708271004e23ec00d8afd161a30cc6304b0d830641ac817408f8dde3cec0138ae113ea2bcc13b8323020a334c1af87990f360ab43a481bb1a4e3e143e585ff01e601bc0fb8b0d011e2d7e01f902a8f1323ec58e81b782ee3be485181830b4a1bb481740e19876009c0709091036e2cb454e8ae90162280c1918730836f038400d81b70b922bf419f878d0d021a1461c80b904da1e240bb834719fe0bcc0de84c3158d1e3684886f902fd0cfe57e82771aaa30041a382f3037a2b5a0dbd09106ca0cfc0db8afd1e4e347437c817f040705dc1798d4d1df2080c703417f951a058c86540e19716006c07081b715fa1a14340817f16be099464942bf81fe14ac15f878d0251324e58e81771fa630cc85181830b4a1bb2619c6f91e1e07a476082931d3d2d7e1b28351163a29ec0bb8f248f1341ac0c1417f84722c342618b1881c3006c0db8b1d047205dc7938f1304ca428c0c185a50dda3f4a00dc01b02fe19ec0138789165a2a745c480b11406)) (q (ReplayFast.packedGroup 6 0x1b8436a8d58a1a31bd4379815906de162c2b350cf9aee35941d68c72889b15bc2b68d6e870b0f942b98385089905b62bf81e902d90c0e18483030589432e32c86b6a193079c55b50c783ce338a7f4c59d1fd142ae121835ea14b0bd417b87e705892c6658c835ea14306346f949bd9be60634707483d8696028c294883c936b42844da843513794286220843b17a53b1e7638de71c2606346fb4ec7a14206940cc8ec6a1433b8c0c78f0ea12b06ac0d28ed2936310fc22289b09e0f0cb4783509381ce038c20450919f4214da843c3310df93a1e743902302513fc634b8ff0a10b17ec34a508186623a72837c50312d517c62f89044a0cf14d42e1505f8642046202bc0571f8d3cbe79783b907663caa77ac1830302152c77a4cd182d605b4004854b0f5d2abe1328cd092ff0c6c55742bf86760afa0e3c0af038d0c3618680290bba0bec0fa4101863e25fa02ac055020124061928900a0ab0d245764ec586e2056c762504f8b5a15c2825c3250235410e13c82a7207b0bd4164503b886a2e72557c325155d3cd626484b707493bf6700818f1df93c262be8f349bdf37bc78481951c1537be0d58dee9df737f477d81991e3540d6294852714e940ae2758428a04b123c153501f8a5225ba80bc7e70855358e0518d628ed32b7c3b489f0817b38f406080bd018a36ba216c4eb09ea10b26d1c0cd0196368a805c0130012025265ec5b10acd100e2018cbc9ffb382c1d58e0c9e670ee478d4f2f9e5e0eb47994ff99e860eb47a3403f807e0e223c1c567038a1e0a6f2ce031bfa0eac6ff44939bca124a7fac54b07493fc619b87049fdf08cc5584fed847a092454942a585fe0bd41524fdf831606846f94f1382b23c4a691c33303e2348c0fa4f859f0a412a7e9d0431fe9354602b8d509f9b13ac27a8426955f0ca45574fbb887611045094fb7812e059c82f88e689af17f426b4faf8a061f820f6c1ed05513e3e422843510853e1684281ab035e352a6bace591ae93cd601e86b29e4b0c6c08d4f1382ba07c2788c4ff09fa2e7a494c50109fa24a2786c5850c1d3bfe20f84089dd3270421a89b69dcb17740144ecf8b0e402a23ac4751dd13b162d885ec9aa3354484d4eaf89fe13f44dc4ead8eba229a74fccf5070e161c15446639b72198a749ce0103323bf2748c57b0afe0a92746c57d0d652ece28084fd176527b618d831913d93a2e5088ba900ee26ba155c50309fe13f450c403f807e0aaa73fcdad1bf6032c7074e7d8666407a737c32504862402736cdaf1c5a0fac70d4e67866e42fc3824d4989ba3522703ce071fbd39667498e59032e06b46f64e599d2637d40c98e109c7714742024e0784f6381a46fc54f11bd385e2fa85fb071d381e185827d2069379667a82a893b701dc4ed4dbf810e0092511c5530ac2183a1c0c54b070102de280850309fe288a005c00b001202da515c5010a0613f45154dbd8e92229a6dcc583070d32f62c18cbc93df0c6c18c831d13dd1d863b0812893bb01e403a89dc8887110c6df8dbd032206a46dc4dbf888606c40cd8db89b7b377c0ce8ec0888736f4221818d034a36e26decee11d8a06646f24dbb8cde161c35142ab866600f41554d75a1262a265448e03033637ea544c19d03323c824c1c3a50aae0dd24bac0571fc525c64b88975151209144c14971849e25c26aac5570a961a8a6a6c5ff08a63f326a4c4e1084d035603080d495f7110421d8afa9a5f0a9c3378d179b0a345a4b8c237048625c24bac239045e25d2695c74f1a4f408c0584d1f8ac6154435446958a321a5268ec07b0bca431c4534d0f868a29ea2fbc07b0bca17da685c22f037a0822675cab7211a3306356840898031394455802896af0e7c253490f8a320fdc37f462782fa189c11242998d060a623c6c01b028e274210dc21b18022d8a10dc68116ad084610d821083fb304c0fe85668e6311ac3f146a5a07605c42c286fc8d373be41448ec88ceb3e3433a84f88b6f0b6c16f8bc088873c340c78e1083fb07f400f80b685070a0c18942bf8c061a4c37e4289831e37ea13ace5b1b560674733426d86920afa107c5191f4d06de190850920a906d634d82a680cb041422182890239006e0138b65186a094c0db8a7b00362f1418b834505b60d7c3cd879d0e921d1c03281b50f56300c21e8723146e3c5c290833b1982409406b41b584a6009c5b282db062e0d7c3cd87850eea2b5c0b1878d134e41f433d85dd210d01967e8801b827e06dc53d8c3504a6009c5b28a370642006c19880650f56300c21e872300ee1d6c3a380d30146390c58e4065986a06dc013801b0662340451b826d036a083c03241b5836e28dc013801b06623404136834f16ca2b5c0b18e8d186a094c05c8633121e30642ee90c710e901960138b6515ae058c1988d011d1a28dc12980b900ca30e42db81b5013639420dac16306620c8428e87030dfe177433d81db0eee1dbc3c381b5052e05d413a82771ffa2e2a032c34f004e2d9456b8163066228dc12980651a1509b60138b6515ae058c53d8c3504a602e458e826d082633ac35241b7825e009c5b28135178a0b6c18b81b7186a094c51b8fd10f56300c39187490f360d7c3988859163906de097802716ca2b5c0b18c3504a602e47468135178a09cc16d81b68f1b28dc746802716ca2b5c18f8ecf12021e6c60187750f0a) (ReplayFast.packedGroup 6 0x67463144f18362066c62d85890de61bc4641844d8dce1a8c25690e0859b355c0d88c7e81bf11342c887b70ffe1b6c2dd4031806201446a586af072213ac182830b09e2338425382c91a4100c62a080310c56166c021856f0b1a037c2dd87fb1fc20b3466e458d8c56166c02880430db206c40d685bb0ff6201c7c282c70caa185463d454180a235940b6cd410362319a018c16d00a200c46ca85411a6212a48748c728a8301446b285411b22010c37a86f30de2190c2c68d110cee331c31a88ff17c6271437c85891b2d18d622c8c73018227522c6c0510a8b0654639454180861bd437881fb0b0a181c65783df006a15042a2837c8a83010c6a586d70a8233822a2c0430f463f841668ce0806305b42cd80430dea1bc436a80311ada15bc2a28d9f03f6161483c8607196e34e41ef80350c8e3ec41be45458ade1b542cd80430c7a16ec3fd8fe1059a3392018c6d50b36010c20d863b0f621edc7d287ff0062151432385bb0ad618d22a2c41b0c761edc3ff86d50b36010c15a85450b76067431e82c68063010c37a86f103f6161483c86070b1a0f7c3238c970062349231dc043085e012c0278c4c8c6b332c6b4804f0ade403a2c6c0430dea1bc42c28607089e2f922a2c0430dea1bc415a85451a4a32fc027842f0f621edc7d287ff0b7618f469a81fb0b0a181c64b83df006115160219079095232ec68a804f0c7a403a254c6f5042e1afa163cc7720f2317a15ac56f0ad643520b6c16d0c6a05b415a80df187d0ad602182b389922f920ffcd4f036231da0b6c0510086352c36b816d20f236443178be5099230fa0b6cd4b05fa0c1469883650c760d745e440df8d5e434a02ac30b054d01461e780510086015406f865d02da11ac378814b17ca2fa43878b9c81bf037c2d28dc50b4a06540d58d0281bf15fc02186f50de60564483856680ab037c02a40518afe0144413865720f2113c62f857f00860c3c18281b50e0231ec62d822303fe2c02028c05118ed015627583910afe06d481f405198ce15cc02a880b00a20f3c2e7405180a21ba4641405198fe319c021866d18a21b3463f82a108fa1ea440980510d1101562bf80430dea1bcc37881590cba015464185a10ace0acc76f86e50b9a12a435142b38de201441e7890280ab010c62f82fd060a318c1b286d706ba2e742e28bcc80870c1418583a7008635c42bf805519ea11bc66f858d0da206d42a285a515ca0acc63d882718ee1b3c63f86eb058e0ad463148278dea1bc432b860685670e9c02a8cf50b1a35c402186d10a8a15fc0da846f19be1bd437883ad1ada0acc6b788270c0e35a4367c62f0d9d209e31586570d9e35a2159c3a700aa33d42c68d710da2202c32e82b28d9f1bc436786f9188216f462146d18da20ec41d68d608da331bc1d48c668a8b0e9c02a8cf50b1a35c42bf900d02b21bcc37a856705fa0c1437885450da20d941598c5f18c601441ae88f28b1b0e9c02a8cf5008635c42bf86f50de61bc40ac8c6b1aba0edc6b9858d0b4a159c80686d112be360437c8d7a8b1b0e9c02a8cf5008631ac572840d83323512159c3ad1a4a06ac6a041b58b3e3bba0b6d02509ea138c83c90c7081901566b88043074e06d420f857f08de409429e90cf0dd61b3466f86f509ea1bcc17e84e3061605641538ac102fe0044413840d0ace1c040b6858d0b3e2b941598ae718a2315463f80eb00a9433e27584f1094e132a812c4f509c6101c0fd840495cf0eb40ca8d24836b35c42bf83a7036a173c2e6859f104e07ec67181e715ce0f2c3324ae79ae20e9c0da85cf104e338c0f3857f0b9a167c2d085a500860c141858ae519be0b1c25682b515cd209e27a84e3204a2adc2038657081906d66b884e309e206d45af8826836b0bf418581b4a04b0c3c27a82fd09c617fc205865d03e935c66b88043074e0bf418590cf21b62d7a6b8c043074e35c45af841f1ae20bf418590249ae335c463583ab18cd439e8758cf48da3195c2e540438da2010c3f8815921ce35942c58cbd21d343a468850f38fe205642c590f1997a43be68890ed832a34c2875c4f509c607ac864840aa1d306646a550e7808606c40ce8d4102b2162c65e8d02a1ab35a483c8d248da305640218c670b1632f462d87f10a9231ca021c159008632f487383b918b615260cd8c628947316c0a9c19718bd010e87383b507720e9c63780058b1216142b78367060a0c2c20b80050086016c62a8c5b18ee31fc6268593082a31ec2e9820502a6320c15dc2c521a9054e0a9866d057615243a98178800b152c1d28495082a105c2c485850ade0d9c63b8c7f189a31ec2518c5519060134368866d000a0adc63150e78fe2439c63947f182b215fc3f850e7874e08ee6a58305061608ec872c1991a21435637990d4997b1bd43798371197900c601a8030a1c7014c21750e18de616bc36050df87560a823f8c6f50de60dc43f850dd8076079c364c0db0d9141e632d9078a1b7409420f50d987d60df283cc6f50de207a483c50d7882a31ea86ac5ad09461b2a6b8c3b307723572690c2b7092e2e0a573c30f060a088c18582c51a42340c66e8d451aa60aec24b8ae6856b0ad41ca42b385fa0c141b2830b058a0acc6a24cdf9906360c1d68d7095cb316c68483ad1a0d0ace1878305044634a46848cdf1afe0acc0ff835d15c92b9e0ff8ae6a1a7))) (q (q (ReplayFast.packedGroup 6 0x409401b81b106fe353a01bc03700621fc402881591a6234d40ce8585197a33f201bc0310fe20dc40288005086640943798159035e06546c88d1102da00dc2d885f8806300c40a98d77061e01420a9c0510062357401780050866409402181590afe054c6bd857307ca0df43d388030476073415082151afd0a8631885e8847700c4028857f0dea1bcc0ac8fcb0022159c2d2840d1a11085637a86f30b3e247c2b3415380621fc46ae857f000a10cc81280430dea1bcc0ac81fb02da329c1f3891f0ace16fc5ea405180a200c40a94051806231ac0028433204a05640288c7318ee16141bf8cbd0945065e0cb8c5a836b1fe410a842c80a301441b8800500861bd4379815918e631ec63385a90ace162463f81b504763bdc3fe8fa50542314211dcc730b26316c02d87f91f0906d636f8c6280a300140218c7318ce014462f81b5189220843d387cd047631342a48c5b042a049211dc631072d06d600286130866409486e842c80a308b47c24005806200140288c7302a71fc46354051800a054c01880511aee15fc15a8031008605646a286f50de60f3c23781b51b0635fc36b862f120e2f9c5f285bd0acd014600281530fe20f0c11d4005800a054c028803121ae31aa028c05100620c3a028c00502a610540d88d52800b16d47c281530732163c15a862d000a10bc7d281b1056a15ac02182fd0616350402882cd193d10be2c7862d0ba620240ce81b1085e340a002c2b50ad6010c63180050ffa16ec36f86d909e231fa002cc67056a15ac0218fa500a231240028c8c885f1ad40924399806231ac187c1b11a890b360f38e890d5900161e18004858f16d47c242b580620ad46bd8c6b058e35dc83c81af1a510b1e83c8d290b0a209c32b8c6b032a34242278700856b05643f882b51b22161483c8cbd1a62151468842b5856a41e40ff42b5861e0c1415a82cd19fa067416342cd832e15a215acfb50249054e0188d730fe20ad201bc6f50de23c32018c031006e054c15acd870403351c0d88c6e82a700c41c88fcd006e00c42bf83910dea1bcc17e830502b2167c2b381530ca634b46a3836506ba23e20a9c6f50b3e13d42758629085219dc10c80df9a1a34b40c98d46806f00dc018902507221bd427a86f309d6056422680df0afe167c2b38153056a18a4214867704320b341008d34859b0f943208912856b0ad41f2891e856b194c69a842f0cee080668a819518ed054e37a86f10c96181a06fc03702a60f941f380df1b2207ec65740df8402113401b815307ca0f9c15a862b00624094021837f1b2232cc64690dd0b12332c6d080df05990ad60189025072213d4275816d1b2232cc224857482a7113401b8031204a0e44021815302da0ad46c884a91a6219141cc44a982da36442b980430952344421790dd0a8232ba15ac153006240941c88043056a0e661e88bd2856b11340a98201095200c4812816d0c7e34540ce8c76840300c42b7844c82a71134018902504020ad40fd837f195e0e640a98c868aeb00c42b7c39109ea13ac21481538cee054c67e8569835e316a0a9c19d02a50ad6100844d006240941c884f509d619a415a8569073215bc86e8c8f033a31222b7ccbb033a31321ccc39109ea13ac1cc4569872213d42758caf089300ec0f386c908510806315844d006e00c41c8804309ea13ac22482b50402364468885730a8315a4028420189d613d41c88031089a0ad401b8043104208043d18fe10d9a010c379856d1fd2125483090d2889300dc3158541089a00c4812804306fe11241008d310a8a331c33b8d10840316442b78200889300c4812837f089a11242b68575033a43b22bac56d18be065c639456d9a221b846814541809e02fc5454449872213d427582b482db1bd43788c16806f00c481283910dea1bc40b68d650afe112401b8d68889305b46b280311ac20e4437a84f509d6112431586310c8a35b4692859f0c5208642144449889211361c880311f99112622485dd02da35942bf80311ac2409437a830f0de60bf40ac859f0ace00440b7844d194607d41f48653122511360b68d650afe19dc6838c8d1a4a06546334449806210be1c884f520550e5e1f480bf08910dfe37a86f10b0a07a430742cd809e10ba15ac6770851018e2cf8fcc80a727147e64051806a436201bc6070c963f32018c06300a600dc01880510de23e1436d907903fe1be431e84571879018e01b80310ada164402880430d9a3e1483c81ff0c7a16ec3fd8fe100c6438c62a40638062010c025842e80a700c401b805100a6350436d856d0b22010c7c290791a9e18f42dd87fd1f4a437c66a405380861bc40d881ad058e1be45f44031806e01446b28031008613246a5867b05fa0c2c26182a716863362018c03100a2366c6b280370de60c1418582b50a96161436086c31b22125467082c518e63e140298d950caa12a2029c02f00a615d433d80430616165c1cb87b10f723e94399837d00c60f7c1f580b9195e079c3568c4501350ad601880511b3600dc6a5867b0dea1bcc17e830b02b20a9c0b880110ace31cc2d790e4806f00c402880371a96365c6cd82b51a22066463942b58de21624379844c806f00dc2b782b5035a350201bc2cd0b12164401880430de61bc42788d591a82335437380370d4611ec1bf87a31fc215048708cdd092a014c1cb45419a06) (ReplayFast.packedGroup 6 0x16460a384198072037c48f82a10022007c42a85910c9e16ec2ea811100ee025c20c45d5827e21ca20cc03901be0a842c8864f0c96247c42a843b06e20dbc7398e711cca39d41d58907056a00e42c888550bfa228411984188b77247c42a843b0022007c10f88f90bfa228404c824900f239922c8c0df123e215421d82a10022007c2c8821f061e41f43f9869510e6025c465892d00ee16d60798e488b2300e406f891f10aa004400f813f10e6025c03b85911142099419685ab83ea166e18083648b230dbc15080df123e10ec7388e770bce257c84e8519125a0de448385910b270914732459180720dc41b7865307a1162e48384350ad1149619590008833188c459438388ae241a187c8f90e2e256210ac74904290a8601c845705410b3612281631c9d0a8601c845f0072241c32a865106e20dbc311803110aa08e445940df8072114c06f421d865a20aa06fc039061e037c4ac84c900720c3c06f8959043e087448382a10aa20dc425b892f028e213c2b4806108de388c71884971bad0a8601c830f120e0a8406f8959043a0dbc2808873096e24cc29385370ad21fac32587491935085610a892c856b037c2648958854300e4187813f043f257c38888f8843b00e4219830f022a087438888f90992241c220814710a90876219830f12bd08664af8711028e23e208ac95901bf1c244af40b58542252c44d85e51231024e2948536807300e44a8408981260dc41b9836f0fc610a4203852d0116162a01cc0b50ab2157c314811506e20dcc044821f0a5a144c0d784290bba087410c80291f1a037c324800506e20dbc6948ced1a4a00e467e421f811202e405a81151286162c09f8200811302d42ac855f0c5204541b8837306de087c42a80ab0fc610a420385250a5a01bc044808b12861324261856f114221cc4838325087e424408d421f86e20dcc42a80ab085214b44a1871312b102d605a821f098e0ad44af421f83fe02d62af8559016a14b44a184dd0c5208042af8551069e0cc484e87c50c1502d62ac855f0c5204541b98371085202ac3788219059a3e3428a821f070602d4669814e822b14f42c984191286166c2c883a708d607ac1d3855906e20dbc28e8f8d0e721cd43a881148b23241c1e7859103fe0cc42ac855f0c520d3c2a8801106ca095c10b816f0885166e4a186f103d5164e22e81470b2308044a1458f864a17da28fc5291105024e1b9836f0a3e024c20340b586e20dcc29980b508511636395812a8b170dcc1b781ff0a3a1eac019840686f70dec426843b12250b1e163884c88b30dc41b7845907a10dee21c837a85070cac1b241cb83960a0a2bad0910e9d15ce07f849c8adf140c27e88628adb26d421c89b08ad30dc41b785691c560eac2b5c3b31c3515a61b8836f1e9e065c7b045498a6e11263e187ec841f0cec25f85fd041e347a217c42f089115163a585368a83140c27f886089e317ec83e44eb8a121a0c7c544bf867617f437e44a98676418a251c34306bd11360b182431d9111263d58a54885f1194187c51d061d105619e85210022007c04c8120881b1d3c3ea8482871b0e347fc8e1087d31e6c44643c98a320f0e2fe909c877f17f462b4399867a04821cbc51d20650e367fe83b307723cfa136c27705a61ac413643838de204242908f8c86ff09e41a682c486fb217447e807b11150dee2228844861f0dcc1b790a8859b00640088ff300050ad615a8958858f21f405188ac856b1c1c4a842a18542244c2f38896854317842f18890847708b43324215919621cc079905e8403254438c88f883ff250c0f5c9510e1a257a0dac077123d06be28990c280fb14b403e419787720dea0b6c25b206d054e195882a80c714b47c6405580ee414a029c7590fa21202028cdef1df500de2a585550c1500c67978de4800b00145af82fd061600c41e490da8063014401880371b0d01460028b5f05fa0c2c1e690da806f0804018c031000a162c0ac803700a231ac3f8805480a300dc018800500a243cc69481ab1a89014601b82c6806300c400290d100a207ac63b8d4f03fe06646c885a51a2901461c884330dea00141b786f30b16014c018800521a20b1c02880631a6a34c40fd859f192e2d0469c4063800a4344163805100c6167c0a940638062065468a8d1903f62d046474051872210cc0318c72806310cc00290d10b1613d42758159006200dc0288c7318be015421385ab032d015662f8c73197a065a028c005086643443f88062808710ec6024037800a10cc87583930982439a018c433000a43443788043079a00dc2d5803100a243248758393097e123c3208055033a346c2b6838c80ab19043788caf1b2e0fa437c8c0680a3001402183cd1f0900c600280430bba10cc01884bf072643ac2674031800a010c0188b5f09ea0c4417e84eb09c61bc402883831c0d014600285d5008500de0028043077e00da021c2fd000a107c247805516bd00de2198fcc8063001425a84ad083d00160028433006200dc092805b036a00c43f88f84806f014401887f1006e43bc0ce81af19f900de01b80310fe20144002804302da3594017857307ca0df43d387cd1efa00c43f88051000a10cc81280c30192331c86e8cae82db01440ce81b11a0500de01887f100a20014219902502b200dc6c8858506fe43c20a9c1951a2100de02880050866)) (q (ReplayFast.packedGroup 6 0x9c4d9455f8026002404b44ed8a5e0e6c276455988aa1ada2a8c5210731121e1bc8505090d150683a8794851b0a3462c451f8a52358a03ec0751f0e42da01cc1c1007209641108f8300fa07ba057c1c1010602bc036440d8a1203cc20644598036211a217c33b11b20afc7d385f3036910562d38fa70bae070a201c0cf1ef2046a1fbc409130a00021edc46d0a4e126a1d5c5290ec214da1d1c03d08060e3c2c38704802300443c143838022399a1bec011121d0dee008863886e700443c44371802231e21b7c0110c490cfe0088ce6861f00441ed42c780223192056c01101590ae600883a2856b004467c42a18022234210fc0110cd5086600885f8842b004430e420f802231b2100c011218907fe00890c083fb00442f641f9802242fa03fc01100fd07ae00883f68387004439041b58022159a012c0110049068e130822482df152c36041158de23004189410f80220d4c0e082790eda356c087830d11ce00944ba833e81df0c1c17c82a28113058c0ed4081802202046df407d80221614335404580220114001402397521c5c60640198cae1bf2008c07d12860044187802309860062011c16f120d006603e8943125a13f40d18089123e0044100830f022a008c44183450a3e10d425b853701de1fa47bf812b014200620d1c07d1286004410f8201061e0cf44d38fa31d3a247c20a86eb08be162a011c1a3004612f44a140238046068c08586f10a32409a0d1c12f026604dc0d180ef928603bc2b7811510e6215418d81b50fd61d243918089123d06d642a8537011210ec48f41a3826e250c00884b7061d06263e887c082df05bc262894282df0044264830e822b004447c408980220804217821e8073070412c82268047087c008c14710aa04d4011801104ae05ba008c8b30ab2157c2b1855103fa01f44a18011004600e4219808906f500e6008813f00fa250c01c887d0696147c163812b1efe1fa443480b58a0614da01cc07d1286147c441824100fa250c222801100460d2c051812b0ece1d1c06981eb10e61eac0da401f869a410200cc03906e202d2008c02304ca0cb400f8019027e17f48408011041e051c7db85aa8023006484080230bfa04fc132832d0aa200440a38d7902e2070a00cc07d1286008c132832d0ab2154400c8011022a051c800816f10aa0d940c482ff0346241c6ba84410dd60a9c0b88f070cae037a0d1c07d056a250a0b7c023065a400401c8559069e070467740b588be10aa019c0331da63b8c0d58de6806700cc70981a11e4500ce84a819f1c09008e03e8943027e008c01985010a061504435886d21021c4c4344033828e215409f80330866228405a887300ea0e0c1728f79216902d605a802380fa250c0198433028e04fc09a8023198a21542b788a1110621cc29490912169055e40881a308b20634618402380fa00442a8816f0066008c00c801f03fe08540ab825f0cba07e4221421580fa00cc219813f128600442a8816f0ab200643d784c3096e132449480ef088614dc80687eb055208520abc07d00660d3480082f7059207fc01c855f0aa2114c22b860f08de198205ac07d016a250a077c527126502d64ac871312a1018e05582248067051c01c836f00c60dc409f80332035018e03e894300c602d40a38218816b018c01c85590aa20dc41b780b501de055c7b18f590b96175415c83ad1c59055e03180ef0abe15443078331007215641b8900d1a921bfa077c0630abe154401180190022007c077860b0bd209a412f813f078202640fc80010ad20df415040ef816a018c01c837106de3d8c7b98f591eda0eac15c81570bd203bc79b41578aa2008c00c8011003e09740fc816f02ad0ae647e888b0022007c04c8fff108502d603180390bba02d432f8569057102d62ee803906e619942ee803906e217dc05a43738bba018c2ac855106e602d420c85c686e7177403185590aa217341b984198dd6421a1b9c0110aa205bc00080190046007c12f81f900c609a42f0890700c226f215cc88b11fa179447f40638abe1544031860b00fa00e41b885f703fd018e15c8373002215440b7800104d2018c29285bb1141018e2ac80190f5e018a15cc37106de0f4409f8011003e02741b9855f057218dc45088550832164a15cc2b900720dc42fbcd4921390ae603e89430abe15443078039057204521b9c14706e200e42158373084e14cc03e89430abe15642a8856306f607f412f80390abe1544332882b0662183a2f4c0390ccd1786422884f0bce20da2eac2690cc906be1d783bb1c3101f601c853d00f9037e00080639fbe3bf201cc0df1286050406f894300720dcc1b7806308c6144c0d784070bfe052401945b585fa0d920d1c1a10316068c6fa406380c6037c0a489428b233b0476481951bbd116677c81911e410a8672f81911ce9018e06f89430022007c04b82a100c6106648f887300ee2152150c85501be250c262891f086e241a031c53d195232ac29d806284333e3c21d844111f9037e15080df0072247c20c8591043210d448385b50ca611622dac6690b8a16d210cc2190b6b051c18742198baa19a42ac85c5201a086448f8011003e41f43f98695097e21cc04e88cb125a228403d85b48bab1544008826904ce087c187816f11421fcc00085bb82c6232a2c8c03901be247c150864b0b22162e18784c90b15) (ReplayFast.packedGroup 6 0x18b602480e72125187683e85ed0fe617222f6c62d127d13ae073907d0092138c134826704c208b484984eb062a0cdc2f0c5c90baf236c42d88890732228c45b88a7037a172e0b18d8a8b93192448d886f113a231c2c9c2db1cdd13ae073804901ba138c22f8fa7168a194c0ad81590885138e07384eb0aca0d841b184e3213915961978149009113ae0d0814d8092053404ac095127d00b62b0855b0aa6159401640e78092039c0248149009213ac1338263065f0cbc49f402d805a238c49a893a89d70124071804901ba13ac0ac815b0ac218dc221459180f634ec45344eb8ac2154c761851d168a193c304445989720e3a216c8db0c5e242a1ccc88910b601ec46d404980920e6412f88f50732012412f84eb0c5e07421ccc59108b213ac1cc4049809210b42c9814b08b1164e024859189d60252216c049085900b62c88711005916464778719128d10b627581a08733052c0d04049809209942c841d183a224fa024c591027e012204ac09512b50126275895b009221442c9801b012b1c344a640498b220d8c1b0815b02b201242c8800f003a02541b0836309c621441cc865b0c9e10b409a8c128733056c39b85d7191e0e640c68c9e89c7138c2728f948b27052c2c8c4eb0a13074449f862f11e901260248f9489d7005c42841d183a223d2144c15b02b216440c582888917303c3918a4286e70cc41b944838d720a04164430d8a1203cc241427184b63e0a110c57b0af211e203fcb5f081100e61a981c1044205ec378833b007201fc086827080730cec378835303820c347e28038831708b40c5447186921872203c0f309d5065e1da8196877f0014818405d84ce01721ccc00519150dee2a5837a80cb0c9403243718de23e62187c35306e10b8e297830e807f36e401f4011858e0042143c2e3050d0ae62ad82b886af01e453b4351850219e2162c1c1191109be119863a822b0cec08a405d811601720f7c6f1188d06862f088f48317056c0ac8591031606846f64157868a318405841158bfa3c4a081c33b077d00861678900802f0b1405c86f1002e0cec0108f95020604542f6411f80ee18ea010c0b900420d840f7813f0ba9008600b833b058a02e40ae8159004217f40fb907d0ba9026611e863a802f02e4007801d002e02542c9809906c2000a04cc0b9001e007400b8099012a047c74e82c500430cbc05c8458802f02e42ad855302b605641a8851d06ae0e641eb879f002e101c227885904de055a00bc3510a3a0e6429980b9058a0d5c08186f107ae13e42a9800f002e0fec2458cce802f0d4428e80b9058a0d5c08183990f3e14cc37883d709f2156c2a9815b002e00842b2815908e20dd47ea83a50d4e1fd42e481578b96055a238c3d70ac2156c2a9800f08e22164359862918950e6616280b90c820d5e378833103de0d846008f9486a302e437885610aa60e641ab833106a20d847ca84e5213a182c32d825f1826044a320c551029d0cbe19788f486af19041cc82c501721bc41358551029e042c1ab8f95066e175c48d80b904e610ec0ad815f02b2201422185bb0cba39aa320c399045a0b1400780170042007401388931fae22fc03c81150aa2238c43388a70eb61de418f816305b6075c1758900822b05740af833106c2045231cc52918a518d619087228b7716ec45b82d511690e6600186350732148431c4399800618d41cc86398bae17e231ac24f048a2222162c14102960b1447a45d78c6a175a162c4c702b6057c32082f5066e190c162863911a60b3c4614649868622ba321c641066e190c04280b90baa0564437889d118e01d40b18e508c8f13142e6464585c239ba320c515098e1bfc2a9856502be056425e86408c87131c31f464185461aa20f7c15d02b20cc40f7800286a3042c37883508c7f253438a89548c7b01bc31dc51f01461caa034c14700d118e616e82d7116918d603a8077111d18c6236840c8c5f131c4ad870b12a918b638b89548c4b08c41af461d81fe41922fbc51d15f916d61a98222865f1c644a641d18e22256a016c70d11d1000e01681d1000507563258ed483a30bd40af8159054500b6001834f069a231c44e88d5115e056c0ac822f02ee058c75f40038b6a003c0ae801702be007401683310b260c4c01480030bba1c0c04e402d805a17dc44e832f001e00740e981d1028e02520e9c15b02b207540e9862483a3056c0ac85f903a216440c98e4c8bf3056c0ac861c8bef05740af8313028e17da016c0291f2a00b419585f902b2056c0ab85610aa6057476386090c96088c0a388351072058c11786259bba18562c881991d7d17e60a3883a805b00a47ca802d0ac2154c2fc86091446114c197800f003a02e404a815b02b2185430ece4f1cb60634731461582b6056406f80c90c0f37ec6ee818d1bd517e60ad81591da63c040c68f228bef003c00b801d0212025400145ed82ba057c1968f131dca0c4a1a8c35106623e52034c32d001e05740ac801d04ca01a478945e18bc2256a144c2891df117a60518402811f09dc04745e18e1e25322ebc85700f2217a2eac00f003a02543d58bfc8b770b4416d88cc877f096c1df459382121bc419e8f948b170bd4162402d848a056c0ae824f0472094c4448885112a0d3c016456f89c2176a2b4c2cf19e102f671e80bd1b46370c0638e408acf01e403b89f08ac7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232212cc89f00f6229c12c875a8aa701bc2ee85588a9301bc3cf451180aa0db421744db813a1992242c3d71959113e17c8cf285a717647d3429984ee0b4c14c44158c061c12161c05506ce0db407984848583113c65c414386ce0db427e848082630b04253405580aa2504161895710e20b0c1b487170e26257447b894f02624204440891d0a5210540a1885286d31594384895685870b0c438836912ba01544a0813f0e2223da1ccc5291062147a1b4c369067a01541b3836d20fa269c319867b1282247449584fd0bf611fc4a786d30fd60e6447b814310a61114098809311010e6602a871912810da61ef805506ce0db41b5907d2162269c2ee83990cf624ac23f87d30f860fb44a08435126212cc48242c390e21594161891d058604f4429852706d2105621d84ff06ce0dac2a4855086d3257409f83690b6a149c20a86ef0e22237421d836d06d604bc29b88770fd2041c3ca4369827e257402a88490aa60154097802710f2041c29584c306d1105602a85010a1624321ccc05507322484282890c873313f427f890886d30154490839911810b0e09e85110aca149c161813f06d2105426d85b58e22210226dc10706d60db428086ef0f261fac09f87110a6e110426088d6882b159409f856111e10da61b4813f082a1592161c56505860da409f8415825e1c4443b4369825e21fa161c56512ba041c29386ef0a02105416180ff0d5e0da4388813f11c20e6445c4369820e0dac1b686ef0a02136c3b5813f0e222104467851f06d1159602a89408ac7092402443998dde0d9c1b6836b0a0e1a141cc451180aa13c428889a70cf613c41b3836d0a4e04fc2b284c30ac613f423f86d30fd616d442088eb088a14da2dac4f10e32253a2b2c5650e321c5c4a2456591d61c4c476456391c21c64388892309e2249a2b0c71112b9156e4a7871312ad0e8e19e8521074615422a4c06f0a920fba2a9c05511ca1c2c49c45118036212202ac14b00a906261b3836d06d606221b4d0391149015602a88f685870db41b482c2831314141f78189090114261b3836b00ee14341f74459826a220220ac36d06d2105202ac055123a12f42848459098a12e4385895c8a1314244a741df934e0cf40ef45098e2a11621f9c52b07e513ae33284e38d16051225cc3d708c6144c2fd879f1c7611e424dc03d0f691166263895680ab01540a0887080ab1314482805508b10b0e161872e80ab10dc02a438987120e1c0048ff488bb0e1c6dc858708f111660a48852885f1a0c206442d8bba197a20ac2c30fb2126a12cc7c307e901561b3836b1b9e143402a403984b200e21f9c0ff09361f743b580b08733416c3de438f865636da1b8d02f06e20e0e388871718850dc68178371179d0df613c8d85022a41021bdc027139d0dce2d1842a86e31c245e6436f83820bdc13f81f104e200ec00e433f80ee358c05182410e550cbe13c83f2861f0704171c25b0d550b1e1a381770472081a161c36b06da1e4a15ac4510fdd0a9602c87e485430a947f1421b84362d8460a8685186d0a262948a7084c714343f042198bfa199210ac563168d083e5f0870d17d1080617f8f9683ff14b422887ce8007000c1b94039800600e20fec003082907e6001842e821f000c087408180060202008c003002107ae001838283a7000c33a41d180060df20e1c00306f506d6001830e8343000c1b7418b80060cfa0afc00305c5057600182c6815b000c056415b80060ad20acc00306e1055e00182a0829b000c10c41458006085208ac003041d039e0018200813b000c0ff4095800607f2034c00303f100ce00181ea805b000c0e14025800606d200ec0030049005e16186fe801f17143594003801e000c073400f80d2003c0a6813f028e1752007c00300d2005c1c7883e800700b4034811502b605640a28f05001e000c44e400f8ab6154c2638646800701a400b8851000600b403481150129000e0a2802d027a003c2fc815f00d2108c0ac815b005a3c1403481150006057414481d30b7600cc2fd864b073216d42e4400f801e05640ad802d028a3c142e2855300d2055c3598115003a027428e85fb08ca3e220a2c069005a045400b81a102922274121802d00d20454001815f028a108c45b816303a2064c0c541d182b605646ed81ab031506860168003107e090c41a4157805a0454007801d210a42c404e4145805a0256001814480d314240168003029604fc0348094829b00b40ae81590f4a000a073c35b0c7e131c1974049862e055a016c0490ac2154c01680e7029a182413181a0829b039c02486f1029a07441c7c149065d07461b083631f290536772802c81cf003c01680e7029a385c2a985fb071612e43d0804904d2099c130822d028a42c431983150bc10536016864f009209a413385610aa6183c0e880dd100105162f688f4805b051402480e3005a156428e8095005a012407185590a3a051431b402d809205140738553001e0e3c0a685190c6e00b20a6c145085a1164016c14d0059116684e8564885b003c0738553071e01240a2822d04c2099c13481d120fa3e9c30e87a1062a175a0a2c0e70092154c007845d0a22038c35b84590715039e02480e709c6099c13484eb0c5a18ec29a804902b6056407181450c5e10b447788890732179c72b8e61031e36ca31dc4eb0092138c31bc26903a1) (ReplayFast.packedGroup 6 0x62c6c78f8880ab0df40338449010a0efc04d85151392116c18a84c7098a12f402a863d1779015631f805517f62b3c5188901038e3e9c19b81da838f2fec2f68a31159e24042ee85eb1b72071c0edcc2d05ba2d720e3ca311b9e1d6c3bc8acf03b6058419b82a900d22b3c32181c71462373c3ad877903b6058402082a304f60ae2321ca310b222c5231fc5ed17422e5421b80611b5d18f61248ace889330a45de8067098e1122267c33b0c65112638a8c2c877f0504033439d802a0e9218ac13700cd0c3e19d85fd04c70c3c25f4067984e18f4131837d1d3a0bec18a851d0bf611e427887ab1392114c39b8f8900de402c01e8067031614cc1ce86230856197c12c902c873b0efc5188a75162a140c1ce8f24877f282c52c8af10a06046c1ced0230a3d062e1eb8fdb0315098e31e8449029e272431e8449073a2ef438b837d17f628c45678c2d0876092413180a110b2133c58a89010b2217743f98b5d059e3bac5c1439d977a1c5c31e844906fa27241ce814e844b0efc112439d897e19ec25485191f5a0e745fd8a31185a304421d80771b9e35e43ad8b5d0e8e15a4069863b170517e6848863488930df44e48bbd0e2e04bc83e85dd0a4212a42fc862317f62b3c81a805514ea30b421d824900f242c40738c110b1a0fc431f8bdc87e313fc1bc853708920fc22fcc521095217e2320c68b02b918fe22b880c8c7b2724317801a85171dd418b8343037a0a2c392408d811a00720f6c5210d2e3fc40f685508c770284775463780de15422f9c6030be60092317cbbd0e3230a2316cb13145e2fdc08f8a7286fb0df461745818b5e1b2a1bec37d029618b42c08bbc8c5b131c1be439d977a08f458a437d93920df41ce8245159d0e761ce8b8906fa272411c8b148c1308e41298b128bb30c8408d411f8876047a1bec37d185d17267d08dce8aef14a43c7851e86fb0df40a5837d177a131c2c0439d87ea309a1ccd02d08550df6613871106fa2ef4613839d0b9204fc1cc89c90aee1104219825f17ba188c66b457784be0d3c4e4882b05f228c456780750aee14222e4c21d073b27241ce801a8b7716ec2e4437d8c1217645de837d0732309a1becc27139204d41be862d162a29d4567860f0a3d18b609f8a3086fb0cb42ff826506de0d945ee8b1514ea0c04220863d03e908a6199810b04f20d54114837c8c3b358c307d023216d18265de8135027e27246138bfb087629d45188b1500ee028c28445f994ea2c545fd8639159d17b62f6807900ee27a22f6cabd00ea286a2f0c70d003517661f68c2689e7111427945d78de63f1202ac34514e9001e02a80068bab015438d45c980aa1f7a2ddc0550e4d161602a871e8b031c2c61645658bfe11da1b7c26506dd158607290731f71156e19681d08a0f141c3428c588a231a3434c815c8a133dec3e542c584b60b12267c3431629095e12b904c8923111421d8bf6885b184c216428384ca0a0a22cc43b0a6d0fd63888bbc87db30bc1cec70d18510e663848c2c86df17fc267436d829a0dba1b5c52107850da62ee859086cf179c2c840918bfa14cc378810b169614743cf83d708a638ec7ed8587092202440ae80110d660e743fa42c3897e17f428d869102ba00442df865e84b317143f241d184ca40020c4c33b0f560e1c6dc85870df9050e2c38386812716f404e40558586255c02a836902860e640e89081123a0964843909d0a3224ac28888c90d22057202ac1d107320da484080550aca140c1b3836d123a0964843909d0cf61464495818908fe099409a86d30cca22043f584330125096602a85650a060d9c1b585dd0bfa09620e8c2c30ab615920c4c0550aca140c1b3836d123a24ac44f847f0faa229a0a1c369031215342a5839906620fb40e880691256050c46441898a9a152c1cc82c308b20cc40e88509124a06248438069028623120c4c54d08b2152c1cc833103a20b0c284892507ea015430185850c02160444c891500f6062407982a9118914262b28713129d116622c856487eb159428483f508b31164384871312911166161856512a61c344a243f58a120e641618565066211644a2843907ea245222cc3990a12159438985bb08b1142621983990aca142421d83690bea0fb42bd866904d2214a1b4c36912b914261b4850912b90da616183688a1315342a5839900aa0db4198908107da074433d80691212103445d445987320b0c2b2894512221c244a4833107eb14743008fa687db17d484343998586159447b871712ad0b0e2b082c312ba1bbc02a85650a0604141b6836b028e214c1cc889f18fa0fb43aa439980aa1594281810506da0dac09a8b8911020e6445843ed88b21e52161c56100aa15942818331198a0fb43ad87590f861f4449583f50a12247428e90330dfe232433d82c28a1301542b284390a12051c42943ed8ac23314495856100aa1594281836706d61d3c46487f32066177428e891d114e227c2fe894f08720fb43df87eb00aa1594281853708b314a422c45bb8876051c42545618ac223da2dac281122d15862b285610aca1c641fac94f09860fd20a1c56500aa1d3c07987590fa2050a1fac05506da24ac2dd889f07ea247428e85fb206616d423c45bb80aa0db425f8d790b6b19ec20688c887eb01542b2850306ce0dac03d88a70eb61d643e187d107ea050c2ee80f30fe6)) (q (ReplayFast.packedGroup 6 0x5a425b832d0b9e400484d8d7480db00742768169003a12dc056806d0bfe114c6e8861f0cd217342bf8f0680db05a400e87ab096e02b4196806d0b9e04d4800862d0dc6028c35e41f7830641b42d2866082d312d40568265045a00743d584b7026a083c316806d0882018441e40978e261c24620401d815a04fc1968097200204d425b86e303ee12d400e8ff7040602dc27981690c8e084200ec01d015a04d40fb84b5065a025c80086e3027e12dc0f0818d086602dc279816904231c242bb8b2882d32f9c030816884070cb42fe85aa831b0f0c25f8aaf20fe15ec0c641f7815a04fc09a84b703ee1c4c51e8a8118120ae459141f78e022a142948c3f164e303419f8a4083c701dc2ec40f78aee41541d5406d80da03da0b4cb2702d22e3a0f0c6670cca10ac2bc839b031b0e7c2e6417195021c4c5424097896e02b41328313096e02b4132813502e2002c297822d065a0d8409f836d0de2300404b8443213604941088d51095a180c25340978de207a40f080970d4905c62b480ad026a099429a8171096a11aa0b8c0ad04ca007429a822b045a12dc196842b073e0d841b684f509ee13847d381e3002e17ca00ec4b5015a12dc00e8171026a06342cf85cd040604fc7fb418d815a00740b880a50842106c297818d0c3e19a42fe814d0de611cc27c8535027e12b4291418d815a00740b8832d20021fdc20d856d032905c600e80ad026a002c33b8265084a106c25b832d096a15b42e78ffb071615ac0c683d5041e0d8400281e903c205c404bc29f0df900760fb859f003a029425b80ad065a14bc1b2813f06020c141d086510c963c1c0fa857f0076057404b847307ba13e436885cc874307dc2cf84b71ff612d42e341f7815a0cb400e9001003a1b8c6ba416780ee39c2036c7090e262c8200ec0ad04ca12dc7fd881d0ad200740f3855f0ff2110a00ec569015a09948088ffb026a169c11684b7065a14d403681f703d20db47d386fd0a321aa423a8167003a0e8425a873083ef12dc05682651ff6207480885a7065a07dc10f84428b4f02b4132822d096e0cb40e281e30a5e04d4314839f0b4e04fc1b68fa709be129a1b6c62d06da1c243898a3b1642047c603436d86da1c3451f8b25023e302a1b6cc05163e047c51c4313896a173a07bcb250e1a2c7a022c17b06da011418940a5805203dc2ee80a486db0a040be836c8e6713fc27e8bf0840715e4101472989ba404a060ce951e3e03047074701888a10ec60446d187361f8a106c20d03e906560ca8e9303561b42107c535041e2f920c8c0010322383c0c78f0a83230694850418d800206440d3818d1e2906467a481911e150a7e14f83128b43168460e46e39bc6426c83690a310291b460c98df28b730de453045a18e1a308a2b4c13f0159098e28084ff161105b6222843b160d02b629a80ad096e0552056c535096e02b43d58370815b1c0439985fd20fa14d40a782630e6612dc0b687010952146c25f869102ba00441cf8d4908ae41fc05080230876137433d85fd20fa02b45ce8bcd1d162dcc36886af0b422c6c11680d30e8a0b642dc87290dc505b638084b704c61cbc25484e5097e1a4428d85fd0ad21c5c0ae801102da0e7c5938023148241fc11e843b1b9e01dc0508f7a8ad33e8c397426384c61ccc38084a90a3212fc33d85fd20fa12dc011843b14222ed459f840d09a61caa131c7330e0217f419d82630e2e1ccc38084a90a3212fc33d85fd20fa12dc0118a4118421adc5b68b27087615a403b875b047a02645c78747150a4174775473586460c845074733896e1cbe29a83708e57140c2ba47279052316236dcb5514a62b8c36d8a008e433bac5c8471f8e32275238dc71b0e321c44620471b97921c345e747018e0212dc382cbc90e262f32380c7170e3212dc61f46df8876424236dc23d023d1b665088bcf1d161f2a112c14502db096c0e0833302da07c469186610abe059c11246d58cce19942de814c8da3146c25f84a90d22137c5ab801081db267c21a89a0807f0e1c2c3803e815b0ccc13c835501da3f9c05642d3888a10ec50f41eb8a3a07aa0acc2d302b11b3e2808503141d1b2628184fd14111b0e5da8b3f0e9e284235fcb6f18461d3c52146b796da30843a78a408d6b107c0f946038676137c23986ff0c063e9a344c3d708a6109a33cc5fd0d2919d60869006882b0cec3498414811f0b3c0474121969a285c0798bd881070ce40418120832b383c78581951e3d19b640b84a6817739ec71880bb1d3119ae05d8e788087111402146558caa2cec5e58685176119568028b3d0cfe2cd2324c697169515ae71581970ad63d3a323c44108762f52321c43b013102362228b508107020c04646038c061aa2138c5fd04e118f627e863c84ff09fc0f7463f89fa13fc531463d89fe2fca316c62d15061c4c53f462d8e1a1c2453e460995021c3454345ed93ae1c244ec44f3950a1c245434491937e10e44e9444993b21c344ea43bf935e0c5638889d880cf0df402a833100ce20ac4e4837d0f5609ec0ed8a3117f629d458a82b98472047a033c37d00aa0cc472189c903b60df43d5827b146240d453a80670c1218b2033c7ab0a6a019c5fd833f162909ee09a805483b704fc02a41c7985a1c4c614406789e61244612405586fa019c28a8449010a01542fd84f108f2118c30c852d0e6e) (ReplayFast.packedGroup 6 0x92c18f8675178208c411f8bff0f3e01bc08b879b0446189233ac549036d162e17b858a8a93041418f824b178a16dc11882dd0c4a15243cd461b837a183619286288c171e6c312429d96ca04f451b8c39053a3062040c52f0cea0202300cb710c4e2dda2dbcbc50c4e300a2a4c549022d13ae130851d0bf6119445484eb08f1094654b8a8d13d62b1c1a182508b2b0c9484c455398e21b1c305424b849613460a38bc4853b1a0c079874f1f3a0a72203c4ad176d092e61a824b15ad0a2e306855303ad092e203835b014e147412590331e2d092e09e8a3716ca3c5c261824a822f1d24825811709a20a2a125c3450496056c60c4369a116400a111c35b0b6e0b845b041eb8c0207aa0b4c33d0a42420c0b44069814e03ec0b2826708be17f425f86650c3e186c0348b64837f17f413386a9097d059605380fb036e04cc53d84a90a320d1458e8251183103f685d857081f7029c07e83690c4e059407d82610b2a1a5c3f984230bea0bfc183827d013a0514835822281f706fc09180fb0e3906fe09e86ab13fd059656b816506d22b442c94165827a06fc0918ad7027a059451b462795ae0da420381b717163e4c1a28e6e86d3029c07e8369065e2d943a88ad689b7098422f86270c46136a3a8c261027a130c1978751026605923a8c9eb144e27fc0b1824305b63b2455b90511d423c6c23e8f2686d306dc0998d0f15ae191461c41659a1e164a07ecb1d01fa059456b8b65027a28dc3a883690fe51d4656b813d146e08c45c5834318720b5c480416595ae0a1407e8343046205940db40fd836e08fc07e8ad68b2b04cc52840fd81fa2d92203c13314f503f618d8343114e1d24197879b01fa30e211fc23f15ad094611b815a847f0d0c2c941bf826627820dbc13d146d059647d8900814f029c601415b86361f82094c1b70faa101a07ec23705c20d7a053cfd1014e12dc63440a7814e2f1409e813319d228dc53d8b8b186a309c18d80b11efe1e6416a825106bd03ee53d8b8b10062b5a053c13d026631a461a8bc514f6343c51b8c27014e2b5c3a88b1d047e03ec0998d0f027a28dc2678c1901fa0c6c2ca40fd8e9e03ee1978b64814f0c6c295893d0172229c125858f0bca1d5468e86291efe06fc65a812901fa03ec053816502b5200e69388a6900311b4217420d8b7a0534106438199de0e043ffc5bd0cc11ff612287fb9a6e02223f8c24f0fe11fe61a182370fe11fde342840c8feb16f432f46d582ba1b523f8c2d506bd0fa604482db0eea0fa23f7cdb91d0a19a20d1c261066e1bfc7d3869f0d22051404e86670b4a068a3f0c74f0b2b0b6c2ca47bd8f7a1d8a3efc07b1b16229a355d03309ba138483d427f9cfa1aaa0f2c1c106a609fa077c1e501dd1f765fc871317ed05b60b689868fb318c4610462586320d0c31247d3887615da2b4c2610ad11f3e1178e808f8b0ccc83b47c187ea2eea3dfc2c317391ef63a488250c051ee64b288a712f51cf617782948b0b0a1c392432f8d2e0cba188cb59198a2d9a123c2470111056e2c2873c821f056c188810e8f6f0d1453643d5887e2e4a0c6c3d503191ec638f89aa8f5f2ac43888ade8b0f160c2c390868f53091404447a795621c6456d47a594221c44521420384062ac2235c53508d51dae311876a8ad3119c31085688ed70984055876a808b001402247a394ba1c64540478f94ba1c4454347898e0a1c5c38c8c3e8f072a1438b8a5c85730ae4508476d94221c5c520476b88be425a3b0c33110551d46055803881b300e406c82708e970d1c0bb8d0a8e8b10e421d898c8e732ca439bc70d16451cd6453843521211b46593871316450e6e593870916510e2e56d871315b907f61cd834b0256028421586d103fa0e2a235cadf08d62b6a398c9f10c7225aa371ca3d0e26290235ecb8d0e262e3a35ccb690e262db2354c51b0d22190622f86408cdb058c0de822f00f6075a320c15d0cc918b6604870d181d18a6453807b1f0d180e19487cb00de0a9c5be81f4812f025c61f870d188517865c88709171d171e56e870915bd16d65b6870916dd16ae52087091485086622f82188b4f10d421d8976843312fc15f86410431167e21a872a8aff02dc66282aa8af701e44ed456d886a10e45f245698b7e199a291ca4d114e279227ac43b00d913b62c78a80894f159c4b5807b130112463238ee88087010c24842c388ae0b0a1c7c34d071d11d638d8fd084e30cec138430f9af20c3a235c62b0bc1019e00e8066884b1ae42da40a5817202920e1c555038501f6192807c821f0ccc087442197aa10fc60443dd89ae27f21eac7170e3230121e1c343068a293a1d0c5dd1a090e7e1a18b0a871714bc336436d866e01a437f431389fe13f45f742b9914e2ac20afc15d02bd001e7d5800685630cdc34f86fc853f05745a2422b88ae0ac2101c71715b906365d28713174d05ce7f78af882d305cc01d8550815b27bc39a9008808b0704022401d895a02b40b48265065a00741b2813f0602080c3d585fd097e35e428d8d230d22057425a818c803b0074056832d02d20994800820306d612dc4eb89c7133a25ac14c89a48407007425b85ec82d3007425b80df93aa1c4c4eb406d93aa10e44e0401d815a2e2425a806d02d200743d584b7040617fc2298dd10c3e2c6c33b85cd0afe037c2208211a14e2f9a101c0ad00da))) (q (q (ReplayFast.packedGroup 6 0x13242e489fa89a3134457c45c995262c3c5858b0109af01ec1f8c43507e111c60e88127051b0a3457b41d180860f8c527839b027e14a419586d1028e1e8484082e7161607444c7843b0a6e1fa43f58f7f0e92135a0e8c2e70a5227ec4c9843b0a6e1fac3a488a7152607440338aed069203fc23883ab160610ec4c444d789ae074403380b115d50f8e593871715f10b9e28184fd13e5046e3a483eb07c6046c173879284530a3457c40438452010c2c4c13515f1135e4fb90b7151d0e0e7d090b6845308a40218135167d023621d808c80830aa4020848f1d9d08a6099822883db1c6c28e81ec8453010c11481350e0a05447cd85030a6a0e0c00e8067217a0dc43d584d7097e008c5da867b087611b429b87eb0da611fc1bc87be87073e6c2818535156205cc85b807505aa1d6c3a485dd0f861fac1b8833707061e8437e8fa70562008c5da869102ba10ec7d780b5014213545a283ef08ae0de45ce4229826a010c7cd8111045226bc5e4844504821c6c0f687a10fe614745da85dd17523a2c16a8ab1003a42f41f885b68453010c7cd8503022226bc2e4801d1af242f41148ba90dbe1b62114c22916e6114c7e081770b1216da2e4cf9b135e140c55890b70e921fac25b90bd0a6e11042dbc4c91739162622080611be5156641782a88a930cdc28e8e9d2066037a26dc3370a3a1eac74e90330715101e11982d4862b110429b42e588820b9216bc5dd00f9094616b8b2a81171c645b4405d811617fc77f805c83db40cc38d40438266010c0f68717164d010e0f68043031b1c5c5b6404383da0d6c29a815504a20cdc0f6835b062a019c29383830f4204bc26d87170e661c64293835b031a010c2038a3889b70d6c19b8383025e0b0c3b680230c8e172405a431584a207b41ad8337070604bc38b89ed0f4208f41a182030eda0c5401181bd00ea1d6c21d87df12021d1c0d280d687073a743c443159842290443a8adc84a30e0c0f6c251062a07b44ce8d790e3d07b618a81ed04a1134638c8b2283db1c6403381ed09a2140c29387ab09b62d520f6c0671af207b43248a3d0a06149c60484db8876101e8488dce862b0c544c9831504a22674097896b072e1fcc2ee89810b22270218ac251062a2b8c09789fb06b612dc02a8527072e13243d087f315f617745498b0b16022c3c03a83f0862b094418a840709a304bc500440784a20c541ad84b700aa149c2818a9b216e1d243f5853708820fde2648b4c862b0d6c09790330f421fcc28e85dd07ee12dc02a8527145a289418a84c9087601e41f88a1687ef04bc819851d0fe617743d0823d06b612dc02a852705aa0c565618ac9099210ec25383f115710b560de807c84a31c6412842bd94862b7c85b89d884a30944146c71116510946145831504a21c446208711025e019c293835b0f4a140c18d828d181e1b7c245428d8bfe1c44229828d0d321a3428887f500210a363e284c917223f045f4817705aa1104785425184a20c52145c71116dd09461ad87110f5e04bc3d290b70e921fac25b837d0a4e02d422084c917d101fe232808b0bfe01fc02e424b88ca33aa123d08d1d6219820cecdf11ae903660ce80d8847f000484683f6836f09dc0bb80b101fe0af20d1c2471a6e046a0b2c3230dde209414640d980d211d45b28133178a03640348c3a81b30b6c116826704c22b5c0b181a302ca119406c865f0c262c740de8d0f036e05d410487810f3a18920dbc2db04ce2b5c0b180d903460594232828b088503660b2846504ce01a40d1828b00020dc42e285bd17c212dc7718ddf01b21be41db83a51dce405476d41a380d2099c56b8261163a06f454c822d0bba07643ba860a82cb0594034878d08e9059613381651d62196432e826900d20dc45b28ad70b8a058c0db80011dc6068c6ef83b71db6130c742416584d22d940b281b785b62f120b2c45f00d2099c134826116ca2b5c0b18371096e06dc4c2908d02d637c4264865f00120594411838d034506de1b88ee11bbe00041dd8c8483472ad45ef85e717a105960b281a3033606c46fb41a39e320664719419d84d21e320b2cf4d1c26067478740d99bbe0ec476e40a79492058c52840878a3212a2034c4d1010e0594043823f01b20d6c04380a70bfa099c0db831b1872300c5c5850d00d20b5c081827102c201bc79287590f0e12fc33d8589170a2d9422f81a282cb08fc1ad8087014e35e41878b6502ca300a06cc08701b208fe04586050a3a156206cc35b014e300c06c835b00d1036606c80878496021c19b8e9d047d068e33286910289045e22f8b4508be02ac0d140fb8156136a031c2610c46018a043c24b022e051c0438aa901f613c484284eb04a103ee0a38087155203ec55f40878496045c2038549001f17ec28e84790d16421445484650f3e3e240ae8087001e197a2a4c147166e03ec5a74407822e130c099824b047e13c40a38c19178a343c51b829d8486056a11fc147178a03ec601411795ae2d940a38133053a08fc08b8a5b16e22f041368406847f045c14e824b0b6e17ec232854904c208fa2a4cc39027a28dc2a48b1c8b6f18043138bff14ce09b42568bf4822f04cc08b8c3885172614660423f8a3211e4332869d0d1e051208bc11704960a7418f8519178a2c742db8d0f05ba0d4c0b1824306be1e6c3ba90af03760a2a08bc1b7020a) (ReplayFast.packedGroup 6 0x6ac3de87af12fe0a141468503209601bc173837108ca1a343e1c22f037a149c07480a102561d8c3b387750f02076410382a90dd62a22346c46501ba0bcc20f8ec30812193c5a242f38552144434686eb0856197c762844283b3058420f82f303b106ae09e87a50a6a0dc45d487bd09861ee445387af04ce132401fc45f05ae0b5401f843506f23cb47a081ab1c351ee63a487eb027a1e94281853506e2149c3dc47bd827a1e9459f87bd05ae1efe29a84c306e11ef6236840d0d0a2f3a3dcc537086a1e4e26482d48f2311b43fb478983da2cfa3a8ca410d6228121eac3d5174a10d45cc474585b62da22c4c589149d1cf609983c28e6f04cc52e464982662a12243c0f30d06121a1eec4ff016e0f74155421984ce08622b6c13313c906e60b181b889eb13f418a41ed83da1e2213fc30704fd13a619287de884315b4210443d87be13d20b9cfed02e505662748158867f10f419f4347868e192202ec46500b9092e03f824a8e3b1e2463442e7868a1c720fec49503f9074614281d0815302a417341e58a5227d2086c10d03c91cce1468ae082bf0a140af40f7850a03da36dc0430db504c629781308e630cec5df415989c2056200bc6f3002d169e2d3897908822aca2c3c50309fe279a1c3d0810b0e0e1a186c4d306191cbe16f8163048a0402394c73d03ad06e612282df03711c7e69980548e3b0d2c57c471388a61e4226bc4530a3a17ec74e84790cbe22a458682f90d16135a2cad0571a6e1652226c2db089903ee24180fa82330464552874f152904664538119173e03cc59947098e92229c5f94705930210ec56146df92d610ec5124065837a0192253c4a713811b663a7899d10ea2a6a363c34313f51a9e253812913ad1a660b187ce8ceb09144b542d985b2411a30ec37f003e08d4153460f824e053a2d7c5af145516e63078d3e86db36f44d043358a4241f42f5836c836b0cd4084827906a606d483b45af827e2eca049c3370d2e1bfc26f86fd0dda24dc049457b8af62774522458f891210022a6ce910b99148e3dc89b88707196c37e42d7976a1c4461141eb8a9615340f542c187ae0b0216acb9d0e222fa2158c3830169051634c868d028a02520dad0210369090639486a682330c942818118846b16bc2b8415f82be090411a81fd02be0a340218523027e051c84089c9206a29d46b187630e920ac485b8ace856327a431c8a1a846b057c11a8241828e019a11ac28d0086057c0fe8241046a0b541588acc85ab04fc2948439056227a419f82d6856318e416b4235851a057c0fe8523027e0ac450d8bf7157a1f7411a87f30bba0b5416b4523828e0df216bc14713910ac61cb81c684830cac539814703b627241be89df0482019c523858f05aa21ec53241fd82be0ac40a38043051a0b5c00e81fd027e187226ac3f1136d07f616b832b027e007427f873103fa1f4c4c041fd8a5213fc1ef88a70eaa1d247bf87eb0a6e10cc0fe849085af0b5c25b84f285af1e8409f82d7028e13fc4b784a70a4629c421d875b0e921f0c3f5853709aa12d42dc83ee85af051c00e42b18562057c14682d7028e007436386748c532894294862913811b1e0a3801d027e420430ec4b70a5216ac2e3861d0bd90b5e0a382d68d5330243898c0c85af007416b8675938204fc51285290c53358c3b18749216e2b0a16bc01d0a5204fc16b84491ac611ac3b18749216e1526521870d14790b5e19584db0a920e5c38181bd04660b5c371460598461c2461045c982ba0252158c15f00860ac226bc5bd0ca6196415cd04500490ac625b8a6d056205c204ac6650cce16f404a42b1a10213ca0afc28d00861724302815f00aa0ac415c84d7027a1b1c19b86971af21bf42ee8acf0b2228c226bc60502be2fea15cca59174214a43e083370d2e35e409387a10dfa13245538a0b1756177426b8b948563057c158871718590ac65de815f896e18142e4828d0a6a19d415c80230d520dc43b6815f037e019a0afc31b066e0d2c29486d9040606f411888a70c521d542ee845f1efe0ac437e812b0d2202840af42b98cea18142e4828d095a008c29a86a905720dc40df86de857314d41b88f1100461b7c19b845f0a520ae43aa87491efe1fac0fe903b0a6d1b7e00e86d88d53008c354813d0db3080c31c81508d5304f40334675808619d438b8a848ceb010c52e46058c0a19d41cb86a90d8f1c4461746a9872e1f0233ac6050b9219d438b87111f0230aa33ac6050b922ee43848f81177518162e484b70c0919260de822f2111182e22085768c0b3e0439745c98f1212dc31744558a0613f451443d588720f52173c52f08aa427a146cae301ef0744021828d0656172407b81471af2156c132828300ce04fc17f830109860b9c5948a4f15da27ec3de80b081ef1cdc3028503149e2ca41cb84b71616051c58a832f09ea264c57680ff01ed18163028b288b932a4c2e48a4f0c1614a40a38501132631f43a487eb0c91182e09f89fa82db1d140b645c9949e182c2e48a91028e264428190b50e921fac0a389910a52192629b8627888218962648b008b93182c29487f3198a0e5c2ee84c90b91182e09f89f90c0b049c4fd46018692134607f83aa88e303fc27e83aa851b0a343888af8851b0744238828d1af21342238c1d1098607440218471149e0a3429483370d2e1bfc3f9851d0bba)) (q (ReplayFast.packedGroup 6 0xfc2007c4b7001e0064317400f896e03ec007807f00321aac5ae40fb896e003c03f84eb061e03ec00c8bfb159e04f451881458486164c0b182eb09d101fe00c84b700fd03ee00781450ed60d4c07d4145803212dc3e040f78f4a056c16b400f896e006407b800f00fd03de00c807f02be03dc39e8b5d17f604f4518859304322b3a07bc019177901fe1fa8c2e80731d3c2ec8ac500f62faa00cc535003200e40a3871c8073051c00c813d0a4e1c6c01c87191422140c03f8789167e2ea4197843916e614dc3f48f7f01621cda03fc4c3027a00e438c828502c100e600c871b007201fc19787a1027a006451e81330f462f241a28c1d03562e3203fc08b167100e6261813d003228f419082850e3601fc29381330f462f241a28c1d03561d3c5c687550e923dfc3cd812b014200e43a290ab0f4d036e5b4870d16dd01fe0a3807f003204f429a80db0e321c745918a3d068603dc60e81330f4606ac5c68145065e022a0a2c46d0a0614d438e85270e9e03cc3ad87590e921de43e887eb090214dc1bb8433028a14743d58ec31f120e843d341ab8a0614d438e8d2b01fe022c1d581ed028b132421040f7803214d4261871c81b701fc00c853501b61c7407b84c3027a006429a871d028a2ea40f68161824210fc2db4145803214d438e813d08720cbc09040f7803204cc3d1813d0a6a1c742618b7301623dfc3f487630e92284429a871d0d8607b407b41219422140c29390910d8503de28185270a6e13241ea40e385ee40f206dc019179101fe00c871a80670b44019405382c6293200cc147003100fe0de84e880670d2c0db4019807e00cc7c080190f4204f4155852700a61c5c3b68c2108da036c3d0871718423e0401183370252229c5f3874908ce1fac29b807f02421bf426e84e10bba41ec2c881d080a700fc0198f8100321e8409e82ab0a4e2ed4508846d00a6036e0df820280a71e845da8f8100460c94094807b114e2e743ad874908ce1de43f5853700a601fe45387590fa21d54082867b0d221a7c23f854102ba0ddc1f282f107b2183404e823a80a70cdc37f86fd09ba13842ee907b215a074200cc13d007e00cc02987f30bba35e434b832f0f423e041558337092a01fc264809301b600641c1842304fa16046ba40db892a036c357813300c60f0c0718bf316f615cc53640e38a4e10d40948a9f09a2293206dcab917aa164403180f680ff35e47c0852717522ac426481291739014e01f8033065e1e8409e8f810556149c5128a050992285c21a85370fd23dfc058856c806700fc06d80330bf617dc34e868f0f3e038c320403380a600fc06d85190952080c09e876d0a06149c01188a70e921fac01984330a6d00ce06d803f00fe014c09e876d0046149c28c84a904061c5c0948be702421a3c01985dd013a16442b48b2680671a74347815d0a323e9c32f82f90b7e33cc01941218dfe11e417a82f90bba42bc2c88b2681b701fc09e80530eda140c38b8b6d007e149c61086b708da18c407987550eb21d2433d87d10fd612fc2408537040617dc281810500460f843ca82ed0b25014e261805308ca119c219813d007e01fc06d85030a4e048429b8267057e0cec25f85fd03121fac33d868b0e920514792806f03ea071401285bd0cc216a4018835d0719014e01f800f00a505165ec86311699014e01f813d00fe036c26482190a4e12540908053086a2fcc5618b5500c60e7c585823102b5014e281849517aa2f645a68ab908da014c03183e50b222c02090c5030a6e1fac3a48f77024205145aa81291535051639587091591036e22f8a01001e28b42368527144a036c074c4c9142d036e27e843506f214dc3f586d3090211fc149829100020e4c7a0407f80fe130401f807f0a3212a40748203027a28442938b9d0252008c23285190952080c09480230bf611e4347869d1d3a0be43cf864102ba33cc06d865f06e600ca094c5030e6904665e686b116e503a6261807f807e04f403f851d0bf611e433d8bb5142211b408c407f807e04f403f8bb508da28440748203097e19ec08cc40d167d03a603f813d14222ed4011807b167e04a45e6407f899204f4364803f00fe0864293849502321d6c3a487790fd614dc219806301d210d45d440e997262a845988aef064a19b203fc13d1421014e079805320ad01761458b3e807f14d41b884c30a6a0dc403f81450e2203a413384c900ba00fc60740e98a6a0dc40a287110f5e058460784650992125407480638c46018c055901681d314d40d587af028a1c440b08c0f06e204f43d2807f08ca1324099878f068a0a1418d8527051a0a743aa875b1efe1de409580a101d10a76142828d068a0c6c281904b00de1f0a0d5c7af028a1c440b08c0f0a6a0dc403f84c90d19058609e87a50f72229a03fc53506e2130c0a2871116de04f43d285030a6a0dc416b86bf08da03cc3ac87d10902058403f8c0f06f21e4a0b0c2d7027a1e940a2871116de1ebc0b081330f1d05861a2829c828b14d41b884c30a6a0dc40d584c900ba1ef40d584650a6a0dc40b082610c461dac0558477028a0254273815706a1058609e87a512fe1ebc29a87bd050a06ac099878f0a4e0a3417387c50eaa1d6c7bf8779025602843ee80e988ca0dc4074806f0f9e058417947dd8a6a1ef41b881ab0d1b038c34647c58a6a04cc3c7813d0f4a) (ReplayFast.packedGroup 6 0x184c0b287e9096e177402a8315162e0b520b0c51d02c102b6055803302e6003c0568187156227c418b83430a0609ec56187050c6a01dc08f823b0e922934050879b06be3bac1678a9e84f700cc010800f0bee421433d83c31591061e055803302e60084007818701360dac50886df144a1b1c27f80790c72279413d8a0504ee0b3c28b879b19323274392427b801e12dc775827b0142149c2a2436b815600cc0b98075037a0c7c2818420830f02b4055803302e6008400785f711521a2c1b583c9030e27921e4c0ab004200cc0b980ad06d617dc345867b1152421400783c9030f1c4c0ae8186879329c4318871302ba1c7a1b5c5f70d163a7417c88a9210a17ec294851f05161d8c7bf86130e921fa42f890b7004a28b42de84f50cbe118450b40ad815600cc0b982850f5e02b43d281bd0a0642d403a85ca83172ea43888c0e804300cc1f18033040614d41b880ab004213c40118639025e1e0a0b0c53300731c4c0c54021815600cc101876d00ea06f41198503216a1d547bf851f00fa177401c8023087608ec050853506e21e0c775816106d62f345c7834300410dae38b8b7305322ed20b0c5191f4e0bd47df40398a6a0dc474e82fb0a3a17dc0078713031614cc3c14033801e00cc01c816107920dac25f8067073719ec4fd8631161d058609f803913f600e409a8a4f0a5202ac0b08a931616098e21d82b0837f0004728865d036239520dbc57713c900e60198331050a00e40d5c2650b361cc201cc13f0071014e31a90b7035500e60298033026a05842bf8cc506b602ac25b9035007215ec7cf83210bb21d6c3a487790fd6116434c8a44807315fc01c81b7087606fa0dbc51f1efe1fa450c84f50992284a01cc51f0ec61d240db803880a704fc0078161013600cc19882851a0202ac1318135073615ec02982391c9d0e6e11c81e284c702ac0b0803306620a14680822d03c604d413142f18ea228c2131c22d05e1078e0f1826309fe2892178c00f013615ec0298e5105be278c535803f1495098e0f187d31449078e007811f0c5100ce09f803302c202ac0078135149e27ec0f180670ab62bb405887630e9218d458541e3806627ec1cd800f06ee00cc54980ab02c2098c1cd90b50e921fac18a8624816f3e8418a4033826a0584055800f05e20994033855b027e00cc52b823902ee0b4477c81812136157c27740338a3e1d8c3a48033016e28140f18b7a85e304fc00780ab02c210b411983e506fa12dc178442d949a003c28f87630e921da431443e5816e0c7c0de83e513ca15ec210c5cb21690f962dc863914490bc6279851f0ec61d2417885c7216e04fc2d542f1801e0cb41328067200200cc2f04161827e04d41789081001e05841bb4337a16a1d3c564416182c227ec0b082f10156140c19b8b0f0c4e08620b0c2f1210202ac19b8a2b02c2279469f87631efe1fa418a83e506de285a1f2c8252102290c4f88a2d142e141c119828b0b8a11842164161a10228ac0b083e50b722a1c3c88a7087cb2b243c88ade82c30cb4132816106de17fc18081f500de17643aa87491efe1fac28f8a61062b149c18a433789860bc684080ab0b560e6c178813509e50bc628f87630e921d3c30285030982182c10840ab815604bc19b80ab084204d4178800f0a6a05540d1800f13820e8421a82f30e9e1d243f587590fa203cc837852708da18c429b84810cf60f9425f842f130110d6007853509860552217c9c10b2226ba210c337001e14d427890810bf617dc1d081550d2a19ec17983c38c62068e25b805481570cdc0078535203e0f0c0d18155015642c4179840da0fa1774007853502aa13242a8806f07eb13544e040ab8156068e09f81a287c312dc4e441a3866e068c66283c3001e407c4e0896b138e167c26489b6834704fc007833707860bc41ea81a31392407c1f089c112d6271c2cf84b5136d0f86007833707860bc41ea81a3095a27220d1c13f03450f56007896e83470cc400783d507c2003c0d1900104ca25ac35389c687ab0cc41e485191156003c1ea83e193ae09b44d243d5801e400411689c112d6186c4c041a38346258a1e1c00f203e0cdc29a84f1210217ec2fb815512de1a5433d86930d160b9c17983a10c621d3c02a87551efe04ac050815d1a650e86007896a86e7003c4d24337866e0dca1cfc4c90727003c2484373801e17b41b98377896e0df21b9c00f12d60d441b4c2f30f2227621a8c00f098617b219bc00f027e0efa179c00f138d0bc6007899285db003c4db429d801e053a145c51f01460d2c1b4423b9ef6176210cc5270ae907b621d85f883a314a415841c5888a10ec53441bf855615da0dbc3210e4616e40d5c74f1575068e4df880113710586196826506c9045e12d85d081f70c5c16d8ef28157003c7e440a9862e0b6c2514081862e1d7a00cc32100f617940d1400f828e006429a800f0e3a0dc40548717185a0204054800f00321c5c61684ad001e02a438b8019022e14d41b8871d01f602ac5b641178a52192207dc0a90e2e003c00c8c2d004604f45208c210b3e12d45f340a9801e14d438e837100322ef407d80818a3a1bc43cf83d70152020207dc019001e14d41b8871d01f62cfc055c15f0156188c08b40fb8032003c0118bbd02c204f42568a11176a10bc26980fa82c3003c5e640fb8b3e12d45ce407f80de)))) (q (q (q (ReplayFast.packedGroup 6 0x77658084b3162905ce06a807f0662008436881730d5218d43aa8f7f0a3e05c609a817082e7008438187ab0bba101c1c540d5827e0084007896b20de03545c480b702e6270400c89d481ab003c010807f01be25ac66282f320de03540b989c1016e019c21e821882e7003c0b9896a81ab003c010807f01be33141798173138203544c9417380fe008400780df198a0bcc198851d0dfe19ec31883e081ab16544ea407f827e00842a4800f089204d4304852900fe2e2423580d504c618b206ac021001e112404b807f171211ac85b87490fd6182429480d50b42054627a80d78992083a06ac021001e11245c4846b216e1d243f5875b0ef201d428184ad07da0c5410782c10bba1ea203fc0210c1214a4281800f08921ce46b187631efe1d243f48635216e17643a7862d08d601bc2d08067062a121410740338c4617ec28e84d70e26114c7c483990cbd0086019802101ae0c3c06a8151216213c483e812f0bba132425b903515862b2455c807f0aa1035601980d701aa054485884f120fa04bc2ee81730c6e132425b81dd206a09240f6821107e208345304211849229c4106c34507d107b612487b707d107767ab8bb517520fc45ce417389e242c400782f3203e10320a8c02101aa04a60078535105903a608a8c7481af0354019800f01ae080c03384bf0bfa12a433d907d0a321db40b986310e2e308206bc0e9001e03540a8802300f210ec18f81cd00660a140b182450252269c83e81690cf6177400080890cb6195c3bb877b0eea3b443c3872d0f360d5c06b81b108ae0a5c5ce82e901f504a600780d502a20914011843b00421db485b81451f5e1d6c050874706ae2e740078151056242f4311822a81d3003c06a8151006613c43b690b70eb21e1c3ad87790e8e01d42fb867b063e058c122810105b60a1c14d80f3176a13041728b9c81ab00843b08032816f003c4c04095801e2702019c535012a0dc4264809505aa0354010803305ae02dc084853506e2003c1df8285025e1e3c29484f50fd21fb47bf874701d20ce40948067030f02c405641298382188c1a98117044e175c106817d029a2c6a074c0210c46025400783bf08820a143d7824702c60d5c000845303150356010809500660b5c05b800f077e1104142822d04b61ebc0b18061025e1e3c29484f50fda1d1c06b835700de062c229823e816f003c1df84410f4a1cac29488590f1d02560748021069e003c41580b705ee0be404a837d008e035207bc0750599035612f834f0c4614bc40f838110321a2204ac0e90042097c055809501ee008412f882b05f204fc05b80331456003c1c9862320b2028406a811f8a4e14da04ac0e90042097c41582f9069e188c2298d9d103e025482c85bd0906336a06ac7eb0fda1d243a3833713e219d406a8a1681ef00cc09f800f06d225aa074c00f01d2019c2e381630bda091401986050042097c142813f0b5603cc31182471d3503a60198605027e16ac3c88801188502b65b98711172100ce3df813f004200cc18b80ad001e019c12d835b0f4a140c29a8371077e1c44074811f091502b60198711001e0d6c1df82bd0e921fac3d285030a6a0dc426082d5062a02b2019c033016e1e94367853506e2003c1df80670042096c07b8ba90c6a047e3a487eb062a02ac16a40f7804203a612d8564816f2e2401040ad89560df2019c033001e12b41be40ab8b8a188c62e40818a4e003c2f689c100d72604264812905d900ce01984c30b5500ce26183510a06171c85a87490fd60c5426082108043003c019802100ce01ac1f182291f4619e41cd84be80d7003c01080670a4e00cc05580ad0e2e01ac25f85fd09521eac33d907d09f6146405b8081145a1b7c512846d0a6e1fac369847f06f203a2040c23d0c622fcc21d863500ee047c3a4823b14e21e6c05080811dd62e0205bc7d90ed901ae05580ad004200cc03580f705ae13f46a680b7031503de19c87ad025e330c0c5878f00de190a035c0ab015a08f41a180330f4a061c03580f6830f1e94281823d062e1c440c5848b087601dc08f874904761e3c3cd80a101021c82035c50300d502b6007802100ce00cc05684bf0bfa12a433d907d0a3205ce5088631176902b60108033015602b43df8bb31a9a2ea405bc43b0aee05ca056c033001e0084033852701561e9436780ad03da2ea2056c02100661b3c3d2800f00ce2f3c3c882d700d700842ff800f00ce00cc0558f03058201bc16a80b70bb1008601980ab001e00840358a93045202b44fd90b109e241f407383a3161e2c2c2ee80790346149c1f883d9160102b603580ab00662a4c010800f015a12dc585805508760592040c2cf0101059629382b0815b00cc03582290042003c2fb90850cf60f0c587406b804202b4019806b0f5e13c485880ab001e18f4382812f0aee2932035c1bd015608cc056802102ca061c85884f120fa17740ee812f216229b4538807900d61dec3cb8d1304f7132453041dd8a52147c31c8f7f17e61fa427a84c917a9061e056803302e602ac01080330a52147c7bf87e909860b5c27a879282cb02ac0568165030e04447cf4187a0fa17740de8233063e147c3b187750c6e07720b9c12f0f1d059605580ad022200cc0b28ba90c723e7a0b2c033179e02b408880211f3e14040de80ab046600cc007810705ce147c14587631efe) (ReplayFast.packedGroup 6 0x7c00180810662008404a80db0f56023409f80030afe15dc721828c81b702540108003027e280406d84451536059425b8b5c81b7007c0108095027e03543a487eb0102000c3668529062213d42648b4881ab000c50090b71535025600f80030d71020600f800301b5007e00f9081010202543d0800302a6010c31f813f02be149c14683d514da10ec4f28105056202d43f58a4d00ee12fc2fe82650cf6149452b81f714e208e40bb846d09b2046c780409580fe020600f90810006003c04087a102a6057c146813f06960aac04a832f1af2024c26486af01aa15dc7dd85b90b4d035615580b712c203b404f8972816f02c407f8763093a1d24291409f8a5214dc1d587eb01fe0db204ac01f210202043d08153027e0aac001828d0662003c04a809f0a3612fc2fe84a904ca1a441b283011a4615dc219829e813f0aac0f182330fa62b0a04ac08102a6007c00181fd0f4214d404a82c309950256040801f02a604fc1d09081012a000c0fe815f001e02dc45387551efe02c44d2833104f21872040c021003e42040018081043a12a414684fb0aee10ec5aa4081827e011c010801f0006280485b87551efe147c3b0828c808f000c54d401f86b6000c023832b003e02040a9815f008613cc26185af013e0a0c1328301027e279406a827b062a1fac3a487cb150d0356037807703ea17fc536409f8006011c0a98043010204fc526801f0006011c0a98043010227941ad84f3098616bc0af90b70e921fac18a827a810304fc06a8047003e0cac001882b01020a34070801901c20e7c04f40e1808e027c132855b003e000c195882b051a147c7bf87e902be0d6c26185af062a1d9c3c080a306de17fc5ba811f0866199411c817704150356023809f003e000c195882b051a147c7bf87e902be0d6c26185af062a02042648ab8813f020400f8003008e0cac415828d0a3e1d8c412874903fa057c2e382650a4a0d9436285e1027e0bfc18085ab0a06180c11c82d91885020600f8003008e0cac415828d0a3e1d9c3c080a30696057c11981bd0b72081c0ba813f06fe0b1c502401f808e0cac1ad8003001e17b40a9815f0086130c4b785af003e02dc141855b04ca0bfc18089a5027e25ac05887630e92209430189d8803f003c0238153039a04fc4b5815f0102003c00180470bda054c021896f039a04fc4b5815f0656130c1ad85af051a0d2c293845307ae027c058812b134a02847ec837f003e2adc7e7805b02ae1f8c202409f88a6003c11781bd05e617b43b187670eca1d243ba87810fb6412c037809f134a03fc1a3874b07b602843098fdc813f0c947ec84c903b1011e023807f826a014e0018a52808f000c2da8021001e011c54d8067171204fc1468a010a3e140c7bf87e900a5011e0018047027e2802023c0210a52000c2da800f0a0642dc3aa87491efe1fac28f828d069e097c41582f705f2188c82c80a102560d24597804706fa014e18a83f68043000c007899c8033147c7bf87e90a5215dc05a83dd0b0d000e01080030e36006438c800f00a61e9c00e862f0a4e26bc29a871d099e2ed43d58ba908761cac508852103f23c4429b87e91efe3e7c2bb80b115f2070c5b940198006008400780530f4e007431785270e361eac29a871d099e0064189807f08da302421d872b0a6e28f43f589a70da619ec23f83790565014e010800300a61e8c09780d50e32000c00789af088a008402987a30a6a1c741428a110a0642dc419874901421fac04f81210345027e0078003135e008429a871d0e3618cc26482f5173a027c18a862e81ab008400180530f4603540978a3c81ab0064010800300ea42dc3ad87490ef21e6c18f8bc90492058c07080fa80a7035400780030e3226bc2228285039a008438d805302d2058c00085350e3a406483e83ff0aa105b608a82ca81ab0084001871b00a607340078273050a07340b4844d179101fe0108c1c80a7048c29a8003053900660018021001e1ec2001c13f02da00645c489f1003201fc01086e3026a2794198828502da2e2468080d5001e14d40b1800305a64064000400380fe008400c86e3000605b46628a2d01aa28f42228053096e28c2029c52909fa14dc3f48f7f0162070c502401980fe0cc40b6834f01aa06dc662813506ca2e2411681c50032293400780530e921fac29485030e0a14da00cc0d5036e2e240e28503004207742228165003212dc5fd41dd981210ec0b284b71851071603f8cc50662147437f867b03da01fc19887030bba035403a87fb216d06de281807f0662035401081b70d5207145c4838a838b18d43ac87870eb61de403b8321048a058c00c87a903ae1774177909d210e146433d872f053603cc60d41b780421c0c3d585dd071601d43fe90b682e713f40db89fa82db05b403f80210dc6331451684fd026a035451e89fb13ca11142bb416d81aa01fc1ad8021001e05cc662813503ba0834107874f0e921fac281816d038a293400e90350a6d05b63a787551efe140c28f816d15260864033420f85122c3c5f986350eaa3dfc6b18a70841b0084106858909da29b2106d0b70eaa3dfc010800f0a52147c0b682b083bb01fc0b98cc506621eac28e86ff0cf607740f6cac90c6212dc56741dd80fe0cc428e86ff0cf61c0c2ee8173198a035420390b70eb21d243e887eb161e18c40ee830d09e9)) (q (ReplayFast.packedGroup 6 0x1b204cc003172e2ad42268b46812f030406280cd1b81025600189a912fa08c44c5406d8006265c4d482dd1399006e001801f003601b2049c0031e423b447518223051e2cda02ec13f004e076c25b805c811b000c5f0405d82820dc402e852100d7000c049405d800626a44e6805d0e16273a02ec003135227347d1806a804f000c0468141004e0172046c141001d022e6218bcd0e1e30fa024c70b0e0e2f2200ecbcf0e2a310200cc52d09f1003e03e813f000600cc023800f025e29ec5c5824f0091003e0018047003a04bc019801b1a1e29ec295800f058a2b5c16d816301f61e647bf8cb108a633ac046400f80060074023800f006604bc00d8d0f1806006456b82490bce0252021c3230a16179c52f82ef0e4d003e001808b008e30ec0978003003a27442908d0f14f6003c5c5856301262b5a007c00313a2003c56b8249008613c483e8c030bba025603c83e8801f148420a800e812712a400d408b825e000c019808b18722f1461d8a7b00362b5c16e8d0f02d214ac44687990f3a3dfc3b88cb102c606e45f08457011b00040618dde8117000c019801d0672070461d801b134e17f4171401d82820072041c70b16d90076001801d00fa009c019408180060dea03fc07702a901f60018b6480ef000c013406d939a01ae38a89ca803b04bc00e40678e16308202ec1410065008e001802280a7000c3a0404780062f1200ec141003a01160018b1c803b050400e8033000629ec1a18d3f1efe1e6407d4043806600de001801a8067000c4e8402382c62a72010c7750b09007e001801b135100760018141027e2f1200cc339021202bc311825b03820d4c2eb811702fa01140a681f0801f14840e0833902120d4c08685d703de020c0d0817b01660802001c01d001e000c00c80230f45003e007801d0252010a007c12f006600dc7c080210032007400780470e2e2a145368d79024e12dc21d8a4d003e2792021c033006e1e847c080210032000c021815f0a4e014c38b8a8514da29c46bc8127087605cc1588a4c80a7000c02180478032007452e40378006008c00c8052804300cc00e800f0a6a05540108d79072e049c3f987a10bba0bcc25b84c900aa149c25383f48067000c00e80190f1e008e42c804280330074001800f0a6a048c00c871b0e3a008c307808a8047000c00c801d167e14d438e871b024e01b200fc16500a9006600c8433003e10ec0118033006e3e042648646806f006400f843b0046110400e87928067008c00e8003001e01745aa84f10f5617ec2fb88a900661a2c0ae8ad880470074001853506e201fc7c08022803f00740078535077e05540108d79072e0cbc09387a106e612dc02a80930d5e00da00cc123003a003c29a80670032183c03380191f0201dc00e8003001e008c27f801f040612fc2fe84a90a361a4483e84e50aee0894146401f803a019c00c8f8100461e8403b8529000618e403c828d003e41f419a85dd0c42011c38b8345049230842c683f1014241245f3404780ce007c83e85dd00323e043d083a300ee0cd400e802300f214a45da83f107b22e7200cc06700ee14a400e800300fe0064187804700d6007c83e90b10bba2d545ad807907e20fda035c003003a01fc0338019061e003c27880328033000c0338077051a01f403581cd1f460062035c003051a01f4033807700d6026431b86da80ff063459f407d80ee147c3b1874900ce13c43d580d480cf0074007853506e2019c1bb406d801e170a033c06d003a019c0c584ff0006017429a83710a5201fc29b87af0fd2096c7bf810f030d01b600e8067031613fc001806d00ed019e00e800300ba14d41b8800f00ee01f404087af00ce33ec261825b1456043c30080ac810301dc03e801d0a6a0dc4007837700ff0074001805d0a6a0dc403b8529056201fc3d28345036a130c056847105ad01fe03b801d0006017429a83710a520ac43d281b5098602b42d7860080fb0074001805d0a520a3428f8f7f0fd201f43d78cfb016a1e9203ec01d000601740af828d0b7209bc6af87a480ef00740078535077e05540108d79072e0cbc09387a113023abc1b983a1069212dc04f805480db15dc146406b803a000c5998639152900de1a4800f016d007e0079067003b020403f807d072e01ac03681350fe617743d0835b001e007c00e903514da3e7c538807707e209ea00fc01f010201fc01b807d80d6007c0b8406d80d6003c09a896e80d7020403f801f00fa01ac12b8037865e12dc211827d0fe60e5c01b86970d9613240e786ec80d701fc035808100fa40cc27d8397003e000c14687010aed01ae040807d001e01fc093896b00da095c1cb89c10a5201aa036c00f00fe007c040807d072e01b4040807f001e01f4001828d065e0d2c0af903309f613444d2407d8a5201fc04087a1003e000c00780df027e1b8c03e838b09b62e2438086a9051a0cfc046407d803e01fc040800f01be04fc37185290de20cac00190b70eaa3dfc28f828d1802091404a84330e0214740f587030dfe1774348807d034206ec175838f02561af405080b1081e071a04ac01f001e037c09f81d10dc5023622a85768103007c04081350c11020603f8081003e025c007844906b6130c2d7800304ae0a3430580d68103003c00f84490a52025c23584c3027e16842a488750e921fac0a8407f80fe) (ReplayFast.packedGroup 6 0x27c41118f90807f062c010818c802701dc07d86f10662097c12e8d0118020d8401f81810306004c00a85570aaa072a01fc07b0172026c116810d1c9a05dc0fb81f1007e05c2086c02302ee39740d28da881f702e4048c13f0035008e01181f480a7035c08e80b901e2420408680f1023a035c02990811acd014e84080b900ee006c113810f00a61eac016803104460d7c3cd807f8e9203ea029d08100ee089c05c908500fe014c3628091005a3ca469e826a821f42040234031806204c4190818681db03b411981d080cb043c105817b02a21434032407b817201ea040c08102e5037e09a80de823b035c08bc069006500b6127802c80f7159c03d815e81f704a436c81d880e301c42ea40f580ee0222078c03704622752068c25b1f65022600d814e80f3153c0b7404f82e6178c5b440198a260f5c00c404380fe0152010c07d008602e400d811d028a058c12480211992022410740218172006c010811d028a058c124831f0eee1dec3ba80fb0ede1e1c3dd87970e5a1e6c08b804f033a0a52027c67d0d0e14140b1812100f203d4078847d0386049c03084371a260ef40d983ef01a2177c2ce804f07a616ea021c0b90036008408e814502c6092418f8043041e02243bb87750f0e1e6c14b819d85d2223207dc7770ede02e400d811d028a03ec261810e81f702e400d81b90982049a044c0b90036008408e814502c6092418f80790112075c2ee82eb01f61e6c3ce87850e8e04041ab81270386045c28c819c83871a0c264810e823b02e400d8131023a3ab43bd411d8172073400d802d012a01e401081310a1a047407981dd063e02240eb8cc90bba0bbc0e18519063e067414b8ead0f15067633d8478823b0c7c139811c8043008403b80b9003620b2010c3df039a02e403b801b0136089c03c821d04d6080c64a8c91033a061c1a1814f0c7600820cec0b9039a09ac1ef809b00f20b34758819c84071ccc16d80e0804301e40de8021030e046c18c850d09d206942014021837a01e401087430efe033c0cc8206821b01dc00d407b8566080c03d810c856701e403a811e806b00d41f383b70192221a158ce850cc50aae378801c851301d45034287850e0a245cd429f97d21c2c5f3429b9e823d141d68e0e82ab011c1a1804481ef08b411c80f7042102de37780d680ff04d409984b7096201fc0978135096e04cc25884b5095a21641b8808d02aa00dc14f829b0262068c0db81dd030e0c8405b8722853704a404f829a853f1bc409781330a62042c1eb8453012214741fe871308510a6e18d804500fa076411e83431631084e14d81f6841b08741068237042505860488160820b06dc0828cf703e1085610a812702b6078a14dcdcf03e100462fe82bf097e1a2c008815d0ffd007e099801e835f06bc6f081b11dd906be0d381a51c49065e14d856b032e06ba14ec3fd13050a6e2b5829b076e0ea4712429b9c3a0ec47a8428f829208fa146c3410fe10a2e08c8bbc85131c545f342878e2a2e72141cdb90d690976022825f006e097213ece4b1c8e06c46d2427b80ee00ca12ec25d006509ce3ad87590ef21e1c394426f8a263e22133c4630cd1001618580050545027e023807f013e022a131c57d0b0619a211fc069028e0dc411f8333028e01a46be847504ce117c6c486d4816704f405942578986076211fc13d028e08fa118c1470461093603480d6847f01a41b884b7016508c60348474845704cc05740d9876e08aa001c00301b101a600180688437000c10d421580060852115c003070908a6001878c844f000c47d42258006324a111c00315a108760018f3a8433000c20942138006262a108c0031519083e0018a34841b000c4d4420b80062ffa101c003137507f6001844a83f3000c57441f78006280a0fac003165907c60018b7683df000c5b841ed80062e1a0f5c0031715078e0018bd683c3000c5f641df800629ba0eec003175907660018c1883a3000c56541cf80062f6a0e3c003184d07160018a508387000c5e141b780062e8a0dac003172d068e0018bc08343000c45e418d80062a5a0c5c003169d061e0018b3682f7000c5b0417380062d8a0b8c003153905a60018ad482cb000c524415f80062afa0abc0031551054e0018ac682a3000c569413180062832094c003146d049e0018a148243000c432411f8006287208dc00313fd045e0018a26821f000c519410d8006259a084c003088d04160018b0481db000c58840e180062bca06fc00314f1036e0018c0281af000c61d408b800630e2024c003168d007604580490039035637986f50049031617a90288167000c0a48069187602cc001814916ca28dc6138791183102ce26180b2816b000c05a40b78faa121a05ac06906e102ce059814906e102ce001814900d102be0018a7a815b000c56b401b804e076c25b81410035029e6fd8f1f0192398a04cc0c31d1d02560018aa902c62cda049c09500060932036c003014d00c60018ca4805b000c55482451351006e1b8801b004e076c25a84ad134e42ec806401b86e2006c01381db096a12b402e81090de2148419e816903be269c83e849f2176027401684730ce601b40188213088500c604c803107fa188c208813103c101b6036897104d6024c6fd8f330131027e00182dd16c901b6001822317820b7c59b4031800600c41c68223219a))) (q (q (ReplayFast.packedGroup 6 0x10ac09284c905963f8c35d82f5074a3f640048fcb0782197a0b8c0a704d202d2054c30105ea02a20b7c3a703f905b61d38fea82130e9c084401187720042030c0610021058621b801082bf0edc008415d876a00420adc3b3002105661d88010828b0ebc008413b875a0042096c3a90021049e1dd8010820304040b04099879a0262012c4f1004900b605c802c81b31284141402f805e0362031c45f00c5048617b827e823f13dc0ac401b8172006a002c2fd0009024609e809081ab03540e940e7981a1c2c60740c1848608dc10840a781ce03c204cc4bd1d09025e04b80c1013237ea04ac0a7012a39fa046c56700220a940a5808d04920a22046c14b15460d7404640938d42024c85c8e3e823b093c129823915e904562d885a50091043e0468010820304ec03440e980d209ea073c62b006e00cc03484750c5608a2069c0d318421a145b640d38cfe1a045ad40d1849e0a2a05fc9d913ae1c2c4d74095819a031c7354093818602fc6d6408d853642cc70583b11e7d01fe13186b280930f440cb8010807f0de4008c08d0962004201cc5ff04cd009604284630bf618642fb85150a5a00e2008c08d026e009401f8011050e2f92008c025173a29841a2803f011a05244db8bdd0022285c0248011142e0c6c5f3808d05c20a7c12780850bee3e041af8ab90cf62d343cd807502c61dd43c2810080930c6c5f3834517aa0474087872317ca1d547bf8623016232d45ba80a106a603443228ab8807f131c046402582960232008c1410119003e37b862b001e131c009400f898e004400785f50bd6045467f86590dda19ec32d8cc50bf60cbc01284b7099236e416587e7032e285c02481e30c62073a012c13f00230044034832f00350046034814f065e003c2fe80690bf617ac2fa835502da120c04e817d211a09ac01f400f801e024c03f82bf012a12a42708ca1004a16f432f80850ab641f425f830f02aa00443d5822d0d2a0cbc1e284b7099205b43f380d3042a06d2069c38d00fa0b6c0234093801e01a42348f750dd6197a03fc0950022003c03f908111523a7417b82f505f24114069802480ff0044116907d0d2a0cbc007809b0126197c21980e91f4e13ec28a803300f601fc12e8135024209f203fd07d01d23e9c28a80e7012a01fc3498025001e024c32f8011024e09ac08f817d082e0802093c02501a60d540a740e981ce025403f8693004a004417b82f50662034e074826a80ff003c049865f086641f4008822d0d2a0cbc1c18f7508f2137427084c9006601ec25b90a508620284069807f0e85039e00780930cbe0044073838308f20be42b740e7801e039c27085db060e0c0437382c8824301f409480f30476028c0ef40e7801e113c7d34093812a004400785c10b7a009420c8092812b1a2c21284df08f1024e13583530392176c27084791f4e1b9417b82c8802341f4197800f19fe19840088eb101260254034803e812b16f42e0800f0bee3a7434582f90571024e007845b0cc900fe04d8033005a00fa007c6f70c56131c0348013065e003c2de865301ce33fc04a80110125025600786eb0bed024e019802d1d62026c01fc07b007e393c04a82db1cc5003e0078093028a421a049c6f70c56131c009800f20fa049c3348069012609ac09082170dfa0bdc6c940938dee18ac263801300d2003c83e84bf09521b9c26e814f06aa0b2c33b812c801f1bdc31584c70026193c67f85f50bd604542fe85fb065e01a425b80550dda003c34581210066026c03d821f012609d2093c127028b1a2c349815c824f193483e86f70c56421c7ba80690026106c775814e82431a4c271411f8b7a1aec310817d0b650476315811d098e00da08ecbe70e2a2f92087cb011b9e1d243cd87551efe0c6c1a2835b017208f469f835f00aa12c404f410d9f12040e20f82a2818b027c02ec0fb00ba00da054d0690189017609f832d04ca40040f580b9026a0cb413290010152022c03b807d00ba04d405784b7038e34ac12b405d81f602e402e812881f7051c01940f780661b3405480370c56004c37b813506e102a609480af03d600cc03b807d04da071c14c84ad03b1021e22985c880cf020c03386851885019e60f808700ce1952041cb6b010e020c32a40878296086a029ced30df23b5a018c31d064e055a009c0d7023a03c4029807700260cec0d5811d017203c406b805300ee004c02e803b006208b410681c10e6100ee01d81870636046a01dc317064204c2018c0f1023a035c02980770172004c02e803103e206dc08f818b0682056c04381e08063047402980f101ae01dc05c801300ba00c40fa81870236373c3ab828c806303c408e80d700a6004c05c805d0062096c054803b025102a60f7821303f21d243cd80a880771c8c3a4879b051a011a018c0f1023a035c0298077044e02e4009805d0bfa00c40f982711cc62d7c77a8f231e360fac0824031844e157c018810303021a6a018c33b00761a92009c0770172004c07b801b044e00b4018803f013601ec08682cd1d62334413a40f7802601dc05c8331027e340404d807b01f605c40c689f105a220ac07b8e6281f701dc009813f00f602e404d83311a020914166818b02361434192813f02360cc46808e4f026a1d8473181c50e6606942f44013845a01dc07d801300ee00c4113810d0042036a086c15702be) (ReplayFast.packedGroup 6 0x242046cf2d1c0204ec79840759b9a05146e4407380ea01cc0af815d1c2101d67a08e0f00223d22039ce0b024e3d0a038cebd02be3ada030c13b1d71000e0a48002802f005c7b28e2f02763d6a02dc7c7055235542e64017802e3d4c0ac8e1e802f057c00b405382c202fa027c0c101c208bc0ab404d826600ca025c0011d62414457f8e0903623cf2023c66f186500e626480611b5500be11c82450421001e00384c5017209ec03e8007098a132426080b9096a009c0178055049e00d609881a310020772017c0b9000e12d401384c10992131402e803501da09ec0228233005d00d601a80b9000e12d401384c504f6017426084c9048a00be0a98151005e27c201ac007098a12d405c80370ec20df2017c8010319001e003802f00ba0914056402f8296001a013c02703b500ae710812d1c51007e7ae8f67027638c200bce27025a38ba003c0070172007c2588055028212f400b822d049e0184015853d0a76025c04a82a91fa607ec20f8f888057064c25884bd0a7a0aa420f802b00963962015c4bd0552107c29e84c70f8e11bc2e69043022a04646fc4007803e131c25e8017000e018429e8e2f1c2a032c0d6819f1b6a38d40bf8de8800f00ac1278253048a001c0178683152a02145b4402f955a02145e34007848a093c00380851549005e00b801f8172007c07a40298172006c0a74017803e08b425e84b1098e050429e853b006a00e400b90bb1aaa00a404281890b9e04546ba40298d8a14f405c822d005e03443108f810cce0ac404d80bd1336023473d4017845a403400b881b005d005e11681c11036005c090802901b2012440c8d7480531eac30883330219005e05c80170f56007200bc5dd005203642a38049067617cc1d28691002e00242af80a8807302e4116811d12e20d6404286111aaa0ccc80686690072053407780a5199900d626384b1097a011c026833304f200d4081811d010a34bc06782cb024a0122026d0bb0c2240342b881890596012e3f38048808f02e4116802f12e20d4c01a90bb0c2240342b8866905920a0404e403586a640e411a8fe28057093c32a401f826e04d400f823d008d007e022802b026e03c412a8135003d00be1278253048a2aaa015c137005500b635880d3172100ae09a8fad0059001e1278253175d00060008ddd1da206c476440019bba00d40268ecd005e00041e7813b1d963a6c76480070056012c76b82a90522024408d404b879e1bac247805a805700bc000804d1d9a0f3c09d8ecb0796001c1fd81f31da63a6c75580eb1d9200d40158e4f0096014c02786eb00b7016c074827b1aaa119439d405b8dd642ec308873b00d20e1c04f404f9d923a6c76b82a90522063403a803300d2119402740539d9211ec2478ed705520a440d080f9031a01c43a64007809a3b340178001079e04ec7658e9b1d5603ac764803500560f2c727804b1d0a0f1423d848d0912124c76b80910522068408d818b01f201cc003403580a600be0268ecd02b21314053804d1d9a05641e68ecb0c56171402d8e83006a393c01780b901ba01dc0618c4f0f661f3408483df0122026c0628ec88187165c2ce8ed50cee3afa017c62b005e030c769859703a900d631580c9006a14fc06140dd809a3b342628158818718ac0ac816f1fca313a02dc62b02b2012c061802f02de3b4c3e4864b1fc23b542cb816c809b0f1c0268ddd00b60374000815f1d9615f481684af0976096400486b281bb14f4026405b878e377402685cf095e1f9c30a40538a7a0002026c04d0002014c1e38ddd02be40b476540539d56168c3748ec91db20adc0f582cb00b63cd2026c0dd009a1bac02980a7001e035a026c0a7009a3afc02d873f1db2022c36b8ec8809b0f1c2d184170ca203747698ed50ba618ac7558e83009a16641028617101e1d4c0bc82af201a014c00940dd8cae029a067cd170aae153205bce351ede05647b440818dd60a9a037c26900de052c019406f82960196037828501220194037825d016e0c8c06780810251033e13280ac816f099403780af82c602b2040c0750f9e34dc63e406f84d209ec03e406580ae4204134808104ca015c8408169063e058c12e828500ca1f3c3bd875d0ee63dfc037820f209613346b180de80df0a14048406580ea02441074057826a052c057826500de04fc2b382690136097c0328da71ca206fc0d881990186395472680571c71019612f826504d204fc04d806f0ace097413d8363043237c40b58eb11a02002c03280611b5236b40cd8db080cb02dc134813f04f60974132806f0ace026c11684570992024c03e82df00c902be0a5826500de04fc116825d00ee01b41a580a3015e063c05681bd02c6081c08d8dbd0efd02be12e826500ee01b4051813f00de159c11680cf0e861d2409488a7015901be0a580da80630ca419389f08007029c13480af000609340f58261051e0554018806f038e0374295822a81bb011411580ff1ad61fe2057c0a704d2011a037c4b702e1000e09e80a704d2011c09980a704d2000c0b8826102520554147824d015a02bc02284b7098607940e381d906ce036c22f828f037a143c09587551e4a01bc06e864f0a221562095c45f08da0a3c1168f7f0efa1f5c09580a102e6184c329864f0a22082437681750d5e0a8424c8ab70722090206ec0dd02e7117c25b8261051e)) (q (ReplayFast.packedGroup 6 0xda00bc03b009e016c805800900ae000402280250062017c00b80670552107c0f3810f00a6023202fc031202a35548068048802f005c746806c80b7014402b8001009e00ec012803100b6017c2a1841f0936197c154882300e3019c036c0b700da056c0a28e2e80db389c0938f6480bf00c4024801100e61f9c1d285ad00420b2c02ec2b7171d016e02880570002013c01d8045004a00c478487e5021e00b4029808d218e016a029c031000e4072016c0310122019c00b402580ba01b404d40018d9a012c01a805100ae003c00080250fce01d403885a30fca024c02780270abe0a940228055013e0b2c016805300be1b5c7a5409384421732016c6cd005a02263e385cc805b1b344ca8655005a024c05d81610111027e028804b00e21b3403cc07908dd01c603a80010096014402b800f004a1f9c01a802f0d9a01c42d680790bde429436083030dfe157406a841d0cbe199c6a181e9088501d6000804b00a2015c0078025013e0144366904f00e3012c03a8070813f00942d1900c80bf014c05d80be804b0094024810f0dba1b5c00b8edf003d00960a18e850079000601a8043001e014402780270096015c012800100d201ac02f800b0f6a3a3401e40018fce000420f84430fca002474640019d8600042ff900b074a1f942d6807180e61b5c010405f8d9a012408786dd00be005a01ec09d0dc21b7405b4033806600f4200907300e20034004829c811f027c0478dd4813f027c75d81271d7101861858305057500a60148eb500c2375a014c02902b2057c759409d813a02847a281271e8d02860ad81591e91023e6ec81451bad00ae015808f1d4e05647544097805e109a047c02b012e049c752401b80363dc471b81591ed501c61fc8db88023023c0388011024e3ad2014c0291ba5002e311800a813f05640ad8ebc813b383c70681451c21013602680bf02c20642046c08d013a04b40af8dfe813b37f40ac8f2a80a7014c0264037806600dc7c440998062173a01ec063003200f4359854f0a960e741ba407580ae01441c4402b80ea372a00dc01b1c52049c7b3401f803e00ac0af81591ea9025e0ad81451b95025602880310d8102463758610811f375c6e9815d1bb1022e5bc8ba714422fc4605808f16a5022616e8250810f021c0448e79018e38ba044c0cd019636d2043ce691e72032470440859c8a3a5c0648dc680bf355402f400184de0002040cfa9000101f604c8000804b0094000407ba0e2000200cc019000101de2b0800080db12e4000406b83fe0002034c2b5000101967ba800080c70394000405d810a000202bc4bd000101462588000809f0524000404b898a0002022c14b0001010e09b80008073116c000403788a2000201ac53b000100ce28980008063131c000402f8a720002011c58f20e5008601080231c62057471b40238022057c7b840219ebe38840938f5c803705140ad8e3080270584736400f8a7a0002001cfb90003029c0078033047e00bc01180210026006c007803308be000c00080311aea09e404086e905ea3f0a018cab7024a01247e580091f8d00060108013009e003c0198003000200c40d381a51c06008400d802f00461ba437590428063008c0108013001e00cc22f8003009e3c7c000869b1bf604940d48f1d1e4217140ac402f8042003c0118033096e02ca009c00f0066008c25b80128047003c02280328043003c07d401b801e045c1b880a7001e00cc22f823f00061dac0278fc10036000430381a50d35006e00780330ed6117c7e0823f0006132400d8d75001e00cc1258ab708be000c2e0846f0dd6338c043893709be3b0a00dcab7009e003c019800300a206540828d7502be0f9c6718daa8027000c0558062801f003c00d803700ca010a007c07700fa003c045801b000e00dc02b807700ca1a04057804a801f12dc00d8135006e006c02b807700ca003c311802f002602540004013806e006c02b807700ca42343568eb1007600e4334845300f5003e01b801b00ae01dc0328247001e00d40b2806d0041003e01b801b00ca015c03b82470cca177401b862b00ba004c00780b906fa006c02b807700ca001c09f8001025200c403680230a1e08940f280ff01623a1c3b18749104a31f437d82930319017601b801b00ae01dc032800709920174123800100da00d433286670af2400423780e280bb00dc00d806500ae01dc05c813f000e188c30f805d0cee06146f8900b000202f401a806c80bb0d34778405780ba006a014c12d1ba9006e03b801b005101360738ba8808b01a40a38370807704f4048403588be116c01a8091025100d622f845b08a600ec01a80430dde00cc02e8077000e041c2198111065201ec04d85090f9600e405080a30eaa01f4022862320b206ec026822501ee0ab413b81ec809b416417c9000808718ac0098cff01ad00d622d80348077114c22f845b0066015c01ac12308be0222010c2450001006e09a803506e200ec019801b006e04bc019851900d602b43d0810b0042036c08085f6807704e405a80358986006e053804d017204d413d80330036022404e807d007600d4021403b84f600cc003801b0076025c04e807d013e0554094835f0f361d243a781d8813b09ec0ec807d001e09ec019801b025212dc02a879101ad025e42c808984f6022204ac0ad02c601f2048c14104f6) (q (ReplayFast.packedGroup 5 0x162d68fa700ca42947de40038096000401880090b9e003c0178035008a0aac02b805100920014001800d00161172006c0650102011a005c0230802003484740038092107c01580031b760aa2001c0030139001602b804b001e000401885cf0092107c18482fb05460012001c61100da00f40014005801200d402b8051006201140008005003900260258001008a00c4155805700a200242e7800f005e008400d8389006636646c6812719010026028804b00ae0024005801300a2012c018800f0012002c3f382cb002201cc15b839480271f9c20f8442801700240228051009e0154007804b00ae0274024808f083e125c0d740098096000404c4007894a0054847400581fa1bfa001c291010500060258039009e00140018001006201444e4800700de010c01a896d001200a402480ff0cb2002c4d14009800a0004018804312da00d4028802712d2001c4e480570006005c00980090cb2018a005c01f017d002620f89c3011e00ac07f80f3134626647ec8f81055236ec0714007800a00c40218001008a26b402b80030012001c03f87ef001601a2004c005000200c402289ad0006199c035807d000f02341ae810e800b000c02b80170172001c0218005017a023403f87ef001601aa002c035005e014400280030002015c01880090cb2194c00f8689085601f4729802d0b160b2c13c8d2e803f3e9c0328edf01c5002601a80030002015c00b804900260f5c205864f012d001602880b9004e001c001800100ae00c400b80350012107c009801f1d1a15f43cf8025000a010415482a30d460bec3388018804b000402b8031002e024403390cb010d007e362809d0036017404740138062117403e81431d3e01c2004c6c500520124087808d003e0adc32c82f116fe10240128b788007000402b8031002e0144004804f004e00d40098037000601cc00886c500420bc415b8b7f004a3b0c5bc402582c200fc0b34003804a016400b805100ae000400a804f005e00d40228037022602f400980090fce00c4165858b00c216b4847800309f2025420e811f0cbe237c0f4804c806f00c44eb40138012005c02880030b460094027804500aa00d4021802700b21f9c1c8800100ae00c401b8093006200ec04480bd0cb200c4048808b00ce0584009866b010900ee0188079059500de4e1896d12d211b41f989a30596162c76f907700f626640338630804b01443f283a50b5a002401080510fca0e942d680090fce0004018801105960174039400980a21f9c02b80170712107c03b80090fca110a00bc05100ae013c01d805b0012157c80585ff002e1f9c01280371d1a110a012c5ff083e) (ReplayFast.packedGroup 1 0x200c4028804b008a0aac01a80090006015c003801d0b5a00142b8807b05f60cec85280190aa5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30719 : (runProg 6 (evenMask 217) (s30719,get4 s30719 0) p30719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h103 h108 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30719 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1158,(R (R Z5126 u63 63) u127 127),Z1158,Z1158⟩,⟨Z1967,Z5809,Z1967,Z1967⟩,⟨Z2777,(R Z6821 u68 68),Z2777,Z2777⟩⟩,⟨⟨Z277,(R (R Z4251 u63 63) u127 127),Z277,Z277⟩,⟨(R u93 Z1293 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2158 u44 44),(R Z6022 u68 68),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2959,Z7082,Z2959,Z2959⟩⟩,⟨⟨(R Z536 u12 12),Z4577,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),(R Z6406 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),Z7573,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4812 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1737,(R (R Z5692 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z6592,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1195,Z5162,Z1195,Z1195⟩,⟨(R u103 Z2019 103),(R (R Z5851 u63 63) u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2820,(R Z6846 u68 68),Z2820,Z2820⟩⟩,⟨⟨Z300,(R (R Z4368 u63 63) u127 127),Z300,Z300⟩,⟨Z1351,Z5454,Z1351,Z1351⟩,⟨(R u108 Z2220 108),Z6062,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2991,(R (R Z7227 u74 74) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z722 u74 74),Z4655,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u29 Z1506 29),Z5582,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),(R Z6452 u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3320,(R Z7637 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z1001 20),Z4840,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z1809 103),Z5719,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4007,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1211,(R (R Z5191 u63 63) u127 127),Z1211,Z1211⟩,⟨Z2048,(R (R Z5871 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u64 Z2854 64),Z6893,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z359,Z4451,Z359,Z359⟩,⟨Z1401,Z5477,Z1401,Z1401⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6126 u92 92),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z3046 u127 127),(R Z7490 u92 92),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4707 u63 63) u127 127),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1554 29),Z5608,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),(R Z6496 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3392,(R Z7689 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4875 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5744,Z1847,Z1847⟩,⟨Z2665,(R (R Z6737 u68 68) u92 92),Z2665,Z2665⟩,Z3674⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4156,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1237,(R (R Z5276 u63 63) u127 127),Z1237,Z1237⟩,⟨Z2068,(R (R Z5986 u68 68) u92 92),Z2068,Z2068⟩,⟨(R Z2888 u128 128),Z6966,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z389,Z4527,Z389,Z389⟩,⟨(R u20 Z1431 20),Z5516,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2315 109),(R Z6272 u75 75),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3070 64),(R Z7516 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z883,Z4756,Z883,Z883⟩,⟨(R u80 Z1640 80),Z5644,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2517 113),Z6540,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,Z7770,Z3460,Z3460⟩⟩,⟨⟨Z1122,Z5068,Z1122,Z1122⟩,⟨Z1925,(R (R Z5782 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2748,(R Z6797 u68 68),Z2748,Z2748⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1170,Z5141,Z1170,Z1170⟩,⟨Z1973,(R (R Z5813 u63 63) u127 127),Z1973,Z1973⟩,⟨Z2782,(R Z6826 u68 68),Z2782,Z2782⟩⟩,⟨⟨Z288,Z4326,Z288,Z288⟩,⟨Z1310,Z5420,Z1310,Z1310⟩,⟨(R u108 Z2164 108),Z6046,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2967,(R Z7096 u92 92),Z2967,Z2967⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4595,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5557,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6416,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3276 64),(R Z7578 u92 92),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z988,Z4819,Z988,Z988⟩,⟨Z1760,Z5700,Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6610,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1199,Z5174,Z1199,Z1199⟩,⟨(R u103 Z2025 103),(R (R Z5859 u63 63) u127 127),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2835 u127 127),(R Z6854 u68 68),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u103 Z333 103),Z4402,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5459,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2270 108),Z6070,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2996,(R Z7266 u74 74),Z2996,Z2996⟩⟩,⟨⟨(R Z747 u16 16),Z4668,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z6460,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,(R Z7641 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z1005 20),Z4854,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1819,(R (R Z5724 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R Z6718 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1215,Z5217,Z1215,Z1215⟩,⟨(R Z2053 u39 39),(R Z5956 u68 68),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u64 Z2860 64),(R Z6909 u74 74),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z366,(R (R Z4467 u63 63) u127 127),Z366,Z366⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z5493 u63 63) u127 127),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6150,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R Z3050 u127 127),(R Z7501 u92 92),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4715,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1565 29),Z5613,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R Z6510 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3397,(R Z7706 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4893 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1855 108),(R (R Z5749 u63 63) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2676 u84 84),(R (R Z6755 u68 68) u74 74),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4176,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1247,Z5281,Z1247,Z1247⟩,⟨Z2076,(R Z5994 u68 68),Z2076,Z2076⟩,⟨(R Z2892 u128 128),Z6979,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z402 u68 68),Z4538,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u29 Z1473 29),Z5527,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6354,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u108 Z3086 108),Z7523,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z927,Z4765,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5649 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6552,Z2522,Z2522⟩,⟨Z3465,Z7784,Z3465,Z3465⟩⟩,⟨⟨Z1134,Z5096,Z1134,Z1134⟩,⟨Z1940,(R (R Z5788 u63 63) u127 127),Z1940,Z1940⟩,⟨Z2757,(R Z6803 u68 68),Z2757,Z2757⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1175,(R (R Z5147 u63 63) u127 127),Z1175,Z1175⟩,⟨(R u103 Z2004 103),(R (R Z5842 u63 63) u127 127),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2786,(R (R Z6833 u68 68) u92 92),Z2786,Z2786⟩⟩,⟨⟨Z292,Z4336,Z292,Z292⟩,⟨Z1323,Z5429,Z1323,Z1323⟩,⟨Z2179,Z6053,Z2179,Z2179⟩,⟨Z2979,Z7110,Z2979,Z2979⟩⟩,⟨⟨Z671,Z4607,Z671,Z671⟩,⟨(R u93 Z1498 93),Z5572,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6428,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3280 64),(R Z7584 u92 92),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u20 Z993 20),Z4824,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,(R (R Z5707 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6656,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1203,(R (R Z5182 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u103 Z2029 103),Z5863,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2843,(R Z6861 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4419 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1362,(R (R Z5463 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6082,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3009,(R Z7323 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4691 u63 63) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1530 93),Z5598,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),Z6472,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3352,Z7652,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z1009 20),Z4859,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1825,Z5735,Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R Z6725 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4046 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1219 20),Z5242,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2058 103),(R (R Z5964 u68 68) u74 74),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2872,(R Z6948 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z376,Z4476,Z376,Z376⟩,⟨(R u20 Z1415 20),Z5499,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2300 45),Z6158,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3054,Z7506,Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4720 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),Z5621,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),(R Z6518 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3427,Z7735,Z3427,Z3427⟩⟩,⟨⟨Z1108,(R (R Z4897 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z1867 u68 68),Z5756,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2680 u84 84),(R (R (R Z6768 u68 68) u75 75) u92 92),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3710⟩⟩,⟨⟨⟨Z255,(R (R Z4187 u63 63) u127 127),Z255,Z255⟩,⟨(R Z1252 u84 84),(R (R Z5297 u63 63) u127 127),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u109 Z2110 109),(R Z6006 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z6993,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z469,Z4547,Z469,Z469⟩,⟨(R u29 Z1481 29),Z5536,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2323 109),Z6362,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7541,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),Z4799,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5658,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6564,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3512,Z7806,Z3512,Z3512⟩⟩,⟨⟨Z1143,(R (R Z5101 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1947,Z5799,Z1947,Z1947⟩,⟨Z2768,(R Z6809 u68 68),Z2768,Z2768⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3856,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1184,Z5158,Z1184,Z1184⟩,⟨(R u103 Z2011 103),(R (R Z5846 u63 63) u127 127),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z6839 u68 68),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z296,Z4359,Z296,Z296⟩,⟨Z1330,Z5441,Z1330,Z1330⟩,⟨(R Z2210 u44 44),(R Z6057 u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2987,Z7150,Z2987,Z2987⟩⟩,⟨⟨(R Z694 u16 16),Z4616,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z5578,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6436,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3284 64),Z7618,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u20 Z997 20),Z4835,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1791 u39 39),Z5713,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),Z6666,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1207 20),Z5187,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2044,(R (R Z5867 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u64 Z2848 64),Z6887,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z353,Z4427,Z353,Z353⟩,⟨Z1374,(R (R Z5472 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u108 Z2279 108),Z6118,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3029,(R Z7362 u75 75),Z3029,Z3029⟩⟩,⟨⟨(R u80 Z811 80),Z4699,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1534 93),Z5604,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6480,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3375,Z7664,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z1015 20),Z4869,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1834,Z5740,Z1834,Z1834⟩,⟨(R u20 Z2648 20),(R (R Z6732 u68 68) u75 75),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4133,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1230,Z5262,Z1230,Z1230⟩,⟨(R u103 Z2063 103),(R Z5978 u68 68),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2879,Z6955,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z381 80),Z4516,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u20 Z1422 20),Z5503,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2306 45),(R Z6212 u74 74),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3061,Z7510,Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4728 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u127 127),Z5634,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2513 113),(R Z6528 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,Z7743,Z3454,Z3454⟩⟩,⟨⟨Z1117,(R (R Z4903 u63 63) u127 127),Z1117,Z1117⟩,⟨(R u109 Z1905 109),(R (R Z5773 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R (R Z6773 u68 68) u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3718⟩⟩,⟨⟨⟨Z263,Z4235,Z263,Z263⟩,⟨(R u93 Z1281 93),Z5305,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,(R Z6014 u68 68),Z2133,Z2133⟩,⟨Z2942,Z7013,Z2942,Z2942⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4552 u63 63) u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6382,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3169 64),(R Z7567 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z962,Z4804,Z962,Z962⟩,⟨Z1723,Z5677,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z6582,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3531⟩,⟨⟨Z1147,Z5113,Z1147,Z1147⟩,⟨Z1956,Z5804,Z1956,Z1956⟩,⟨Z2773,(R Z6816 u68 68),Z2773,Z2773⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1164,Z5133,Z1164,Z1164⟩,⟨Z1969,(R (R Z5810 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2778,(R Z6823 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z281,(R (R Z4252 u63 63) u127 127),Z281,Z281⟩,⟨Z1304,Z5310,Z1304,Z1304⟩,⟨(R Z2159 u44 44),(R Z6024 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2962,Z7083,Z2962,Z2962⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨(R u93 Z1491 93),Z5552,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),(R Z6408 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3208 u128 128),Z7574,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z984 u84 84),Z4815,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1749,(R (R Z5697 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1196,Z5163,Z1196,Z1196⟩,⟨(R u103 Z2021 103),(R (R Z5852 u63 63) u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2823 103),(R Z6848 u68 68),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z308,Z4378,Z308,Z308⟩,⟨(R (R Z1354 u74 74) u92 92),Z5455,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2223 108),Z6064,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2993,(R Z7232 u74 74),Z2993,Z2993⟩⟩,⟨⟨Z724,Z4659,Z724,Z724⟩,⟨(R u29 Z1507 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2381,Z6454,Z2381,Z2381⟩,⟨Z3321,(R Z7638 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u20 Z1002 20),Z4846,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u103 Z1810 103),Z5720,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2604 113),(R Z6713 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z4012,Z88,Z88⟩,⟨(R u20 Z1212 20),(R (R Z5192 u63 63) u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2049,(R (R Z5872 u63 63) u127 127),Z2049,Z2049⟩,⟨(R u64 Z2855 64),Z6895,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z360,Z4458,Z360,Z360⟩,⟨Z1404,(R (R Z5480 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6138,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3047 u127 127),Z7493,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4708 u63 63) u127 127),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1555 29),Z5610,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),(R Z6498 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3393,(R Z7691 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u93 Z1076 93),Z4886,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1849 108),Z5745,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2668,(R Z6740 u68 68),Z2668,Z2668⟩,Z3675⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4164,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1241,Z5278,Z1241,Z1241⟩,⟨Z2070,(R (R Z5988 u68 68) u92 92),Z2070,Z2070⟩,⟨Z2889,(R Z6971 u92 92),Z2889,Z2889⟩⟩,⟨⟨(R u80 Z393 80),Z4534,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1469 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),(R Z6274 u75 75),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3076 u44 44),(R Z7517 u92 92),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u20 Z894 20),Z4759,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u80 Z1646 80),Z5645,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2518 113),Z6546,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,Z7771,Z3462,Z3462⟩⟩,⟨⟨Z1125,Z5070,Z1125,Z1125⟩,⟨Z1930,Z5784,Z1930,Z1930⟩,⟨Z2749,(R Z6798 u68 68),Z2749,Z2749⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1171,Z5142,Z1171,Z1171⟩,⟨Z1974,Z5814,Z1974,Z1974⟩,⟨Z2783,(R (R Z6829 u68 68) u92 92),Z2783,Z2783⟩⟩,⟨⟨Z289,Z4332,Z289,Z289⟩,⟨Z1315,Z5422,Z1315,Z1315⟩,⟨Z2170,Z6048,Z2170,Z2170⟩,⟨Z2973,Z7099,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4602,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z6418,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3277 64),(R Z7580 u92 92),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u20 Z990 20),Z4821,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1761,(R (R Z5701 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6614,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1200,Z5176,Z1200,Z1200⟩,⟨(R u103 Z2026 103),Z5860,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2840,(R Z6857 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z336 103),Z4404,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1358 u74 74),Z5460,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2271 108),Z6072,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2997,(R Z7308 u75 75),Z2997,Z2997⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4671 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5589,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6462,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3335,Z7643,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1006 20),Z4855,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1821,Z5732,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R Z6719 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4035,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1216,Z5219,Z1216,Z1216⟩,⟨(R Z2055 u39 39),(R Z5958 u68 68),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2867,(R Z6911 u74 74),Z2867,Z2867⟩⟩,⟨⟨Z369,(R (R Z4468 u63 63) u127 127),Z369,Z369⟩,⟨(R (R Z1410 u75 75) u92 92),Z5494,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 Z2289 108),Z6152,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R Z3051 u127 127),Z7502,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4716,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1567 29),Z5614,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R Z6512 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3399,(R Z7709 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z1091,Z4894,Z1091,Z1091⟩,⟨Z1856,Z5750,Z1856,Z1856⟩,⟨(R Z2677 u84 84),(R (R Z6756 u68 68) u74 74),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4180,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1248 u84 84),Z5282,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2082,(R Z5996 u68 68),Z2082,Z2082⟩,⟨Z2893,(R Z6984 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),Z4539,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),Z5529,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6355,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u108 Z3092 108),Z7531,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4767 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5650,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6554,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,Z7785,Z3467,Z3467⟩⟩,⟨⟨Z1137,Z5097,Z1137,Z1137⟩,⟨Z1943,Z5796,Z1943,Z1943⟩,⟨Z2762,(R Z6806 u68 68),Z2762,Z2762⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1179,Z5148,Z1179,Z1179⟩,⟨(R u103 Z2007 103),Z5843,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2787,(R (R Z6834 u68 68) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z293,Z4350,Z293,Z293⟩,⟨Z1327,(R (R Z5430 u63 63) u127 127),Z1327,Z1327⟩,⟨(R Z2187 u74 74),Z6054,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2983,Z7112,Z2983,Z2983⟩⟩,⟨⟨Z688,Z4608,Z688,Z688⟩,⟨(R u93 Z1499 93),Z5573,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6430,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3281 64),(R Z7585 u92 92),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4825 u63 63) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1787 u39 39),Z5708,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),Z6658,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3981,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1204,Z5184,Z1204,Z1204⟩,⟨Z2030,Z5864,Z2030,Z2030⟩,⟨Z2844,(R Z6869 u68 68),Z2844,Z2844⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4420 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1368,Z5464,Z1368,Z1368⟩,⟨(R u108 Z2276 108),Z6084,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3020 u63 63),(R Z7353 u75 75),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4692 u63 63) u127 127),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1531 93),Z5599,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6474,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3359,Z7654,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z1010 20),Z4863,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1828,Z5736,Z1828,Z1828⟩,⟨Z2626,(R Z6726 u68 68),Z2626,Z2626⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4047 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1220 20),(R (R Z5246 u63 63) u127 127),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2059 103),(R (R Z5966 u68 68) u75 75),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2873,Z6951,Z2873,Z2873⟩⟩,⟨⟨(R Z377 u16 16),Z4502,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1417,Z5500,Z1417,Z1417⟩,⟨(R u45 Z2302 45),(R Z6186 u74 74),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3056,Z7507,Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4723,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5622,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),(R Z6520 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3430,Z7738,Z3430,Z3430⟩⟩,⟨⟨Z1111,Z4898,Z1111,Z1111⟩,⟨(R u45 Z1880 45),Z5757,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),(R (R Z6769 u68 68) u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3712⟩⟩,⟨⟨⟨Z256,(R (R Z4188 u63 63) u127 127),Z256,Z256⟩,⟨(R Z1253 u84 84),Z5299,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 Z2121 109),(R Z6008 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z7001,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4548,Z478,Z478⟩,⟨(R u29 Z1483 29),Z5537,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6366,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7542,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z934,Z4801,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5662 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6572,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3527,Z7808,Z3527,Z3527⟩⟩,⟨⟨Z1144,Z5108,Z1144,Z1144⟩,⟨Z1948,(R (R Z5801 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2769,(R Z6810 u68 68),Z2769,Z2769⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3857,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,Z5159,Z1186,Z1186⟩,⟨(R u103 Z2013 103),Z5847,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2816 103),(R Z6840 u68 68),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z297,Z4364,Z297,Z297⟩,⟨Z1332,(R (R Z5442 u63 63) u127 127),Z1332,Z1332⟩,⟨(R Z2211 u44 44),(R Z6058 u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2988,(R Z7203 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4618 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z5579,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6440,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3317,(R Z7633 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z998 20),Z4836,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z1796 103),Z5714,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),Z6668,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1208 20),Z5188,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2045,(R (R Z5868 u63 63) u127 127),Z2045,Z2045⟩,⟨(R u64 Z2849 64),Z6888,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z354,Z4435,Z354,Z354⟩,⟨Z1380,Z5474,Z1380,Z1380⟩,⟨(R u108 Z2280 108),Z6120,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3034,(R Z7364 u75 75),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z812 80),Z4702,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1535 93),Z5605,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6482,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3382,Z7674,Z3382,Z3382⟩⟩,⟨⟨Z1042,Z4871,Z1042,Z1042⟩,⟨Z1837,Z5741,Z1837,Z1837⟩,⟨Z2649,(R Z6734 u68 68),Z2649,Z2649⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1231,Z5263,Z1231,Z1231⟩,⟨(R u103 Z2064 103),(R Z5980 u68 68),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2882,Z6959,Z2882,Z2882⟩⟩,⟨⟨Z382,Z4518,Z382,Z382⟩,⟨(R u20 Z1424 20),(R (R Z5505 u63 63) u127 127),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2312 45),(R Z6246 u75 75),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3063 64),(R Z7512 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4730 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R Z5637 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6534,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3455,Z7745,Z3455,Z3455⟩⟩,⟨⟨Z1118,Z5058,Z1118,Z1118⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5774,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,(R Z6793 u68 68),Z2731,Z2731⟩,Z3719⟩⟩,⟨⟨⟨Z267,Z4236,Z267,Z267⟩,⟨(R u93 Z1286 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R Z6016 u68 68),Z2136,Z2136⟩,⟨Z2946,Z7014,Z2946,Z2946⟩⟩,⟨⟨Z525,Z4553,Z525,Z525⟩,⟨(R u93 Z1487 93),Z5542,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6402,Z2329,Z2329⟩,⟨Z3183,Z7568,Z3183,Z3183⟩⟩,⟨⟨Z979,Z4806,Z979,Z979⟩,⟨Z1734,(R (R Z5679 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2550 113),Z6584,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3533⟩,⟨⟨Z1148,(R (R Z5114 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1962,(R (R Z5806 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2774,(R (R Z6818 u68 68) u92 92),Z2774,Z2774⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1167,(R (R Z5137 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1971,Z5811,Z1971,Z1971⟩,⟨Z2780,(R Z6824 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z285,Z4314,Z285,Z285⟩,⟨Z1307,(R (R Z5311 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2161,Z6030,Z2161,Z2161⟩,⟨Z2965,Z7087,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4587 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z5554,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6410,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,Z7575,Z3209,Z3209⟩⟩,⟨⟨(R Z985 u84 84),Z4816,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1751,Z5698,Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z6606,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1197,(R (R Z5164 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u103 Z2022 103),Z5853,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2829 103),(R Z6850 u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z322 u39 39),Z4379,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1355 u92 92),Z5457,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2229,Z6066,Z2229,Z2229⟩,⟨Z2994,(R Z7257 u74 74),Z2994,Z2994⟩⟩,⟨⟨Z741,Z4663,Z741,Z741⟩,⟨(R u29 Z1508 29),Z5584,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6456,Z2382,Z2382⟩,⟨Z3323,(R Z7639 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4848 u63 63) u127 127),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1815,Z5721,Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R (R Z6714 u68 68) u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4016,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1213 20),Z5213,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2050,(R Z5875 u68 68),Z2050,Z2050⟩,⟨Z2856,Z6898,Z2856,Z2856⟩⟩,⟨⟨Z363,Z4459,Z363,Z363⟩,⟨(R (R Z1407 u75 75) u92 92),Z5488,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6146,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R Z3048 u127 127),Z7495,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u80 Z818 80),Z4711,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1556 29),Z5611,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2498 49),(R Z6500 u92 92),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3394,(R Z7697 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u93 Z1077 93),Z4887,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,(R (R Z5746 u63 63) u127 127),Z1850,Z1850⟩,⟨Z2671,(R Z6742 u68 68),Z2671,Z2671⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4169,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1242,Z5279,Z1242,Z1242⟩,⟨Z2072,(R Z5990 u68 68),Z2072,Z2072⟩,⟨(R Z2890 u128 128),Z6974,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z395,Z4535,Z395,Z395⟩,⟨(R u29 Z1470 29),Z5521,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R Z6280 u75 75),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3080,(R Z7518 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u20 Z895 20),Z4761,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5646 u63 63) u127 127),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2519 113),Z6548,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,Z7773,Z3463,Z3463⟩⟩,⟨⟨Z1128,(R (R Z5072 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1936,(R (R Z5785 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2750,(R Z6800 u68 68),Z2750,Z2750⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,Z5143,Z1172,Z1172⟩,⟨Z1975,(R (R Z5815 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2784,(R (R Z6830 u68 68) u92 92),Z2784,Z2784⟩⟩,⟨⟨Z290,Z4333,Z290,Z290⟩,⟨Z1316,Z5426,Z1316,Z1316⟩,⟨(R u108 Z2173 108),Z6050,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2976,Z7101,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4603,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5567,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6420,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3278 64),(R Z7582 u92 92),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u20 Z991 20),Z4822,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1762,(R (R Z5704 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2575,Z6622,Z2575,Z2575⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,(R (R Z5177 u63 63) u127 127),Z1201,Z1201⟩,⟨(R u103 Z2027 103),(R (R Z5861 u63 63) u127 127),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2841,(R Z6858 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z341 103),Z4408,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5461,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6078,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2998,(R Z7312 u75 75),Z2998,Z2998⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4672 u63 63) u127 127),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1528 93),Z5593,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6464,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3337,Z7644,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z1007 20),Z4856,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1822,Z5733,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R (R Z6720 u68 68) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4036,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1217,(R (R Z5221 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2056,(R Z5960 u68 68),Z2056,Z2056⟩,⟨Z2869,Z6946,Z2869,Z2869⟩⟩,⟨⟨Z372,Z4470,Z372,Z372⟩,⟨(R (R Z1411 u75 75) u92 92),Z5495,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2297 45),Z6154,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3052,Z7503,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4718 u63 63) u127 127),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1580 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R Z6514 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3412,(R Z7718 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z1095,Z4895,Z1095,Z1095⟩,⟨(R u108 Z1858 108),(R (R Z5751 u63 63) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2678 u84 84),(R (R Z6758 u68 68) u74 74),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3691⟩⟩,⟨⟨⟨Z244,Z4184,Z244,Z244⟩,⟨(R Z1250 u84 84),(R (R Z5284 u63 63) u127 127),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u45 Z2084 45),(R Z5998 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z6986 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4543,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1476 29),(R (R Z5531 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),Z6356,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7533,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4781,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5651 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,Z7803,Z3506,Z3506⟩⟩,⟨⟨Z1140,Z5099,Z1140,Z1140⟩,⟨Z1945,Z5797,Z1945,Z1945⟩,⟨Z2763,(R (R Z6807 u68 68) u92 92),Z2763,Z2763⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3852,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1180,Z5152,Z1180,Z1180⟩,⟨(R u103 Z2009 103),Z5844,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z6836 u68 68) u92 92),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z294,Z4354,Z294,Z294⟩,⟨Z1328,Z5432,Z1328,Z1328⟩,⟨Z2189,Z6055,Z2189,Z2189⟩,⟨Z2984,(R Z7120 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z689,Z4611,Z689,Z689⟩,⟨Z1500,(R (R Z5576 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6432,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3282 64),Z7606,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u20 Z995 20),Z4831,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1788 u39 39),Z5711,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),Z6660,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3990,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1205,Z5185,Z1205,Z1205⟩,⟨Z2041,(R (R Z5865 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u64 Z2845 64),(R Z6871 u68 68),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4422,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1369,Z5468,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6086,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z3021 u63 63),(R Z7354 u75 75),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4694,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1532 93),Z5601,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6476,Z2435,Z2435⟩,⟨Z3372,Z7661,Z3372,Z3372⟩⟩,⟨⟨(R u20 Z1011 20),Z4864,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1830,(R (R Z5737 u63 63) u127 127),Z1830,Z1830⟩,⟨Z2628,(R Z6728 u68 68),Z2628,Z2628⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4048 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1221,Z5253,Z1221,Z1221⟩,⟨(R u103 Z2060 103),(R (R Z5968 u68 68) u75 75),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2876,Z6953,Z2876,Z2876⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4510 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u20 Z1418 20),Z5501,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2303 45),(R (R Z6192 u74 74) u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3057 64),Z7508,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4726 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R Z6521 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,Z7739,Z3451,Z3451⟩⟩,⟨⟨Z1114,(R (R Z4900 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z1894 u39 39),(R (R Z5760 u63 63) u127 127),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2687 49),(R (R Z6770 u68 68) u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3715⟩⟩,⟨⟨⟨Z261,Z4197,Z261,Z261⟩,⟨Z1254,(R (R Z5302 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R Z6010 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7010,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z479,(R (R Z4550 u63 63) u127 127),Z479,Z479⟩,⟨(R u93 Z1484 93),Z5538,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6372,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7543,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z936,Z4802,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5671 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6578,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3528⟩,⟨⟨Z1145,Z5110,Z1145,Z1145⟩,⟨Z1949,Z5802,Z1949,Z1949⟩,⟨Z2771,(R Z6812 u68 68),Z2771,Z2771⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,Z5160,Z1193,Z1193⟩,⟨(R u103 Z2015 103),(R (R Z5849 u63 63) u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2817,(R Z6842 u68 68),Z2817,Z2817⟩⟩,⟨⟨Z298,(R (R Z4366 u63 63) u127 127),Z298,Z298⟩,⟨Z1333,Z5449,Z1333,Z1333⟩,⟨(R Z2212 u44 44),(R Z6059 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2989,(R Z7207 u74 74),Z2989,Z2989⟩⟩,⟨⟨Z696,(R (R Z4619 u63 63) u127 127),Z696,Z696⟩,⟨(R u29 Z1504 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R Z6449 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,(R Z7634 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4837 u63 63) u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z1797 103),(R (R Z5716 u63 63) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2591 49),Z6674,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4001,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1209,(R (R Z5189 u63 63) u127 127),Z1209,Z1209⟩,⟨Z2046,Z5869,Z2046,Z2046⟩,⟨(R u64 Z2851 64),Z6889,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z356,Z4449,Z356,Z356⟩,⟨Z1381,Z5475,Z1381,Z1381⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6122,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3035,(R Z7371 u75 75),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z4705 u63 63) u127 127),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1536 93),Z5606,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6486,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3384,Z7675,Z3384,Z3384⟩⟩,⟨⟨(R u29 Z1044 29),Z4872,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1840 u44 44),(R (R Z5742 u63 63) u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2659,(R Z6735 u68 68),Z2659,Z2659⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4152,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1235,(R (R Z5267 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u103 Z2065 103),(R Z5982 u68 68),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2885,(R Z6960 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u80 Z387 80),Z4519,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1426,(R (R Z5507 u63 63) u127 127),Z1426,Z1426⟩,⟨(R u109 Z2313 109),(R (R Z6252 u75 75) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3065 64),(R Z7513 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4731 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1624 64),(R (R Z5642 u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2515 113),Z6536,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,Z7746,Z3456,Z3456⟩⟩,⟨⟨Z1119,Z5064,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5778 u63 63) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,(R Z6794 u68 68),Z2734,Z2734⟩,Z3724⟩⟩,⟨⟨⟨Z270,Z4240,Z270,Z270⟩,⟨(R u93 Z1287 93),Z5307,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R Z6018 u68 68),Z2156,Z2156⟩,⟨Z2956,(R (R Z7057 u75 75) u92 92),Z2956,Z2956⟩⟩,⟨⟨Z530,Z4556,Z530,Z530⟩,⟨(R u93 Z1488 93),Z5546,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6404,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3205 u128 128),Z7570,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z980,Z4808,Z980,Z980⟩,⟨Z1735,Z5688,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z6586,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3536⟩,⟨⟨Z1154,Z5118,Z1154,Z1154⟩,⟨Z1963,Z5807,Z1963,Z1963⟩,⟨Z2775,(R Z6819 u68 68),Z2775,Z2775⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1169,Z5139,Z1169,Z1169⟩,⟨Z1972,Z5812,Z1972,Z1972⟩,⟨Z2781,(R Z6825 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z286,Z4316,Z286,Z286⟩,⟨Z1309,(R (R Z5312 u63 63) u127 127),Z1309,Z1309⟩,⟨(R Z2162 u44 44),Z6032,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2966,Z7095,Z2966,Z2966⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4588 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z5555,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6412,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3275 64),Z7576,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4817,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1759,Z5699,Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z6608,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1198,Z5173,Z1198,Z1198⟩,⟨(R u103 Z2024 103),(R (R Z5856 u63 63) u127 127),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2832 103),(R Z6853 u68 68),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4401,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5458,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2241 u75 75),Z6068,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2995,(R Z7259 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R Z745 u16 16),Z4667,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5585 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6458,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,(R Z7640 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u20 Z1004 20),Z4849,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1818,Z5722,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z6717 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4030,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1214 20),Z5216,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2051 u39 39),(R Z5954 u68 68),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u64 Z2858 64),(R (R Z6906 u74 74) u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z365,(R (R Z4466 u63 63) u127 127),Z365,Z365⟩,⟨(R Z1408 u92 92),Z5489,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6148,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3049,Z7496,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4714,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1564 29),Z5612,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2499 49),(R Z6504 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3395,(R Z7699 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4888 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1852 108),Z5747,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2675,(R Z6745 u68 68),Z2675,Z2675⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4170,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1243,Z5280,Z1243,Z1243⟩,⟨Z2075,(R Z5992 u68 68),Z2075,Z2075⟩,⟨(R Z2891 u128 128),Z6976,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 Z399 80),Z4536,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u29 Z1472 29),Z5526,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u108 Z3081 108),(R Z7519 u92 92),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z926,Z4763,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5647,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6550,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,Z7774,Z3464,Z3464⟩⟩,⟨⟨Z1133,Z5093,Z1133,Z1133⟩,⟨Z1937,(R (R Z5787 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2754,(R Z6801 u68 68),Z2754,Z2754⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1173,Z5146,Z1173,Z1173⟩,⟨Z1976,(R (R Z5816 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2785,(R (R Z6831 u68 68) u92 92),Z2785,Z2785⟩⟩,⟨⟨Z291,Z4334,Z291,Z291⟩,⟨Z1321,Z5428,Z1321,Z1321⟩,⟨(R u108 Z2176 108),Z6052,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2978,(R Z7107 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4604,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z6426,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3279 64),(R Z7583 u92 92),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u20 Z992 20),Z4823,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1763,(R (R Z5706 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z6654,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1202 20),Z5179,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2028 103),(R (R Z5862 u63 63) u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u64 Z2842 64),(R Z6860 u68 68),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4418 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1360,Z5462,Z1360,Z1360⟩,⟨(R u108 Z2274 108),Z6080,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2999,(R Z7320 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4688,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6470,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3351,Z7646,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z1008 20),(R (R Z4858 u63 63) u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1824,Z5734,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z6723 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4044,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1218 20),(R (R Z5234 u63 63) u127 127),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2057 103),(R (R Z5962 u68 68) u74 74),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2870,Z6947,Z2870,Z2870⟩⟩,⟨⟨(R Z374 u16 16),Z4471,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1414,(R (R Z5498 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6156,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3053 64),Z7504,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 Z827 80),(R (R Z4719 u63 63) u127 127),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1581 93),Z5620,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R Z6516 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3417,Z7733,Z3417,Z3417⟩⟩,⟨⟨Z1107,Z4896,Z1107,Z1107⟩,⟨(R u108 Z1861 108),(R (R Z5752 u63 63) u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2679 u84 84),(R (R Z6766 u68 68) u75 75),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3708⟩⟩,⟨⟨⟨Z247,(R (R Z4186 u63 63) u127 127),Z247,Z247⟩,⟨Z1251,Z5293,Z1251,Z1251⟩,⟨(R u45 Z2090 45),(R Z6000 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2921 113),(R Z6987 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z466,Z4546,Z466,Z466⟩,⟨(R u29 Z1477 29),Z5532,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6358 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7540,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4783 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5652 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3510,Z7805,Z3510,Z3510⟩⟩,⟨⟨Z1142,Z5100,Z1142,Z1142⟩,⟨Z1946,Z5798,Z1946,Z1946⟩,⟨Z2764,(R Z6808 u68 68),Z2764,Z2764⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,(R (R Z5156 u63 63) u127 127),Z1181,Z1181⟩,⟨(R u103 Z2010 103),Z5845,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2810 u39 39),(R (R Z6837 u68 68) u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z295,Z4356,Z295,Z295⟩,⟨Z1329,Z5438,Z1329,Z1329⟩,⟨Z2209,Z6056,Z2209,Z2209⟩,⟨Z2985,Z7149,Z2985,Z2985⟩⟩,⟨⟨(R Z692 u16 16),Z4612,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z5577,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6434,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3283 64),Z7607,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u20 Z996 20),Z4833,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6664,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1206 20),(R (R Z5186 u63 63) u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2043,Z5866,Z2043,Z2043⟩,⟨Z2847,(R Z6872 u68 68),Z2847,Z2847⟩⟩,⟨⟨Z347,Z4426,Z347,Z347⟩,⟨Z1370,Z5469,Z1370,Z1370⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6088,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3023,(R Z7356 u75 75),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4696,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1533 93),Z5603,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6478,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3373,Z7662,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z1014 20),(R (R Z4867 u63 63) u127 127),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1831,Z5738,Z1831,Z1831⟩,⟨(R u20 Z2646 20),(R Z6729 u68 68),(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,(R (R Z5257 u63 63) u127 127),Z1229,Z1229⟩,⟨(R u103 Z2062 103),(R Z5974 u68 68),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2878,Z6954,Z2878,Z2878⟩⟩,⟨⟨(R Z379 u16 16),Z4515,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1420,(R (R Z5502 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u45 Z2304 45),(R Z6210 u74 74),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3059 64),Z7509,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4727 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5633,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R Z6524 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,Z7742,Z3452,Z3452⟩⟩,⟨⟨Z1116,(R (R Z4902 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5769,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),(R (R Z6771 u68 68) u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩⟩,⟨⟨⟨Z262,Z4211,Z262,Z262⟩,⟨(R u29 Z1255 29),Z5304,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R Z6012 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z7011,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4551 u63 63) u127 127),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1485 93),Z5540,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z7544,Z3158,Z3158⟩⟩,⟨⟨(R u20 Z941 20),Z4803,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,Z5675,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6580,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3530⟩,⟨⟨Z1146,Z5112,Z1146,Z1146⟩,⟨Z1950,Z5803,Z1950,Z1950⟩,⟨Z2772,(R Z6813 u68 68),Z2772,Z2772⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,Z5161,Z1194,Z1194⟩,⟨(R u103 Z2016 103),Z5850,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2819 103),(R Z6845 u68 68),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z299,(R (R Z4367 u63 63) u127 127),Z299,Z299⟩,⟨Z1342,(R (R Z5453 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u108 Z2217 108),(R Z6060 u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2990,(R (R Z7216 u74 74) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4620 u63 63) u127 127),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1505 29),Z5581,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R Z6450 u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3319,(R Z7635 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z1000 20),Z4839,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u103 Z1808 103),Z5718,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),Z6676,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z5190,Z1210,Z1210⟩,⟨Z2047,(R (R Z5870 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2852,(R Z6890 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z357,Z4450,Z357,Z357⟩,⟨Z1383,Z5476,Z1383,Z1383⟩,⟨(R u108 Z2282 108),Z6124,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3045,Z7489,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4706 u63 63) u127 127),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1553,(R (R Z5607 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6494 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,(R Z7688 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u29 Z1050 29),Z4873,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u108 Z1846 108),Z5743,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2660,(R Z6736 u68 68),Z2660,Z2660⟩,Z3672⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4154,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1236,Z5272,Z1236,Z1236⟩,⟨(R u103 Z2066 103),(R Z5984 u68 68),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2887 u128 128),Z6963,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z388 80),Z4520,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u20 Z1428 20),(R (R Z5508 u63 63) u127 127),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2314 109),(R Z6260 u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,(R Z7514 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4732 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1627 u16 16),Z5643,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2516 113),Z6538,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,Z7757,Z3458,Z3458⟩⟩,⟨⟨Z1121,Z5067,Z1121,Z1121⟩,⟨Z1924,Z5781,Z1924,Z1924⟩,⟨Z2744,(R (R Z6795 u68 68) u92 92),Z2744,Z2744⟩,Z3733⟩⟩,⟨⟨⟨Z276,Z4247,Z276,Z276⟩,⟨(R u93 Z1292 93),Z5308,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u44 44),(R Z6020 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2958,(R Z7062 u75 75),Z2958,Z2958⟩⟩,⟨⟨Z531,Z4576,Z531,Z531⟩,⟨(R u93 Z1489 93),Z5547,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z6405 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3206 u128 128),Z7572,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z982,Z4809,Z982,Z982⟩,⟨Z1736,Z5690,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3538⟩,⟨⟨Z1155,Z5122,Z1155,Z1155⟩,⟨Z1966,Z5808,Z1966,Z1966⟩,⟨Z2776,(R Z6820 u68 68),Z2776,Z2776⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30719 ok30719)
