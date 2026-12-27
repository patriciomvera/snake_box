import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s28535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 10330573011789929414664) (lf 6198808649475800924176) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 900812290088566824) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 1153030365385375752) (lf 14832738461) (lf 14832738461))) (node (node (lf 13355901063) (lf 734172511369134104) (lf 13355901063) (lf 13355901063)) (node (lf 125905692598437) (lf 8265006115321614434320) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 918829987132964910) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 107763145932836) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 878301993499017246) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 8264961083723387158552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996997) (lf 1107970729612066824) (lf 5167996997) (lf 5167996997)) (node (lf 16577798329) (lf 140753327390756) (lf 16577798329) (lf 16577798329))) (node (node (lf 46731190542357) (lf 918833285130903604) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 8265105201110486532124) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 130852890828836) (lf 122610110881991) (lf 122610110881991)) (lf 3490077))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 972878684850667656) (lf 7379409277394614468624) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 6715425585324827770924) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 15973072910) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110510650499207) (lf 864774695835664408) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 7084252369413516525592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 7896107282434980642868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 107764488110136) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387275) (lf 774711505823563816) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 6420178592157042720796) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 698140415144149006) (lf 16040648847) (lf 16040648847)) (node (lf 17248985325) (lf 1062957276547547192) (lf 17248985325) (lf 17248985325))) (node (node (lf 810731505810817156) (lf 900825483422752832) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424633258007) (lf 7084333437505344225310) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106603593) (lf 127555698122808) (lf 48934106603593) (lf 48934106603593)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 878285499884830736) (lf 4630683653) (lf 4630683653)) (node (lf 121506572181645) (lf 6715389541134645952528) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 7896071249239915102252) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 15570468884) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 756690503801831452) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 6641584554839210524696) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899528773) (lf 8265060179407863906358) (lf 4899528773) (lf 4899528773)) (node (lf 16443662515) (lf 134153707094086) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 819749701120606252) (lf 1187857) (lf 1187857)) (node (lf 3020234769) (lf 7527046286976412385308) (lf 3020234769) (lf 3020234769)) (node (lf 794641) (lf 127553751908372) (lf 794641) (lf 794641)) (node (lf 3227907) (lf 140753327652932) (lf 3227907) (lf 3227907))) (node (node (lf 118207768879251) (lf 109964249694280) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 7379562407478526738462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 140750777180230) (lf 14564384921) (lf 14564384921)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 864780748316999696) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 7084360451406527102992) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 8264952088618760306734) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 15973138454) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932933) (lf 85767544659996) (lf 42333143932933) (lf 42333143932933)) (node (lf 128104447385737) (lf 7084333434206809341976) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 963882476215369804) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986667575) (lf 17181884534) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731948680) (lf 819750800632234030) (lf 9731948680) (lf 9731948680)) (node (lf 16308920467) (lf 7527091322972686172188) (lf 16308920467) (lf 16308920467)) (node (lf 102762974708232082422267924) (lf 13288128539) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3162383)) (node (node (lf 7896026205551489900690) (lf 123158389325908) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974297) (lf 8264916056523206393896) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 108860778528776) (lf 1826971) (lf 1826971)) (lf 3293511)))) (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 84122774184073) (lf 6715317483540607893520) (lf 84122774184073) (lf 84122774184073)) (node (lf 499755) (lf 7896125290236420390952) (lf 499755) (lf 499755)) (node (lf 794719) (lf 1153055654153191432) (lf 794719) (lf 794719))) (node (node (lf 40133852209157) (lf 878294296514854936) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229502117) (lf 8265042144118633463824) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 15839035428) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 900806791725080606) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020201997) (lf 7896071238244798824472) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 698140415009931276) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443580633) (lf 1062957275339587622) (lf 16443580633) (lf 16443580633))) (node (node (lf 46732801187861) (lf 1008905283517022260) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 7527028273677414498334) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 828753601303609382) (lf 135804116164807) (lf 135804116164807)) (lf 3440927))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 253979) (lf 8264852992934283558928) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 810742496564248620) (lf 1548349) (lf 1548349)) (node (lf 123709958095064) (lf 7231862345302922264590) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 84122371432581) (lf 918841536568459288) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005338443943) (lf 7895909108658213191704) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664485213765386246) (lf 963869282075836468) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 130307900154029) (lf 134152767569976) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956871) (lf 810740302842593320) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260750) (lf 7526983236581629083676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130855441318030) (lf 828747553117241358) (lf 130855441318030) (lf 130855441318030)) (node (lf 140753327849660) (lf 1071965575313932344) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 30238247673875) (lf 105558753935395) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957927) (lf 6715425577628246376478) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 127556503429188) (lf 48934106505241) (lf 48934106505241)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 711647910458277904) (lf 11074084997) (lf 11074084997)) (node (lf 990895282651873420) (lf 774698306382430224) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548445) (lf 7896107278036934131756) (lf 1548445) (lf 1548445)) (node (lf 1990887) (lf 17181081620) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 783712101566103580) (lf 1138699) (lf 1138699)) (node (lf 31338833174537) (lf 8264898033328603856920) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528713) (lf 7896107289032050409536) (lf 4899528713) (lf 4899528713)) (node (lf 1675403390463148084) (lf 15839461464) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1140973577) (lf 900814494413422636) (lf 1140973577) (lf 1140973577)) (node (lf 368657) (lf 6641611578635998052380) (lf 368657) (lf 368657)) (node (lf 16309215443) (lf 747682760361295894) (lf 16309215443) (lf 16309215443)) (node (lf 3350935) (lf 1099008064738984006) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834823) (lf 112161125466188) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 8265006123018195828766) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564270233) (lf 140751984590875) (lf 14564270233) (lf 14564270233)) (lf 3522881))) (node (node (node (lf 4764852231) (lf 900827137522073616) (lf 4764852231) (lf 4764852231)) (node (lf 1351843) (lf 7896017190651223769104) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 819750795330633774) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 6789140491931134230550) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017446539126980612) (lf 1008895937198424092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044928033423917192) (lf 7895990173451506008088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296258756) (lf 698139315229851656) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577781975) (lf 7231952429390097743908) (lf 16577781975) (lf 16577781975))) (node (node (lf 82814444134824463330082835) (lf 900827139535339566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 7527136358968959959068) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 1900699) (lf 48934106587207) (lf 48934106587207)) (lf 3195157)) (node (node (lf 1253401) (lf 5829855753602429288464) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 8264925063722461151272) (lf 12953526455) (lf 12953526455)) (node (lf 999920077649821850) (lf 135249057988616) (lf 999920077649821850) (lf 999920077649821850)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119309428007063) (lf 702640712344371216) (lf 119309428007063) (lf 119309428007063)) (node (lf 11584834534455200006170) (lf 6641611587432091074604) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778271) (lf 90169349013516) (lf 778271) (lf 778271))) (node (node (lf 79790579942186610048679940) (lf 783715955561054232) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855906) (lf 963849490866536464) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412161093) (lf 8264961099116549947444) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257833) (lf 17181212708) (lf 15638257833) (lf 15638257833))) (node (node (lf 7527046286980976582794) (lf 918841536971112478) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 7896107267041817853976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 828747552983023628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248886969) (lf 1153030367398641702) (lf 17248886969) (lf 17248886969))) (node (node (lf 99516339626131) (lf 864791188510081078) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 6715389548831227346974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 127554490163238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 1269907) (lf 7084306408210998558736) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 7379517379178834346028) (lf 4094074925) (lf 4094074925)) (node (lf 140752589652184) (lf 9002749776382260445198) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 110511187370117) (lf 963853888912908312) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875364007) (lf 6641539518842936737816) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 864791189650931766) (lf 14430052551) (lf 14430052551)) (node (lf 15906480301) (lf 118760409858116) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938911371) (lf 900827139132686376) (lf 96217938911371) (lf 96217938911371)) (node (lf 3154485265) (lf 6346436651858344083484) (lf 3154485265) (lf 3154485265)) (node (lf 6510190665) (lf 130852286742542) (lf 6510190665) (lf 6510190665)) (node (lf 210014640521278) (lf 1099009163311087672) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 30238650327059) (lf 1008911876090232867) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669463) (lf 810734799982854174) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287234073) (lf 140750642249755) (lf 53332287234073) (lf 53332287234073)) (lf 3178809))) (node (node (node (lf 13221601413) (lf 774698305241579536) (lf 13221601413) (lf 13221601413)) (node (lf 10551960982613777399822) (lf 6715398548333900709904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 8265060173910305767468) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 7231952420594004721684) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 819740898585133084) (lf 11476787339) (lf 11476787339)) (node (lf 3825541129) (lf 7084324427007554584600) (lf 3825541129) (lf 3825541129)) (node (lf 48933166948361) (lf 8265060184905422045248) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443662517) (lf 17181638744) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140957193) (lf 94568939421740) (lf 1140957193) (lf 1140957193)) (node (lf 532497) (lf 783712102706954268) (lf 532497) (lf 532497)) (node (lf 64327135158341) (lf 972862741730230294) (lf 64327135158341) (lf 64327135158341)) (node (lf 3178761) (lf 140753462034520) (lf 3178761) (lf 3178761))) (node (node (lf 118208171532435) (lf 963882483530252364) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542185) (lf 918821191039942686) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 17181819035) (lf 680011) (lf 680011)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 918841536031588368) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 7527091316375616405520) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 7527136368864564609070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 1062957274265845782) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 878296495940796446) (lf 95118293049483) (lf 95118293049483)) (node (lf 1400875) (lf 7527082313574408159256) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258696) (lf 747682759421771784) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1112522164304265398) (lf 1062957275205369892) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12013723795) (lf 1008901984982138926) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 7527172387765978988572) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 16510050422) (lf 48934106488855) (lf 48934106488855)) (lf 3326231)) (node (node (lf 31337759301641) (lf 6641512492847125954576) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703145) (lf 7379517376979811090472) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321693) (lf 1071947979906400264) (lf 6510321693) (lf 6510321693)) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 828746454143238280) (lf 6346391609265000529936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 7527055302971760164908) (lf 1548443) (lf 1548443)) (node (lf 1827031) (lf 7231952416195958210572) (lf 1827031) (lf 1827031))) (node (node (lf 79791760605869320014209030) (lf 878300893584719896) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 6198808653873847435288) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7896071253637961613364) (lf 112713432342661) (lf 112713432342661)) (node (lf 1049465172316979368) (lf 15570616358) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603766799) (lf 963857187447791646) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154436111) (lf 963853888913047576) (lf 3154436111) (lf 3154436111)) (node (lf 16040681671) (lf 127553751842828) (lf 16040681671) (lf 16040681671)) (node (lf 1153056760913395896) (lf 140753327407142) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 99516339626117) (lf 100061195821110) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930791) (lf 774706002963824670) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 140748629696550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 7895963147455695224848) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 90169885884436) (lf 843811) (lf 843811))) (node (node (lf 110512261177481) (lf 734173611149213724) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486322021408760414342) (lf 711652309645639704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 7896107283534492270646) (lf 15503909063) (lf 15503909063)) (node (lf 131407344877742) (lf 135253084520516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671480967) (lf 1008898681950724136) (lf 10671480967) (lf 10671480967)) (node (lf 385065) (lf 6641602571436743295004) (lf 385065) (lf 385065)) (node (lf 630801) (lf 828747553519894548) (lf 630801) (lf 630801)) (node (lf 17248821441) (lf 1153030369411907652) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546404981246148614) (lf 918844280247222307) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 7379517371482252951582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 130855172530246) (lf 15101272279) (lf 15101272279)) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 878297594512916496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 999886538786652302) (lf 783705505637187600) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516151) (lf 7084360467899201519662) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 107762206408726) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932939) (lf 900827138327379996) (lf 42333143932939) (lf 42333143932939)) (node (lf 128105521160359) (lf 7895981166252251250712) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 918844280784126024) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547829) (lf 16510730358) (lf 16443547829) (lf 16443547829))) (node (node (lf 79724123619464) (lf 1008900885470511148) (lf 79724123619464) (lf 79724123619464)) (node (lf 12148170899) (lf 7379508363183486566428) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 11141341222) (lf 64327135043605) (lf 64327135043605)) (lf 3293449)) (node (node (lf 118209782210711) (lf 117653516222531) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511025036863824265240) (lf 6420241649148895789096) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810635) (lf 1153002877594271752) (lf 1810635) (lf 1810635)) (lf 3162439))) (node (node (node (lf 10134610055) (lf 963877532305375248) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 7379562399781945344016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 7527172397661583638574) (lf 140750441922748) (lf 140750441922748)) (node (lf 6912794663) (lf 1153040261929697302) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 810734798842003486) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234443) (lf 7084369463003828371480) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 972862740790706184) (lf 13758980235) (lf 13758980235)) (node (lf 17249001705) (lf 1062958374717014052) (lf 17249001705) (lf 17249001705))) (node (node (lf 1220629) (lf 864790088797028387) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 7896125283639350624284) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 882795697320525860) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3522841)) (node (node (lf 48929945329673) (lf 684626313834856464) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622761) (lf 7527136365566029725736) (lf 12416622761) (lf 12416622761)) (node (lf 15101305037) (lf 1071957875511197704) (lf 15101305037) (lf 15101305037)) (lf 3490135))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 10330573028832560988180) (lf 6346382602065745772560) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416524441) (lf 7896107275837910876200) (lf 12416524441) (lf 12416524441)) (node (lf 1810589) (lf 1062968268442763272) (lf 1810589) (lf 1810589))) (node (node (lf 13356032135) (lf 702645109250031640) (lf 13356032135) (lf 13356032135)) (node (lf 99517145063557) (lf 7527172381168909221904) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 7896125293534955274286) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 108862657576996) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 864780749256523806) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 140747891343368) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248985321) (lf 7969822193439333613606) (lf 17248985321) (lf 17248985321))) (node (node (lf 46732801155093) (lf 98966985932852) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 6346436652957855711262) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 1098968479434702884) (lf 135804250415303) (lf 135804250415303)) (lf 3522845))) (node (node (node (lf 1204363) (lf 3277175) (lf 1204363) (lf 1204363)) (node (lf 972878684850651272) (lf 7526983229984559317008) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466523) (lf 7084360466799689891884) (lf 1466523) (lf 1466523)) (node (lf 141302345490649) (lf 135249460641806) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 92919001325703) (lf 878307490654584856) (lf 92919001325703) (lf 92919001325703)) (node (lf 88859811120685952352403462) (lf 7379400274593406222360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 918833285667848244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 108863999754296) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 774711499381112872) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 6641539521041959993372) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040845455) (lf 10403037198) (lf 16040845455) (lf 16040845455)) (node (lf 140753864851676) (lf 1153029269094957112) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 810733704834072708) (lf 900827140743299136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 7527055295275178770462) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 130854233006136) (lf 48934106603545) (lf 48934106603545)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 734172510832263184) (lf 4630814725) (lf 4630814725)) (node (lf 846763051944411276) (lf 7084324422609508073488) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548469) (lf 8265006130714777223212) (lf 1548469) (lf 1548469)) (node (lf 1876163) (lf 15838904340) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793297612932) (lf 774708756574732316) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 7084306412609045069848) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 1008906378532257846) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108019665060905138) (lf 135253218738246) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 9346855575561) (lf 864785697394393132) (lf 9346855575561) (lf 9346855575561)) (node (lf 368681) (lf 774704903452196892) (lf 368681) (lf 368681)) (node (lf 1513262256455483408) (lf 130852286791700) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 3260675) (lf 1153055658179723332) (lf 3260675) (lf 3260675))) (node (node (lf 87421443301511) (lf 963880284506996808) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 7527136360068471586846) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 127557845606488) (lf 15101272265) (lf 15101272265)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 864770297789153296) (lf 4764803079) (lf 4764803079)) (node (lf 319523) (lf 7379508356586416799760) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 134150485868566) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217805837) (lf 107212853379100) (lf 42334217805837) (lf 42334217805837)) (node (lf 128105521160329) (lf 7379481339386699038744) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 1008918473160163404) (lf 119310502109321) (lf 119310502109321)) (node (lf 13798700558169410289718) (lf 7969741127546529169444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 9731932296) (lf 864786796906020910) (lf 9731932296) (lf 9731932296)) (node (lf 8929043885775664726162) (lf 819740899725983772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726246480931749908) (lf 13288824902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211535)) (node (node (lf 7896026202252887867526) (lf 1008923970718318659) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 7084333443002902364200) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 118756383326216) (lf 1728715) (lf 1728715)) (lf 3342663)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 119307280507029) (lf 7084252365015470014480) (lf 119307280507029) (lf 119307280507029)) (node (lf 499739) (lf 8265060171711282511912) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 78074720927756) (lf 6510338079) (lf 6510338079))) (node (node (lf 22541666230281) (lf 774708756306296856) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692565637) (lf 918813494458548240) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 15973253156) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 900827138461597726) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 8265006119719660945432) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 10403020812) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443580601) (lf 1071964474594328614) (lf 16443580601) (lf 16443580601))) (node (node (lf 83418980840614172431630340) (lf 1008905279020490804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 8264898036627138740254) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 882796796832153638) (lf 118211661586583) (lf 118211661586583)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 221203) (lf 6346436645261274316816) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 7896017206044386557996) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 7305649321597894688782) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 92918464454789) (lf 89620398899224) (lf 92918464454789) (lf 92918464454789)) (node (lf 100616656707719) (lf 8264843990133075312664) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736542807803314182) (lf 1008905279020630068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676941) (lf 135252279214136) (lf 15906676941) (lf 15906676941))) (node (node (lf 96217938927759) (lf 819747502097350696) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664227982) (lf 711654508668895260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783528078) (lf 882790748645785614) (lf 130856783528078) (lf 130856783528078)) (node (lf 134156258083004) (lf 1062968271663988792) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 30238650343447) (lf 105558753960000) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 7084360459103108497438) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 130855038312516) (lf 53332287332425) (lf 53332287332425)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 878288798419763216) (lf 13221568645) (lf 13221568645)) (node (lf 8117414155484147122316) (lf 7895981161854204739600) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 8265042159511796252716) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 6125057704176870785044) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 810737553593761820) (lf 1006739467) (lf 1006739467)) (node (lf 3825541157) (lf 6420241640352802766872) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964745) (lf 8265042170506912530496) (lf 48933166964745) (lf 48933166964745)) (node (lf 13724904574675183108148) (lf 15973679192) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1140973577) (lf 900827139401121836) (lf 1140973577) (lf 1140973577)) (node (lf 4362412049) (lf 6715398554930970476572) (lf 4362412049) (lf 4362412049)) (node (lf 14430134419) (lf 828747553654112278) (lf 14430134419) (lf 14430134419)) (node (lf 3449251) (lf 140753059381336) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879239) (lf 112155823800387) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558569) (lf 7527172388865490616350) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008925627905540248) (lf 15973810331) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 918813493921341456) (lf 2617434119) (lf 2617434119)) (node (lf 1368227) (lf 8264952072126085890064) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 7896026214343152943150) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 1071947980845924374) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720907) (lf 1008892084880957468) (lf 86321394720907) (lf 86321394720907)) (node (lf 8560118005452542083208) (lf 8264925054926368129048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 972888033719779464) (lf 698140414741495816) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781943) (lf 7969822192339821985828) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 918829992434565166) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 864776895999770652) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 1933467) (lf 48934106587159) (lf 48934106587159)) (lf 3277077)) (node (node (lf 13745439023113) (lf 6198790635077291409424) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107875993) (lf 7379508369780556333096) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 17180983304) (lf 1810525) (lf 1810525)) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 101715094446217) (lf 7895909104260166680592) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 6715398563727063498796) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 135249326424076) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760533807327459983364) (lf 783709902542848024) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 1008885487811330064) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 7379562419573154644020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241481) (lf 101166210285606) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980775231620) (lf 89620801552414) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763674252) (lf 918817892505059352) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 882790748511567884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248755897) (lf 1062968270456029222) (lf 17248755897) (lf 17248755897))) (node (node (lf 86321931657349) (lf 900827140072210486) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 7084324430306089467934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 130853025046566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 1269899) (lf 7379454313390888255504) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 7527091331768779194412) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 9076536752677232869390) (lf 843877) (lf 843877))) (node (node (lf 110512261111941) (lf 963877532842246168) (lf 110512261111941) (lf 110512261111941)) (node (lf 127005338427527) (lf 7084261376612771282968) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503794375) (lf 7896071254737473241142) (lf 15503794375) (lf 15503794375)) (node (lf 1067481769849749676) (lf 15570862148) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671480971) (lf 918826693899681832) (lf 10671480971) (lf 10671480971)) (node (lf 385069) (lf 7527028272577902870556) (lf 385069) (lf 385069)) (node (lf 630857) (lf 10403086356) (lf 630857) (lf 630857)) (node (lf 2105569) (lf 1108016362565845048) (lf 2105569) (lf 2105569))) (node (node (lf 47830836371475) (lf 1008911880586788928) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 7896017198347805163550) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 140750642962500) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211577))) (node (node (node (lf 11074183301) (lf 878296495001272336) (lf 11074183301) (lf 11074183301)) (node (lf 10551960982613777367054) (lf 7084333429808762830864) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 532543) (lf 963864884029325356) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 1153040261795479572) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 878301993364799516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92919941079177) (lf 7379472332187444281368) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973286921) (lf 963875879145603136) (lf 5973286921) (lf 5973286921)) (node (lf 16443662517) (lf 16376463476) (lf 16443662517) (lf 16443662517))) (node (node (lf 139277) (lf 94563637682220) (lf 139277) (lf 139277)) (node (lf 1466419) (lf 7895990175650529263644) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 127553751924758) (lf 64327403610181) (lf 64327403610181)) (node (lf 3211529) (lf 1153055659521900632) (lf 3211529) (lf 3211529))) (node (node (lf 118209782145171) (lf 1008918477656555596) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 7896125284738862252062) (lf 35737953542169) (lf 35737953542169)) (node (lf 12765570287955020955674) (lf 140753998405750) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3260741))) (node (node (node (lf 10134560903) (lf 79170474893328) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 819734302656217104) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304824) (lf 864786791604420654) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 1071964473520586774) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093899) (lf 783715955963707422) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154485291) (lf 810731501447970840) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296242312) (lf 828747552714588168) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17249001717) (lf 1153029267752779812) (lf 17249001717) (lf 17249001717))) (node (node (lf 14161207443) (lf 1008901980485607470) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 900805693018800156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 2097307) (lf 65426915254295) (lf 65426915254295)) (lf 3375385)) (node (node (lf 48929945346057) (lf 7084234350616960499728) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703129) (lf 7896026211044618059816) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 9002758780282980319240) (lf 6241820749) (lf 6241820749)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 972861642219094152) (lf 6420178585559972954128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 783720898799976492) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 6051198666989325418510) (lf 14967038111) (lf 14967038111))) (node (node (lf 79791760605869320014209028) (lf 819744752580083736) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 30239724199943) (lf 6346382606463792283672) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907571875973) (lf 8265006135112823734324) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040960235) (lf 15973269542) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448974183116652550) (lf 1008895937332641822) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11142112669538808283150) (lf 1008889885857841176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624729743) (lf 130852286726156) (lf 13624729743) (lf 13624729743)) (node (lf 1108019664322756792) (lf 1099009162103128102) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 6641530511650192507012) (lf 107214598209590) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 7895981169550786134046) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 882806692436803640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 8264898028930557345808) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 7379562415175108132908) (lf 12953559197) (lf 12953559197)) (node (lf 942147) (lf 101165002326036) (lf 942147) (lf 942147))) (node (node (lf 110512261243017) (lf 711654507528044572) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 8264852997332330070040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 8265042165009354391606) (lf 14430036103) (lf 14430036103)) (node (lf 7986913395) (lf 17181474884) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 1008913530189774888) (lf 11745222791) (lf 11745222791)) (node (lf 4362461201) (lf 6715389547731715719196) (lf 4362461201) (lf 4362461201)) (node (lf 794697) (lf 882790749048438804) (lf 794697) (lf 794697)) (node (lf 3162371) (lf 9002983993249698086980) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 918844280247222339) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 7527091324072197799966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 1098987171132375110) (lf 123709622509721) (lf 123709622509721)) (lf 3506491))) (node (node (node (lf 1105927) (lf 810737552788455440) (lf 1105927) (lf 1105927)) (node (lf 999903581552459926) (lf 7895990169053459496976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 7379508373079091216430) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 108861718052886) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 918820090991370268) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104447402121) (lf 8264916047727113371672) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 7896125307828606435400) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547829) (lf 2097390) (lf 16443547829) (lf 16443547829))) (node (node (lf 79724123619464) (lf 1008900880973979692) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308936883) (lf 7527082315773431414812) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 12349300792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326217)) (node (node (lf 118209782145159) (lf 117660831105108) (lf 118209782145159) (lf 118209782145159)) (node (lf 11511056563710617518104) (lf 7379472340983537303592) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810587) (lf 1153003977105915912) (lf 1810587) (lf 1810587)) (lf 3211591))) (node (node (node (lf 11208351879) (lf 1008895936393117712) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 7527136352371890192400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 900815588623450158) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040927463) (lf 1099009161029386262) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 878300893987373086) (lf 112709673787525) (lf 112709673787525)) (node (lf 15772000427) (lf 7527091320773662916632) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 127553751810056) (lf 1925323) (lf 1925323)) (node (lf 17249001689) (lf 1044953871812329508) (lf 17249001689) (lf 17249001689))) (node (node (lf 29139004465171) (lf 864790095440904244) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 8265060165114212745244) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 891802896575283236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375389)) (node (node (lf 48932092846101) (lf 7895891089861657165840) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416622745) (lf 7896071247040891846696) (lf 12416622745) (lf 12416622745)) (node (lf 1843421) (lf 7305793433487435923464) (lf 1843421) (lf 1843421)) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 10330573028832560988168) (lf 6420169578360718196752) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516157) (lf 8265042157312772997160) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1153040260990173192) (lf 1826911) (lf 1826911))) (node (node (lf 1122313) (lf 711652308504789016) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 900799095949033488) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 8265060175009817395246) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 118758262374436) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 864777994370547742) (lf 112710479093893) (lf 112710479093893)) (node (lf 3020251173) (lf 7527136356769936703512) (lf 3020251173) (lf 3020251173)) (node (lf 5167947789) (lf 698136016963354636) (lf 5167947789) (lf 5167947789)) (node (lf 17248985305) (lf 1071957877524463654) (lf 17248985305) (lf 17248985305))) (node (node (lf 29139004465157) (lf 98961684193332) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996881045) (lf 7084306415907579953182) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1107975678689460260) (lf 119311441649815) (lf 119311441649815)) (lf 3359007))) (node (node (node (lf 1335435) (lf 3342711) (lf 1335435) (lf 1335435)) (node (lf 1269787) (lf 711647911599128592) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 7379508371979579588652) (lf 1400987) (lf 1400987)) (node (lf 141302345474265) (lf 6125057700878335901710) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110511187370119) (lf 900827138058944536) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059377319) (lf 7526974227183351070744) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026932878448541828) (lf 7896125296833490157620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726093) (lf 118759604551736) (lf 15906726093) (lf 15906726093))) (node (node (lf 87420906365063) (lf 878296496611885096) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260774) (lf 7084261378811794538524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783528134) (lf 738675560569667598) (lf 130856783528134) (lf 130856783528134)) (node (lf 140753864851644) (lf 7969885253729721565240) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 810733705035423876) (lf 918839888039215168) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93694038668630720082395158) (lf 783713202218582046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 891820488761327684) (lf 53332287348809) (lf 53332287348809)) (lf 3457327))) (node (node (node (lf 9463472261) (lf 702640711203520528) (lf 9463472261) (lf 9463472261)) (node (lf 990878240020267148) (lf 7379472327789397770256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 7527172396562072010796) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 134150351650836) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399558) (lf 878296495806578716) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825541159) (lf 7379454317788934766616) (lf 3825541159) (lf 3825541159)) (node (lf 40136939708425) (lf 7527172407557188288576) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007157) (lf 17181491270) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 864785690951942188) (lf 1140973581) (lf 1140973581)) (node (lf 4362444817) (lf 7895981168451274506268) (lf 4362444817) (lf 4362444817)) (node (lf 1728595) (lf 10066550806) (lf 1728595) (lf 1728595)) (node (lf 3285391) (lf 1062968272603512902) (lf 3285391) (lf 3285391))) (node (node (lf 100615985504407) (lf 1008916274136809539) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 864777995511398430) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622395033) (lf 130856380489816) (lf 123709622395033) (lf 123709622395033)) (lf 3440961))) (node (node (node (lf 1543626759) (lf 878307490117713936) (lf 1543626759) (lf 1543626759)) (node (lf 352291) (lf 7527082309176361648144) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 7379517380278345973806) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 135249997512726) (lf 15638241477) (lf 15638241477))) (node (node (lf 80999653353768227677749252) (lf 963856087936163868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 828755251310133384) (lf 7527055291976643887128) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 8265105227498765598796) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880279) (lf 1071947981785448484) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 900815593925050414) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 8264961085922410414108) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 14496235547) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3244303)) (node (node (lf 7896026205551489900678) (lf 1008923977362178134) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719529) (lf 7379481348182792060968) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 15570370568) (lf 1728667) (lf 1728667)) (lf 3375437)))) (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (node (lf 101715094462601) (lf 7379400270195359711248) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 1008898681950863400) (lf 516147) (lf 516147)) (node (lf 778327) (lf 81373255860236) (lf 778327) (lf 778327))) (node (node (lf 40133852274697) (lf 774702703288090648) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229436549) (lf 7896125277042280857616) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 134151425392676) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 918823944785068062) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846771849111306380) (lf 7527172385566955733016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464516) (lf 738675560435449868) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443449529) (lf 1153029267886997542) (lf 16443449529) (lf 16443449529))) (node (node (lf 86321931657363) (lf 1008913530995081268) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759956) (lf 6420241643651337650206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 891803996086911014) (lf 135804653068487) (lf 135804653068487)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1286299) (lf 6420223621556246741008) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 8264952087519248678956) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668572) (lf 7969732108252646506510) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110510650499205) (lf 83568521404440) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875314855) (lf 6346391613663047041048) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 7379562420672666271798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 17181376568) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671497359) (lf 864783498371137576) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959233624260750) (lf 7895918118056491204636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783495310) (lf 972862741193359374) (lf 130856783495310) (lf 130856783495310)) (node (lf 210014640521278) (lf 1071975470918729784) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 47830836387863) (lf 107215269298240) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 7379508364282998194206) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1098986071620747332) (lf 53332287332377) (lf 53332287332377)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 878294295977984016) (lf 10000375941) (lf 10000375941)) (node (lf 1302559) (lf 8264916043329066860560) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 918828887621337132) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 1062939681945321492) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 810733699330375708) (lf 9597722763) (lf 9597722763)) (node (lf 2751766537) (lf 6641602569237720039448) (lf 2751766537) (lf 2751766537)) (node (lf 5973286981) (lf 918839882737614912) (lf 5973286981) (lf 5973286981)) (node (lf 1675403389523623988) (lf 134154915053656) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 139279) (lf 918828892922937388) (lf 139279) (lf 139279)) (node (lf 532521) (lf 7084333436405832597532) (lf 532521) (lf 532521)) (node (lf 16309182611) (lf 882790749182656534) (lf 16309182611) (lf 16309182611)) (node (lf 3514795) (lf 1099008065946943576) (lf 3514795) (lf 3514795))) (node (node (lf 118209782161559) (lf 112163272949836) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 900806792530427934) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 134156391768180) (lf 761939) (lf 761939)) (lf 3178821))) (node (node (node (lf 4764917767) (lf 918823943845543952) (lf 4764917767) (lf 4764917767)) (node (lf 1400995) (lf 7084369458605781860368) (lf 1400995) (lf 1400995)) (node (lf 864796144030826654) (lf 8264961095818015064110) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906676901) (lf 7231952421693516349462) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743115) (lf 1008913529384468508) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044936279962468488) (lf 7084360455804573614104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044945627757707400) (lf 10402988040) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577650871) (lf 7305793448880598712356) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 918841538044854318) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 7896071240443822080028) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232775720983) (lf 1949851) (lf 52232775720983) (lf 52232775720983)) (lf 3162391)) (node (node (lf 31337759301653) (lf 6346364587667236257808) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639145) (lf 7527082322370501181480) (lf 12416639145) (lf 12416639145)) (node (lf 6510321749) (lf 1062939681140015112) (lf 6510321749) (lf 6510321749)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 119307280490633) (lf 8264843985735028801552) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548467) (lf 7084333445201925619756) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 17181016076) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605864921497911300) (lf 810737553325326360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 8265105194513416765456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241449) (lf 107763280150566) (lf 15638241449) (lf 15638241449))) (node (node (lf 7527046286980976582788) (lf 86867056287774) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1062952877763625100) (lf 7896125281440327368728) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 891797947766325260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638143161) (lf 1071975469710770214) (lf 15638143161) (lf 15638143161))) (node (node (lf 99516339658901) (lf 918834390481076278) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 7379472335485979164702) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1098969578946330662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 1286173) (lf 7527028265980833103888) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 819749695819005996) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 1153040261392826382) (lf 942181) (lf 942181))) (node (node (lf 92919001391241) (lf 1008889885857701912) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322024707362447522) (lf 7379409281792660979736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023060679) (lf 8265006136212335362102) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943791) (lf 15839297604) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 918841537642201128) (lf 11745222795) (lf 11745222795)) (node (lf 4362461225) (lf 8264898035527627112476) (lf 4362461225) (lf 4362461225)) (node (lf 794701) (lf 738675560972320788) (lf 794701) (lf 794701)) (node (lf 2105537) (lf 140753461772344) (lf 2105537) (lf 2105537))) (node (node (lf 47832447049751) (lf 1008911876090257472) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 8264952079822667284510) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 972886381565771846) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277113))) (node (node (node (lf 13221666949) (lf 783715955024183312) (lf 13221666949) (lf 13221666949)) (node (lf 86441664369572064459407374) (lf 7379481334988652527632) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 1008900880974118956) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 90170020102166) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1155085) (lf 1155085)) (node (lf 128104447402149) (lf 7527046284777389129752) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 1008911876090396736) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007269) (lf 16510681206) (lf 2007269) (lf 2007269))) (node (node (lf 139273) (lf 107213927120940) (lf 139273) (lf 139273)) (node (lf 3691421747) (lf 8264925057125391384604) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 130852286808086) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 140753864851572) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488007) (lf 1008918473160097859) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339638497305) (lf 8265060166213724373022) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 9076428662987640897544) (lf 1827037) (lf 1827037)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 107212048072720) (lf 11208302727) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 7896026197850478526480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231151800) (lf 7896071250339426730030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 1153029266813255702) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 878297595452440606) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154468875) (lf 7896017195049270280216) (lf 3154468875) (lf 3154468875)) (node (lf 1663051) (lf 882790748243132424) (lf 1663051) (lf 1663051)) (node (lf 16577896681) (lf 7969885242734605287460) (lf 16577896681) (lf 16577896681))) (node (node (lf 14161436819) (lf 1008913530592428078) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 8265042150715703230492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 747687708499165220) (lf 65426780905495) (lf 65426780905495)) (lf 3408153)) (node (node (lf 48932092846103) (lf 7379382255796850196496) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526453) (lf 8264961092519480180776) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 1153012773199069192) (lf 6241820701) (lf 6241820701)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 972878684850667668) (lf 6641539514444890226704) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 7895990184446622285868) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 6051207674188580175886) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432583) (lf 819738699561877528) (lf 84122371432583) (lf 84122371432583)) (node (lf 88858040197222780681601030) (lf 6420169582758764707864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878649893058) (lf 7527172400960118521908) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906726091) (lf 135251071254566) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448981879765196806) (lf 1008893184392585246) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 96218744414351) (lf 8265105198911463276568) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 1098963530625744908) (lf 16040681615) (lf 16040681615)) (node (lf 1153056760108089528) (lf 1108016361357885478) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 702645114753925252) (lf 1008906378532118582) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424767508519) (lf 8264916051025648255006) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 891813891691561016) (lf 1777753) (lf 1777753)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 734170311808974864) (lf 4630618117) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 6420241635954756255760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581245) (lf 7527136367765052981292) (lf 1581245) (lf 1581245)) (node (lf 1892581) (lf 107762072190996) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 878288799225069596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 6346436649659320827928) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 918834385179476022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577896691) (lf 118760544075846) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745353871) (lf 783720904101576748) (lf 11745353871) (lf 11745353871)) (node (lf 532527) (lf 7084324429206577840156) (lf 532527) (lf 532527)) (node (lf 6510157841) (lf 891797948303196180) (lf 6510157841) (lf 6510157841)) (node (lf 3195139) (lf 1153040265016705092) (lf 3195139) (lf 3195139))) (node (node (lf 87421443301523) (lf 918844288233209928) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 819741999237611550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 1107994370387132486) (lf 14564384969) (lf 14564384969)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 810727102260609040) (lf 1006706695) (lf 1006706695)) (node (lf 999903581552459918) (lf 8264925050528321617936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516143) (lf 7527082325669036064814) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 118757322850326) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 918841536836894748) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716168319113) (lf 6641611576436974796824) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 963880277192114248) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023543) (lf 135256305746036) (lf 2023543) (lf 2023543))) (node (node (lf 79724123619464) (lf 1008913530458210348) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 13153894427) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3195149)) (node (node (lf 6715326495144419672198) (lf 123156241842260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 7527046293573482151976) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 101164197019656) (lf 1827027) (lf 1827027)) (lf 3227975))) (node (node (node (lf 13355835527) (lf 1008885487811190800) (lf 13355835527) (lf 13355835527)) (node (lf 99517413531813) (lf 864770298930003984) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441906360) (lf 7896107279136445759534) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577798375) (lf 91270471270436) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 819744752982736926) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452171) (lf 819738700702728216) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 130852286693384) (lf 1663115) (lf 1663115)) (node (lf 17249001657) (lf 1062968270321811492) (lf 17249001657) (lf 17249001657))) (node (node (lf 46731190509587) (lf 864790088998453300) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 963856087936303132) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038389123694614) (lf 972867689868099620) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3391773)) (node (node (lf 48932092846089) (lf 8264825971336519286800) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288604825) (lf 8265006128515753967656) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101304989) (lf 1062957273326321672) (lf 15101304989) (lf 15101304989)) (lf 3211609))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 10330573028832560971784) (lf 6641530507245635469328) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499763) (lf 918826688598081576) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 1099008060578234376) (lf 6510338135) (lf 6510338135))) (node (node (lf 40133852209159) (lf 878288798956634136) (lf 40133852209159) (lf 40133852209159)) (node (lf 99517413499013) (lf 7896107262643771342864) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 963865983540953134) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 15570599972) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 878307491057238046) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020251149) (lf 864774696976515096) (lf 3020251149) (lf 3020251149)) (node (lf 12249052438445024641036) (lf 698139315498287116) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17248985273) (lf 9002839861568947552294) (lf 17248985273) (lf 17248985273))) (node (node (lf 46731190509573) (lf 107214463991860) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 7379454321087469649950) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 140748495478820) (lf 135804250415255) (lf 135804250415255)) (lf 3408159))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 237595) (lf 7895918111459421437968) (lf 237595) (lf 237595)) (node (lf 855787295240175770) (lf 7527082324569524437036) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1153045214564942040) (lf 6789140487533087719438) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110512261111943) (lf 918817891968114712) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218610196615) (lf 702645110390882328) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 15570763832) (lf 15906726061) (lf 15906726061))) (node (node (lf 96216999387271) (lf 783718705078321192) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071952929991475342) (lf 7379409283991684235292) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122059348295822) (lf 747682759824424974) (lf 122059348295822) (lf 122059348295822)) (node (lf 140753864720572) (lf 1062958376059191352) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1237015) (lf 918839882200670272) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 8264925058224903012382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 972885282054144068) (lf 53332287348761) (lf 53332287348761)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 878287698908119056) (lf 10000343173) (lf 10000343173)) (node (lf 990895282651873428) (lf 7527046280379342618640) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548461) (lf 900814489111822380) (lf 1548461) (lf 1548461)) (node (lf 1925351) (lf 135249863294996) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 783715955829489692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 2751782921) (lf 7895963151853741735960) (lf 2751782921) (lf 2751782921)) (node (lf 5973286983) (lf 900825484228100160) (lf 5973286983) (lf 5973286983)) (node (lf 1675403390463279156) (lf 15571026008) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1140973581) (lf 878307491996762156) (lf 1140973581) (lf 1140973581)) (node (lf 532525) (lf 8264916049926136627228) (lf 532525) (lf 532525)) (node (lf 5839167571) (lf 738675561106538518) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 1153040265150922822) (lf 3318163) (lf 3318163))) (node (node (lf 118208171548823) (lf 1008916280780783688) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813353) (lf 7896071241543333707806) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272217) (lf 1108004265991782488) (lf 15101272217) (lf 15101272217)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 900799095143686160) (lf 2617368583) (lf 2617368583)) (node (lf 417827) (lf 810727103401459728) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 7527091332868290822190) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 6125057705276382412822) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000833945388945089052676) (lf 963877533110681628) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044936279962468516) (lf 783709903683698712) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906121) (lf 698134917183275016) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577880247) (lf 9002758795676143108132) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 900815587818102830) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 7379562406379015110684) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 14496784472) (lf 1761367) (lf 1761367)) (lf 3490067)) (node (node (lf 7896026205551422750854) (lf 5756068777307456864272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 7527055300772736909352) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 134149546344456) (lf 1663131) (lf 1663131)) (lf 3440973)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (node (lf 119307280507017) (lf 7526974222785304559632) (lf 119307280507017) (lf 119307280507017)) (node (lf 516123) (lf 8265105207707556298792) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 6051198665889813790732) (lf 6376054815) (lf 6376054815))) (node (node (lf 40134926082057) (lf 878296495538143256) (lf 40134926082057) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 8265060158517142978576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 7527091336166825705524) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 135250937036836) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 918821190502998046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877763674276) (lf 900803493995544600) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990904631520952460) (lf 747682759690207244) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248887001) (lf 1071965574105972774) (lf 17248887001) (lf 17248887001))) (node (node (lf 99516071190675) (lf 864791194952532022) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 6641602572536254922782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 972868789379727398) (lf 135804116066455) (lf 135804116066455)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 1302683) (lf 6641584550441164013584) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 7084369473998944649260) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668568) (lf 1044925283033186318) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 92919001325701) (lf 107212584943640) (lf 92919001325701) (lf 92919001325701)) (node (lf 100617059360903) (lf 6420178589958019465240) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 7527136373262611120182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497500845) (lf 108864805060676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745239183) (lf 864783491928686632) (lf 11745239183) (lf 11745239183)) (node (lf 4362461229) (lf 8264852999531353325596) (lf 4362461229) (lf 4362461229)) (node (lf 1071978770662473870) (lf 127553751859214) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 25636356158) (lf 140753327554616) (lf 25636356158) (lf 25636356158))) (node (node (lf 47832447000599) (lf 963875879145463872) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 7527082316872943042590) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 1107993270875504708) (lf 48933972287513) (lf 48933972287513)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 774708755769425936) (lf 11074117765) (lf 11074117765)) (node (lf 10551960982613777399830) (lf 6641611572038928285712) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 7896125292435443646508) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 6789149498030877360148) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 819744752848519196) (lf 13624254603) (lf 13624254603)) (node (lf 31338833158153) (lf 6715389545532692463640) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899512329) (lf 7896125303430559924288) (lf 4899512329) (lf 4899512329)) (node (lf 2007283) (lf 135254426697816) (lf 2007283) (lf 2007283))) (node (node (lf 1140957193) (lf 918841537910636588) (lf 1140957193) (lf 1140957193)) (node (lf 335889) (lf 7527055294175667142684) (lf 335889) (lf 335889)) (node (lf 1089988771729391762) (lf 891797948437413910) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3547567) (lf 140753327816792) (lf 3547567) (lf 3547567))) (node (node (lf 100615985488019) (lf 963882476215304259) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772715033) (lf 7896107270340352737310) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 135255903395958) (lf 761931) (lf 761931)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 918813493921603600) (lf 4765048839) (lf 4765048839)) (node (lf 1466531) (lf 7379517363785671557136) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 7379562416274619760686) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1071957876450721814) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 774708756708950046) (lf 112709673787531) (lf 112709673787531)) (node (lf 1044936279962452104) (lf 7379508360984463310872) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262138234951729288) (lf 738675560167014408) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 135805189939383) (lf 7969876235535350530084) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14161191059) (lf 95668451049518) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 8265006121918684200988) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 16509747227) (lf 65426915254343) (lf 65426915254343)) (lf 3277079)) (node (node (lf 48929945346069) (lf 6420151563962208682000) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639129) (lf 8264952085320225423400) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 1153011673687425032) (lf 6510321741) (lf 6510321741)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 119309428007049) (lf 6198817656675055681552) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 7379481350381815316524) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 1062939681408450572) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869319544422404) (lf 810731500307120152) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 5829873772398985314328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 864790090139303988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638012073) (lf 118758396592166) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 107212987596830) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 8265060162915189489688) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 972862741059141644) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153056760913526968) (lf 1153040263003439142) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 99516071190661) (lf 100066497560630) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 7527046288075924013086) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 1107976778201088038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 756683907872915472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559221) (lf 7896026213243641315372) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 82473304375316) (lf 843843) (lf 843843))) (node (node (lf 110511187435657) (lf 1008913529116033048) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486285992611741450374) (lf 7526983234382605828120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 7527172402059630149686) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 134153572876356) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911367) (lf 1008898686447255592) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154452497) (lf 6420241642551826022428) (lf 3154452497) (lf 3154452497)) (node (lf 6510190609) (lf 747682760227078164) (lf 6510190609) (lf 6510190609)) (node (lf 17248821441) (lf 1062958376864497732) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517438318590189256710) (lf 1008913531800387648) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 7084369466302363254814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438467608) (lf 127556637646918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 783705504496336912) (lf 13221798021) (lf 13221798021)) (node (lf 855771350710796430) (lf 7527055287578597376016) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309023) (lf 8265105209906579554348) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 101165136543766) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888523) (lf 864776894858919964) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716168335497) (lf 774702704428941336) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 8265105220901695832128) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007221) (lf 16510713974) (lf 2007221) (lf 2007221))) (node (node (lf 79724190736521) (lf 963877534184423468) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282405043) (lf 7084360458003596869660) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 11007123492) (lf 64327403610133) (lf 64327403610133)) (lf 3260681)) (node (node (lf 118208171532423) (lf 1008918479804039244) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953443865) (lf 963857187447930910) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 6124985639985762959368) (lf 1810643) (lf 1810643)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 963849490866397200) (lf 13355786375) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 8264961079325340647440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 8265006131814288850990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 1062968269382287382) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 810737553727979550) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745468587) (lf 8264952076524132401176) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 891797947497889800) (lf 1679563) (lf 1679563)) (node (lf 16577896633) (lf 1044943976207532068) (lf 16577896633) (lf 16577896633))) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 918820091528314908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 828752501791981604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424537)) (node (node (lf 31337759285257) (lf 7526956208386795044880) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 7379562412976084877352) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241755165) (lf 1062950676256456712) (lf 6241755165) (lf 6241755165)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 7969822186296669536392) (lf 7084261372214724771856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564827) (lf 8264925065921484406828) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 90169483231246) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454791) (lf 864780748853870616) (lf 92918464454791) (lf 92918464454791)) (node (lf 88859811084653856798556166) (lf 6715317487938654404632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 900818887158333492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726059) (lf 17181229094) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365067) (lf 1008913529518686238) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971407) (lf 6346391615862070296604) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966907023) (lf 1107970729880502284) (lf 14966907023) (lf 14966907023)) (node (lf 1153055660596461752) (lf 7969876246530466807864) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 810733705035423890) (lf 1008913531129298998) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424767508503) (lf 6641611579735509680158) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 972878684984377400) (lf 53332287348821) (lf 53332287348821)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 684626312694005776) (lf 2483200005) (lf 2483200005)) (node (lf 103914386137229) (lf 6641602564839673528336) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 864785692092792876) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 118757188632596) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 756694358065217564) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751782949) (lf 6420223625954293252120) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 7896125297933001785398) (lf 1646665) (lf 1646665)) (node (lf 16443662547) (lf 15570878534) (lf 16443662547) (lf 16443662547))) (node (node (lf 6420178585566483398790) (lf 810742501865848876) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 385041) (lf 7379472334386467536924) (lf 385041) (lf 385041)) (node (lf 598033) (lf 972862741596012564) (lf 598033) (lf 598033)) (node (lf 3219847) (lf 1099008064604766276) (lf 3219847) (lf 3219847))) (node (node (lf 100615582834835) (lf 109956800512067) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 8264961087021922041886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441666201) (lf 140750776483867) (lf 119311441666201) (lf 119311441666201)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 878301992559493136) (lf 1543577607) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 6715425569931664982032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516127) (lf 810743596075876398) (lf 516127) (lf 516127)) (node (lf 6778560549) (lf 15570485270) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888517) (lf 89620667334684) (lf 24740957888517) (lf 24740957888517)) (node (lf 128105521160357) (lf 6715398552731947221016) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 8265105225299742343240) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986896983) (lf 17181868148) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731948684) (lf 810743601377476654) (lf 9731948684) (lf 9731948684)) (node (lf 16308953267) (lf 7084369465202851627036) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 13154607172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244301)) (node (node (lf 7895918115861830975622) (lf 123151745450051) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974313) (lf 774711500521963560) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 107761266884616) (lf 1827019) (lf 1827019)) (lf 3260743))) (node (node (node (lf 11208417415) (lf 1008913528579162128) (lf 11208417415) (lf 11208417415)) (node (lf 95119098552453) (lf 7896071233846752313360) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 8265042160611307880494) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 819741998096760862) (lf 112710479126669) (lf 112710479126669)) (node (lf 15772016811) (lf 7896026202248525037592) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1098963530357309448) (lf 1679437) (lf 1679437)) (node (lf 16577798361) (lf 1153040262869221412) (lf 16577798361) (lf 16577798361))) (node (node (lf 29139004497941) (lf 918833290969448500) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 1008892084881096732) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 127554355945508) (lf 119311441748167) (lf 119311441748167)) (lf 3440925)) (node (node (lf 10330428896601853558792) (lf 5829873768000938803216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526441) (lf 7527172394363048755240) (lf 12953526441) (lf 12953526441)) (node (lf 1810637) (lf 1153029265873731592) (lf 1810637) (lf 1810637)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p28535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e404b507b826a00b2828c57109593eb61d68faca06b1a2c82847619fea025a2c6c21320f516262c685888b1f020481a451f8a3e17a2296c4890102163c25e45298a52177c29644e38cca138a1d8c8290ec1084610883b0a05f0e8c2ba902f209141f610a907b808e030a823c665208d41e6064811aa0ef04bc06247b790621edc208418b82ce07bc2aa80410315411613182c7208940f62b8903c8ee31efc3b840998cc2026283ac633095541ce3ad87bf0fc612a624084a8a07b12041648679207a41c61cd9048a0df1a5c05f504180de4104824506d84d63eb2835c5c1043941a637683bca0cf0824061506586de27c2831c6e70cad41860379060a08341043d144a3890e128a81ed03d0959416608d87650fb9414e2f185df0b211f3e3e7882b00de414a0dcc0410aaa059c24b81b90f9a1db6414876c8b0f121c02890588763161c1d881e0a0c340fc81e809aa087410c04b505f89ee14aa04dc2630135096e12d9018a06b19fc24484db20694176325864d005940f681e87e0a0b71224330805109ae416628484a08b1316242f44583891219f426d8582a0af17ec7ee50558c663fca3eac4d70d310ae613582b88e8f1d1c3ea50538fb64002002c005037140160118112813719dc80240998d361aca000c0990002026a828c3af0571411e2439046a09f19e47f9504d8efa1e1a17fc2ff084d3fd67fa87cea09708fc0d1504780aa411a824c2630cf20a827e4c6811f91411e27084a29ff7098c0f8839b1ff60262822c319053d410e3ad90418f7e1f8c800503f890219d42b784aca07b202c3d04fef8c9e1ae22ccc47f0cb6154c24b44d9891213647f745978b2e17742cc503b8cde138a40dc487103540e633a8575095940de04b875990161d621dfc20f00e6030a1dec3bd08360efa3cec79d0ecb20843b250358b0a12f2819c01700260772818c26305920a7c7fc8096a05f06e43cf876f90321dba1c9c2e309ce03121c7c393082a0e3a816c619096216427d6c0831f5940ae0e3861b0b29079630a862c83c3079400e81e0a05309a4027828ea04f13dc2935025a04a38fc75281ed1cb940968128e3b03ea38da812c1fb03de395a811c69b0d714086099802c857711a423582baa03f119c1db501d82d6077a80dc16b03414066066813ea02f03340874f85845e3e142f450158baa1764292463187fe031a12dc61d04b518be31885d50c5d1ef641d84110f961ef2809c3a7106a1ebe41387aea0230c3c18a82f902190976235825ca01f155c5794249845a0922806c3ff08e5402e066810ca01308cc116810ca00f09b417c802c9fe7018c7f95005873a0a82801c46308e5400633c84ab890212aa40ec48100de12b23cac795103220727ffc357084d3ff613586870cad3fee1508ff98f361d426eac15302aa37527fbc0950f231e447fac82b0ea53fce24084ab012a1f663ec88290ea13fc617b83228fdf209c3f744e3890e138c7f7c04b094509ee1308fa904f53fb62178470892b11fc24a4feb90521f627f4ce99057e3a1a7f3c5db0bce143a004c00901d109de13082769fcb01cc05f4fe380e201dc2934fe18ebe1e4a7efc4f70a1d3f7630a86288d7f1afc2f44fdb85ee034409f4e0b82a60534705411582d60672088c111002a04527bac4691ee93f6611484570356093a7ebc813102a1f1a7eac22f04b53f4e2bd847d8e961e2223dc5ff0e51069639387290d7a19a432b419f833e005c0d242dd84d20124338838105ba0a52063c47d082611ea062c0c70026031239fc7530e7b004439f873c9fa31cbc7e7c82f10191dde41387769f9b199424e4fcb8cce0b5434c4fc984d60eb416c82b88b07160c25e4fc786be109a40fc35707711ffe7e187b28e8b1d143ff85b48f6b20643da47fd890e09a402b802c8017002c00087fc8ed320ac3b447478e8e207a698cd310bd13f16339805709411ff60c587fd0b693f0e41587908f3305b421347498e921e62069c23301a53ee640c87fe8f0b3ee43c24fc18cda1aca7dfc68b05713ef613582ba9f7705c40ee4f5f8bfa3d7a7dcc83110193ede13f830c9f6b0bdc194425d8c3a08bc09e825c9f5708b47d54fb384d61a3415d4fb1887611e23afc8210ebd1f4e2e48f588ed7062c3e988190ed51ff63fe87689f5f20ac3e74fad8d1a0ae23f9c8310fe51fe63be880e8fef20543fc474b8e961fda7cec22d1f393eae300843b04913ea63ea880b0f2d3e9e2ff85149f4b10e47c64fa38d2e13ca3fec82b0ff93d863008f609f431eac413877e9f3b180c7ce4f9f86a20cf452a4f9d889209227cdc2f706493e6621c84729f2f0ff42394f9587e63d9a1e0c3c11f2710841964f91820a09227c7c26d04de109a7c6c2f706253e2e22386b10e553e263e1877d905a1df27c3c27d087e0c327c2c17304b51ea641687a89f07122c24685e89f03151c2bd4f7f86ae3df617b843f084d3dee1a3835114893de62208195048d3dde1f582209eeb08bc0e2825a903719bc25147c98f1e1e6e414879a8e9f1d3c3e447a590361e927b9c16b00593dc6117825c9edf1f047b6c8310f093dae41c878b902a1e2a417c831105d3da61f88f67886e11ca7b2c43f061d3d8e41788310f813d8611681091ebf1114124474d8e9a1e02123c22d048d3d7611385f1085e08e27adc2290c1611441274f598176088a7abc4fb0a49) (ReplayFast.packedGroup 6 0x206435a88b71c5d38c629488190d6a21fc717c69320c538b60628e8109ca3a1a715c2db1d0d389e25385289c4b119423c4e1b9c36387a70ec2c520c1386e73e814d19ba031425f8e8709ce13947408e8500d23f3418c87dd0eca046c00187db1f5e166482482c51cfe38463858e8c99bb031466e8e8699bf15542494cdd89be3a0a410d03f0ade337a3d1c77d1eb91a8620b82488cc71eec3bd42a39fd63f32109c5e90d421ae208ece391cfe07ec74240c5823a01d410980c51d0d047670f8e7d19ba084c331811d1caa3f343f187a30cf201a44108e2917720e541514b118cb6125a410cb11104206d4151c31905453376743909b1d052ee65dc8bcf035632e25dcc1af035a2ee2560c79b054120867148ab490172b1460181ad170d0856234825e823b084c08e82151c4a01d44118e111c5e012c16d80c2842b047466e8e2f0e2a085408e821319ba198c70e8e2f213638448238e1b207638c4713838f03da0dbc1628ac0842b198c08e8e1d19ba38bc84d8e11208e386c0b38e2b057a0b8c71381ed1016085208ec213023a3a1c03a80c585b6030c022815f01891d063a0811a823b3a1c66e8715023912be02586650941047673f8e2d1d0e208466e82130cc63a0c73e8e55018a0504162867900ca1f2c3d090a10fc240ec823811d095e3a341c78e39035a3efa716c66310423a1c1098cdd029a38b40af90a10b0e3a22716ce5505c6428481d9047071e39fc71c8e8d03da419266ec821205d085637f8e328427084c10b82151042423c3318e871d061c241c78e551c723a3466e836f1cfd337665085750dfe3a3a543c46504ad084e70f8e871042423c3318a87016a084c34086990cc23a22109c663211e208454380b51d0e38b41098e831caa3a142b88cdd0e1638e42ab8e8c9c5b3a0c7338eeb1dc60b147164e679d06399c2b88c031cfa0b1473f4e6780d239a477b8e6699bf1f7c7dc85b6950f2064543909f0a82337a851c46904ad41061cd9040a11f423c85150a785b601d406050a58c661252851c82121433a0c2608e80904301dc4108e868e831d943a04a87950e427e7418e850ae2395284ec66b2109426e03b8820a11f012c74390758cca128a838c4f901a53e466bd85e88783119c1e04e298c3a0962416c505092920a683a84948cc7198c414479d8cc21a62331c82d00e63a1c4108663008a1e72416c0731d0e2084331804b002e20b410781df03c611a47b886170b95384671584c11c5120a60398663002e20a23cec20f01521e7470f81471c211e76543881915122a142cf8e848cc7198c039879d1d0e198c1718e7e904f1a1425e479d8186083473f411d80ce0c6414f879d0239198e039882701860efc1048e87104214a4817867b0d3238e474283c30cca198c740838f1d1a15541b78c9e904f01cc15e88271d0e0b6c41090709c5b426c7168f911dc541c670f8e831cfa41260348f909deb3bd47e6503182d620a2413ce872062209a822c6950dfe1c243618656a07b17742f18526a073119c1dc50318e1e3a42413c3c300e6209c410902f9d0a131c741482785ce208c4134ffb81d600b27c8cfcd0cf20c6477a4efb8c2e3dc2413c8271df53bde7e6867906320b1477ac7e30f460a7a418c687056d20b64168ef509823bba416c4cd098e3bb2415c615204d20a60ef81e308d218747b84827898e3bda411c68d0979208633f84bc90333f7430a908e837307bc0dc46bf9f061afa40ac0612061204e1648ffa901701bc817480980de40f2403c0612089201624090388f9701bc8384239844e08e2128c22904a109d63008f9084c3098413a427984c209e211dc227047508f6113823c846f089c11b449388fe124a12ac22904a9093e114824e8547098c151429d84c60a72256c48109590a7e131829e895f1204257478d8f961e323c1c7cb0f051de63e587788f7320543dc4169902a05a23dfc81510251d6e3df875a8fc3202c3f047ab904e1eaa3b3c82d0ecd1d0e41687428f7720c43dd47ad90621eb2401c81910451fa641087e88ebb20ac3ae473b90521cea2e9c8090ba5200640285d28f7720042e947b9900e174a3b3c8030ba510463dd84108e871ee420841698ece05a2008c74300211d063a080108e771cec0084393842e0e4a800c06f20910aee13582ba9f9b01bc8004f9988c63e627e5c4871f993d7e3408fca8d1308b47af4177846205da180c26d06010ade13582b6856b09ac15a4243845a090a122c22d0489092e116824a852f09a414b429584d20a52148c26905210a4e1348292893f121c24f44a5890e129225ec48909790d8e13783628a9f12342a7428f84d20a3a12cc22f04b1097e117825e84af08bc12b44a1890e128224ec48709390ed603f83b48a5b1a242964fc980fe3f227d9c0831f653f162438fc49f1717fc7c5509b80d201bc7125099884210741dc5097837a00b218ac11f00590c461888417062942560bc821ca12704bc0af50918baa423e2ec85268b0f19ac2c34f7f88ce3dfa846c17103c51e063c08411102a1eea845c3650341422603a82d720691e8e3df87a2a10f0ea4213508589ee144a7dfc36f15810ed613583b51f7d0ebe13583af0d160ad2841c61d09ee149281ac26b2069420640787ed905a1fb2828c48120a11afe35f85e902e6153a24bc47f092d0a8613182a09f5b09ac7d6507f8066)) (q (ReplayFast.packedGroup 6 0x12548e9cff5012947460a98ce6875b0eb481951cf846208bc0f481f703d635dc6a391cd875a07728e5c60b2335472602a8d34a38f060456a51c58d020ada8e1d1c30632364a8e1c5e70bc2176c2f28d30a3830cfc42751bf846208cc14982690c8600b24a7c45108e125361188233129a253c01651bda37a0afc1668cf0a37b35d41638ceea37735fc15f8d90a3731c0c39547458ade1d1481f51b781c608ea3d7c44d074a11c43d787c4a36b09b41358322a36717c487f51b19f3a01348bf51af83a2075c01646db8c12089c2f887668da71b4c36d8656a35b11a430d81d91fa946ae23481c504ad46a630d81c704b1469e30d81c71fa9469623481d504ad468e2f880daa34317c406d87f90c41467e337909f09464676082824a8bc7178c2ef8594a33709443c2c7850c414666417917281b710d406d823a8a2b13dc28a519781aa045c0af519588921c9a8c9c6130b7218a28c8c5470b46157a8afc60322bd45fe301917ea31f100c280518d832a0e3a8c5c671052d17463018f788a030a9c172432b8ba214042ae43278656107419351898c3207042e08594a2df11048b75187854a0ef28c2c1cb0441460e41a872ca30303fc7ce517f8892091a8bec0ff048945ee2a58176a2f31cd423b51778976409a8bac43d0e5145ae308845f0dc245aa8b9c45f0c221cba8b8c4fd01a545be0ca8242a2db118c7ca4fef8c923fba8b5c1b50e623dac12a51698dae0e2a8b3c5fd03c90a463368290a2cb19c4336872a9f5703fc7d55163887a458639a90f4a2bf1124394515d8e6618aa8adc73322b31b5c393514789fa451a8abc2af203d4556229872ca2a717f42e38fdc87cf11841f35151825e0c8a8a7c7f70af511ce1f28472a29b1cd4895514b810208828a4c0f901da00b28a3c12301a5451613e82e4a28719ac25151418dba069c1de513f888e1ccc2fd8726a27b171c82b46898bfa1a24123804d01e20634016513b8f5e1e22875c4450bfa43aa89cc40108e544de3368294a23b17f488e51358e6a031a899c27d22621c84187513184fa0e2a897c43921e944b607e8f9ca257100406351298e72449e2e3862ea24b17ec87b51238b3a3f722ddc5bb1fb9448603d802ca23f17f439c911d8b8e446e30a862aa2331ce488bc615222b17ec316511382020c4a888c3f5018d443e39c8478a21b1184884510b88c210f4884c3e908ed441e21e90f49df711ac77d510588be1cb4881cf6b04a1440606a8271061943fe0bf8238a1fb0e44210830ea1f71fdc39850f98f7220e287bc6130b7218aa87ac46308f143ce370872c86d30da43db50f1886217cc07190ef831208f277dc12b1df50ff61fe80c6a1db04ac19447f78fee20e2875c0fd04911dd63be87749ecf11841ee8f66851f014c14750e9834e439e36e83baa1cb0a9419150e38cce0a423ecc061099619e404b87d90959438632f8f68a1bf082480e50dd8cce012414950dba136137c0e680c2a137137c84d47d58cca1f523ffd06106da1ffa86cc05d0292024286bc1f71dee1e4400050d5808641847d48598a1a701340d1822d048217a27b9c0791ee543460aa8000a19f19e414f50cd9ed2053c7fb50cb8c660a7a864c7590001431e0b68362a18b053c00050c38cce1a623b0c7610b312c462ac8b10904301ec41050c1809a412c0d18f8f1ff542fe0d8873c9c6300cc2688e30a15b0dac13046738ce642b285ec2cd0cba0dc404890bb8f2209e2844c0532111145e32f8516a173186c7b850b785aa0a52360c6c106c5412e026904aa16b01fc1d682b8870f014c3388387052942ce3fa8576a16319cc02b84a4a15f1a8c18050ad80ae128a2bfc5810afe17a2855c65f1c6142a632f849504ee13fc1819016a143015c717509f80aa206a847c65d1ed138be16a8e2e8a3f1994818451b8a36147a845c30901d1422616f866706fe0a52830c36d20c1419627f90638cbe1252830c65d04f120b632f882ca0a30d5c1dd47ff8ffe0f6281dc07f1c5d40c626b84a0a05f1a3415b4fe5841e3f927dfc50517fd3da601d830904ed3bde0208eeb86d609e21dfc4e700920b841df48018fde2002771c67105293a361ab8467077539a62ea85949ccf07040bb4e5585c2012403a8e2e9c73118c7b44e338086197c718836b0e931f5c3a482789c63155424b4e2f8d02199c15c82b7052a3dfc1494e2d8ce60a4a40cc8190ae21d163a287de9c5701cc10680bc9c3f18642c84aff877a07d41cd8afe9c3701dc26f80c09c2318747ea4bf387860ef41cd8bf299bf110430082468a2f010c84582788a2314442ec851699bb010466f48318d1a04bc15b431582d60c5480e4821864220c240cc06d20a11776367865687cf0f9c23940038006387a2d9c6210ece203a1dac357071103162ee85e30a55000e06280031d0a139c743411d8bc2179c293400399ba01a42538e1b00ea031425f859d1c5638b424784e90d020adc15c8317072a053408e90891f923a3c84f903f00061f7c7dc85b30aa6384208ec0c51c3633742538e2b00ea1674716848f09d21a0415c82b700d209ac25f8e7f1c5e047474783b51c62395405b81f51031047673f859d104207a40fa811d20623952717c0750d020ae41ca82b7062e12fc74880030df23a3a001c0690cea40fc2b787db0fba1f7c7d787651006046c37180030c6a14d424a48198a52) (ReplayFast.packedGroup 6 0x41b43738ad38d9e1b0a1edc26b1b9908963ea85e7084a107c2ed82250a1e0f6c16c8fad205e1c5481a832910622b4c0aa8dab0bc217942ca8dc51b9e33742828d1a99bb2a342b98d5495a717842f285950bce176c2878ce719ea33ac8e88cf91a0214142b98a8c87b708941ed921119f92b0626984cf1b4d0f6e6e88cfd07b6136c1128233046212243ea826b005a00bc5608d111a26345c16891eb0ea63ebc2cc87031a392b0667e83db09b60894119823109121f54135802d1b563714282802f1b460b448f587531f5e20b466e8d8100a6350a1edccfd0bc2179c29587d502aa0f6c16a91ef05a2356a1edc5e70faa208c2ed82250a1e109420c830d24020f6c2c78d0b15822b4c1848c450a0a366c0fe8da695a735dc0fe8d7c958343443a98fc31abe47e46ab43db82aa17842f3852b15820f6c6854ac1883e108c522812f1f66094e37683ba844b08cc11884890faa09ac01685e7084a10642f084230ffa135c02a830d104614ac67e815515823ef48ee8389044a14b410f825315a60f6e1848d80844b48048f7841908460e2441185e10bca16540d382251f660e540e6825315a60c246be91cd1a6a35dc3ab91cf0f6a2b8c19783da95a708b459f8c2515a605fc69f81fd1a71094e20c8423071234346838d1103ee0dac5774225845e045c112822d025e0a945108a0d148a298c537843306aa117c3088dcb04a547be81791e1825e28ca8eec5e10bca0b647d687010b293ef61198231091209ac016805509ae1ff438a822f022e1a341128419045a108c1c485831f7a04bc5108a0d148a298c537843306aa117c30882511b971e1c3a18305060e3432560c7d50832109411982310ffa0c3467e8155091209ac0168055005e2b046868d0709a6345c2c78d0900be07ac85e91dc958317842f3852b09ae208c1198231091209ac01680550ffa106421184d315823ecc81782d90712160c6be8d3f1b3e0c240fb836b159a073410f4583883e108c2c1858f07752b0626b8823046608c43fe812f1b02484c6e283090b8227b23eacac119fa478425f8ac119ce054c6e5867f091247dc3ea8fe6a3c347cc5608ce71b9619fc6b586610912179c11885db0466485434d91ef04d21ff4016850f19ea014c8fb86b30a0a33a426d827f23c233e28f7cd6b1b96485434d8ac119ce054c33085e7084a10642ed830d23de485e28786b2a42b2b0467e51f3958233c46e5867f1ad6122416291bd19e609a467e8dcd8cc2108c2f2869b0cae1c2c38086c29583372c2f382310bb608cc0aa8ac1058e0b448de8d0f1b121ff484487150a1e362c69b8d8f0a0a15540b18a8a958305546e5867f1ad6198424485e7084a10642ed8ac11a1e01848f98dcd0a1e482c68980950ea63ebc68d869b23ee1acc26d830d1a2e09a42cc86570d9e34726e6cac102aa37328f9cac102aa133c6898dcd8faa346a560c1551b9619fc2448231046600c46e691f30ffa2b046ba84d31b1e411c2c78d371a92017c0f590bd0e123652560c1551b9a12246e5867f23e61f54018806109a6371490985830b1e02446e78d550ea219dc1d18ac08fab1064212823304621ff41868dcb0cfe107c29087d502ba0c8c17283ff2405484e6e290470b1e350c0f58d54a3e712fc2f384250bc2107c2ed8233045e143c8fb832523e614aa908c4cf1b5547de6b58661084a08c420c82330d361acc34c830d04fe09a40164dcd82aa372c33f8d6b0cc212242f384250832176c21185e523ee143c6e6869b0d660c34134865724131b3c36186f90e4d37360188489046208cc9048269005a014c6c98061012a1d4c7d78dab1a8614145888cdd1b9a1c246e25209806248246c58d7521c2483e7d4882ca41300c403080950ea63f0c6c090e11b5547de0aa8dcb084a08c420c82330ffa135c18691ef23ee01846c951f7806208cc11887fd1b020c248668bdb0cba0b943858dcca3df135c33f85210faa057417283ff2411372e2128231083208cc68c8cfb1b22053c1638dcb23ee36a43fe830d1afe0ba418491ef145547de6e58061058e053c0188505099e02543a987511f5e1e6c24a8633100e47da906c2d11b410eb61d68d52a41700c401b8d12a4133dec53c52078bce17842975203a4060cf4902c3331485480e51e834714a5480616682d11aed3f867f080e8a3ff1c448fec70b0e4d47ee01a80311a1947e616690e0a3ef148469751f590f2167c43a4dc18df21bd43934db5a3ea13142688db71b6a1c3c6e051f59b4a36a42658da70e1e36ca8f9c163027d47a68f48d4ca3e3179c2f08524a3df14840ae51cd806208c411790c5012a07a40fe81f300c235dc6a391cd1ae912b603184aca3db08c41168053033947ae0fe90d09b7b1a6c7fe4dbb9b7a37043798dbaa3d308c4117858503bd479e143830ca3c7018c16791e2a3cb0b248f1c1fd012d4176118823320b947862aa8c06a08b006400d86610846179434d90450d31476620c85db0e121c3c393427b897e476413d8494a3bf054c2828a46a38f10641168423168231345ee8189238e309c1fb8388a38f471c5a051d7819605140744e0b9c1602ac0a98a469c17475c024822d16822f748dd88211c162b540c08c4c9c1702a47058a46a3af01240238709045a2d0420c84230722475c61351dd8e1234728edc4c909a636d28ecc22d1682475e0c48c4ca3ab))) (q (q (ReplayFast.packedGroup 6 0x2152056c543094e106421284ed061a026c6b585e70bb6342c8f887e90ffa143c05684c11b5102b68dd8153045a0894056880501563efc6af4805950628340718a44815b02cc0568a01146a038c5154225a376054c1188233044a00b23fed1bb02a608c4119804b005a1ff4112c8051aae0c2411280b9109d20164a483091aad1ff625f91428fd335ac20c842509da0c3404d80991fce012c27291428a87106421284ed061a35ac2f385db090e190c328921689db08cc11887fd0bce176c28782690136012401684ad1a1608cc1188269009200b43fe8d5f02a614142608871137a02e449a8d59058a35a46ad84e72112359c6998555139912b62448d628927109420f8233045e04fc2908324844b08c41198921124a00b206bc4a723e1026e6b5822501ae179c212823108321784119809b09fe124c0aa85430a4a149c04c830d0ffa36d425684ed0a0a36946c587d7858e413a276cd151a1e19e42764543846208cc8fd87fd241513b60318ff309560b1c16682d10fc6343c6868d110eb642247e480931a0e07ac6844493813613fc11280d71ad6179c2128231083217841198ce70a0a33d43fe830d16e1026e6b5822501ae179c11885e10466026c6738cf7092633bc3fe8cf5007a13048f885271a061c8467f865b092a1f347f58fcd19e212b616a88208927026c6738153044a33dc06b8425083217842f2827106120c3424982bd059646f46798681056e3f2481a8ceb0b3634042ba8a4b025e0572249c419084a09c4186809b19ce0c246b5822501ae1984118822d0466124c67491f10d3602647f38d1d090e01540168921033a068c1fb82e4892708942f385e10a4a10642128271061a339c1848d6b044a035c330823104661a6c33d80991fce347424382df09c2126467c802d12a2155c681872119fd0b7e20c85db0d3247fc172409b844a035c04d8211a3b2476a04dc155044a035c11882330136345410882c7059a0b446878d0d095a3442108c063046208cc1088d0d0ffa482c68980950ea63ebc82a84948423018c6b58661006a02543a987511f5e3fac8318d131a361a6c68e8fcd1a1d026e11280d71ad6179c21284190bb600c404d82710faa0c34108850f013236aa108c4ed01360b3420c842504e20c340aa822505be253402a91c7042234f216fc48708321094138830d02aa08c411982df005a058c42742df88321094138830d059a00c40aa8225045a015424c8b3f188e084469e8181031200043c8826084230b34018806319f9026e276803102aa089406b8d6b0bce109411884190bc2176c2f2823301360c347c8806304220af416891bd240220141358fc9206a1f8c6a3859b1b0a1d6c2ba809312ae313c8e7802d23923f9a108c0630062055433080951b021d4434d80991fd6353a04dc4ed0062055411280d70bce08c42ed82330ffa143c1088da509260af416a82df1b1a367403080950ea61d447d7879b092a026c32d8dba892708cc1188269045a124c5ee8b33126a00b402982871a7a2fb40c48c06892708cc11887fd058e0b446c688291b3908460188155044a035c03182110fc61d6c04a82bd058e0b442f385e10a4a149c4108d890e223662108c0630bce176c11982310ffa143c276803102aa089406b821105a202543a98faf09260b543eb44938bce176c2878225146a05742f385e11f9a12ac3198525092a20846c5421180c608cc11887fd006226e424982110a861f5e7e684ab214a362a2a1c233046212b63fe88288423422403187d70eb6025404982c70a8607a4118822f1a6e07ac0fc8d491b1e08440ef8d970ace19d4256454380c61f5c3ad80930fa21fa44dc90350a8520a67af871509d5150e2a184ab0952169c33a8dd30e26371a249c063046608c43fe80311b36124c1638d8910521d4c0498cfb0fa21d7c8eb8d291042368a67dc1e9046608c43fe8d9b045e125431984ad23da159c69c81df03d6352a414cfaf1051124e11982310ffa366c134822d012a2f7459989350ea600b47d78053050e124c69c818917d926e616a82df1f9a3622402c5e70bc2176c2f28f911aee018c69f82d91f9240d46a388051b0913b627687511fd60c241818d6b044a035c33089b919f6360434d80991a9f3f9c68e8d3f9f9a35d268ec4870832176c21185e524123ff267dc3030bce08c42f085db04661ff42878b71813214924dcc3090606179c11885db046635ec3fe850f013236e2276c3090606055411280d709da018c030805f1b1a35ec6a782d5237e3f240298d9d1a7a0b440fb800089db00c40aa834301290eb66c08da32112350a06bc5e7046208b42ed8233045e346467d8db700620554264848100c634fc68e83091afe09a43fe850f09da36a45b889b9137a035c01680531a82372c3a9809501260b1c16881e903d636441d68da09b973ebc39e817d0925347668c8cfb1b6e055469f8063099200c42f38231045a176c1198d1d1afe09a43fe850f09da36a45b88c45137a00b402982871a8232740bf818901263fd42494d1d80c613240188d1c9a7f018c2648031046208cc2828da90ffa35fc68ec2cd19fb41548664225844a35a2411c6cf0e4d1f56267920f23f10896119823109121f54135802d1ad6109420c84230bca1984112869b1ffa337416a830d0d663f9c24c88230dca2b4a66ec66109121a6c7fe84230bca) (ReplayFast.packedGroup 6 0xebc6b58d690cc2179c21285e1083e176c2f28cef065233c4340807f1fe618cc31c8d1b1a62355486680cb1b021cf416a90b702ce0ad41b283ad072a07c41ec4cef829e026c03d8cee99e3364c8e190ce99df1f5c6c947e98d3619ec2f385e10fd21ae2560c4951f5209da500c5e70bc2408c3f4c13b0a4d1af627f87e88cef28040fb90370f2d0ebe1d791f11ad219dc34083af1ad6179c2f090230642149a33bc677075e004c04d804f00a200bc6b58d6906fe1094116841f1b1635d46c68063098a364c33d9023064604bc0aa809519d21d4c1818faf20ca044233bc013013601441d783db0532013c6b58d690cc202148f884eb0cf60b7a2c1c6791de90f6e8ec8d68875f004c04d8d691ad619fc1ed83af09b641146b643af80c219fc027804d00a200bc00c8013003635ac330837f1582160c1d78d3502aa0254674875306063ebc83184ff0132350a1d7c05115820184027802f06fe35ac33b87530ea23ebc3cd8155075e38c424a8d7d1b8a13fc674830301310ebe027837f1ad618cc32f829f075e360233bc1550129160e560806106fe35ac69d8d791b4e33bc0aa907f217a1d446d58dad0f361a6c32b86bd1b5e19dc40385211a550f6e0aa8d6b1ad2004c04d80d5009a013c6788d590b060144017837f19f20f6c68181f900021d4c7d78fc31a26366c8558d769a27004c04d8051009e00bc6898d791622360c3818d869a270dfc50090611b5a1c0c6d94d039b4e35f46cf8a378cbe435a500c65f1ded20c641889f10302281a418c1890306279a1edc0130cfe006c1bf8d6b084a08b420f82d907b641b451a8329106228dc5008181031227ac1f08a2e99f3004c04d804d1a65160e33f80130bce10642f0842309b6411438a852b0712160c08b8fb3025e0554117822d141a2884531861108be10cc12887870efa08ec2fa8a8499e3133c009809b009a014469d8cef02aa33c2677c1f919de369a678c0130136013c0288d79009a34ec6b4802f1582163c6a6805f217a1c246d64cef83d207ac8f44c07829202524a6c0611ab120162848d5e8fd30c0c08944ed8cf2201a1d7c31720450e0634d86850d710dfe6b582bd09da344c4a6838119e6026c04182bd09da344c1c08cf30136253403d837e87030b346bf437f9a26179c2f0852f0d3613b415e84230bca2534343920d216a0b346db8d2f1aa635fc2408063029219b4679809b1a320084009803101963ff414a829306fe0e041818d410d8607ac0b383af062e046c3b187650eba1cf43ee875523ae18e4678809309fe36a425f8fc489db10642ed8dc1180e13b415e8cef19e633b404d807f100a1fa404d80810bce178403c852e980f33e42768ced0d0219ec6034cf999de0af4679809b0026198414a84ed19da33e43f483e3180e109420f807b06520ad267cc2bd0cc233bc679809b00260a5401084ed19da09a4212841f084617941dd880500f60ad4194869b0cae1b443614805858e2012679c04f19f133be2768d1519de13b41658cf30e22340a68ac2cd24021c446c34d1389da33b2686c209017933e6336830b052524964c6818911d913b66868d5900ea33e415e809b124a13b2686ccf9058a356a685c15701353406358810a924b0c2c4924cff8026011404d4cfd8dae0e4267dc5e70bc23f8a67cc4190bb647fc6b44cf79fea41fa67ac2c7063207c41cd90d91ff20a72678c4c5095533ae118823304d6020c0164ce98cbe010c7fb827699cf0c6452b4cdd8c220942603c2c71b252dc67b78470946b020c81749b98b5206b46a8494d858e3642404c5e70bc214aa402c2d11b111fa600f80210cf63732169c4cb101109ee0f985710fb1053e04d8d0b028a053c691807119d9094e021865f04f64382056cda91b6e130c6e140ab8e6a11e204dc5e70bb6026c056826b0fd2143c2128231083208cc6858253057a0b6c169830d129a122401680ab100a36a24a6cda91afe36dc282803d0612197c13b84c104f73ea424a42539ad602b42f385db013609ac3f4850f04a625344108d0b084a08c420c82331b52141401e811d091200b40248047061a35fc6a083090cbe09ec7058c45099a370a4a6c8210bce178466e8526905300b4244852684a7094c68c809b015a09ac3f4825310520b4c20c8425061a179c2ed850f0bc21494169826b0fd208c41198489005a02ac6d58805900a477a414c09b015a09ac2f382310bc208cc4148049129920a604d80ad04a620a42f385db04d61fa428784250832107c18691f1205e0ca468c8dab025e477a4a6c02d126b12242924829860620a4492c049237d20a668c83091d0d094e2f3809b015a10942f0841f05b61a0415b82b90652149420f84232136137c83b83ef039a094a276cd570596356a112c4df0d3102b611280ad1ada14846b14225884a35ac20f8323044a470c27687fd9a5e0c646c845439aea0c6469244ed8d3619ec35c4225883e109419185e70bc208943268653095b1ae42954225844a054c20f8425064602b420c84ed061a026c6b585e70462176c11987e90a1e12b4016854323761ff4402c3091afd1ff651e80ab17b1150e2f385e10a851fa61188233090e012c0164543813214aa112c425015a1064276830d013635ac2f382310bc2176c1198d15091214ac112802d0096143c04c8d18844b107c21283231a1e34140a6831902be)) (q (ReplayFast.packedGroup 6 0xb8486e44af89ca12ba42cc22d08921cac35586a50bd2152432b484d88ca469a414c5f7236d202e12491b1021d202622f872c900b0a9480f47fd8c1a43ca3f4c49d0c02467a3dac6111eda20bc127839f0e590dfe2fb837e8eaf11ac09e825e8e93182431046c1a13a143a344c4450d111af607e916e8c73181c2f886208c53076485145e79fa6093a2c1c60f035a093a2a1c61d0a2f04b47b844d98c423f3c39644ad8b3e3e02249c46721c910960e28469076d108e36b8724883f10f4232913888330c9419480cd22410f6e02a9142875f180412443ad8d6211ea1bfc0dd04750ad6027830b052d0846026823f200a412a0f3c16d0d81053e7e18516815b015425240a78cca136204fc66509ae128a02dc07302d608240f14001800233b402d809f00e2342a04fcd6b07b6027c05380770239029e25f8cff046217842ed82330136161c31480a7091233ac0168d5f083e109419184cd1a5a363c18c853b12e1029e6af8d670986358a04fc05b19fe0f6c1bf85e704621784119809f014e20a4691841f04d646d44b283191ab1029e67f85e70462178411980b91052107c13591b5124e356418c8d22813f10942f0841f0bca08bc03b80a100ea01cc04f809d0646164c5f2880b0959016e67f837f1ad608c4116823300b612fc053809b2012042c3a484ff0a120c0c0a7826b005a122420c863905b602b4426414f99fe08cc11680a70136042c1818d6b2012142427f874900b612fc1bf822f029e406424983170b060eb41d7414f814e026c67f8d6b0e92016c25f90090a1208cc116810b060613fc1bf84250462107c19180ad029e150c42a88590059053e1bf805b097e35ac67f80a70136402427f8509046608b4085830308460eb426f8da8815b0ad41d68210814f016c25f8cff07b60dfc6b585e10bca01dc03a80a7014a01c40398593015a053c80487490a12108c00140ad883e1094191822f145a27ac50b8a39035a12b202dc37f07b602b404d814f083e01d421280710646079c02d87fc895b352418c8d2083cf01dc2f085e500e6164c1178a55145a296c50d80a3137227ba02dc0ad013601dc6b587e900ee016a056ccff07b635ac2f085e50e92161c0f3905d00ee01d403880730b26000c21180ad0cf6481a211c233045a042c181900909fe0dfc1d686bc83cf35ac67f85870e92079c67d80c1017e10642448ceb08060b9a20cd0091ad608cc116810b060613fc3a483db06fe02b46bf8da9075b197c1d641e799fe40246b58233045a042c35484ad03ce1fa48f841e787b635ac67f8749201208cc116810b0d521abc256869905c6429c11884190bc2107c21185e5045e02fc6b987030df20e2c2c883b90346079c10e44ad99fe429c2f384250bc2107c03b8493064612b216fc65f00860b7a31cc5e70bc2342c31c85248e9308b4119830b02151af66d28d8b209234aa1d7cda5075e362a2c1c5e70bc2176c2f28f911aea0ebe0378582875b010c56042df96220dc43a442b5829a34aa108c14d1a49035e021865f04ed016e2f385e100e214ba000cd69000208441d78d691ad6179c21285e1083e1224675805b013601f419187b50a55016e00084bf1ad6161c02d85212421016e6b58489075e33ac6b4867f084a107c19190231011000602d80011ac5016e06b83af1ad20dfc6b5848919d6416c02d82b5092605044a68489046608c401682690a420eb215ac489075e33ac15a806100ba349a15ac41f09120ebc675842506460554119823100b600b406b8d691ad6416c1bf82b51a56362c18c86bd12c90ad61348d691ad6416c24483af19d60dfc01b80950ea61d447d7879b056a0b7c27f9063092a150c86542df86fe0ebc2448ceb1ad235ac134841f084a0c8c33f8661010a08b4119811306060b7c67485430d7b1a5c49342b5845a08cc6ba82b50d7a33a202dc0d71ad235ac82d8489075e33ac1bf8425045a107c119805b00fa055419187b523861d5c185811309fe36ac01b80950ea61d447d7879b092a20143198703053e3662402c037092a18cc32d829f1b291ed633f90228eaf05541d6c22d046636046d5803519d20254181875302263ebc83242b59aea362c01a91d320c5035e15a837f075e026c0a780d700b600846b58d690cc20214212841f0cfe33ac040807d20620c8c0ae920b012a1d4c40283ad1a1e34246828cf51a210eb6211841f076e08bc1d68d8b1a92349c23f8505019621ac51190bf14e10eb63da83ad1a9a1d5c69048058136007c0108d6b1b9a20223dacd9b1a521d5e2828ce6875b107c21183c3073633d41db8d2b0a0a29c206bc09b0042053c1d78d6b1ad20214212841f01ae0ad433f8ceb00fa0c8c0ae8a552046470a15ac09b000235a46b587e91b71035e7f380011ad235ac26b83ad1b7100066b4837f1ad6129c03180d7006200cc15a809b029e482c8fd8d07208e422468b8d1103fa00043a88feb207e347c33e8a011a350ad606b80351aae35ac1d780d7006e08b4119830b100a044a06bc2b501ad1cf616a8cf28c7308cc117832100f604fa15ac3af056a35ac6b4867b0c7235ac34d84a70bce178435c812f0a4d18e611682331a02043215acd6b1ad20ad41d6c09b003e198433d80210d36195c21185e515a6007c33d80210d3610642ed86f903490ad6031837f029e02543ab87b50ea21e6c3a9809b0902) (ReplayFast.packedGroup 6 0x20a47d450e586a231da870c3d31f02339a86fc26904d60b9a414c829212d437639a9108a13b062484e4f97808a0432414c829066d34962328f969053119421c900c902b06bc80947ad899619e440a43a58bfe20a219bd0310e6a441c19b42f18f5a1edc1d282f105320c8a19bc33706922d1c5ce8c1f08b63dac61681190f0e1df485a8c5490531aac36a87228bbb17fc23d87270d4a1aac2ee42718d8a09c219bc3371a4911de1aa878110510cde19b83ff0e6a10f423b50cf8d2e0bb26c7cd8f219d435e41c9172a19f0f9422f861119ba093c08b81a7219b124c21088049b1336243bf50cb87920f4c65a431f86ba2012068c31f01a10c1618287b6a027116437090130ff942fe1ae8426a17b0bdc7c6830f009e199c14a4375a09a3372138c27106e942de3628718a16b10cc2fa8189047142be22684709a1f115c68750ad8efa08e2855c77f0f560dca1d3c1b50c1e0e9c89d824e879f1eac3c443c7878e32441ea8b00878f0f3c1e38af6a14b429464883d1196942961e383cb1935428e2318474a13b3e841bb4ee386260c3c0278ee2a12f0cfc1a78be8a0ff110c8ac4fad97922c2c0d58cb49ed73dac8188fad0d9b118c364c44307ea45e231ac6cd0c6a1b2283dc46319d941de2218fe30e550a4e08a8292a0cb0e34029838aa0c73f8c392505d804e006c085505b88b21ed43bd50558c22117c127504f88be1ed266ec45f19b9412e1498049071141162388f6f1b0d36066c08cb516160f3c5fe503b85fa03cc83850378ffa335a81ac4b11b0718646c1503186a20a361a48c4283330664146838ea05f35ac397502185fa45c2192c26d04d60c9280fd13b07491b6622f861122050a4e1c4867105251b461ab86d90da2342a80bc6b50d6e195a805c1d5039e00b2802c13d06fa3ff6194807f06450e8622c861110120e841274dd3869e0d245f043299ba60ca21c1c3831299034606890ae9a8318042208d409ff3152c2f44d7b8c3a3e0c6bd4dab8c3236aa7fbc7891b131ddc10149d788d236224e9c9d313ae00b26abc61108be3db44178d568ce30e24338838c9f9f02040f14d1386ae344a692cd251f9e31da7f3c17922fd179e30785a30bcd3f8e1c5866d1a5d3f4e3c4877703fd3f3e19d833118853f1603c81dc9f7f186c12f408d811a2c2a7dec61d1ee91d363a688389f7720bc6bc473f8e7e025a1a0c2270f010cde1a08331066e2f821a0cbe90682307a7d9c351136d3eb66e68fa986a23e4619f8c7687070e0c8bf4f819f1211c27bec2f7061d3dae6e683510dae3e2c29c8cd08eeb1dd41034e0b8bea382a77bc1c31c513bd60398fba9d0f09745e44e2d8bea10bc705c1810471374e35b82b9064537461a8834f17f9373e0e4915686f710841bd830e9a4f1b5c7c54d1b9a36349a6e6c3f52269372e0c091909b8f129485880510619371621f82871b19370e00d802b033911de23284769b830c2c1c54d5b8dba069c6ad4dbb8bbe36e607880d29b6f352c7144d318a921b943688d308bcf151c2f34d5988be18446ac91729b6b3a7c1ce8eac9b6717042cb4d9988be36626d7c82f0ff9096e117825b04ad36b602280bc9b5713dc2974da98962369e30c85249b4b20cc3fe4da3a06601cc05e4da18c1e117c3fe81b51ab11a2e22d8d9086f30de42134425838a10941dd868b056e01ec12b4d9f834e36762e08220811b02346654d9b8dba1cc26ccc2f70646045c6cbcd8f19b9365603a82b89b273dac6784d918232363e7b591729b1b040c1864d8b8b463e026c4c6ed03b20eea6c3c6111fb1361630090849b0740f42c94d819b020f5c1e68bf49b032c041e58ac89aff10841c84d7d885e10b45a34d7b9a963dc26bcc60d19e135de29c8ce49aeb12c42754d6d80e201e410d4d6b9a3220ea6b4c4b10a51359e0e584b70b2d356e4048d599ed6093a6abc80921d2093a695c26f1a5535560e3837c9aa70bec2134d51887e0a2436c838a8233184408c4d4f8386425a6a6c2890db20e3a6a5c1392041352609d907a9a8f08c41ac8f7c9a6b04dc69a4d43850e065c1c74d418332467269fc287201534f603f82b69a7706440cc802c9a7307141be4d018b7a340269bc421082e0e2a69ac131005934ce0c7802c9a630d6c3614d2f87160e3402982929a5b25644ae86569a570d6401644f380a213ca692c33b068a307a227c44f1a4934a61248247009a405a693cbfd066e31da692c44d18d9348e1ad8426823304641284935891624d2690cc0b06fe2cd268fcb711fb1347602884a49a370d2c19d8be8860303441804d198e9e11c268bc7c90541345622281090625344e23484269a23069c10e4d0f836a183c1274d0b8cae341c15883b89a130d5c5884d078dce1bac32b4d058882091a681c6190a553406258859699eb00fc85e45cf80c233d2195c5cf065533fe03091e499f7132c8f14cf985aa40ea409c06110251fa633787e899e3117439746c189ee1b02256c60709591f5601a87d499df152c8c44ced887a44e2675c6112209339e21990fe962310fc898482d807e42b2115c03b105905a61158168958310d441448098c2220223fec4590ff9295630a905e8847110c2114a178086418a500c06f219d26e60208b108eaf01cc86f4275845a09d21bec61d0ead0ad633682b483cf0df40f340ad8cde02b24b2c0571c592536301919490d7)))) (q (q (q (ReplayFast.packedGroup 6 0x2052887c43d221d482e39a9174a4131b5c8ef52078be217b45084a03868e280a3dec2f30f7a33c28d9c433047144e603d91c499f700d467d50a9888e44e2203c457080d0c7e1f5831e9c4b10e47125021886646ca2a6c13520410d861b0854c90b3180c42c4419808642a2192c325083144ce21f913297e7069c5f9431580f20c520dcc47f037148069008cc70b5a2c0a900c5b10b562c1a8ffc45918c547be21791eea3f717b47e8c6091fa218828fcc58523c947de21a823aa3e71d347ae51f1a3e2270c2cf89c0897b17242e084bca3e316942d589daa3df3e0411d4e67831e399a8f6c4510b0547ae0bc82189fdb11447f64a5194a2286a8f4c6190b25479604084bca3872f1c2cf8bc49a3b182c3bd8f6d029a0942284c5091a392b268e18ac8a3c710d411c51df88861caa8e7c41b08260e2a087c023002e043a69fc269239d0c3e21f830f1a7e0c4a8eec6030e55476e2e484f09a2708bc68951d9833a0e3a564cac913e94636185918ca3a734ec12351d1885e08ea8e7c26d061d47362f785ed199947262f785ed1901471e3398fdea38716c42d589f8a37f27cc2d68a7c9ccf152c73351bd8bde17b454551bb8c0634a280fd01f14f50a0e1418055071d46de8db8b070b4e334a8dbc5ad0b3e2c228cfc5f10bde17b45bb437b887e0dea8cec5ef0bda2732369c4430da61caa26cc60909b114362ff850c9a571104695838d071609a469d519584d2465207dc0fb0059399e1ac8e6694a329446878a5aa3371df411d4d33809a34ca8cac26b05c943f621f90fc9a3b19ac68e47858c161e141275179985e29b48d08b5ea26f181c310510b832e063c6a55029838e16fc2c9501f94ae0cbc5234e9b86323a6a1d7c0ff075d3ec65b882509ba3182c228919a959316b454249658c0e15da3d3c12d2351101e30781b504a90f3e05a8160878f11a42a1437388b6160a178c2f1087618c404683c706e644bc8bc43c785e210ec31890f520520ce41a18c1e86e703f41218fb1083a0c341898053226d0bc689582f106e630b41e785170c622fbc5ae910b19222ed41e38af71b0e1e1c3be833918c2118c09782f706460a6480f840712c90dce178863106862fba178c37305e218c48978b3506722d521b9c2f10c622cd41a18b4685e344ac3d382f122160f3c28b8631159244bc1e3833906e52b263d3912f22160bc419c8c6c86e72e9c1b98aea8f4f44ac178910b079e145c31883c7068630e48ca8b9c85e3442c1e785170c620bc421c912b17ea0d545c583c71592361c7b687a685e30f3c318910b22562fd41aa85171716117c2199031078e40a45648dd108c604bc178843d0f4d46561b98adaa0532f841998be892cb382c655429192ca0a448148510a31312e42cd43cf8c620f3a676c46119d90f3e883918886e70d540bf8373203e0b0c890437386aa10cc0bf8d87079e0dca80fc45f0356407a8c4c08d22f328ec19c8a5c8a2f187423285168f4f1dec3d3843302fe339c1bb85eb0d8a1c9a80fd01f1b0d456615291508cef0d5408c43c7878e2fbc56483c917e90fc601b867687cb0f941f883629f8b0fb41529099092504fe09f8fc4a14b42945fa8bef078a2ff26c6c27f1b19455e0818193048544ee02480bc827f008c00e813ea2731ab436a8724874f115c1d350978866425a877c40304413eb68bf818d1f5a46aa84bc5f521dd40c61138229165d374e300819320610c7e0df831e9ba32b245c581ab17e902360468dd11ba644bc0469096a26b10e488651318d8a42725bfc17f16fd448622c861103563f4e7e9824e9ba702346e95109887a437623090dca2030d5484e408d857a0232865c1171a0540c60828244900b0d744024fada36234d277bc1d906f935ee63083c518d902361a8808c85cf1b942a48590855b352c77b802c82db060c8c8411985e610c43a1408d82320ab431889b3136e457c4a686691ed61b3c04684031f2240c435386570d220aa417382b51f39023666a8bc91ed6326c4a68b0b030645fc3bc816b02da05bc7c88805196a3eb48658d871cae1e2437b870d0eee39940ff86e1011a40b466b480587da20123f8c3c906ed005600a802303410ab608c8d7b055a356c4a684490c0608b47c8846b05ee109c0f382468ef345fc8d881a0855b04646ad8d7b1ed6326c8af894d0cd21b1430183ad19a21a9c4d989b710460fb46838cd50cae17cc34882ad0e3a0ef42ce81a7038a07645858cd7030646443f88779040202141764d7b823240c46adc4491c490ee623382a508be18444028d5b077109d630e822d1f1e180413a84f71f0a35ea1d6c4470759208e2238822a157111c213509d8866427485a4fa1a09a339a6c8d10106e534867d08ce6866f10cc0bf90ab19cd046608c8d9104ba2e2c19b8f6b17de2cd421982f721ca3484882d1990ef5439622386b11dc63e2a6c8cfa91b223dac872835116de2f24874d1990ef643a2822c45f208943fe1af83b8a1e70a942338d98a1cb0d4464d502f854a119c7cd46c388a640ba2a6c54d0d851ebe1aa87aea0df41bc17247af878a1eba6c8c25d023120a60d3837c823320a408c8be908ba2e2c6c88be888e71184239411982322d547d4833b16dd04667b58119067e318208cc82902323ea4872411988ba3ea419d8bc902321e1c3be90e9a16a33527d4c3ff22692dfe0c18b7e9053) (ReplayFast.packedGroup 6 0x2326ecc48b090e1ac40808fa6931b09e44e3817913c245fc4768189131a0fec6ec4e078c3640a26eccdd9016e088a702c22d0c063e0a701cf89047138061fc827d071d37fe26089c7137b14d44de48718a8221c245bc9e1030222da6fec45d1fa1239e7688ebb0aaa3922469c8d30ffa239a6f1c2791bc61224243862109d637d66c491f09bd7167c3104de3938647c489b4de18bf23f7214ac2e10529245e8b9884a91f7244445e891711f6241c44385f31b6b10cc22990e0980317ec245848d1801026e010801b2012026a600c22f1801358e23290b89abf0b8434c4d1788c63fc2002c0051d65300630b85e8926b175412347c990f20d244ab4701825e3f1235dc5ff0e4d19d6244848d1c3d18967588ebd098a378a311d0411d550e762358f708543185449a40438912010c15084c11ac50a863cf848b091a09e431186250bd109e624480051801010e24484871d763abc6af84c71bea3ac2002c4bf0c96190c24482a100863b1434c8703057a001438787111d823b0c75e8ea30d7613446f082e11d060db413c4043854212fc3258643098a130c1ce8ed11bd6001438487151dc23b7c34c8ead057a0b8416d8e911d3e36d402190010f9241821cec2a10986131425f864b0c860014381870f0e22378c7668ecf1d4a19d434c82bd05c20b6c7428e97008601bc1ce8d1720c10a8625f864b0c8612242438ebb1d5e1a6438182bd000a1c3c3888eb71d723ac475086bb0cea132c6ef82db1d2a01bc1ce87010541200e24484871d66130475f479f8912121c75d84c11d891c063cf88030e0137ee26684c71bf51d0e13282670e8537de34b80bb09dd37d631286231f0537b6244848b0c3a37b26f7c77f0fde15726f6c12d0a4d11e621b84789bb7114c2384dd990fe3dac4c64d899bb2276c2d685411b1222ca6ecc59f0b4e22bc2a08d89816e47d2454c53513a2169c2a088a9016e21c24c9c9930a8221d24c9c4890ca2192c2458535139a36a430c9027025e1ae2365c90b1fb2264a279c04509e50eae1d590868b1b18f432386b284f3197402182790d95050e03a858c8123050c0484d0d80be00d40f882cf012d1dae2ac89b906de1daa315c6170c55094e28282529803300476345718ae2396c2b98ec28ae315c42b78e6499eb33cc71e85531c8933ce2ab85551d6d30062638ebe92570b2c75348138cf213240aa88128f2b17ec3ca4217842e030a494c0731a19002e0fd856f00161d1240cc1f510312076031803303ee025a3e7c7cf13711ece83980968f6300c40a880948b6b07ec2da4795887a48423b6c18915091b2e2a9865b0d951c062b786750dc51bd633d86988c6b1d247eb90ae8a5b06046c48e0a87b3110c2fd915a853b06ac7ec83c91fed0a0e039804720cd01ae3c89060800b1be437f86f50c6a24ac1418701057a12fc3d9879505c20b6c84d852d0ace20740028f3d1ea63bfc73c8043073601ac830878f0f360a747a883190a4238d2002c4cd1e863bcc1ec8e750f620e6c03581f50eda00143ff481d9e1a133478b4283925612fc31a87010dea1bfc37c881d05063d4c78b82db1ebe24a47028eff0a5a300404f81f102aa017c02a8cf51ca50a0e25f84c709a637646798ddb0a5a30040fa82829bb70b8416a8df49bb324a416d8f108507029c2698def013e0db414180551bb2087c807481d8df21bfc76886f9103a131c762481d8df21bfc37a8cf3103a12fc6ed86731dfd376e26980a70df21bfc37a8cf3103a12fc3398dee99e73d4c26980a71c11207637c86ff097e14b440e8c019cf2134c0538dda903b18d41cd863512560af425f82110dfe1be405384a3005e015440e87fe80130024048492b897e084433e8698925324a426984c91e8d24a670284c71c01207640e8e0503f6376240ec1fd03ee394a3cac7951e7213347a347b38f6637fc2668e048f67134c2678f3c8f2b131c3ca4723925624b41e289288cb319e440e46358df21c0475643a585c233ca108c3a50cca198433387010dea1be410887b31f863cbc7808f410cb23d52108cc01074a084433286610cce1c0437a86351d6a130c7938ef90e463d2231acc010c6a0e9410886950cca199c34987010dea19f437c909b0dda3654266852d07b33c8c7a18ef31cea3c340fa839b06da0f62600c6610dfe1be47a7479589823cf232cc04320c118d633286ff0df218d479e86ff0e021a4c33082110c6a3cac1d286950cce1bd477e8e031e9a00d42628f450a5a39dc0f887ff072a0e6c8368f128c6b0e9410886950cca198433386930cb21c0437a86348e47010c2a9836d242a418231ac6350996134479b8f211de23cfc29681fd006a39c43ff8395073641b478446359bee381c6f68dfd0aa60db4021863504f31e5413c43a58422486433286610cce1c0437a86ff0df2108c85483a50e4617ec1a68343184630fc6218c3d0b56124479d8f1f06da3bba108d2190d2a198433386930dea1be46008bf722be108c8548725074a2d9c6498cc7187633140c4827301c639341088e1698031a5433286610d261bd437f86f9069a485c600521d8b3e18e290dc5f921ed486633086f50df2484a90bd2171ea93c6621b91cf08e92a0e29d854115050b067978f0105823c6290bcf4f0aa63d0290ac7950c69484e21e872488af06ac22b8784a4231cdc393520f99ce41342c1520d86aa)) (q (ReplayFast.packedGroup 6 0xe468ce839111c521a600184890916369a32ac42f1bb50fc616783f0891b33c447a420d8542001429a848d0912000c294812f022e122c292860510d208346ec865512da364c66e48698a2e1236246820d10bf1cd41d647c98e6a356a1eec46107b91ef63048cf08d97118c7cd469982f208e2328c4351c150f962ce827907c9192e39a842287bb0f748284643a04242d4457463188be160a291c45d0f790e9621e900c87071cd41fe430b8b9213aa106d14d0ca208341c183a4841b0a84002830b0ca23eac46285f1111e08340018489091636a4841852912ae23c408b85a70f910c2e1c18651061608341d280d500061224243852310be13aa291c2a1000a000c244859d210614a408b85230c6247dc3e488bc8c631df4407874887071cd41c1420d8ca20c2c318894b0c96035415080051f5623642f8843504761dec2ff843d1eda190c199896900023e0c302820d20f6229488486ca841b0a84002812b0c36400c0b08a87041a2782325c34910d1190e06a82a1000a3eac46c85f1086a08ec3be880f05421d2400246318c96190c13c88030d321c3c318430b8916121c287830b0a21217e0ab85288ca30a8400286510a7626f2425c609234119462448003202a212c246885f0ca1212e24480030a52045c24585250c3a19442ce82a1000a237432a87c988be472a32ac53512211236150848c8ca3000c24584891b52121c27582a1000a22a476542a180060a822f0c4691fa90f964e085ad11490f3e0958628873b04ac1ce43ab81aa057a1c8c48b090e21fa185c6510c8617fc359400380060f3c185854100090c2e001864b0ca21ae41d583910b3a1224245848707ca04bc84885270a1e181430a80d501fe0014185852391c60012185cfd101361884202830b11790f961c886510c961ae400183ab1096117c1e78005122e20e43c583e50b92271a1f2c8410b06271c2de8878879f18542fc80011f050c2e8cd880e8137117c7e84027816e0582001c64b0ca21ae41d583910136175430a830b0f92000c42f870f004d000e401800286171944325809b0a4617842ea86b90e6a0c2a1d4c17901aa08da185c6510c96190c01580210caa118c21e91750d660bdc213847506460ea41f282b880071944325809b0c2a175435c83ab07221f2442f8003220e009e83f800511ba167424484870e923aec762880d1bfe20bc2e488fa80071944325809b0c2a00141c885d50c321f2442f88dd0d72148c1d5859d004e057c0b080d50e921bec3898003101a203c0bc8e450eae20bc3be82371d1a234a001c16102be111c002885f11ba167439a870f0e0a1c4c395874906162034001838f105e24ac47d83cf0b9224c247dd17311f5009e04d83910baa1f2442f85230036009c443c11302bd217e3288643089244b4359872b0e0a1ca23e4c09b0c2a123204dc64b0ca21ae4244848b0a4e04bc04d8f830bf61236438800487cf122c24386010212143a1d5c4890916187409e85268723194432586b90722097482b800507560f9c41c878b0f7e14d482b80050c121224246891108be093c0d391e913a227342f68dea87cf415c002860922e61cbc22c84531202241c21d90dc8757415c002848b090e18047b0850f01fe381422486190756150448b43ab8756150442543ab90721e2c66e845f029a1f244298da10b060d1c42f884107ce21921c8c6510c961ae412e9057000a09e4245848707220eac48588d922e617c42ff8833138e1df42878dd901aa47dc4a543ab84ba415c0028489090e13ac1d5812f016e409c30286191b86238c015802103be121c24484e909d6415c0028de3101a20bc44390250e2236247684887a2e6221a1d5c48b090e0e94358850c874b122c243905d0bfe143a1c8d057000a0e941c88870874b415c002827913790e4632586510d7204bc12e9057000a1224010801b0916121c01389e509d6149c84880b70172178430c8dc302be044c17b839108c6345c7cc843907560ca21c8c01b004e044c46e80211c9a0e941c888fb08be387a1c8c44705ee1b5c7bf839108360ca2726c447241242f270fcd891fa121fe300887e90e314d44384d2da3da3dbc4a74a8387da461a4f0c9e111492796244848709d127862d389c291c717c42f688e2938f150429d8868936f14d454147759c1606043ba499f9fae11c24bac1830539257622d920e91bb17c42f788dc870744ac01580c707061de249dc6d70e6a253248fc3af225a2792476c5af011e081a43fc0ff0a1d1ed636e9050800b1ed400288ed10fe3eac32886430c0644b4359920a90ff001447689b70f6a44b44ae47b590fe023439a8fb310fd00164e389b7085e00144f082390ef61df43e18e1f0ca2192c321865508a60d1c2388d2d067a0d344ba893b05ee04bc12e8493123e1ed44cf495d868e2572722c02b0036068a71ed04d216938d61ab892493c317d44f04e1f86a221fa4e3c7351b9a0bc245bc4650d9100164e38005116d379e30080ff04952796359915e938f3f9c476498d8c0245f2492c6d70dff110c1c64005931a17042e489e5138e2784002820f1006122424387090dfe38d42ac8e591d5e15d475c4005931a17244e38487000a26342e489c713c205e42ac8de722fe1b5c4924de78912121c6f38e1f1d8138d62448e631d8215d476986ff1db9387e2628eb69c2f1bfc1754e098e6a) (ReplayFast.packedGroup 6 0xcf44a141139bd6044c209826f04d20fd48b4411986664702089cdeb08ca044c23188f3066623ba089c1131bd6118c08c893d229a1184231896112be22440d583410f0e41521a0c46108c625841e4835508621ea41bb817902fe45fc463411986821df46f5846106d21cd48958d830efa00a439a87790232262447490b513b904663be82291bd6112c44581190cee260a08cc5ed0232225443f88ca86d300a44bb87352256265c85a8779119d0d063088deb1066112c39743058f0243c2089c6c50e6a253400c80251bd6104c39385ff022617ac231846108ca112c44580290032068c18288f712ee25fc46580e323ee1dec7b6912b1b0e2252182c431060a243448988fd11e622e4878835505e60d02182c43104520c1446f896f132e27241798476860b08a42188269060a25844ca88cf05e643c407181890ef60da47074305845210c413483550232231c4b590b50312038c3bd83051c1d04661aa822908620bcc08c87b70f0e1dec85a912b1b0e2202445cdeb08c2119449f88ef1282254446190b50ef63db46c3912b111537ee30885229bd709b4137843d1bd537d609583229bdb09b413784391bd700042134de58d62111c69f4d33845e11946994de19bc222526f1c5f903c937860c488808fcf05fc46f46258fce18926ecc5c71bc1370e135826f207136f62018db7816a4652688cd1120a90e9e37083a69b2709ac00c801f04d241bc86f4d898302060c4654d838e66445a3bac5af0ee9356e39991249a9f0c2469a4d4b886643824bdc97b07920f1444f497b912a0f344bd4d49803200a41378269033a0e2269dc26f04da08b422484269a6b24fc445817f118534ce21e8f8e9a570c247444d1d84d609a473f82bf1d250b961e29100815f02bc13f82e4903f0a9440f4d1780f202048484d158dda3f12685c6190962409a683c465221d2dc65b8824e99ef1ac468a49018c2e2402175c69105d533d60d685a70f09301e0968e28980311ac0958256950f360c0d38d5893cb1ccc8b346138c2645724f0c5a70c41276e303890a93a3152c0e88594939b169c31c49c788ca09d24c3d191130e160a4e1c4b123d1157e840855e84f30bdc13c49c185ee3ed413cc3231f1a09e4186413585ee03c409a9170937b10bc7018654935b3db47ad49a388a2266e7fb824e9327114c26c45e7835a179a4c3c7ef0f1125b6267848892d302c4052802c92af40f481649558dda07346d94497807a125a4a5c037099e01848ea4947819a013400149319ee2104c124488988861b5c831469b8c8e0f8c1ab86490c7a2222341c447104642a439486a70cad069634187290d3606923cec67b0f3924ae02e8c06922f1a6c34286568123017401880908afb114c30690fb0af92446711814b1bd1242e2f686208a1f1264082850e920f20bc39749018bf218b2055c43d015523ee0df81c901f519be0288509094a19bc39548f589924342001c0031ee523c600191d291cf000c69546d380061b4a471c003221523760018d3291b3000c69d48d38006402a156c003055923160018d4e917b000c6db45dd80061772459c0031f591b4600186d0915f000c80b48a980063522451c0031a9522660018d34864b000c192488f800636f2344c0030d1122260018d0a90b3000c42c48798006341a43ac003235d21c600190c090d3000c8a4431580060c52432c003200d069600181a48caf000c32b402d800600b2429c14b1fe5211e0298e2e852b012414a484199ee38c23f3cdfb09a2132c75747b1806a017c04b47ad829a046a33ac3c5215d190e0fe87ac8b8b0f34822448b80ea0b6c83e448984563fd43d8421785ae085a0b7c16f1f0a104c123448788a210bc2f88d1d04750f9e1e98d2c87cb060411b43db8a260f6c7ef439180023dfa07dc00301de03ea150c00301ee3fea0efd1b703bd09e6001866d1b79077e66a8cd70b462c2a010cde5058e3a6200dcaf5243a2bda002c3e11d19000e1508005000617b41c8919d11c621d413c83e712a9000e00d81df0b92008440682a1000a182400184890916121c31084eb1b5237d20efc021101a077c15080050c1227042f6886910f1008601082a1000a0d2e4178453061718243974279868a0082106c3ad0e0a3e2a010c0210036083405b8489090e0c2a106c20d0036268c13c85c70a760012021c12b235500ae3f787e6804300ac01080048057006c10690570b8a010c4d14021841a00aa00dc01b0542001200dc01b041a0084015c54110c9006e1a880210036211c1a3885307ce21c200dc20d004208d4015801b033a0d2c45189ad10ca06042d68609234238fc72489470e0a3e2c438434b846a00ac00d819d090e0d2c2ce83e50c8622bc67a859f11ce1bcc33a88b28c8716b42d3899313b50d2e11a802b003606742f880210c121d2440788170efa1d3c3218655078622a4420889923420d2c36b838f111e09f444448a9878610bc70583cd130e38d44cd47a38f46203a452c42b07a611c243fc18123c5200e23590ec8f3f1bb4541448d8c360e72010c02103bf09e43cf870f10050086001802b0042123400290570b8616e445289c31802242c0ef887e891b37b4246890b114a000c244802b0042122c292861903be270c43fc1ad1cc1123624480030a5204bc08b848b1b520e443048879101a3db44178cdd091921e6310859d1bc5))) (q (q (ReplayFast.packedGroup 6 0x30214fc59d010a0b340aa84d303f228cc4fa82d9044505162ce8e4701ae139426b8de91d860b340aa81f911ea1d4c76c8fc310420c8416c8f591d5627bc199882c81af035c27281630a123b5a06bc0d71bd20b6c097913881af02143118162817f1064755406783fa07dc76790471c8d00961518ec3053e37a40128eb90077029c76a4025804a22e47114025853e37a40a28e13008a019c18c82a31d8601dc15f8ed51db2009406b878f07621eb40648ed71dc200ec3308703122e0d84016402585463b0c14f8de909be146484d8619008a0a646b883031dae198404c879d0a160b8c2bf85e91d563b3c2a4858b099a245c1de80bf06ee00946de8368828b197c15f8309028a032c2828028853f0a7c75c84cf1daa0a7c75c865f00c20afc0aa894b19d23b6427f830301323b5a14fced5006a01841518ec3057e135c44888b91c460c6449587530ea23f0c3cd829f1dae18cc2c38f691c2522e6151889f913e3b0a448c2a31d862244711889f8a423b62448c89109a63b3a448c2a31d86135c33f803523f239942e788878e2a3aaa20cc7151d9d0a8e1518419099237a220cc2a308321f362608eb889131c2476e4419854612fc76a804b20e90a8e20c82a31bd1106601a81550fad0a8e76a82bf2092388c2448e13008a0a8c0ab878f0f9a106475c84e50c47161c76b44899daa0afc770870305463b743c7908e817f0afc443862300e63f9406080bf1d9e0b8c10484891d55188e76182bf0c460b8c1c98ecf0b2e15c460146239cca0afc3114887857e0a6403b8e1b017e0b8c75588871cca0ef41cd8a6f1db214840a68e22910f163c1048ecf091338cc72343f189120fc470989471c8d1d8622491dc89a300dc268876090db119c8da886c910340843fc89cc90f7234c1be486d88ce0bdc19182af088e21b44348231217d21b6223846705ee00047e389c090c30fec492485b878a26f20f7c42f0f821f0c7b6877d1eb607bc11c46d187c61b42287c6010a1d0f9e21583e687cb17d41f24855879248323d7c46722b1009622180248e47011c494448b8c36274216bc4e70915050e16b8142852b199c14a46d188ce1b42329c29917e5193622088f08c8b10ac3d7434188d64012137c2cf146d09b627b8d028233267c3104113888e1ac4889403b80760436000826d04de0064855403b8226250c01d834d1241042e0cd894e8077044c0858942805300ec7f08276804b09bc13491688033046442a841306ee043400c886108d200a432280250896104c13682690682379418680d5067a216a322c6530c9a043443086b906ee09ac4b18e9b025a3882014c10d10c20ddc322802911a9191608688610c8a0cf44634645821a21841bb8029a25a0d02012c02500521b5c391402984de09a41e1802507161c8a012c3c304da09bc0858db722660da200cc44b06ee194c326826b00320c5c35c8e9b067a365c481401fa20645ca00cc85506ee043400c890312c624b4233898f1ab206ac6de889e8033215400c8de5003d006642a810d003244b400fc10b068e248200cc11910aa112c1bb810d04da09bc00f83c300320d0443688c712d636dc89985f71122352c4af40198786046442a841306ee0434137826908ce006469f872107161c8c6db8368803304bc00c8025110d007e42a844b08260434329864504da09a443d842f08e21f04417801f01aa0c343598d2b22e623ba00fc44b0032007c014802523de1f9c2f88d8313a521ee22588bf118e22e423388cf22e6356441d81ab0e9e22042388db707ee10ac465486d925a0cf4493485b92d61f9e2fb91ee8233104c42a8377021a04646de892d1b0636f449b834712420eb429a89328233046400c802904de09a40ce8e4919fa1f9a42ac26b04d22154134826b10b61c447f4485b84d609a468e82cb058a39f242ace9f057e3a4208cc10d0ca6191448f410d823204341bbc735087a194c326826d04de35cc21384630d723b6a08cc85b06ee04646c1887a8233216c69d846310aa21b408c437790b6360c43d837710db3d8429a886c90b7230c6c1885b06a226cc0a083771ec214d44d248c38282043442dc85b0226118c6f6485b9a66360c2a089710d16246a23dd1b908f50dfe219837e908712c44ab410d8032009442183771bca0432421c26d04d2210c1bb84470619210e1368269087a0c34089483d8de63e2a40fc42f0bee08e21b8c3df103d0ba6135826d068245441bb419ba3321f02085c1130216100c6db837682170064014802511860ba46c9810b07f2066c1b887111c8234d41a2883d10b605fc4214371805200640cd82691d2239246a78e1485d3230c00c802911ce066c17487e71c910ba646188e704d609a41b882e90172237a1b8c8e906e1237e6c1834711bd22563be902086e3044c1b480290032066c00f82690e221c0c387834110c2077471d90251cfe3aa41b8889491d3044c1f690df0df2370c1a048e791860fe42218d4891bf237c4ac48c38032007c01288c307f21b5c47348df8a762522461c0290ef122ae3058fd8913710bc7c08e2c9117182c2f8847123de1f0406a8f6d04a221fe08b815c90c309ac136846b1be9213e2d6890a8fcf1f9c6f088aa8fcf36243f3898288ef180c122437786ee0d441a3884e86ef21841a4894286d325ec4bb898f07a6226a1a0c341127a0d1c4b143418666) (ReplayFast.packedGroup 6 0x1724111405d82aa37a2028c0251bd23f24732805f00063ae426780290012391c02080930ea63ebc4dc8068805300946f480091c8e07dc0f58eab1f923992012c0031d72002472380411ae2395474780250062388c709814700063ae428280cb0cbe0c248eb815f00521d7c16587d11d5608ac1c984cd1d9d00960018eb91ae23954747865f00ea47143408d9508ce0e540048e47008a0094410831d02ae0c9470d90a7017a3b0c25f84e7037e3b3c732806d00b90096711804500ea1a046ca800900a20094761909b09be030c1f7906a804b399403280031d7235c472a8e8f0cbe1a046ca839500ea002472384a70982017476784e7042e0094061405d8ae206e2012cd711caa3a3c0048e471d560874012848880a301140018eb91ae2395474786811b2a01d40048e471f923aac86d8ec309820174107805080bb01140018eb90186139c028cecf059638ca012c0031d72130416582de80131a041358d710012159c0128de905ae01d46ca804721363b3c8e284670ae205ac10487230eae0ecc01683151ee20bf42ef842701a608fc08a402580063ae46b88085006e133c0128e6500be01447479089108e0e1c755807b1dba07c4488865b01261d4c7d784950a0a3b5c39e8e1280a30094732805d00a23aaa02ec0031d72133c01b806b007d0096340826b00063ae46b8816b1f9201fc69e8eab108e0c5c1688e8f004a3b0c2c78ecf03fa017471189470faa384a02ec0031d72133c01b805d029625b404b8e130ea201341d89079005900966b8807f108e3a3c7e48eab05a205ac0018eb9099e00dc042826b094e018c4b683f11c26388c488804d004a025427587530416053a035cd0d059e01aa034c70b1db9002600480518e223b82012c14b022e000c75c84cf010a0142004c0031d723aac0048de9004a00c448884cf05a201460b08a32804b00246f48eab1ae212fc0128ec309b6020c767884705a23a3c0018eb921aa00fe76e803b8e063b82012c0250063208476c40259d5600246f482d1097e37a403180031d7200dc4889073012900261358075008e471418b8009050605ac39184bf09be00b40a081211d860324711806920b212a2004c075238a0c5c3408d9508ce35c472a8e8f05ae3b3c0238eab04d6000c75c8e651d1a0eec0fa835d005a032400484bf09be3b0c03680251c46033470982cb04a500960018eb909521f6c3ee87df1f5e1d947dc8a17023614dc2db4009808e09ac03a86811b2a0d740168421238a119c6b890a710e2451a001cd71001201540018de900623b0c76a904709ca3b3c84f8edd004a3a743408e55028601d416d82b71b2a3a3c75580c3050600144aa836d098e15c465040258062002476a90471d9e000c6f484e500760a0c2b885971cca009474790891d560b14329403b9daa000c6f4803585c20242018c003007637a2001ced5006a3a3c00180c11d85000e0048ed5006a3a3c8448eab1ae2015401f8e6519f23a74164806104c6411c76781fd04d205e46b784810996014471189470006384c0648031218a1cfc32187d90ea61d442b4875d0f3640041cc839702d242c427f815101ce03a421a82f30821014601a8e8f1daa35c40048055007e399467c8e9d208e3b3c26590891d560b240fe84ed029243243d0403f80123b548238ecf006a3a3c8448eab03fa02140d38221007e3b0c2cb857105a63a7416a82d1158d00fe76a8051006b002402a8ed5006a027c7614035859a002476a90471d9e132c03184a7006a00fc732857103e61eca01fc0251d3a09ac0048ed5208e3b3c03180a709fe00d4042805502d63f2403f8eab005a33ec06487530ea21d747e183b101ae388c488803f023618cc199827681af09ac4a38e131baa422a053c06700123b548238ecf00aa147c76180ad1dba029c7558665094212fc7e48e650ae20b340f9806320e61ec2053c65d006a33ec1b682cf217502460128e8e80cf009474e40339f9a3a72004ced51c8e002471180d71d8600cc74e802500a303047474033814e37a40a4803300ba027c06080511d1e384c16683090196024408d8317146a0b647558067105a1e4486c4091819600cc3b187650eba3f0c3aa80e504c205fc04840d78012388c03486651c8e05340a2867b054609ec06b8e9d004a357c74740d7895e012c06b427b9c8e00247118069029a0a8c6f48161006613243eb8e9d053e1c5475582d100ce207401f89f50ea618cc10c8fc31ae209ea14fc00902c237a4711814d1c8e35c476781f9053e27d4747821b00ae33e2151c4a71ae212fc27284e11bd23b3c01987d703f23a7404987530ea23f0c7f584ab095218cc2b8827b80fe3f248508eab1d1e0b2c77541458012389a06bc4e3214e057c16d90a700ea1a041358d9501860fbc47d821c807f132442940099c8e002403c807100fa01ec7328de91d863a7401982c704f63b3c409888680130024747803f1d9e1384339403f80123a3c060803f1d85030626b8672807f0024747803f1bd235c48508e9d058e391c0fc803300c2132c821403f85c2139433286f51db1002672380251d3a00fc33280c11d9e13842718de9059a055406b82d91d56019c1b5849d094613fc0288e13061209843c987970ebe1d6400440d789c637a434082b90e121c541ca8edd1d56019c3ff40c19c8e009474e80d7028a0a7c6f482db0096)) (q (ReplayFast.packedGroup 6 0x460446b41fd890a12040d6857883f31b143ca41f7886e3ffa0d2c5610b9a15920b7c09304bd05ae1ab86fe82d3120c242876682ab3a941cf8e5c818704dc35080d280e7063409b40718c3a13dc3008097045a05bc2f4406f8876271a031c3c906aa44c2017c4492375002e03181a50e061c44387816b0d1e1a4433e86810cf619fc017834d06860ce40058f031e0e393c2ab8cc718f61b2c623400b86720d3478e82cb05a23c540378df30016375a037c56f00e201bc725800b1dcd01be14a886b009210fc061838d08363e6c7ca8c6e805f1c440b5867d0cf605a40d2806f00c61c0c388870f02d61a3c348867d0d0219ec33f863d02aa0b1c15f8f2d067237e42b780711e6240fc3ed8faf005e030c0f487450aae154c2518e50805f00bc2cc81f680e301c403983270b2e31f20fbc04900963ba20aac2c502d5002e2ab836f0015018e0b58063058a018c388816b0cf605541638df882ab07dc03187110e1e1a3c348867d0d0219ec33f8283077a165c0aa8e6e83ef018c388816b0cfa19ec0b4c2c51e65018e33e86810cf63c740d287030e221c3c0b5868f0d2219f4340867b1e0a018c14183bd02d20e7c73540639e0a3c7478a8f1b03ee37c403181fd0e8a154c3398f0a83ef3c146f882cf1dc907c622282488373106c7c941a58e2205ac340867b0cfe3c3c1628f2882d71a44347816b034a2fda0b5c6910d1e05ac602867b0cfe150451981b90a52145c5f28117170e07b636c87bc82d71a4434787330bf606945fb816b0f290696348868f0cf6069439985fb07b218545f586270e2a171c79a83d315890696348868f034a0d1c5ed41b98a82478429441a58d221a3c60286910d1e06e43818f8b034906e61d681a58a6a2ffa0c5c5c70c5505a6347869117e205a41a68cac82d31a3c340867b03161b2c0b48c6483171a3c3488bf10d02191c31e8735031617fc35984232426438c38582c083171a3c33d873518621a445f8907f191a438c1398e8a82d71c2488d41698d1e1a4419c8bf082ab0e8c65c85730aea3c920a8c15102aa2a8c0c48b0e82ab05fc0c18b7282a32d645778181193d00d6334869d00d1006600c803480630064018414f803221ea0a6c019128d052e00c89688293006448b4147803206920a2c0190d05050e00c869a826f006415040fb803203ea098c0190c99046e00c86d2821b006447140e980322372073c01911b1039600c88d281af006415640cb80322312064c0191179030600c85dc817f006445940bd80321b42053c019115d027e00c88a8812f0064451409380322262048c01910b101ee00c887880eb006443a406d803221a2035c0190d1101a600c8656805b006401640678486091420980658baa3f5200cc377021a0064174406188820eba02fc3fb1111017607f86010c3a04b4498405b81fe3612028c82f0f7900ee4178f6d0c2200ec12740418b863f7201fcf6d105e415401dd141101100de23590aa806b1cd421e85dc806717fc3954031826e04c401688d3100900a603280cb0e81000e0018ed4804b24d47ea40098c9e1aca001c0091d3a02440188ecf0e2a00946f480311d9e0efc73280331c8e059c0018eb9008200a475581ed0ed61222019c0251bd200c476783bf1cca139c014803300123a748448eab077a0e6c1628bf0806300c433d8ed8806300946f4803300623b0c01480091d3a000c75c803521120b740288e46806b00d401b859d004a37a401980311d8621ac134802900123a740018eb91d5600ec2b385970cb21f6c3ef8faf1f7200fc723838702d61c8c76e88690cb6154c24b8e12807f15542da403b804a37a40048e9d006600c4761802900063ae401f8e47007601463e78edc807f3aac0048e9d004a37a401980311d8619e44358295087e00a40018eb9070e3b742a988191cca016c3ab90991a2500de0128de90b3a00cc0188ec3052a0d9401480091d3a000c75c8073014a39942b885971f9a1f6c3b4818b1c8e422457f8eaa806b00cc86140318cce19fc11240298066000c75c84bf00623b3c2618ec30cfe00a48618e8e806700946f48009006a3a72018c4bf004a37a40148e8f009200c476180770cfe12f4061403180061f32012c0091d3a0b1c0128eab00063ae40048e9d006200cc72381f900c213440344033804a3aac0048e9d21120242018c0bf004b002474e806100063ae401b82c9006600943d087590fc233fc04b8ecf03e239942c780308067000c2678eb8804b002474e80031d7200dc0198e23004a173c732402580123a7403082c900063ae401b8033010a00947618911012a1d441d88e2300523a3c2c780811d9e00fc72388410c66201a01fc26900123a74029816b005a032418c87ac8067227c012c0291d1e09a40048e9d059201840018eb9006e1f2c50090011cca0c5c1ca80330fc61d6c0128097012a391c0f4814100a605ac01f88a3027d00fe0a48e228067002401940319f9a3b0a014c0670013000c75c800905b637a426780031d72002416d8de9006e0b6475582d51d1e0af401487531f86418401f40298052391c0018eb900120b6c6f4803705b23aac16a8e8f057a09ac4958d0d1c4639944a382531c2500a60018eb900120b6c6f482d91d560b54747805d099e09ba012c4c510390026018802500ba01447558de905a200240018eb9099e00a40b08a3313d6) (ReplayFast.packedGroup 6 0x3ac47688707058d08fe11f8241059614248af87050ec10b2e23f826f1d410b1e2848760857b460443942758c36358c2328f9d22fe05347ea42158c0604b412c8931236203ac03a41fd890a120c114860b0b6507ae02088eb05ae07f40f588d683fb0104475860905b222ec0b488e5090a120c4c985b304860f0c0fe888305a60f34466826111a107f630d81c71eea35141cf88d083d701044758609090a120c0f5846504ea22ea0f5c73502d2239424081eb045236fc6e488bb0b0216147ea41eb808223ac30482ca82d30af40f5816911ae07f420f88ba83fb0af40b488d7064207ac11482c7036a33b446841698642010415e88eb0c0e0b641908041057a23ac0b487c70f7e1d220b4c2bd11760c8402088eb03d6114c0b481fd0dba23440e283ef08d24144466842b042a211423883d10676230454188c8842b22ec46881c502820852190c2bd008223ac16bc5ed11c10af602082d7057a0c8443e80410a722752190c1eb05ae0c848bf860708fe12142408179032606341b089cb0aba1fac3f98579034e121424180c9121e08a43dd432185ae0af429b853510dd07f63068485090207f209bc1bf039204da15ec1eb05ae0af41b0832106d214d44874369a2fe3e7407591b105450c868bf818d02f246c4020847f090a12044ef891d0aba0c843f5899d0fe61834370857686c301041b489df0be6275215ec2d7057a0d841b4c5ed0bde272a1b0c2d706c21f943f5847f090a120c7ce917f01aa05e42ae850713950d863078229090a120c3dd42bd8c1e08a4020847f090a120c4ef89d522fe17cc0bc82bc85af460416b4309824a0c22190d1ab05b60c2608f802c85bb11ac049825685af13fc0f582dd08de0c24303832104920b5a190d17f02f208a418c831d8a8221ca18cc47f090a120c2f682bc862b17b42ae87ed101e1882184c04105d3382443e42dd80820b74171c9b51ec20b861a3895a849345fc7ce91b104910b7616e82df8a82218a16ec5411ec20d1c428424981e60a8a0f5c04103d622d444182490bda22b2124c041116a05a402088b50c0e1b8444e82490e6a228416c8885078e0d4441f42498892180c23f84850906457c4a686c5115a156c3f582490f7614246d842db824a469216cc485090609d611485b282d3181c242848112ca05a43a5840f2305090e24284830c4209d4406840b0f7507ae12181eb035a06bc0d38915133211a470842d388560f4c13ac4850906046420785b2848707ac12188e104ea0b4c24084850c0e15e43a588110c4217bc16b89ab00de272a16bc90f120a3eac2a0884885a7090c3038481090a15e43a588350593114c39742758902121430385790ff61e3482a424383d601044ef41eb8082090c16488eb123a09d40f5402b8056141a13ac04108fe180c2248253048e3e740bc850900661b140d287eb105e1ff44ce846904e9094e22486030cde11dc02a80ad094a19ac3b041eb83d6159c129426f8e1a1c4c3934253808211fc2408eb11d5e377c26e85ca83d7010416488eb03d617cc4ea8041230221f4046804108fe3ac47b5871313161cd475083d3136907ae2b3826f0c1a11fc24282ad04a61fac0f542c985920b4a0f5c1eb0ab90b4e2f6860d0597121424185b282d70f8c0b542c98ace09ba10ac8bb108a234430e812d042909be020847f090235946b08d5d09aa172a112c1890ab9010688c804083fb116437090fb0aed0106399826f0082449c450404184de356c4d781fd11ae089c11285f5030211fc02089a10b4212142ae87eb055b1214241860d0f7507f61128d5b04de26bc02089a10b4211fc2428235059207f43fa87ed0aba17cc156820a83fb356c13789af0c1a089402089a10b42121424081fd0af224140d381af0c2e0b2a164c5fd044a09bc0bc81831a0a25f20b4c485090205a2112c22522520b4a112c2d31ab601044ec89bf115a0b241128d0712290896306845f044a160a169c26f13550b2e2f08990858f183412942c19f5621ca156c26f008214fc4d0429f908a235c28b88ba84a71214240825284df44f416582d705a60a7c2fc91930582448c156826e85830a7c39989008543239437082c0853f0b4c15080411376236c14f89ca855b0ab44ec826b058d0b5e15088a70e660eb41a3888c85ab3a3444b42d385420b4c8c088a685a717f489185fd23260a841229181139e0ab448742d184560b3e2b9880885970d4430a82cb05420104437883f0bf213dc1678849045e17a419e885706fa04f41688173204e162c7e742d18c2a0df409e8ef703aa29544139026859f114c8cc87c1114a0f6442e42cd8e660eb2165c2a106a2376443742c9859216bc2d489d8859322b42d088b0858f2394156888282d305a4859426f917609bc44242458e660912162c1a7180d0b061e388d0857f18443dd42bd90021572150c2bd0be6415c2e3859d054222b415685b913b10af615082958c220a5215bc83322e50ab630781fd08fa47b2151c18d01ad0a8629c80410a6624244338efb067a259a14fc5af04d50a56114848509060a0e3dc90d684f71bb447f426f922a09ae23f848504d317d40c08def1c5909861ab89d684a705a43fa8578848b185c2fe862c8487184422f85830b460892020c5fb008108ae11484850906174c3c6824e844b1e243a581fc842f02dc0ad420f89622a1a105c9a710c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x572003c4850906010400386db1066182411587830be201c40bc8239080a1cb436e91b3047e003c20082270b6616743dd87eb0e6a1c6436286d7042a2612038c23f001e10040208609000e17c424284830db6089c2d9859d0f0e107c0388d1100ed01c611f800f083e01c424284830082001c36d88330be2089c30485b30dba2024396816908b209ea038c23f0e6a003c2008007008217c42428483044e18242d9859d04561e0c38c871d0dae1a3c00c8535000e260485a89ca801f12142418041000e1b6c41986090e5e003c11f822b0f06001c02085f1090a120c11386090b66117c22e8459110a224c44e83e9115a025485a81d90dda0b52007c041000e17c42428483044e18242d985ad04561e0c673823f001e117c22c8915012a26144cc81d900e1003e0038041090a120c36d8609001d08fe11f82410082001c24284830db620cc8b98904847f08fc1e3804105be09060208609000e121424186db10660b2211fc0410c12001c24284830db620cc16480410c12001c24284830db620cc4c884590e5d08ae00380410be2089c24284830c12174a0ddc35f15a506963748718809b1ba43728068808301044ef81a5116a01344da800704d6168c4f185f50376114c44d8d4b07860f344c58261133907f630e812d20bd06ee020891d0c22277c020804d136a001c0d288b5085e089c24284830bea198c70541a5800e01040d285f513bd06960d280410c22183448e89e30f4e355443e89730082013419d89b4834b001c020804d136a114c1138485090606ea038c6ed07b9013602089df00820ba40038041009a22d42fa8517123a184422f822b03560692026c0070bea0104026877b216a262c7b5887d0082001c11384850906145c038891c809b01040038227009a07f2105c73505e107f648e82ad109a278a052c6ad0e55020e25884f71b4d0036300822d09ee1864685850f0bd2048c094854b0059001e006804111d6001c8c0887d011a1cd4171400786c200340208007052a2472038c61105050136114848509060afa003c041001a23ac7ce8041001a01344da8041001a277c475800704ea107c0fe404d814a0134020800d13be23ac003820b116a168c4f1861b010603cc03a807104b1020e020800d13be001c2d189e30b5e2714475847f0902094c041420b8082003447580a504823de44c5861d1eea26741aa82d3031a01340208f75133a03240d381c72026278a0fec9e30b4622d20f5c61b00ea097a052c041001a45fc475400d814a003416b40a58a82003442284850902029447281eb11760a7c1508c07034e15f20f5c00d000e0294472860903d50296304800d014a121424187a7117608a414141bb8ece003a052c00d1106001c2d688e0812b02542d681fc812b22b42d389d8801b15040064077922a16ac484400d800e003403b918104a6025429a88a6812b11fc24085b10b5a169c4df89d9010712c4757407790e616b441f400d800e1674006917f1f3a01dc0dd809500e61cd4200809d2296082a03bc00d00ee453443140778c063de47ce917f000e167423f8481225a46040398253013a072c1108403080224bc14789ab12fa25142d58273134212dc776400d800e003403b808310e616ac258886681073e748bf84bb00e501de301859d08fe06ec8968f7922fe3e748c0807304a601dc04080830442100c1478ddf1d2a3a04161834712450036003847f090202940068eae814b1124301859d08fe12048bf8f9d031a3abc1298509014a11ec278421588fe12142f685628417457c23f84811f3a1424757400d889200343f482c708ed04160e58104814b0294082cf9d01e6041401641fd8b3e22c20f5c485090608a487c845f05a106ee43b859f10e505a648c859f122902564d7859f135500ae066821b1ada0114016400f90661cba003c02b02d2001c007891903fa17b44ec400f82d2001c01581eb0a6a273c2a0805d10ed001e11f802b03d6001c13a800f110a2454304893b11f2060c170400f801e3eac0fe85ed0639003e00782290c12229c49d89cb1302060c18c400f8bde07f2003c23f005618240f5816908920af40bc820b000e0b841d788731ec20c52006c055213e450c3b0400782f2182400382e11395001e30485ef0a6e14c416c8007107e085444240078c120b6431d800f001a001c31b86211326090c40883cd07ae1ddc37188250eb61dc404a81bb0401082e015820b0a6a269a105c1eb1f3a13fc0f5820b02120d244a242bda2fe07aa11fc1eb0056182411f8fe705c108fe0f5816900560af4304823f13560b0413a8914858307ac01581fd06c215041604315868a254a15ec02b0c1207ac0b4823f22fe18240bc819505c2261418a83611ec2254c1a282bc862b0b641218915078a46b44cc42e188fe121418a423f88fe12148bf8179062a2762015c1eb02d200aa10ac61b042900ae02089e3047e00ac45a804107860c844c5893b0dae26d41e683d7133a24e41ab8b1105c10c8602083d3079226d40d2d109133900ae020802b10fa3dac4ef823f08fe45fc7ce91b102f2063429c89d501e60c840d287eb01ae466448e43218082262c23f86c506da1d8415a85090b823bba015c04113be11fc242848322fe3e748c0817901aa27541b0802b0ab90b4e02083d3078a22d47ba899c859710ac085423f9f3a45fc23f823f1d4a) (ReplayFast.packedGroup 6 0x29405383b280ab040c07a85c10a8226dc02a81cd1f161b1429d82e4872b20f430c8591077617947ed83a32156027c23642e5941a29e45428a6305ca29ba1aec0f50b82071c1ef80f50b82071c02a89b6820f08c47fc4055907a165c1b58619107a16542a483950bca0e6467784f7097601541ae809f06de40642894055907a0dac30c810700aa0e642ca85150a920e5202ac04b00aa086a1d9c46d21550e8e08383a18d6217fc842431588da354a05dc1c10962186417384fb09fa01341b6814b057e126c27740a5888e1b5405240ad81760c5434b8403044602b438d40f58c32040c0cf83a1096215041298e49088e16f417383df0746020c68586b10bfe01e423d9085076613cc07a81d100590e8e2a0810304a6067c1d085bd1c7e0e8c8df43b38d623e2c1d986d5014d0f76223868f0e060f721efc4470962186417389c30b2e175c37986e907bb0a8439543bfa16240421d0c1030742040c4db86b1033e14f41df43bb8bfe1ac41dd835c87430e8410689b6877f054472143bb820e42121d0c19f07410ece80c908487432b241298e3e86bb0d7407a802c84a720c450889f902fe299a125c665094907c6222802d01e2064c12541039ec20e842ce8361020633bc4db8d6701e23e72081c5411ec20e841b08253020616740f88ac886c3180c374836102890e8e22986090746241c3e043a388a614d41d141038b3a180c90486d7032a34c435686a715920a84026868f096a1c6c277859707f2040c71543a19ec215048de83a10763114c7e842b986c6192415c43a393ee229453243a18a823d841cfc53514f50e6e229880d102e413c68c426187c609820f8c1f120590e662eb8e68872f129427743958d5e1aa4034435d86ba00b21c9c45311490e2617b830c870f1bcc37e838c86ef114c22e91fe80eb075c03a886501a50dbe04b854b0a3647a21b6c68f0d2601a21b5c4b90dd2165a1b0c6e50de60c720b7c46b02dd0d7e37282a086bb2194838431985ee0c62192d0530a4d040e0818321808e11da18ec2a10ec10c662228d8c800b073400240a387ee09f40518500862b17042588df6859710ac33a42bf83960afa078c0f105950ba61ae90aa83e311142eb854b03e2091c08181a085c7466440642e1841e331216fc4bb1b650b7629b8bc285b30f4c2d681188127186c2358f711faa074404942d78bda17bc5e842d58dee2532169c5bf1acd0b4625d8596856b00b42e08d670dfa0ad215fc1c100590ad62df802d0296461203ec5c104f646a40e38db3091640ac03e85d7005a03340f842a3a34e106c8d481c70266035c151917a84eb01dc0f383ad0c3e09d2156c27d1f0e0c443908d3683cf1cd4035400983ce431c3b086410011079603586030e6a01dc2a081e50119007600e801303410a762d68c52852b462c15a876081031a9403d406b80d60afc3998de280d701dc1a88077057e0a541688bc70102333c15686110bf61ccc1ec814519321adc1548cd3205e0c9c659811719ba1e1c3be837f16da01ac5848183053a167488d42d184ba0a52164c5ed0bde338215fc07705920afa165c10300590b262a08076832b180c0ca86d707f648248c68476852b0a5403b4241a2fe064c1208f9c80231dbc00842c7a0760392161c183040505ce0b98fce858305cc2a742bf86a2335a15ec3e31d1908162f885ef16f1022e04583d504090a8635686a700d10a7e1f686d71a1102061a4829e80d70ab420185c71ec201ac15380a305da088434b8fcb0102189415042ad86a20d3c5fd42a186a23322012c46b05ee111413d802505ba024c0658dbb1ee100960de818d00490a7e1a88c40852b0cfc1a88c74851f10cc11d42838872349213dc44522ad016624c805884eb15046bb402984ea1e3a003c00700510046003801084eb001c39d426b89fa36e2121c3cd1a3d054e0a98486831717ec399818a829b45fc0a68f9c848303c415141e387f6353203bc077144e090454a8d0714fe0cf4121417182e2078a079d17f031a3e748d882dd01e6032a120c26b0481078e03f81e284d701dc513861d045e17fc27b827514963e2c1358a7f0d7e0df419e8a5a84eb09ac1a38a7e84d71cd413583ad048109ae5258077144e0ccc121c25d14b5085622f82291eda20bc1d087b680ef01dc52d8215067a29fa10acd590e6a44248958a75035627ea04ac6d70e6a3c6203bc07714960d1c1a18a7f04d628e203bc07714d2085413d84630486443c54a4077842a01dc5258347127629fa03bc215045a3dfc3668a7514fe01dc1a683cd147202544fd422b86ae0f7c1dc4215845629fc13a821514d208ac13dca7f00ee0d341e28a3921e629d210ac22b14fe085413ac347149508561158a7f142608541a68a388457284c366822b14d109ae23183a484bf0bdc67b424385ee33dc120c535151908fe39b912e845746643bd90b51521085621f82f721e609f47c38a751efa03543588a8d02d238e453f41698bee117c3f3905b23a101de228834d068e28e452582f7059629a413e8f8701aa01dc21f8f7d14261f9c3588a8c80ef0d1c52582f7069a28e41658a691f0e025408489fb151a01dc29a8a94812b111413e8f7d05ee37147c3819507ee0e3c1c4841b06b20d6c3348d99111e0c9203bc33d14b60d3451c90f314ea171421583d914d101c620e8d56808303548f7400f816a)) (q (ReplayFast.packedGroup 6 0x17c4097824f10da32bc22b859d0b620b8225ecce7192912de29d8cc4896b203c40b877d0e9e38b432a83cd197912be2d681ef17a1093e5b48609187a093c66644ab85ee01b41948f870d860f3464744a9995e116430482f700da0ca47c3872f192a225441944a1885a10bc5a04397901a3db41cb83470941129e2de820e89471cd483f44a1972e3f646194341941e339c532407588d604ac7df81d703a218a417b806d00ea111c7db834085870f2416140139f7e07440eb806d0c5208bc22390ab061a004c03a449d986a38b459d40a18142058224dc1070ef1125e097820e864f119c7ff42b3868e2e3a073cd3101ce029c15082b3064d12261e68487868e2e42242c44505ee03f4135437186e241da05cc3ed054a02e48674483868e2cea0fac8170e9e203c3be842f1c5a11c41e68bbc83df10bc24181ef129e1dec0fa89ac89073d7421781ef03f6253a240c347167111b6305846c88ff458c01a4479825e21b21ddd07f0baa175c1fa8d310dae10f41dd84790dd2106c38b80b30cfe166a236c5ad12e90e16113878101b50c0622e867681a303447ab8300806b14d401a838507bb150452b4385806a14d42a083330801093e42787f90ca100d601a91c90a6a0f7428b803517462b9422f8fd10b5a320201ac24f0bda17c429a83dd006a2dda127c45d07ba145c29a824f156e3f442d68bd0849f14d41c287bd1072102c3c587bf049d0e1622e85350f7a20e429d878b0f7e093c236431398ba339c5a7424f8c16116c128824f0c42045c0d3859d20690bee20d8fe285a30b442d885ad18f500d639a8034851701b4150831306220bec432828b00d10de629d8bca83d716f408e40f190ca03c2009c01303d507be2f881ee80ab10cc02a4295870a0de2027c04f052911f620187d2812b0fd404a447b8b3e276a082c1c1020907de23081f684eb000c13a41bb8dce06ea23bc2f709250dc623383708287119c0a1440588a22dc21eec53507ba101420c446d99b210e62d691fa883314ec19e8c78880b16f408e83dd0a6a103c20285bd023a045c22986090e5e20e43c587bf04a2213c5e844058a6a0f7409680030809103e19e8ae4881714ec586440586a2407a200c003148d0ffe3fc884e87e317c4217811887bf117c25886191eda20bc128824f022e069c81e8d9b0b350f761df853518e218243de88390f7e213c66643bf8a6a2c121d9c5f10bde2d3a1d1c34718250e5e5828fd9195d0e5607c819c870f17bc1aec5ed16250c861e68654860b0bcc18240358c32180c8bf91b122be253483f81a1203619a4367854b020e13ec01a804d23110c3e0368f86823b04743748842860b10d4113835506090a5e1a8833f06923052109c3491879039e073847680a70a5c029804f08ed01160228320823b12c408e84b10c3235a4187903d042504fe15f813e815b186428e80ac85730ac41ae41eb802e09fc15c407584ae07440f584fd00e90d7637783bc861f12c48484003800616f4187400380060e1c063800308720e1c1ca840107fe42a41d6910d07460d74258902d1a02175c8fe8396872b1b941ca43a380060e1c712435f8e4a0d7c38c43979b4640cc1cb43958dd21bdc1508724871b3b342ac8eb0870f1cd4001436384621e62192c27d1a6e3e1a187c0030e6a0d72168cae70b562b8a144d1431fbd01e680c807905a109ae189866d0619076e15781db20d103c601680f101a5078e17c826a83bb166c37d8592827f16fc4e1405586aa05fc3f8400380aa349c00181038a820e7a059c6d70165012e274804b09e102b6083809e8007000c0818055087e1b5c056800586ae1bb423383e3000a4144059c38d20ca0452056c00304ba186402a8d27015a1b5c69880b30d4e1ab4150804d014e12e41b5859120a614bc03c854b013e07741fd8d428167000c02a81032412176469382f701660c3c68140b39a620bdc05382891ec9000e1b18003015b16f44db400380aa349c02a80b307f634c409f89b7064a12c476284bf1d5a3b44001871d1ace02b48e28e1d1d3d04fe02a80b307f604fc37986f91a8626dc02a84b107be13c410481e3094a13a209fc9b700aa02cc1fd8d31205a175c36b8394816702cc02a813f1a620c9637483ba827f0d440598ed115920ecc02a40b38206015405989b7027e1be4376843f09620f7c819811509e23bd41c3413f80aa34c405989b70c3212c4680902d0bae1b5c1ee871b07c604fc19240b380aa34c41d186e901660eee15084228167015408189b707461ba469882a10dfa1be437984b107be07440eb84f1016644ec39190fc816709f405991d8874701544db83a3076740b42eb907e874726dc02a8d31087e12c4680902d03ae175c36b83dd0e360fe42788dad0e4644ec6bf830c872b0f7438d411b8bfe046a1b1cd2700a90c565e28bab216a2c92173c5f10bda2daa172c189137903d66638b67216a324a01bc2f7006d02ee50590b514c1015607a85c100aa0e541d980bb06d60e8c4e140bba152111c6b984b112aa170430c82e70382072c1b182e5017601346d486b506290ece07a83950962170402a81c71c0e0dac1d1c5d702890e5602a835d875a26da02ac0f50b82040c30c835d00aa12c41738955088e0f7c0e081cb06c60e5417286f90dd2476c27482a101620efa172c61909620b9c81690531086175c2f28da91fb6) (ReplayFast.packedGroup 6 0x10bc2fb84530caa47bc20289bd0f8203840b38f6d000e094226dce67061d008e011818e88fb0d1c5ce447787d61ebc21083b880e3108403843a9867a0ea460f42818d2a0a04177431f847a05e423e81d38a66332a021cc01008611ac09581bd0386074c036800e815f0a9418f847707d602ba26bcb8b07962efa26ac3cb16c90d7e1a3833d183d06962e081a4815f049c09080af005906960d2835e861f0bdc18741498b2e0e640a4872889a30d340ac80b517c112f604e918e831f063c0cb802c861f028c18744b587d64332255c34d067a2fa217cc2f9228d121661c833318d910a61a38c3881c7310c0718b6e87770d1c5a3426784ca099c3db43a986660d1c63b4287850e00b21bdc33d06662b421a0c467054a0fb403d90fe865335ac8aa41b79b060ca421e8735036e43d457541b78e6a02344fe85170e6a2aec178893b06662b6c89a83bb1602368458e4011802206da194cd8316160ca41a889fc8653360c585832904ba0cf457543299b062c2c58b834715b62aec19e8aeb225a2aac097886d16020eac0b44313878a2a7a174c34706a227b214cc29922890b5e1bd8ee285930bdc23382e88333066455f834d15c10a5614a8ae106a227ba14ac33d049f0cfc4f94199867a0ce456140ab88660f24296408b8156022c29a803503320ca41028caf067a135a102c5a70c12116437083a90b9a13620cccccf197e01ac0cc8bd3067a13520ccc4530c121304121833d16f210a4216842b069a320c6278ca5181203f4242408b815606643018449040a093c04582950955022e0558199040a093c04583c7096a0d448de408ba39a14d464a824f0b4e1824264880d102220bc3f987770f7a31c42618a7b199a0df404581a70dba362a045c13d06fa3f140d3808b17f1093e2d38535049e114c26e82d71fa1093e26e8bc2840b14d4055803500d608141e38bd2840b14d401a82c903ae33820ccc2050b4e02ac29a84d108d20664221835707c60a54127919f01661ed44c941998a6a467c2d384c9101a203c40b882f0efa1d3c25e839313262d6c36e86550f7a06641a883130e020d02268c4db02d605e426885f1165213760d68d5889a3134406d84c90f462f0a26dc4db0be22ca45b483e716b5136e26880db178636d45d74205815614d401a8ccf040a2de422984c11a960cf45e98ca519060df4221835707c602ca055c4db08ca02aa26dc535006a442426d83298a6a169c30483290b9a17b426e83a9177513766d08cbc8653036c26483291775136e3048bd3197e3f647b6880d109e338226bc25d18cd135612e8c8287531ff40d783a889a720d43a58d8a897b12f45b444d181b62ca2267c46d1965132e17d864a8993181c4f044c7852e480a1cec34717190c9e191807f211a42aa098c2fd064d030e095839d05b630042ea85df039e030c09844c39802073c3bc44a1901e1df4250429586ae11a411790ab05f210fc6a98294896b169c1d844ab8dae045490444a9868e3072250cf5d091305e40b5448584fa0e2223fc5a71bf9045668983e30d3e3f0469b4065822a0192205c319006211da0b5c6d702d50ea6370914e872f192c36b8fe286bb140c2ae43299b5e2032170c6e109b10ade13e832507520e3a14ac3e30dae3544832807b01ca41420edc2e30c41074e0958ffd1801039e8d8901b22fd028609480a081b7117c67a407588b633d201ac53508fe036c5828035000627dc1a28ad4806b14d406d835d01b614d423f8b05006a04bc03a842d085e10ac56a8aa515e203f424281350c06039c9044075806a036c29a847f160a04bc0e98afb03b62adc03a810e83b7036c29a847f160a0e6c3a4859d041e102a0e9c03501b614d423f81d1960a04bc436810f868e2b5206dc0db03a214d4087845303b610b40e941db86a210020e9c6090006074c2f684a883a7074c2d683511515074e08c83cd056d043e08780db806a14d423f80db03a20ca40e9848d0c12076c2168b97072e213c62641db8c1214d406d81d1006a1234194847f03a6114c17085ad0bda213c08c83970911074e05e81ef0dda182438086c303330f5c1e98bec817b1bb4233822d08820f8c0a183571a620af40ed82ff00d2074c05e8671033200b41c582fd05290ca689680da85c332f42e28bd0856f29c41a28c3283df10b42158c2683a311fc29a81d10a8229ea087c003006a036c1168603089246c48bf8f9d1016043c17e83270341074623f8535006a074429a847f239a33340ebc5ad013507462468bc281b7036c0e8853503ae283c00183451681075e29a81d101b600d4260825d0006288c1a28b9681b711fc0e880030a6a00d453d8c3d16d217c406d877d04ba0adc5e141d18a6a00d40f7812b0c520b842558b61079a11ac7df81a703a2075c19484a11bb61f1c3df8609109e2dda194cb6105ee01b4191832905323e1c3228b5a89570b8421785f103de00d4235812b1f7e075c0e886290a6a18242298d4b095612d442784a9868e31320f7c53503de2ca42548b61095f06ac6ac44a98a6a0b8401a86ed0e0207d61a68b3283df0b8401a85350952114c2f881ef03ea12bc3a441ef8be207bc25a87488953114c2f88d4b095213041a38b96898317c40f7809a895317c41c8886d175e045c0f78dd085c300d429a847f16d20b845e1846b025618a47df81d103ae12a412742e196d2))) (q (q (ReplayFast.packedGroup 6 0x174481881e900ca0fec05780b30e6a1b2420d805e81671b5c032804f18ee2dbc2ff843520ee0d4c6fd40af8706088a050c0650142082c5e440a1800a45340328c9b03d2013c8c090e916dd02561a08068800b01940028c43173a2b6c21e80a10e6a0fd449d8c55168e08f461c8d870f0e1e2c3be883907ca428c56d8065188608f461c81ab0c961cd483f85ff0b1a314449d8b4718aa060436b83f50c22117c21e8c1f20460ce45f083a50e62025420d86dd216202cc0578e730aa239ea11ec3f508c20d5c1c040a180ca082c6214005800a458c05080bd86662e9a050c005017a1b3405e80a1000a0e5c39a893b20fe17fc2428d870f0e1df411e833316a90e5e0db838d8bfe128a1c0c43d074a0e5a11ec6511582338a05ec20b00090286884800580ca2c2c5e4823d0142110c0328bc9161602f45b782230702335c36b8004870318c43c3877d158233442ff81d2817b01941af84dd017a335a1afc065044502860328bc91616028411ec4af19690286032823d04461bb438080a0801b00346f3423d9792326c5858cd7035a184422f8cd503be060c2f3899b0dba0f545fe870104470ccc63b40a38c32041a032c06504460d1c6288b4706be028c61c844d07020e3411e8ada871b04ac60081c3037a03ec2684381868e028c61c806518a217fc1118d7d173a18442e28da115b6315c36183c3078a0f2c6168be124121b5c2e08d310d4a1aac08ac069009a1a4438d40a386be01941a38c510bfe053c1af8065068e31442ff8223168e2e7405181d31859028e22880a315b60f4c08a40a388ee028a1b8d20903ab04b430e905f0702409a0a7c12b0c5218741be84f70a5607540e7902701f6209c2a68fdf0932053a18fc469025a187412b84f70a5607540e7902701f60e04842429987c60a62112c4f704490c6e2f4858b204d05ce30e822f09ee04b412b85e902e640f214cc6d706ae01ec1b8426b82ce09560c38006844b041c30c826d204e0e0425d8224810317fc84286c10101089607d9084844701942248347075e3142006c0ff09ee00341ed411b8d56046a032c46f09fe013c1a38223168e17dc2298d4b185a08940328c39047b0f3408ac89b18a9019636b844303d213fc1ab816b07c60454234906500ca1caa112c34709fe11bc0278223168e17dc2298d4b185a2e741d484af014608ac61c4223868e11bc27f804f044630e42578b9d04ba0d7a111c34708de13fc0278223078e2e72111c4530c06184419e8c1f03a630b41e9842b07ce22942028c570f8a069c37687771a022a0c62a8c4b17c2060c47641d386ae1b5c1f1822b20ed070619e8c7e83470cf464440538892180c8b2805282b310740548158823f047c05a818f0431013e0278cd1036e068c5ea81c100860cf464241c1868e31420d1c04f19a206dc0e08cc11b4233941a38c51225a2dec217833d034632120e0c34718a20cf423c8c848347042c1e283cb194e136c605404385ee010a0b1c1290059013e0db826b009e0284071825d179211e417b912d16de111c8b9883302c6335c0e081a319a907062e084470dae0fec6988e671a8607047c684df05410706076806d057e027411041a38f521df465a8c9b214a10cc1aa9097031236420b1d173106a1d2c65a8611036a45ac08b8cd50dc2151c2bd85a1004e332a071cbfd067231da057c5f7044e1fb43b385030aba158c2ce90b6814313945fe404f84d606dc027912d088e2dbc05080af04ba32d45e480230346335c3708c9b101220cc41c877d0f16101c08b800f01aa425c66a40a184d606dc02780b5014205645e440a184d631dc0db804f036e100c308845d016a45cc41c878b014232d46d08cd70b8208840d381cb03820954036887e814345cc41b87a510661fb43be845d036e100c8968b6f0bee02d414f84290142326c66b8ccb19aa12442d08547044902861f580b5014205842048433022e0c6c14c8c9a814302840b180d500da08f40df91ea809f0e3463b8e8718860e3463b804f16de10d407181d3196a0c7c4198223206d0c7e2fb877d063d088e20185f7016a17041118179220a08f20e9c0b903a50e361998c4284d706dc1dd80a30956097425e826b1716135c1e88391176909ae89684d5085e17dc17b844708f2429436b834d17ea05a46d0904f01aa303c3bd826b0b8208e46e38c0d19e60e3226acb3508f2135225ec25d097a13861a68b8a897b0c5c8968141061e11f61a68b34883b150c603841d037a070c065806d228d0e263908fe2861f08a4187413787de04dc11041a3880602d42e082210446072c0e0806d071209fc0d14429839a36721ddc1b709ce0eec896842904ba2cbc2fb80af04ba2efc8968b2f08a6008c5da83c523de0354097800e885302bc89680b50806008c214812f09c2035400744298c222d945ae8da108560f145c08d9f08090eee1dd825d08f90eee027812f08ee003c1dd84ef0851013e7ce917f0ba2013c25e807289cf06dc27383a9016a0cf45d38159980e04b40de81c300da0562273c1b7075244b427684e689df03540b444ed816a138406a816289d3100c05a81370556088470b83bc89cf0cf45aa44e58686310a0d2c4470349138e71e8cdc89bf17042a682bf06d50c3e21784530caa1f0c3a184de81470d1c1a68be080471b5c051830f00463802270c42f0bee441411d44df8c22) (ReplayFast.packedGroup 6 0x48240ad81630bda16b401d416398e605861a38c1a8077182c69384570c422034065835707c60e2422f803a82b70e745d040d19ec2131a065c3a318c5025e5d08ae118e6025c30583fe815f0d1c59b409795c2305463986511699012e1a38aca8093012402580af012e145c29a80ab18e1025e0258049015e107c04b40af8092012c06580af0a2e3162057c0af0a2e031a065c04b0196150452740cb8196012c1c6808b0a8227ba065c04b0092025a063c53518e1025e2a08a5280c3000c263404b8096145c0308049012e14d464a4097809602ac030804915da022c3de88390f7e012c8c08b57139a032c64c404b80c215040258097009229841418339145d025e025841f00c201241998c2280970184024815b00961cd41d6808b15e214dc4f8404b809201840ad843d0e6a058c00c85ff0e4e031c3248465045e187427b853b0bd20584259902701a2109c0ba80970a9e16f4025416381160ccc56640c78e16031a0b0c54114c5056e19f8a60823f203c23d407f985e1944658406180c201fc0968543180e106c430820902c103a61998c4080ff018420f8049098e1504693839e80c3012403f80e90a2e047c5508061077d03a602488b701d2093a093c4b91b5503a60458d27098d01fe03f8049023e1b5c45b844301d20efa08fc0af011501fe03f808b01ef1504036407f809201fc2f8845d0bfe3f4430f84a303bd038e36287350e4d01fe2ff80030be21174199807f1fa216b483f873515a101fe2a08a48809301fc071833d009202ac072c53518b9038e19e804900fe2b7404580e323022d22071c453085e0222065c5ff0c3604b41124049867a01fc07280e3023e032c07b804916a62d2c5a886e10ffa20d43a582c5095901260ad80f7024e1df47ae8179009221820adc5351905049e419880f0ffa4874634411f8116045629a8ae481c7038c01a40e580fe02ac03f8061067a045454e8061023e2d4c10280e51695047e03082611696113421c8b50822b0cf408f812702b50396234812d0c3a0754813831f022a417c3428d17039e479435c80fb0d4614448a3849901c9056e22985f11fa1049e09385a70b5a321a093cae70b3e2ba208fc33d00fe04b468584530be20b447e840fd95822b6207bc46906ae46ac1f081c5084a0b6c08f40e983aa00ca055c7a7025a187460381bd038602aa071c5c101c5032e7bc916f01ee03ac06540e381d2065c07481c70152086a055d02701f6417c10b8826811f167c7e840898be218247e886c3061607ec8f940878dc21ff43fb84ac80ff01fc1a8833d149e349c29a8a5680ff11bc26340718ffa29ca036c53513ed013e1a38c10805317fc83f4021a28e058c0ad40058c020032000c005043200142238001005208bc01082f7100604ac23580371a4609e41918d4701f201b434382a700fe0a840b782d70baa477a010c0290a2e0082024c41b0a8500a6014800122221cd4014c0210052000402781e9000a01c404380491b01021e0008029004201c402781e9000a012404384e11791021e027808716de32d466a8bfd030236848908cd7011e332c09784a6810f117c04385c5085e11f2024c6d705ee111c13e8f8707f2380407c91cf06c60672010c0490041021e5b2889b19850126000804f03d2001436b83f91c022c44192835901fa0e52014c001000a0e447b3800500020a7c010c4ab01c500061058000802718441ef4001809e001401482f70002326c668807116de17dc010886d196a0f241aa804908d60c8c40a801319ad01265b78bc91f42361a010cb6f022e04ac5e48fa119b90006014804f00e200042298021079a01245ae889b195501260278071000a00a400082f703d20124117812b08d600dc191801302e23002024c42b0042114c2e281c08043114c0434001800a0bdc223886d08ce04ac090812700020b247e3806d005a0a2c1868049056209fc7cd867b004236645c5408799222d940928cc08053068c0bb8cd100e232d463b804f19360f241aa881519ae2dbc2fb817f0866089c22a8005066e08e43bd877f1eda1edc3d58d8705ea01545e4865d005216f4096811c805326c41818ccb19aa10cc1e48775015602240478087035200a413b417780e2068c2278177009d07065ea8125165d068e0d18223009e01c422981768347013c0d18c9b19a201c45b785f7220a339a0bbc33d02ed068e0278611067a3214630842b07a60f9c20281a3034e1bb468085330381088e1e38bc882ef32145aa8c61024b17dc6a5404f800a08640db914d009d03a68d48e670611032e06585d70baa3f5412c841b024a0c240748176843304041d04071a25a001201dcf6d00e200ec66e82ab022e03ec838802c82e7086405a904a822b04b412b40bd89ee1432059c3f5087a1b2436b84ca80cb0c04419405f816a3dda002c065000a017c28b8c42815f17fc1b8405f800a145c02f40ab8b5e02aa050c46b025608bc30e837d09ee0c6c0b9405f800a09741af400580ca001402f8c43087a02841f986d70e6a192c36483fd05f5017e00280650142017c5e4916d0179017e050800503d2019402f916d009e17fc05783fb0dae482483b86a50d56106c210835706b632d40348da119ae1704026871b0d0219ec097832c815f07a48b6804f0bfe01941fb86d724121a9435581d3196a368466b8d310b82045202fc0050142)) (q (ReplayFast.packedGroup 6 0x141b2811d072200141b2811d012e0bdc08980fd036605cc03f409781fa025c07b40fd8116025e693800480ff14d455b400586ca04740d986cd000a025c07e808b02e601fa07ec6d70ec208b4221846706ae0f8c1c582ff0cda03f20b9c5350243022c01a81a901d1025e0d98365023a1b34002808b00fe05d436b8443012e0d5c1f18121045634ba090c365023a06cc366800502ea022c03f809706ae1b5c22183e307164194336828508460a4c15e86fb1d92167c0b940fd82860f8c1ab86d7088602546974097811614d40d44005800a17fc08d8365023a110c36b80330d4a0a641c681b300fe03f409080971b42086a090c19d161103f61b2811d0236110c36b80330d4a34c407e8068822b0d1c56b40fd89ee12e430c80a70a4902261128aa280ff2acc1a38aac800b17fc08d8365023a110c36b80330d4a0a641c6807f19be05e4002808901fa045409084510bda33d41a38c36822b114430581ab04860f344d1842d0b4e0a7207ec61f03be03f46598115196103f645584570f1617b441c87fd19a502266988069011203f40688121868e30d207ec4510c1606ac12183cd134610b47e9834d0b5a02145ef83f90411022630584af19620b8c4274005836600143048121090e022407e884e811308145eb40058366022424383cd036605dc1a88005143105de21686090d8502265db8bc508b210e203fc0890bfe046c1b2811d08861b5c01986a505320e34305807f109e05dc2608199868e2d0a0bbc4af196101fe406880f1eda1df4455807f068e127203fc07f16bd03f6406882f01f904860cc8bc681fb0d1c5cd87fd17210226304811b08861b5c01986a50bfe0d9408e8299071a06cc07e884f178a2e64595842d011103f640b874f01fa2e445c98321163d03f6407877d068e05da077c03501d203f4554405980b200b2069c2fd024213e407780d2844b04bc685411b8c7a18fc08d408988a60222111d0ad101d05d6045803502ea086e1a38ad884130aa434882ec839f169c0e741fb86a227e20e7c59f0b4a2c3a0e6c4350be208e2087c10f1609070e30186bf0ec1070617b843f23cd02860a780a083670d9412e811d9b9a04720cecda115f1048e34b82ee823b00ec02b819d03660cf4091861f0ace077c08e41239ec2048c2f681bd8b3e37f20d9c19d1a4e022a08ec11d1541067601d819d06f506c63c588391af106a66d08afa8347368457e419d8076067422d80570b061e2c41c87bc833b00ec024804e833308145db4177978a194459241738116048e29a8b12812f0d1c567405780ae048c04b914d0a6a09d410c80e8812f14d4024803b00ae048c0bb8097071a313c1f984370ba22de42a08077086a17c430582290f7a148c6ac883306a6069c3be869902e5025e02b8123071a025c58a4177871a14d45e9412380ae048c1f987350dae0694059412380ae0e3401a411d8be237f2074c08b1629016e300805b01fe0a22030c5f10bda2caa02bc0570076018419e8535199d018602b803b067a349c074405780760cf401d8057006a01842e083fb0dae0584258811d016e13ac09481232162063c1c74061800615049024057809200ec0bb806103320fec73386d70bfe05bc0948123031e03ec016838f00ae3f7a0ccc45b09ee18642ff816f000a041c08b812902460b9c8e580fb005a480424c8fde800b1104002417782ee065e29a8bc28323150450f41779a4e013a0bac08b161105be30c85ff0449058629a84b681cb18648bb404f867a0ccc5c9403b8076031c027914d18b1013e063816101ca013a0b0c0c706a2293a072c21901c9013e063804f18b2453401d404f809e031e01d914d018d032e29a83dc81673ea405940c7807601240ba80c70195056e2f884510c1620344078f6d0efa0582063c6bd1a4e0ecc0a0815b018e05bc0bb819102d605e48828f5c8323064429a8c8108f6320a0c8c42f08a2182c114880d101e0e6c7b6877d0e8631a46358f5b04a23d748e881b304a905de22883b316a2023c5a9416f87f6349c36b8d430b8205ba0b0cf5b04a205847ae416f8a6a14ec63c80b7096235d412584f0818f349c063415b9a4e14d45d140cb807601240bb80cb02b5058613591d0819706440b084a901960d1c29a8c1881971b5c22180330d561a94065416182e202bc0b0845108f612840cb40cb87f61704698804d0e3601a4348867f02de36cc0d38f5b1eda1f0406580af1fda0f2c1a38bd8832f167c3c281b50195064636b844302e231cc06385ff006641fc35586a508be06440478c74832331cc1fd85c11a62058c02680690b56002e005871a82ef174401d4175898e00ec024817703220fec36b817104ea05d40cb8a59140a11ec407834d0efa0adc516419786a205d6693817104ea294c6398b4d18e211ec06e880d101e3db43be8175091208da0c8c541143505de2638195007505d613a8d0f00062d2c528815318c500e63058f6d209e3d6c12891ef137a06c401c41718be217b45a8416f87c2073437783bd0d1a165a0b1c2e7013504562f680da8077012401d8b9f15ba317c068c5ed03ad00363008449001900ee01d8097071a045204bc38d011500ee01d8049155e2b840258d27006a2ba46d08adf053e066201cc039000d00ee024803b0116349c0ad8097098202ba01dc08b009203442208de7032218046a08d2720fe) (ReplayFast.packedGroup 6 0x2e4468a8b8281e72cac2cf85ab01e505ae0058bb10b3e16ac5d98d0b1759013e027839c81e72c9c6858b2c819342d461140c59582073466681891929019e6fe8b4c80bf1674005806700be0b9c3048621101e1df429d85c901e9017e2ce80c50c1603242f88621101e1df402f40c98b3a00ac2f6853b0b922dca015c4510c1610ac3c28119034e0f141e8802a818b167405fc02f00c20ec2033c00b00ce14ec2e48c9280cf167401780650be2019c3058621101e1df41d591d080cf002c15940658016120202fc3ab051d013659290b5178900ae057802b096a120a015c34716610026079846b045e45fc30180bf0892202c17e8009084d005e00b81930056019a017c04d00be019401791a91f3a1124301880b019e45fc0c691b104ba08bc005861d0192070c869858d20460312032c2490099017e1b4804d809a05ac032884d04ba017c3048351187e31cc8d1845d120e1dea02fc25d00ca2134026805f14b229241978a7c80cb05ac02681b504ba019420f8049086617c46398c3f0c12117417991a3070a1dec1a98355105e32c439681c508d20fbc873406584ba01240b58227009a017c52c807700ca29220dac04d00be11bc03581b503ee0d1419d8c1a83ef06d4026805f14b20cbc52441b5809a002c0da8345185202a469c8c34836b013402f800b14ce02a469c8a7282d7013402f8a11168609741988b50809b017c0b581b50c12013485a877b0efa20bc407847b04ba07dc426854119e2294a0fbc41f00d506d60b5825d009242d41a5877a82d73ef40b5805f036a21342a08a0a836b05ac12e805f083e17b45af806b06ee167c170416b84ba017c1a8833d140902ce1f59186810f1ff45af405f878e021c12e805f0a2e1e9c02480b318a6321c1978cd28167089c05980a9186a0cbc63440a98ffa3d8c165408784ba012402f83c716c6021c3d38b7c810f1ff441d874f059606d202fc5ed04ba01240b590b508661dec3be882f0f86203c055808708f601242f680a908a607dc2388f75038a0f0c1e886050c4216742d5805e8153469c22581c7235211c41e1860922aa1d2436e859d09160884054830880bf017c11080b7180507de1658c6b065e30da0b5c51704ba02ac3d383c702d62d4c1998b44816709741e38c73196202cc6d241b58a2e2daa043c5170016021c0da825d0a861e9c1e3844b199e310463a8305196506d60248d551931021e11386070b3e151c0268189078e301c0d38087195e30bc878877b0efe1eec3f7832a82d7301c0d38087167614d45a7832f16d101967de8a7300ca01c2059cc3f060232c2057c33d015d013612e8048805306d4043400b805217b42f5804d06ca002c02480c709462e641978bc480530d940058029009a012402780c681630cf45e2402986ca00141fd800b00ae159c06380290b3a37f2026c0050ba20d9400580c70166013419e82e6809b02cc1b2800b00ae031c6fe859f009a0cf45b5404d86ca002c02b80c7009a02c40b5817923c6074e7dd877a816301341b2800b00ae031c0598dfd0b3e0d1c04f404d86ca002c02b804d0166159c063833d03a501361b2800b1bfa031a014c4a30bb60e3439a864b0dae1c6438f82110b1a1acc327869f03ee1bc2005c0050ba20974014804d1732018400283fb016216742cf85ab1736002c104c535172d076e1a88a18816309740028099031e2e42026c00507f602c42ce8029009a2d0c2cf85ab168a002c034c535168101360028099016200a418b85f1009a1b340e98153085e076c61b8077007214ec3bd8c4923a204bc05b806883b7167c6d08c3483a730fc2cf8c40809b001404c80b10b3a00a410481d302a60134520853b03b60894618404d8be210bc0a986d7000a0fec058859d00520c5c01c877b1eba47440bc80d5071e08542ff804d238d08562ce81db8a6a14ec20084971889074e00283fb0b3a30fc2d5800b036714d461e40b18c1600a4002819d168617b4485880d1eda20bc1fd80991676117c26c90550ffa069c0588b44833b182c2f881da80530d1c00283fb04ba00a403081b3033a0e340e991c2833b00a412e819c841341ec00241d38b3a0e340268bc50b562f020d9c005013209740c78bb7071a06a629a8bba833b001429a916d1785063e22c8fd082b7203c3a1815a813f36846584029868e00a204cc3fb088605cc0b540398be2054c228803904ca0852014c005005202648b68b6a813300a4002809922da04bc04f859d0b3e16ac08dcb6d041e2d9a04fc5ed013502661a4844322c2282a014c029000a14d42a0809922da333408d85ff03a604bc6588da119a634c4053826c813329f41c68a8a809b34c436b8443023600cc352804d06da1c6a014c18f0b56167c2ce800507f617c429a8541013245b40148cc9016e04bc88291f700d303540ae40298016125c662400b9a621b5c2218029023600cc3528069009a002a04cc6d70886001403b8e671a62026453d8a79023600cc352806906da12e404f84f081331b5c00283fb0c96128c39a838d0bb21c6438f86dd0132432c675418f886a17c430591a10c42203c3be91f723c6037c0be860b0c4220347b6880f04520c5c22f8743000d0556667859f199902c62e08154800f41540038cdc813f02c40a5854d013e342c088417786a228220bac1b5080905ce1ab8dcf031e04c61198130800b)))) (q (q (q (ReplayFast.packedGroup 6 0x102021d14d0085013e2a5813e8087003c8968043001e14d410c8b688087013c021800f01a6086429a805881a7003c17b811308f214d45b0819b0595010e021800f067a05645904043801e010c06940c78202424a027c04f0a6a003c10c8b5b018e00ec02b87bd10721efc23d8b76818f003c1c88b611b422de426d81f4809f003c027800f0432031a069c2f70226031e29a8b2881570f840b940a181560282061c0c30985031607b81b6817f00d407440b98bea372a05ac0f9038102b61c381b6813f04a4072409d84620b2201bc22f006d024601d8c60811707a407e408386ca047202bc36500ad01ce1b280c680d303b417c406783d2022a032c42f1115016e117836e809f010c024402f886617b40c4801e80572c8c4258a1c801f4534007401f8c16088c310400f8056007c0d985350056007c0078a7b0056007c109400f801e002c015801f192a014c8bf91b11f3a33340758073013a00bc2e082bf00b608845fc804f04e633142d58e84805f003c8bf8f9d00e6007c015800b00a600bc65784e906862fe2017c01f00563334667802f0056007c0148bc2805714d41a3801f00560d44523402b801e0d1c00f800b22fe3e7403980eb013a00ac2e081cb026e08841e1804f0a6a07bc6268c33188a17b42d58634805714d40078f9d22fe01cc005805300ca11443058347003e07bc6138c4d189e17b42cf802b023230cc1e884e917b901961a3801f005e2e5c032853714310196007802f068e007c5cb806517361704017917f23623e7407580730a620afc04e8b95009e0882032c02f00162e3c8bf8f9d173201cc23d8531013a205c5ca874f0b920b2c09b8b9080b702d487740218c120082027d17f031a46c416982b505a9007e02d804f003e0312027c34900b6007c304800f089229f427b804f101a11ec485853b00d6167453c8619020a0dac68080c10de60242027c05b003e00bc50f845f009d016e1a88347003e003c0178a19149217b402d874908f616ac0358a450c020cf427b8d0b010628f428780ac80b71144406804f905e0c2a010c4530231007e00783af082e26340c68dd301fe451c010814b00b5003e027801f001e045c017800b00ca2e4c61184e3187d019600f800f022e00bc005834900ca287c53e837501750196017800f003e013c08b812f0c1201a422f82510f0e1df4199803b216a31ca027c01f167a02e400f800f167a04bc032401f868e007c033860b001e045c22882510f0e1df40a9804f001628fc85a8a4880cf013c1a3802f03b5013e00f800f009e182c08b845104a21e1c7b687c10f1604bc033860b022e114412887870efa04bc04f90b5067a306a04fc33d0075019e2f8877d23a211442178fed1eba089c197830700760d9c208404f801e00bc097804e803f003c08b80670c16114400f4067805e019c04f89fe80cf003c09780ae801f003c03380bf020503264198787101e05d431040bf80ce003c05f80c58a82290a05fc0bf00ce003c062854101922034028805e819314ec53c8d0b00ee11ec53e40c580ce00bc0078190817f019c0078b3d01730d24505406786a202e4033800f00160d1c51f833d007228f4520834d14560fac07940b9805e003c1a38a1880cf0d44033409f868a2c7a033c00f1405017e4068f6d20aa203c3be85f1086a07348fb80df02ce3db4114800788be099c0034059867a2d3a007c00f00be02fc007805900be019c29a816103d60552034cb9306662e82033c05f00b2003c173802f0016065c3058621101e1df404f8b3d00cb0ccc5a6405f80b2003c173802f00be01945b58c7302de334c0e9816f19a6002c64b828f01aa169410b8cc680cb017c2d5859f00ca002c033877b105e05bc3de8c7480cf03d485a8d0b193101965b38d0b16d9017e173800b00d2017c6fe8c7280bf182c310880f0efa019c85a8dfd00750166007805f005e016403280b9017f14d466640b9801602e404f877b032e182c29a816107be055205cc59f0b56046c592409f818a032202cc00f05ce017c017800b01a6019405f8bc5192e2dac29d8cc7016e342c669809f01720fbc14880590ef63db44178175859e415202cc28f236603540bc821f039206fc02c40bf80ca003c017800b0b56167c05f817502fa342c0b58c9882fb441407a4175978208945e340bf8b3e16ac5b3822516d9019618b800f05ce0504017800b00ca01a43058621101a203c7b6877d017e325c4d48c3f051e46cc06f817b000d02fe00782e7001600bc034860b0c42203c3be880d1eda019418b8141216a308c4bc81cd23ee05f40c3800680d32f1418a877d0c12203c4854065801e0b9c017809b164900e621782cb00721f02015c3c502e9003e05f800f005601941a380690a6a3132034d0b50ef61df47b687c3067a0d347ad82cb0a6a30645ee81a7096a30ca032c00b068e14d4613402b868e01a2007c0bf00be00ac032834702d610bc2f881990ef608ec1a680d5001e2f7a0ccc4510c16241a0b5d105216903ce1dc842109250196032800b068e30a42cf85ab1856342c6124065885e17c4228860b07e21e1431083c3034e203c3be9095047100ae05f802b068e2d0c2cf85ab168a342c59f402b80ca00ac2f68198817f02fc0178347041102fe01780bf009e00bc0b580f3036a0d1c5cc41b5805e42d42cf877d0f860b2c1a3834d1736) (ReplayFast.packedGroup 6 0xa6001805100ce01bc01486090096012452983930f8e1efc02ec84f14b101462a0805100ba012c001806d0046009c096816f15d101b602580d313dd0176025800300920164502801314b1014600187c9000603b4014829480970cfc025806700060124028806f0a2e01d490380fd142101460258003009201d40288003009611743048049061620e441d87bf0e9e213c1c98b6a80a3012c033800300ba03fc19e8a7c8097150403680510006012428b808113ce10cc903836504a6012c11c40818006107c036c54100a20204001806d067a27cc02c812d02de2c22036c02700d902060018049067a01ce011800f04ea282c0098a7c80a3150400187c9000600a4001805101ca0cf44f9405181da01b201dc18301e500be2f68102802703ac85a40038006008c009802f00762abc3048073164240843be880f00a101ce009802f0c12000c0118aaf007602fc5d083930f8e1efc028c84f174900be01780130006008c041805100c201cc03a80fd176101d6025902080e7018407e8b2a80a300bc00980030046020c02880ff1761014601380bf00e6003402840738bda02c2028c45d0c1211fc5eb8103178d00be00980030046020c0118ab9156200bc0408a96809701443bd402f804602fc19e8ab2802701cc01d8013016a000c039801308be00bc013804b0bda05c40068c868097117c017860b0096075c5a8404b804e02fc006803b190e040c63a402f807633d41f385ed02e202fc639401380e6000c011804b153a00ec0118ae701ea00bc85a8ae905a2004c3bd404b804602fc57080270432012a039c00300e6008c0418075004e008c041808f021217c405a80fd195102d68829020811f009c011808302122c6457a80818f7a1d3485a40758be2008c03a80c9010206f45794081804e17c402b877d00ea008c07a828f034603546fe808107d2006439a859d016a073a039c0730006116c011808f01f20414013810982de045c0f6410588722df207cc027004608641998a9a811f116c07c8aa70bda023a081c42b05b101ce001833d00e5040621583d30d8503fe2f680fc80e702fc06480270046003403940fd8b5a37f2039c61f19a6077c03940c980460cf42b3861f03be032407cc1b106e5032658380738bda37f202bc60b0191000e2a086090006286c67888390f7e015c13a800f13d2213c51240578006182450d8cf110721efc23d8a248007000c039868b00ae01cc305853519e220e43df847b1516349c00540a38ef213dc05140038a82000c07c80ff01fa09d400789ef03ae296207ec0fd01ff17b452c40fd81b627bc007803b1ec2296407a8a0481f3000c305845b01f233c441c878b04a2045c07e80771a1614ec53140fd90721efc23d8a6681f3000c07c845b0c1633c441c878b04a2045c07e85ed00ee342c29d8a8481fb182c22d8cf110721e2c1288dfd0b3a045c13a800f00ee083c56440f98006182c67888391ab21efc0d6847b01f2481c07289f881f3182c67888390f7e11ec6ac81ad10661df41148dfd0ad61ee427a80cb001e27e2065c5ff0d62144c06a8109051e2842001c0030d16019c29b8ae5229a0d4463840038196000c03b91bd0a6a37f42cf8a8a80db019c03640ab887e0f8409880ab06ae0ed46e7828681ef2b342608b3881eb167c01740f38bda11ec2a3859f0abd03b6120800e81d71df408f40e996be0dfc65740e59ec2003a06fc00f155900d6550837f1609000e01a8003001d02ee05d8a7c81a709d400740bf9f56009a04bc09713e1005e8d482a3038e005a05bc77d051d02d6347871c815f2a845928b5f08da2daa056c17f03062daa03fd18100cd019621583d3101e205c3d4874f114a1034057810100c901a601385ff01410196358831104e23e2a02cc22f0ace009c2ff84f70c3a097460381fd0bd23fbc16040418b4e181c31088170e9e220406d8393164900e68c0802680530174013c03922c6009c0338023008202b402c81a3037a2b7c0148ae680b3442401cc0270072008c033853503a20482013c02300ce01fc28b802300ce01fc01c8023004e019c29a810e80870d1c54d402788d604ac1178023006a009c1be403980ce008c01c83be808314d405f403980ce008c29a840e804f0bdc4368326804745340078041018e003c020812f00d2009c01180430be200e405b85c902ba03e4032845f00b23f42032c2bf2069016629a81548083003c10c80270046010c17191990ef614d4666847b216a015c64a403982c2009e011800f004e031c09780430be200e405b815d01aa44148e84039816a003c23c812f062e01a430580430be2050402c862108f614d429d859d19b632dc54380390976019402040b58a6a14ec66c4065816a399c016405988a210bc113815a804f003c10c80270045010665185ab1939009e02180590b9202dc228800f004e01040328535067a00ec1e88be680b314d420c40418502048c7d1827f0949009e2288043085e182c2f883c31f62465c8f74023801e01640638059025e009c011800f02b22f0c2988bc08047003c02c80c700b2034c02185f1016e04bc0ae80d523a21df43e1800f02b2010c2f880b7001e11e402081a905960f2c06f80230a6a2e22069c00f02b2034a06fc535175d01660078219001e05640cb800f02b20162069c53506f1016629a833d17450106097815d08a6)) (q (ReplayFast.packedGroup 6 0xd601185a70b3e02a457e402f806a00860078007005e114c022804104ea00842f88d4b05d10086017800f000e01140208275000609740104045805201062cf80a900dd00be0038041005d010e5368da1143d0106006854100e5004e2f884531a96008c10d400f8082004c2f884531a96000c0078027018e008c0038043008a1bb41a3834d0e022af2022c5f11a96086a021c5f108a6352c011859f022901060078035800e009c0118044801f004c00780350be2114c6a5800705d209d42cf81fa806b003c003802f806a16b401740358a8227ca007c013000e00d400380290b3e0104014800f0be2000c1a88d3909ee2894065877d00ad010600380290b3e0d4429a8a8a806b00a42cf802f8a8229f2009c007002600d400fc003004e008c304800d003e114c02085ad0b6200bc1128b728083009c011800d00062aa455385ab011100d600385a70085004e003800d002600a413a806b235a007c010c00d004216b41c9819b16550086006802113cd007e55085ad16d5004e003859f001a2dac1a88a10800f001c2f886090c42203c3be90b5204200d40098023031e2bf2003c0070026000c8b1801f004e17fc00680030142018200fc041004e17fc0018609001a188440b874f07260284592400780260504026860b0452000c18b85f10866007c310818502f620344078007016d013600980270bfe000c0268463087a1cd423a872704de1c2c7a5404d802600d40268003004e031c126800d00a617b402c842b0b8a2d8a02cc023001a02ba029c00d08ae2cec1a38b5e809b008c0068a9f00ca008c0068003004e031c54d84310c160e6c4858aa6806b000c18b80130282182401a82270be210cc310880d101e1df414791b3030a05ec0039021004e031c88480230006013402c83cf04362c22026cab3068e037a003cf6d000d0106011800d00062a5c02c848d155100d68848041006a1824009800d000601341e78b6d08a600ba026c0350c120134080800d02c50136006806107622c92017c00d16fa00bc5b64041a212004c01a80270bfe000c0a7800d00820b9c1f38060806b004c011800d006a2a9a021c00d0046000c01380c71536016454b80431542363c1a18a988087008c0068003004e031c02140358026008c00685ed076244245504021868a2a6a009c035001a182402680130052014c036842b00e200842a0920680e30f4c189406d801a00d402680130052067c304805304ea019402e800d22f202b41e48e3f1c921c4c71d4065801a000c8b18aa080270194054806d002601be1a88a7280db02a4006817680cb000c03285f11102004c31c880d101e20bc3be87fd051e32c457e80d500de003a032c5ff001a01b4406880f105e01943f680870ffa2a7c21e8b630bda01c2036c00d08f615045084065801e0034417885f010d013600680650099014e13a8029001a17c4310880f0efa40848d990b504a6468456b404d801a013488482e6809b014c88486090c42203c3be800d00d646b404d804c80a7014c006806587620d4490340538c1200d402980651102004c4fc8b07234201b456b406580a64424032407181c605b2036c43d00060bdc23990e480cb003400182e7154209740204053806a003c358820d1d9100d6006919f076200348cf86090c42203c3be803500ce0034014827501dd00d6006919f0c121884407877d101a20bc3fe803500a6017621e805c80a703a405d4035a21200348cf86090c42203c3be880d105e019c00180bb006a34e48b9804c8093089464f400d809201fc03a8541001900ee8848ba8801b0034024808b143a034453340398d6e049a006c039009200ec0248609001a0e4c3e387bf109e1f04417805300ce000c0f280650a8201c2032c541144a14ec54284f706fa04f428782c680a701243058101001b019400640458006187c03681de8077019c300808b03d2028a006c541008a0124033800d230218240018a6d14fa16b4041884e801b011401d804900ce014c0068cd3099e2f1a029ca1f14da11b453e4045807200ec024808b00ce07a4001825f148601dc07386ed1506011201dc04900ce215401d918114d901161a18a308077012404580670006023c0298a7d00761b140224053809207a40618002808b097c029876114861aac352834300f628c4152808107da025402282ea811f012404784dd1789023e2b380490116019c0f480030bda00ec06d86c5143e3e2c3b0844917261aac3528de7068601ec00e8b85203a2a0a041c8110eee20a4161408187da00c4163918680eb0974001406f8d623e92024c5410091012e052804a80db0894900404980720124032c43b00bb45840014049809227cc02e8049068e27b202ec0490006097c06240498006003c02480250052180c0528195143a36840258a5e8093003c30180a5009200a4007800304be02a402580518a6a29c2025c1350c060bdc222822d08ce02747e390ab03e2029c157813b037101260078003229a097c1cf4029801e008c13a40038a82000c032851700520144304804b00922814810877d101e0172032c5410052012c0b8805100ce000c30e8049045e0194036812d03aa019c27b85ff0bd215140b780bd190e31d45a9848f0b5a09a2036ca531b6a2812032c04b02e2019c0018049110213245028065169900a6001805100ce01bc0148f61052d) (ReplayFast.packedGroup 6 0xcf405a85c501120f5c04580bba1e600d2047c5f72212022c6c387870efa339c6e6805e811b117c03440818bee1fb40c085a30a8e0d743b3407f8222383202dc05b00ae10bc01d405b885610cc02240599a420152027c00700d5011e42a807a805b07840a88bb91c6d00461e683d300fd001e008809f04ba001c1a88010804f060402c40118002009c01c8011005e00b402f8005010e09748d68377002f0f4c00b40278f92011c1be8001004d011e016801101cd00ce12e8088805b000445b825d0042009e043833d0111005e44d80788023062c2e080170f4e35544268011008a00e419d802c802346b43d38d55109a0044045807b06760202008d1a9011a071c2e0821d021a0884023805b0bd605e48d68d55109a0044015808f1379004604681c70b82088410e8047235204cc06b804f0f4e004405f8028802346a404681c70b82088410e80470266035c027854b23d214840868139002e1e9c6778165234e0dac15d8413235a21340f4824d0ace02f4131829b006602fc03c80230176020c01384911c3239b406c80e1002102fe19d8d55109a001a05ec033018502360e385c10f4e35544268403017a0e642dd80bf011a021c19a8088811b21346aa8403038e02f42e083990b760232061ce97099a3a5205fc08d006902f637e85c10c5e1bf42018d550f4e2134005808701120cd401a40bb845e13dc2ff85892105001e0008006816f0cfc01540b5867a0c3a059cd83000100ce8a1849f103600ca058c5fb094502ae152846720aa02ac66e40af88a60ca2056c54b034102a605480008157045c0d380b3076e10540a381b88153185c053c7332229028e30684d322a9028612e8068813f1cd4005409d805e022c42a805e81370dac007400380062dfa04bc003036d023e0018d7a811b000c68d408b800629da044c00314b9021e0018a808107000c5474081800631b203fc003192101f60018cba80f7000c65a407980062a4a03ac003163501ce0018cd480e3000c66b406f80062ed2036c003179101a60018a2880cf000c58540658006332a030c0031859017e0018a6a80bb000c57b4059800632aa02bc0031935014e0018b0080a3000c555404d80062932025c00317dd01260018bfc808b000c5b7404380062dd201dc00316b900e60018a14806b000c51d402f800627f2016c00316a900ae0018c768053000c5444027819a055c7cb40258bf64572007c5fb001d008e0018a8114ee0f14535402180063daa000c0030001006e001913d0001004e2fa82e4801300640098003001207942e086030c26006a00cc351001207942e080130c06184c001828c802700240f2836100120794009827b026a33bc15f82df0059004e00481e506c200240f2807d0026170403c8f9c802700240f2827b0b8211140f182bf1b66178c1cc82470976064c0c680f08017000c04640098ba2002488e87330013000c004800b04ba004c00c8c908027000c0048a6b011a1cd40094019800636845da4009801241ec00540098032002c009802300120082011c00b0032004c012802186a2000c5148a7706aa0f141d340138032004c1a8801f8006006e1a38a4c8027004c005401980160064001801b196a36845e4401b8016000c0098c4306922a0200cc0250011004e301804a801f1ccc0a2400ba2a6002c00785d10121003e00985670482003a009c00b0ba2000c5da868b14d5003e1248f9d0892180c40580cf1a5245fc0c6822d0c3a17a42a78fef0a55002e005800f22a6000c1a88a5c801f0cf400540058e6a0012005c00b223e002c006c00306ca082a005d153000f000c7c88a80800b0bc4001c00304ba001c005800d1a4e003c1a88007000a008c29a8a22801f001c0028023000645b416e8a1e801b001c0058d27001a003c003800500523684011835100a1003e00380050052000c8b68023001a1504021400d800e00140058003013a02aa003c00f000601a4009801b001a001c0078027000604bc01c8018800f001c5d982050075004e00f801b001e009c0038003002616b42d8804880270674009401f802617c400d80db0c12003c0138141000e000c18b80c71856017c4278ca88037003c01180071562003c01180070026009c0a08003062e187c0638acd00be14ec577822500362bca006c007001e009c001800d003e2eac06382b2803f004c2f8800f004e008c00380030982036c64c82252402026a006c007001e008c013800d00062bb455880c7068e03da009c007001a000c009916316ad004e003800d0006003c01380c70901003e003800f002615045334013800e16b42cf80290041003e003800d0026007c007807500ce00ac42f8b8e801f007c009800f0be21824310800701b6115c13a802f23424424610402f800e000c18b805f147d007e00780130be21824310880f0efa000c017825d000e003400f402f8be21824310880f0efa001c00684c101b602ec13a91a11845004e00980070043150404b4013801e17c43048621002606740018029000e0974406882f0ffa00ea009c007001e17c43048621101a20bc01487fd0026203c3be800d000634e40ce801f943a0d4418a401399160d4452f400f800e00342a08a06800f01740038003001e008401380c70bfe00bc01a801f0026009c0018041825e13dc04f8619020e03ec0af401f800e003c010802f003e))) (q (q (ReplayFast.packedGroup 6 0x15cc2b6806f00da10ac05740058282008c00181e702f2027c004800f040606b4002400f810a07cc0a080230b3a07a400380212362406c01787111cbd0026010809f0002000c01c4007804207a40cf4003800e000c0a080230e6a00161a8806c8007000c01081e90282008c0028035013e067c00487111c8100260108017006610cc01a81e9033e38ec1e9802700e61a2c016802b0ef60a9401f40058c3200840a080230dda1124301917f2362039c24d8015015a07742ca84f7037612e4382831d1015000e30c802103d20504011800322fe46c480d80ad03ba12c4007400383d200da000c46900023ef400180290026039c8bf8f9d2362095c00e803104b5000e7de9109235a00040028009033e000c01180251c7e1c3c720402586a2077a00fc5a30bea06042a3860d044e06b422f8631241e179c4c387870f121b7c3be87ed0eee1d2c1f2855d040215e4040865b007a007c01287470d8d00a63e48029016609140024035806605fc00b4033800200cc01a804480670004019403986a2003201bc003000200140058735006e0144029807500ce01742fa885a806f0004002800b0e6a016c01b800d00e6001c016910500d900de000803586a20012019c09f00090046008807b0792015a014c25d005100661a880330282002400c806d008a015c0b580728067062c019402982820d44014403384ba45341a880b6805f377475281f31cad00b60228e0b00cd00a60148a310672294a014c34f067e2f8a012c4bf0929003e29f800e803f1314007401982820062009c3d9003d004600880128047002c002401f8002002200dc0010009005e005873500420d4402b401380a60f1402e400d80ae011c038400980420016009804d000a00241f18357001a110411686030dae48241c590770cda0ccc044814308ce0bfc04a4013800a00241f18357001a11043018f9d0dae3704904400981160014006860300123de4043802f00261b840d780a300f1004e017804f095e01a2004c00d1276001600b8013000a021c0068009069a0cf401a80890632024c03b840b0139005e02f8005001a021c004802f07a610ac085806880270014043805f001a002401783d30856004c00b80771a5a028200bc005010e017c0068009005e0f4c215845308e21f04417800722e601a2009c04d000a021c1978088801f004c00d8065002e003c5e086170049005e009801b00ca171c00d8013160600cc00b806514f2007c10683491875005e0a0801b0026003c01c8bc0801f0934009801b198e01940198017001e2c0a00bc01b002644f403240138052341c0148037006600ec0098737087a17ec0cf910d21ee00b2009c03b006e2bbc01b8033002e004c85a8b0e802700a400980231a0e00ec5d6402380261dec7b6803700762bbc0119054807702c4014401380261dfc3f7877b1eda00a401b8033002e1e5468386c500762ad45e780b9179900ee0148d0719ba415408b803b22122ee201dc029087a1ce401b809701822954342882a802700a439c9109002600a401980170efe1eac01b803b012e07e402a403ba43600a201bd129005100ce4f2801b00ca00a6000809f0051006e00d803700660d441a382cd148900de00d8347015200dc10c8b94806f00cc2fc8347006e10bc2299199067a1f0423883c3069a010c0978d59034e010401d40438432305a01dc0c717b631248668da10025006e01b8235003600ca01bc0330e6600cc8b38016806700041a88028803f00cc00b83d9001e331c64f8cd90f2a17dc00f400f802e1ccc2fd85f5001e00dc01d8bc118de257487b8cc8807717d43ca801f8d8a016400f403787b24464649400f87b21ccc00791071925003e00b85f50e6617ec85a877b0efe3db43f78037227e0294223800f104608fc3628bc100b205b466e90550026332408b81a70dd60ac42dc8149078100de3999107178230ec1a18bf70c6241546c38cc9034e1e7c0094033802e0f64683818b012e05440cf801b1926331c6628039015217cc1bf80dd0efe1fbc0198c6f00fe341c1ec8c93227e003c01b86c506a601640b6909d002633241e181d9057100ce683833f0071006e00b801b0316010c04b401b802e0f640218097003600ec3bd8f6d06a20d347cf8a21006628ca01dc04906a2207c3b6803a8093327485a8cd88087114c2378043024a0f4c44d8cd880870f6464f8c930086005c02483471849012687583510075010e22983d911360f341eb8013068e309419e800f18b61adc5f58c25205e316a01dc3d914c500e60548a78804f009c1eb83d500ad009e02483d30095000e001805100ba062403a40038006009c01d4033a0aa069c39985fb08de171c20180ab0026343c035809b1ef5008e0d5801fa212004a00bcd830085004e03e8733222e01f2006c013001a005c043400d8026119400686c900bd005e19e80328027005c8a680690026020c00b8039010e02d419e834707860224026802301321b5c04581691b420f2c06a806b006a0ab40d24013802e01a401c80630026022419e808710be0ccc026401380be4534043801f00f2008c00940639a4e0e340268347010d008e02f808707a202ec0114017811a023c041802f0072005c21e838d0e6a442402f80790d76018c0454017810e00e4017801f10be349c043801700bd023e01c8069005e023c043801f085e) (ReplayFast.packedGroup 2 0xf4c0364007813e0014010802703d2004400383d3068a1a2c03090f30121001e0a080230006079c04f80050c621e2c41c8021004e07a400880070d16202401586dd150605347e240058282027c00480230006079c00287731eda0d44318806c800b00240bc809f00420504011800303ce00140ff8207035a)) (q (ReplayFast.packedGroup 1 0x40f3800507ce005a002c09f02820004005800303ce00148bf8033003e01ca000c09f0042000c1a8806d00020032002c09f00420024002800700de) (ReplayFast.packedGroup 0 0xc053800080071854000c01b013e0d44000801900cd000600581410006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28535 : (runProg 6 (evenMask 217) (s28535,get4 s28535 0) p28535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h40 h56 h63 h80 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u55 := (R u56 (R u40 (R u24 Z2850 24) 40) 56)
  have u54 := (R u56 (R u40 (R u24 Z2856 24) 40) 56)
  have u52 := (R u56 (R u40 (R u24 Z2859 24) 40) 56)
  have u64 := (R u56 (R u40 (R u24 Z2860 24) 40) 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s28535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z587 u16 16),Z4752,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1458 124),(R Z5375 u106 106),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2364 109),(R Z6855 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z922,Z4854,Z922,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z4208,Z289,Z289⟩,⟨Z1091,Z4997,Z1091,Z1091⟩,⟨(R u40 Z1925 40),Z6022,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u124 Z3087 124),(R (R Z7560 u54 54) u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z472,Z4435,Z472,Z472⟩,⟨Z1348,Z5178,Z1348,Z1348⟩,⟨Z2220,(R Z6386 u55 55),Z2220,Z2220⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z616 u80 80),Z4774,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),Z5431,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7078 u16 16) u55 55) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z4079,Z174,Z174⟩,⟨Z960,Z4910,Z960,Z960⟩,⟨Z1761,Z5611,Z1761,Z1761⟩,⟨(R u113 Z2719 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z329,Z4254,Z329,Z329⟩,⟨Z1193,Z5059,Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z6106,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 Z3195 126),(R Z7692 u54 54),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z509 u106 106),Z4515,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1376,Z5224,Z1376,Z1376⟩,⟨Z2244,(R Z6510 u52 52),Z2244,Z2244⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3976,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z715,Z4801,Z715,Z715⟩,⟨(R u93 Z1532 93),Z5458,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7196 u16 16) u52 52) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z4127,Z190,Z190⟩,⟨Z991,Z4939,Z991,Z991⟩,⟨(R u40 Z1819 40),Z5675,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2928 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,Z4322,Z353,Z353⟩,⟨(R u24 Z1213 24),Z5093,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z6210 u52 52),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨Z3321,(R (R Z7762 u54 54) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z542,(R Z4564 u106 106),Z542,Z542⟩,⟨Z1412,Z5258,Z1412,Z1412⟩,⟨(R u124 Z2278 124),(R Z6598 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4827,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5516,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7303 u16 16) u55 55) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z265,(R Z4163 u106 106),Z265,Z265⟩,⟨Z1031,Z4968,Z1031,Z1031⟩,⟨Z1858,(R Z5796 u106 106),Z1858,Z1858⟩,⟨(R u63 Z3018 63),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4374,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1299 93),Z5129,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2160,(R (R Z6313 u16 16) u80 80),Z2160,Z2160⟩,Z3382⟩,⟨⟨Z561,(R Z4656 u106 106),Z561,Z561⟩,⟨Z1442,Z5322,Z1442,Z1442⟩,⟨(R u109 Z2321 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z593,Z4756,Z593,Z593⟩,⟨(R u29 Z1470 29),Z5384,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6882 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z156,Z4060,Z156,Z156⟩,⟨Z927,Z4863,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R (R (R Z7406 u16 16) u54 54) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z4215,Z293,Z293⟩,⟨(R u24 Z1107 24),Z5006,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,Z6038,Z1969,Z1969⟩,⟨(R u124 Z3092 124),(R Z7592 u54 54),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z478,Z4450,Z478,Z478⟩,⟨Z1354,Z5199,Z1354,Z1354⟩,⟨Z2229,Z6406,Z2229,Z2229⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4779,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R Z5436 u106 106),Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u104 104),Z7085,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z178,Z4088,Z178,Z178⟩,⟨Z969,Z4915,Z969,Z969⟩,⟨(R Z1787 u39 39),(R Z5632 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2770,(R (R Z7441 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z333 103),Z4262,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1198 u88 88),Z5064,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6126,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7701 u55 55),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z515,(R Z4525 u106 106),Z515,Z515⟩,⟨Z1388,Z5235,Z1388,Z1388⟩,⟨Z2251,(R Z6546 u52 52),Z2251,Z2251⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z721 u80 80),(R Z4806 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5467,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2512 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z4135,Z194,Z194⟩,⟨Z997,Z4947,Z997,Z997⟩,⟨(R u40 Z1825 40),Z5711,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R (R Z7469 u16 16) u54 54) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u24 Z359 24),Z4330,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5102,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u109 Z2121 109),Z6242,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3328,(R Z7788 u54 54),Z3328,Z3328⟩⟩,⟨⟨Z546,(R Z4594 u106 106),Z546,Z546⟩,⟨Z1416,Z5263,Z1416,Z1416⟩,⟨(R u124 Z2288 124),(R Z6649 u64 64),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4012,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4832,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5525 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),Z7309,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z270,Z4170,Z270,Z270⟩,⟨(R Z1038 u88 88),Z4973,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1865 u104 104),Z5962,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u124 Z3033 124),Z7512,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z429,Z4384,Z429,Z429⟩,⟨Z1316,Z5139,Z1316,Z1316⟩,⟨Z2191,(R (R (R Z6326 u16 16) u52 52) u80 80),Z2191,Z2191⟩,Z3413⟩,⟨⟨Z565,Z4734,Z565,Z565⟩,⟨(R u124 Z1446 124),Z5335,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6791 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z601,(R Z4761 u106 106),Z601,Z601⟩,⟨(R (R u29 Z1483 29) u61 61),Z5418,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6932 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z162,Z4066,Z162,Z162⟩,⟨Z931,(R Z4883 u106 106),Z931,Z931⟩,⟨Z1723,Z5593,Z1723,Z1723⟩,⟨(R u124 Z2663 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z297,Z4220,Z297,Z297⟩,⟨(R Z1144 u88 88),Z5015,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1973 u104 104),Z6058,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 Z3096 124),(R Z7604 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z491,Z4471,Z491,Z491⟩,⟨Z1358,Z5210,Z1358,Z1358⟩,⟨Z2236,(R Z6426 u52 52),Z2236,Z2236⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4788,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5444,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7092,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z182,Z4099,Z182,Z182⟩,⟨Z980,Z4924,Z980,Z980⟩,⟨(R u103 Z1796 103),(R Z5656 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u126 Z2780 126),(R (R Z7446 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z340,Z4276,Z340,Z340⟩,⟨(R u24 Z1204 24),Z5073,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u40 Z2041 40),(R Z6154 u55 55),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u63 (R (R Z3237 u55 55) u61 61) 63),(R Z7727 u55 55),(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u63 (R (R Z3237 u55 55) u61 61) 63)⟩⟩,⟨⟨Z524,Z4533,Z524,Z524⟩,⟨Z1396,(R Z5240 u106 106),Z1396,Z1396⟩,⟨Z2260,(R Z6565 u64 64),Z2260,Z2260⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z748 u16 16),Z4814,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),Z5476,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),Z7238,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4143,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1006 24),Z4955,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1833,Z5720,Z1833,Z1833⟩,⟨(R u124 Z2976 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4342 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5108 u106 106),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2144,Z6266,Z2144,Z2144⟩,⟨Z3351,(R (R Z7829 u55 55) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z551,Z4600,Z551,Z551⟩,⟨Z1424,(R Z5278 u106 106),Z1424,Z1424⟩,⟨(R u45 Z2306 45),(R (R Z6698 u55 55) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z4840,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z5533,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7357 u54 54),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,Z4196,Z281,Z281⟩,⟨Z1042,Z4982,Z1042,Z1042⟩,⟨(R Z1869 u104 104),Z5978,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z3051 u127 127),(R Z7526 u54 54),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4402,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,Z5148,Z1327,Z1327⟩,⟨Z2198,(R (R Z6342 u16 16) u80 80),Z2198,Z2198⟩,Z3430⟩,⟨⟨Z573,Z4738,Z573,Z573⟩,⟨Z1450,Z5353,Z1450,Z1450⟩,⟨(R u45 Z2333 45),(R Z6814 u55 55),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z612 u80 80),Z4769,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),Z5422,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6982,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z166,Z4072,Z166,Z166⟩,⟨Z936,Z4905,Z936,Z936⟩,⟨Z1751,Z5602,Z1751,Z1751⟩,⟨(R Z2677 u120 120),(R (R (R Z7417 u16 16) u52 52) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z308,Z4231,Z308,Z308⟩,⟨(R u24 Z1154 24),(R Z5036 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2015 103),(R Z6078 u52 52),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z3101 124),(R (R Z7626 u54 54) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z502,(R Z4487 u106 106),Z502,Z502⟩,⟨Z1365,(R Z5215 u106 106),Z1365,Z1365⟩,⟨Z2240,(R Z6446 u64 64),Z2240,Z2240⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z4793,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),Z5449,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z186,Z4122,Z186,Z186⟩,⟨Z986,(R Z4930 u106 106),Z986,Z986⟩,⟨(R u103 Z1808 103),Z5666,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7451 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u103 Z344 103),Z4295,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5089,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z6190,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u124 Z3309 124),(R Z7740 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z536,Z4553,Z536,Z536⟩,⟨Z1408,Z5248,Z1408,Z1408⟩,⟨(R u124 Z2274 124),(R Z6586 u55 55),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3591⟩⟩,⟨⟨⟨Z87,Z3996,Z87,Z87⟩,⟨(R Z772 u80 80),(R Z4819 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5510,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2522,(R (R Z7297 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z256,Z4152,Z256,Z256⟩,⟨Z1024,Z4960,Z1024,Z1024⟩,⟨Z1848,(R Z5754 u106 106),Z1848,Z1848⟩,⟨(R u124 Z2987 124),(R (R (R Z7484 u16 16) u55 55) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4350,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z5117,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R (R Z6298 u16 16) u80 80),Z2156,Z2156⟩,Z3357⟩,⟨⟨Z557,(R Z4651 u106 106),Z557,Z557⟩,⟨(R Z1437 u60 60),Z5313,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2315 109),(R Z6763 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4028,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z907,Z4849,Z907,Z907⟩,⟨(R (R Z1656 u80 80) u88 88),Z5542,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R Z7382 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z4203,Z285,Z285⟩,⟨(R u93 Z1076 93),Z4991,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6002,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z3083 124),(R Z7534 u54 54),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z459,Z4425,Z459,Z459⟩,⟨Z1341,Z5159,Z1341,Z1341⟩,⟨Z2211,Z6362,Z2211,Z2211⟩,Z3439⟩,⟨⟨Z580,(R Z4744 u106 106),Z580,Z580⟩,⟨(R u124 Z1454 124),Z5364,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2357 109),(R Z6835 u55 55),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z588 u16 16),Z4753,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1459 124),Z5376,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6864 u54 54),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z923,Z4859,Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5553,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z4210,Z290,Z290⟩,⟨Z1095,Z5002,Z1095,Z1095⟩,⟨Z1931,(R Z6026 u64 64),Z1931,Z1931⟩,⟨(R u124 Z3089 124),Z7581,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z475,(R Z4442 u106 106),Z475,Z475⟩,⟨Z1349,Z5193,Z1349,Z1349⟩,⟨Z2223,Z6390,Z2223,Z2223⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3855,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z617 u80 80),Z4775,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1494 93),Z5432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2467,(R (R Z7080 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z175,Z4080,Z175,Z175⟩,⟨Z962,Z4911,Z962,Z962⟩,⟨(R Z1762 u106 106),(R Z5618 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2720 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4255,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1195 u88 88),Z5060,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2023 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7696 u64 64),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4516,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1380,Z5226,Z1380,Z1380⟩,⟨Z2246,(R Z6518 u55 55),Z2246,Z2246⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3978,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z718 u80 80),Z4802,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5459,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2509 113),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z191,Z4130,Z191,Z191⟩,⟨Z992,Z4941,Z992,Z992⟩,⟨Z1820,(R Z5688 u106 106),Z1820,Z1820⟩,⟨(R Z2942 u125 125),(R (R Z7459 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z354,Z4326,Z354,Z354⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5095 u106 106),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u40 (R Z2052 u39 39) 40),(R Z6218 u55 55),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z3323,(R Z7767 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z543,Z4568,Z543,Z543⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨(R u124 Z2285 124),(R Z6630 u52 52),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4828,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z267,(R Z4164 u106 106),Z267,Z267⟩,⟨Z1035,Z4969,Z1035,Z1035⟩,⟨Z1859,(R Z5797 u106 106),Z1859,Z1859⟩,⟨(R Z3023 u60 60),Z7494,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4378,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1304,(R Z5131 u106 106),Z1304,Z1304⟩,⟨Z2161,(R (R Z6314 u16 16) u80 80),Z2161,Z2161⟩,Z3384⟩,⟨⟨Z562,Z4675,Z562,Z562⟩,⟨(R u124 Z1443 124),Z5329,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2322 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z595,Z4757,Z595,Z595⟩,⟨(R u29 Z1471 29),Z5385,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z158,Z4062,Z158,Z158⟩,⟨Z928,(R Z4869 u106 106),Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R (R (R Z7407 u16 16) u55 55) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z294,Z4216,Z294,Z294⟩,⟨Z1140,Z5007,Z1140,Z1140⟩,⟨Z1970,(R (R Z6042 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u124 Z3093 124),(R Z7593 u55 55),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z483,Z4451,Z483,Z483⟩,⟨Z1355,Z5203,Z1355,Z1355⟩,⟨Z2230,Z6410,Z2230,Z2230⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4784,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),Z5437,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2484 u80 80),Z7086,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z179,(R Z4094 u106 106),Z179,Z179⟩,⟨Z970,Z4916,Z970,Z970⟩,⟨(R Z1788 u39 39),(R Z5633 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u126 Z2777 126),(R (R Z7442 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z334,Z4266,Z334,Z334⟩,⟨(R Z1199 u88 88),(R Z5066 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6130,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7713 u54 54),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z518,(R Z4527 u106 106),Z518,Z518⟩,⟨Z1391,Z5236,Z1391,Z1391⟩,⟨Z2253,(R Z6554 u55 55),Z2253,Z2253⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z722,Z4807,Z722,Z722⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z7202,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4138,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1000 24),Z4952,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1827,Z5712,Z1827,Z1827⟩,⟨(R Z2970 u60 60),(R (R (R Z7470 u16 16) u55 55) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u40 Z360 40),Z4332,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u24 Z1218 24),Z5103,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2122 109),Z6250,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3333,(R (R Z7822 u52 52) u64 64),Z3333,Z3333⟩⟩,⟨⟨Z547,(R Z4595 u106 106),Z547,Z547⟩,⟨Z1418,Z5268,Z1418,Z1418⟩,⟨(R Z2290 u106 106),(R (R Z6658 u52 52) u55 55),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4833,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),Z5526,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R Z7328 u55 55),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z275,Z4171,Z275,Z275⟩,⟨Z1039,Z4974,Z1039,Z1039⟩,⟨(R Z1866 u104 104),Z5966,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u124 Z3034 124),Z7515,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4386,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R Z5141 u106 106),Z1321,Z1321⟩,⟨Z2193,(R (R (R Z6330 u16 16) u54 54) u80 80),Z2193,Z2193⟩,Z3417⟩,⟨⟨Z567,Z4735,Z567,Z567⟩,⟨Z1447,Z5342,Z1447,Z1447⟩,⟨Z2329,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2329,Z2329⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z605,Z4762,Z605,Z605⟩,⟨(R u93 Z1484 93),Z5419,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z163,Z4067,Z163,Z163⟩,⟨Z932,(R Z4884 u106 106),Z932,Z932⟩,⟨Z1734,Z5598,Z1734,Z1734⟩,⟨(R u124 Z2668 124),(R (R Z7412 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z298,(R Z4226 u106 106),Z298,Z298⟩,⟨(R Z1145 u88 88),(R Z5022 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),Z6062,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u124 Z3097 124),(R Z7613 u54 54),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z496,Z4476,Z496,Z496⟩,⟨Z1359,Z5211,Z1359,Z1359⟩,⟨Z2237,(R Z6434 u55 55),Z2237,Z2237⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4789,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5445,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),Z7093,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z183,Z4100,Z183,Z183⟩,⟨Z981,Z4926,Z981,Z981⟩,⟨(R u103 Z1797 103),Z5657,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2783 u120 120),(R (R (R Z7447 u16 16) u52 52) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4278,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5079,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z6174 u16 16) u80 80),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7728 u55 55),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨Z525,Z4534,Z525,Z525⟩,⟨Z1400,Z5241,Z1400,Z1400⟩,⟨(R Z2263 u60 60),(R Z6566 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z749 u16 16),Z4815,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5488 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2517 113),(R Z7277 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z4144,Z244,Z244⟩,⟨Z1018,Z4956,Z1018,Z1018⟩,⟨(R u40 Z1836 40),(R Z5732 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 Z2979 126),(R (R (R Z7476 u16 16) u52 52) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),(R Z4343 u106 106),(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1254,Z5109,Z1254,Z1254⟩,⟨Z2150,(R Z6270 u52 52),Z2150,Z2150⟩,⟨Z3352,(R Z7831 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z554,Z4602,Z554,Z554⟩,⟨Z1425,Z5279,Z1425,Z1425⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6710 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4023 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,(R Z4842 u106 106),Z894,Z894⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5535 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z7358 u55 55),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z282,Z4198,Z282,Z282⟩,⟨(R u29 Z1044 29),(R Z4984 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u104 104),Z5986,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u124 Z3079 124),(R Z7530 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4403,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,(R Z5150 u106 106),Z1328,Z1328⟩,⟨Z2199,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2199,Z2199⟩,Z3432⟩,⟨⟨Z574,Z4740,Z574,Z574⟩,⟨Z1451,Z5357,Z1451,Z1451⟩,⟨(R u45 Z2334 45),Z6815,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z613 u80 80),Z4770,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5424 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),Z7039,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z167,Z4074,Z167,Z167⟩,⟨Z953,Z4906,Z953,Z953⟩,⟨Z1754,Z5603,Z1754,Z1754⟩,⟨(R u113 Z2708 113),(R (R (R Z7419 u16 16) u55 55) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4234,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1174 u55 55),(R Z5037 u106 106),(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨(R u103 Z2016 103),(R Z6086 u55 55),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3102 124),(R Z7627 u55 55),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z506,(R Z4488 u106 106),Z506,Z506⟩,⟨Z1368,Z5216,Z1368,Z1368⟩,⟨Z2241,Z6494,Z2241,Z2241⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),Z4794,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),Z5454,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2502 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z187,Z4123,Z187,Z187⟩,⟨Z988,Z4932,Z988,Z988⟩,⟨(R u103 Z1809 103),Z5667,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2895 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4296,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1209 24),Z5090,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6194,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3317,Z7751,Z3317,Z3317⟩⟩,⟨⟨Z538,Z4555,Z538,Z538⟩,⟨Z1409,Z5249,Z1409,Z1409⟩,⟨Z2275,Z6590,Z2275,Z2275⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,⟨(R Z773 u80 80),Z4820,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),Z5511,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z4155,Z261,Z261⟩,⟨Z1025,Z4961,Z1025,Z1025⟩,⟨Z1852,Z5755,Z1852,Z1852⟩,⟨(R u126 Z2990 126),(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4351,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1287 93),Z5118,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R (R Z6306 u16 16) u80 80),Z2157,Z2157⟩,Z3359⟩,⟨⟨Z558,(R Z4652 u106 106),Z558,Z558⟩,⟨(R Z1438 u60 60),Z5317,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2317 109),(R Z6778 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z908,Z4850,Z908,Z908⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5544 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R Z7392 u55 55),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,Z4204,Z286,Z286⟩,⟨(R u93 Z1077 93),Z4993,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6006 u52 52),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z3084 124),(R Z7546 u52 52),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z465,Z4426,Z465,Z465⟩,⟨Z1342,Z5160,Z1342,Z1342⟩,⟨Z2212,Z6366,Z2212,Z2212⟩,Z3451⟩,⟨⟨Z581,Z4745,Z581,Z581⟩,⟨(R u124 Z1455 124),Z5367,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6839,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z590 u16 16),Z4754,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1468 29),Z5377,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R Z6868 u64 64),Z2382,Z2382⟩⟩,⟨⟨Z141,Z4055,Z141,Z141⟩,⟨Z924,(R Z4861 u106 106),Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z4211,Z291,Z291⟩,⟨(R u24 Z1096 24),Z5003,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u40 Z1937 40),Z6030,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u124 Z3090 124),(R Z7584 u55 55),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z476,(R Z4443 u106 106),Z476,Z476⟩,⟨Z1350,Z5197,Z1350,Z1350⟩,⟨Z2224,Z6394,Z2224,Z2224⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3857,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z618,(R Z4777 u106 106),Z618,Z618⟩,⟨(R u93 Z1496 93),Z5433,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2473,Z7082,Z2473,Z2473⟩⟩,⟨⟨Z176,Z4084,Z176,Z176⟩,⟨Z967,Z4912,Z967,Z967⟩,⟨(R Z1763 u106 106),Z5619,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2768 126),(R (R Z7437 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z331,Z4256,Z331,Z331⟩,⟨(R Z1196 u88 88),Z5062,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6114,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7698,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R Z511 u106 106),Z4518,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1381,(R Z5228 u106 106),Z1381,Z1381⟩,⟨Z2247,Z6534,Z2247,Z2247⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3979,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z719 u80 80),Z4803,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),Z5464,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z192,Z4132,Z192,Z192⟩,⟨(R u24 Z994 24),Z4942,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1822,Z5708,Z1822,Z1822⟩,⟨Z2946,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u24 Z356 24),Z4327,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1215 24),Z5096,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2083,(R (R Z6233 u16 16) u80 80),Z2083,Z2083⟩,⟨Z3324,(R Z7777 u54 54),Z3324,Z3324⟩⟩,⟨⟨Z544,Z4571,Z544,Z544⟩,⟨Z1414,(R Z5261 u106 106),Z1414,Z1414⟩,⟨Z2286,(R Z6638 u55 55),Z2286,Z2286⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4008,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4829,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5522,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z268,Z4167,Z268,Z268⟩,⟨(R Z1036 u88 88),Z4970,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1860,Z5802,Z1860,Z1860⟩,⟨(R u124 Z3028 124),(R Z7497 u55 55),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z406,Z4382,Z406,Z406⟩,⟨Z1307,Z5133,Z1307,Z1307⟩,⟨Z2162,(R (R Z6321 u16 16) u80 80),Z2162,Z2162⟩,Z3385⟩,⟨⟨Z563,Z4676,Z563,Z563⟩,⟨Z1444,Z5330,Z1444,Z1444⟩,⟨(R u109 Z2324 109),(R (R (R Z6787 u16 16) u52 52) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z599,Z4758,Z599,Z599⟩,⟨(R u29 Z1473 29),(R Z5398 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6902 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z159,Z4063,Z159,Z159⟩,⟨Z929,Z4870,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z295,Z4218,Z295,Z295⟩,⟨(R Z1142 u88 88),Z5012,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u104 104),Z6046,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z3094 124),(R Z7596 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z486,Z4452,Z486,Z486⟩,⟨Z1356,Z5208,Z1356,Z1356⟩,⟨Z2232,Z6414,Z2232,Z2232⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4785,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z5438,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7088,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z180,(R Z4095 u106 106),Z180,Z180⟩,⟨Z971,Z4922,Z971,Z971⟩,⟨Z1789,Z5653,Z1789,Z1789⟩,⟨(R u126 Z2778 126),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u103 Z335 103),Z4270,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1200,Z5067,Z1200,Z1200⟩,⟨(R (R u103 Z2028 103) u104 104),Z6142,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7714 u55 55),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R Z4528 u106 106),Z519,Z519⟩,⟨Z1394,Z5237,Z1394,Z1394⟩,⟨Z2255,Z6558,Z2255,Z2255⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3988,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z724,Z4808,Z724,Z724⟩,⟨(R u29 Z1554 29),(R Z5474 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),(R Z7210 u54 54),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4139,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1001 24),Z4953,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u40 Z1829 40),(R Z5718 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7471 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z4334,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5104,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 Z2128 109),Z6254,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3337,(R Z7824 u54 54),Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4596 u106 106),Z548,Z548⟩,⟨Z1419,(R Z5270 u106 106),Z1419,Z1419⟩,⟨(R u45 Z2298 45),(R Z6690 u55 55),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4014,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4838,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1604 u127 127),Z5527,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2555 113),Z7343,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z276,Z4172,Z276,Z276⟩,⟨(R Z1040 u88 88),Z4980,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1867 u104 104),(R (R Z5970 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u124 Z3035 124),Z7522,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4388,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,Z5142,Z1322,Z1322⟩,⟨Z2196,(R (R (R Z6334 u16 16) u55 55) u80 80),Z2196,Z2196⟩,Z3422⟩,⟨⟨Z568,Z4736,Z568,Z568⟩,⟨(R u124 Z1448 124),Z5343,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2330 45),(R Z6801 u54 54),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z606,Z4763,Z606,Z606⟩,⟨(R u93 Z1485 93),Z5420,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z164,Z4070,Z164,Z164⟩,⟨Z933,Z4889,Z933,Z933⟩,⟨Z1735,Z5599,Z1735,Z1735⟩,⟨(R u124 Z2669 124),(R (R Z7413 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z299,(R Z4227 u106 106),Z299,Z299⟩,⟨(R Z1147 u88 88),Z5023,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,Z6066,Z1975,Z1975⟩,⟨(R u124 Z3098 124),(R Z7614 u55 55),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z497,Z4478,Z497,Z497⟩,⟨Z1360,Z5212,Z1360,Z1360⟩,⟨Z2238,Z6438,Z2238,Z2238⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z671,Z4790,Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5447 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),(R Z7157 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z184,Z4103,Z184,Z184⟩,⟨Z984,Z4927,Z984,Z984⟩,⟨Z1799,Z5658,Z1799,Z1799⟩,⟨(R u103 Z2829 103),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4280,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1206 24),Z5083,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6178,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R Z7729 u55 55) u64 64),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨Z531,Z4535,Z531,Z531⟩,⟨Z1406,Z5242,Z1406,Z1406⟩,⟨(R Z2266 u60 60),Z6574,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z750,Z4816,Z750,Z750⟩,⟨(R u29 Z1564 29),(R Z5489 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z4146,Z247,Z247⟩,⟨Z1019,Z4957,Z1019,Z1019⟩,⟨Z1846,(R Z5733 u106 106),Z1846,Z1846⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R (R Z7477 u16 16) u52 52) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),(R Z4344 u106 106),(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨(R u29 Z1255 29),Z5110,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,(R Z6278 u55 55),Z2151,Z2151⟩,⟨Z3353,(R (R Z7847 u54 54) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z555,Z4603,Z555,Z555⟩,⟨Z1427,Z5280,Z1427,Z1427⟩,⟨(R u109 Z2313 109),Z6729,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4024 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z904,Z4843,Z904,Z904⟩,⟨(R Z1654 u88 88),Z5536,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2589 49),(R Z7361 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z4200,Z283,Z283⟩,⟨(R u29 Z1056 29),Z4985,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1871,Z5990,Z1871,Z1871⟩,⟨(R u124 Z3080 124),Z7532,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4404,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1329,Z5152,Z1329,Z1329⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,Z3433⟩,⟨⟨Z575,Z4741,Z575,Z575⟩,⟨(R u124 Z1452 124),Z5358,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2336 45),(R Z6817 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z614 u80 80),Z4771,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),Z5425,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7054,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z172,Z4075,Z172,Z172⟩,⟨Z957,Z4907,Z957,Z957⟩,⟨(R Z1759 u106 106),Z5608,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2713 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4235,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1186,Z5042,Z1186,Z1186⟩,⟨(R u103 Z2019 103),Z6090,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z3103 124),(R Z7628 u55 55),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z507 u106 106),Z4495,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1369,Z5217,Z1369,Z1369⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3974,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z696,Z4799,Z696,Z696⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5455,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2506 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,Z4124,Z188,Z188⟩,⟨Z989,Z4937,Z989,Z989⟩,⟨Z1815,(R Z5673 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2921 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4314,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5091,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u40 Z2048 40),Z6198,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3319,(R Z7753 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z539,Z4556,Z539,Z539⟩,⟨Z1410,(R Z5251 u106 106),Z1410,Z1410⟩,⟨(R u124 Z2276 124),Z6594,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3999,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z774 u80 80),Z4821,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5512,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2531 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,Z4156,Z262,Z262⟩,⟨Z1029,Z4966,Z1029,Z1029⟩,⟨Z1853,(R Z5768 u106 106),Z1853,Z1853⟩,⟨Z2999,(R (R Z7486 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4352,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1292 93),Z5122,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R (R Z6309 u16 16) u80 80),Z2158,Z2158⟩,Z3373⟩,⟨⟨Z559,(R Z4654 u106 106),Z559,Z559⟩,⟨Z1440,Z5318,Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4031,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z920,(R Z4852 u106 106),Z920,Z920⟩,⟨(R (R Z1658 u80 80) u88 88),Z5545,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,Z4206,Z287,Z287⟩,⟨(R u93 Z1082 93),(R Z4995 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6014 u55 55),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z3085 124),(R Z7547 u54 54),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z466,Z4427,Z466,Z466⟩,⟨Z1343,(R Z5172 u106 106),Z1343,Z1343⟩,⟨Z2215,Z6374,Z2215,Z2215⟩,Z3452⟩,⟨⟨Z585,Z4746,Z585,Z585⟩,⟨Z1456,Z5368,Z1456,Z1456⟩,⟨(R u109 Z2359 109),(R Z6843 u54 54),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z591 u16 16),Z4755,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5383 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R Z6875 u54 54),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z150,Z4056,Z150,Z150⟩,⟨Z926,Z4862,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R (R (R Z7405 u16 16) u52 52) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z4212,Z292,Z292⟩,⟨(R u24 Z1098 24),(R Z5005 u106 106),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1949 u54 54),Z6034,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u124 Z3091 124),Z7585,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z477,(R Z4444 u106 106),Z477,Z477⟩,⟨Z1353,Z5198,Z1353,Z1353⟩,⟨Z2225,(R Z6398 u64 64),Z2225,Z2225⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4778,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5434,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2482 u104 104),Z7084,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z177,Z4087,Z177,Z177⟩,⟨Z968,(R Z4914 u106 106),Z968,Z968⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R u126 Z2769 126),(R (R (R Z7438 u16 16) u52 52) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z332,Z4258,Z332,Z332⟩,⟨(R Z1197 u88 88),Z5063,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6118,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7700 u54 54),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z512,Z4519,Z512,Z512⟩,⟨Z1383,Z5230,Z1383,Z1383⟩,⟨Z2249,Z6542,Z2249,Z2249⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z720 u80 80),Z4804,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5466 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2511 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,Z4134,Z193,Z193⟩,⟨(R u24 Z995 24),Z4946,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u40 Z1823 40),(R Z5710 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7468 u16 16) u52 52) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u40 Z357 40),Z4328,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5097,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u45 Z2084 45),Z6238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3326,(R Z7781 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z545,Z4572,Z545,Z545⟩,⟨Z1415,Z5262,Z1415,Z1415⟩,⟨(R u124 Z2287 124),Z6646,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4011,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4831 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5523,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z7307,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z269,Z4168,Z269,Z269⟩,⟨(R Z1037 u88 88),(R Z4972 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1864,Z5954,Z1864,Z1864⟩,⟨(R u124 Z3029 124),Z7498,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4383,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1310,Z5138,Z1310,Z1310⟩,⟨Z2189,(R (R Z6322 u16 16) u80 80),Z2189,Z2189⟩,Z3408⟩,⟨⟨Z564,Z4733,Z564,Z564⟩,⟨Z1445,Z5331,Z1445,Z1445⟩,⟨(R u109 Z2326 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z600,Z4759,Z600,Z600⟩,⟨(R u29 Z1475 29),Z5403,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),Z6903,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z161,Z4064,Z161,Z161⟩,⟨Z930,Z4871,Z930,Z930⟩,⟨Z1712,Z5589,Z1712,Z1712⟩,⟨(R u124 Z2662 124),(R (R Z7409 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z296,Z4219,Z296,Z296⟩,⟨(R Z1143 u88 88),(R Z5014 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u104 104),Z6050,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 Z3095 124),(R Z7601 u55 55),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z488,Z4470,Z488,Z488⟩,⟨Z1357,Z5209,Z1357,Z1357⟩,⟨Z2235,Z6422,Z2235,Z2235⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨(R u109 (R u93 Z660 93) 109),Z4786,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5443,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7089 u52 52),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z181,(R Z4096 u106 106),Z181,Z181⟩,⟨Z979,Z4923,Z979,Z979⟩,⟨(R Z1791 u39 39),Z5654,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2779,(R (R Z7444 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u103 Z336 103),Z4271,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1203 24),Z5068,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2029 103),(R Z6146 u52 52),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R Z7726 u54 54) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z522,Z4531,Z522,Z522⟩,⟨Z1395,Z5238,Z1395,Z1395⟩,⟨Z2257,Z6562,Z2257,Z2257⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z747 u16 16),Z4813,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),Z5475,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z7216,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4142,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1003,Z4954,Z1003,Z1003⟩,⟨(R u40 Z1831 40),Z5719,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7472 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u24 Z365 24),Z4336,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5106,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z2133 u106 106),Z6258,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3339,(R (R Z7826 u54 54) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z550,Z4599,Z550,Z550⟩,⟨Z1421,Z5271,Z1421,Z1421⟩,⟨(R u45 Z2299 45),(R Z6694 u55 55),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4015,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4839,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5532,Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R Z7349 u55 55),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z277,Z4194,Z277,Z277⟩,⟨(R Z1041 u88 88),Z4981,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1868,Z5974,Z1868,Z1868⟩,⟨Z3045,Z7524,Z3045,Z3045⟩⟩,⟨⟨(R u65 Z441 65),(R Z4394 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,Z5143,Z1323,Z1323⟩,⟨Z2197,(R (R Z6341 u16 16) u80 80),Z2197,Z2197⟩,Z3427⟩,⟨⟨Z569,Z4737,Z569,Z569⟩,⟨(R u124 Z1449 124),Z5347,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2331 45),(R Z6805 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z611,Z4768,Z611,Z611⟩,⟨(R u93 Z1486 93),Z5421,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R Z6954 u54 54),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z165,Z4071,Z165,Z165⟩,⟨Z934,Z4904,Z934,Z934⟩,⟨Z1736,(R Z5601 u106 106),Z1736,Z1736⟩,⟨(R u124 Z2674 124),(R (R Z7416 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z300,(R Z4228 u106 106),Z300,Z300⟩,⟨Z1148,Z5024,Z1148,Z1148⟩,⟨(R Z1976 u104 104),Z6074,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u124 Z3100 124),(R Z7617 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z499,(R Z4486 u106 106),Z499,Z499⟩,⟨Z1362,Z5213,Z1362,Z1362⟩,⟨Z2239,Z6442,Z2239,Z2239⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z693 u16 16),(R Z4792 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1527 93),Z5448,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z185,Z4104,Z185,Z185⟩,⟨Z985,Z4928,Z985,Z985⟩,⟨Z1800,Z5663,Z1800,Z1800⟩,⟨(R u103 Z2832 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z343,Z4294,Z343,Z343⟩,⟨(R u24 Z1207 24),Z5088,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u40 Z2045 40),Z6182,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u126 Z3306 126),(R Z7736 u54 54),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z534,Z4536,Z534,Z534⟩,⟨Z1407,Z5247,Z1407,Z1407⟩,⟨(R Z2267 u60 60),(R Z6578 u52 52),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3995,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z771 u80 80),Z4817,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),Z5494,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z255,Z4147,Z255,Z255⟩,⟨Z1023,(R Z4959 u106 106),Z1023,Z1023⟩,⟨Z1847,Z5738,Z1847,Z1847⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R (R Z7481 u16 16) u54 54) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z380,Z4348,Z380,Z380⟩,⟨(R u93 Z1281 93),Z5116,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,(R (R Z6294 u16 16) u80 80),Z2152,Z2152⟩,Z3355⟩,⟨⟨Z556,Z4604,Z556,Z556⟩,⟨Z1430,(R Z5292 u106 106),Z1430,Z1430⟩,⟨(R u109 Z2314 109),Z6751,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z906,Z4844,Z906,Z906⟩,⟨(R Z1655 u80 80),Z5537,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2590 49),(R Z7378 u54 54),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,Z4202,Z284,Z284⟩,⟨(R u93 Z1070 93),Z4986,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5994,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z3082 124),(R Z7533 u52 52),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨Z1330,(R Z5158 u106 106),Z1330,Z1330⟩,⟨Z2210,Z6358,Z2210,Z2210⟩,Z3434⟩,⟨⟨Z579,Z4742,Z579,Z579⟩,⟨Z1453,Z5363,Z1453,Z1453⟩,⟨(R u45 Z2338 45),(R Z6834 u54 54),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z615,Z4773,Z615,Z615⟩,⟨(R u93 Z1491 93),Z5426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,(R (R Z7068 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z173,Z4078,Z173,Z173⟩,⟨Z959,Z4909,Z959,Z959⟩,⟨(R Z1760 u106 106),(R Z5610 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2714 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z328,Z4236,Z328,Z328⟩,⟨Z1190,Z5058,Z1190,Z1190⟩,⟨(R u103 Z2021 103),Z6094,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3104 124),Z7690,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z508 u106 106),Z4496,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1370,Z5222,Z1370,Z1370⟩,⟨Z2243,Z6506,Z2243,Z2243⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3975,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z714,Z4800,Z714,Z714⟩,⟨(R u93 Z1531 93),(R Z5457 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z4126,Z189,Z189⟩,⟨(R u24 Z990 24),Z4938,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨(R u113 Z2927 113),(R (R (R Z7455 u16 16) u52 52) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z347,Z4318,Z347,Z347⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5092,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6206,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3320,(R Z7760 u54 54),Z3320,Z3320⟩⟩,⟨⟨Z541,(R Z4563 u106 106),Z541,Z541⟩,⟨Z1411,Z5253,Z1411,Z1411⟩,⟨Z2277,(R Z6597 u64 64),Z2277,Z2277⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z776,Z4826,Z776,Z776⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5514 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2532 49),(R (R (R Z7301 u16 16) u52 52) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z264,(R Z4162 u106 106),Z264,Z264⟩,⟨Z1030,Z4967,Z1030,Z1030⟩,⟨Z1854,Z5774,Z1854,Z1854⟩,⟨(R u63 Z3011 63),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4370,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1293 93),Z5127,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R (R Z6310 u16 16) u80 80),Z2159,Z2159⟩,Z3375⟩,⟨⟨Z560,(R Z4655 u106 106),Z560,Z560⟩,⟨Z1441,(R Z5320 u106 106),Z1441,Z1441⟩,⟨(R u109 Z2319 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z921,Z4853,Z921,Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,Z4207,Z288,Z288⟩,⟨(R u93 Z1083 93),Z4996,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z6018,Z1924,Z1924⟩,⟨(R u124 Z3086 124),(R Z7551 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z471,Z4434,Z471,Z471⟩,⟨Z1347,(R Z5173 u106 106),Z1347,Z1347⟩,⟨Z2217,(R Z6378 u52 52),Z2217,Z2217⟩,Z3454⟩,⟨⟨(R Z586 u16 16),Z4751,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1457 124),Z5373,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6847 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28535 ok28535)
