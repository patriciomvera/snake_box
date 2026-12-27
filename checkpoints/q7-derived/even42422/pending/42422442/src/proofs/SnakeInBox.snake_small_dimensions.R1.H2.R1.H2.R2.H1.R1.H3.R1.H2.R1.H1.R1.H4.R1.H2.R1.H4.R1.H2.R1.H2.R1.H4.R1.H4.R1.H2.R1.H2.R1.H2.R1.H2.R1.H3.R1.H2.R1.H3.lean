import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s15311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 698136016963354636) (lf 57349) (lf 57349)) (lf 130304007577771) (lf 123709622509769) (lf 15033565200)) (node (node (lf 7453250302387237781643) (lf 135251742539790) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 101717107957927) (lf 1990885) (lf 86871887822876)) (node (node (lf 46732801155093) (lf 16510714064) (lf 46732801155093) (lf 46732801155093)) (lf 12819292335) (lf 140204310192311) (lf 1135023664933797918)) (node (lf 1269899) (lf 16040730827) (lf 3211591) (lf 139650863104052))) (node (node (node (lf 2483101701) (lf 96768164585510) (lf 2483101701) (lf 2483101701)) (lf 1360121175480811534) (lf 1810643) (lf 1135024763505917968)) (node (node (lf 112710479093893) (lf 891795194289324054) (lf 112710479093893) (lf 112710479093893)) (lf 101717107974297) (lf 16577847527) (lf 900818891990007836)) (node (lf 7822230220957885309060) (lf 1630403) (lf 1148555360443678942) (lf 14362935382)) (node (lf 86440483642843358226989070) (lf 14027432081) (lf 10939924496) (lf 138551888363574))) (node (node (node (lf 1006706695) (lf 15973843099) (lf 1006706695) (lf 1006706695)) (lf 97318457409680) (lf 6241755165) (lf 12886147096)) (node (node (lf 96217938911371) (lf 16510222368) (lf 96217938911371) (lf 96217938911371)) (lf 1548443) (lf 130307497500845) (lf 1135023664799580188)) (node (lf 118208171532423) (lf 118210990497927) (lf 3490073) (lf 963875884916981804)) (node (lf 1351843) (lf 134704738771155) (lf 109964250300446) (lf 139651668508748))) (node (node (node (lf 1188963496369373188) (lf 134154915217416) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 101716973740197) (lf 15101321375) (lf 963875883574804504)) (node (node (lf 114908697043081) (lf 16510730272) (lf 114908697043081) (lf 114908697043081)) (lf 12953559197) (lf 16577880243) (lf 1008906382692761630)) (node (lf 84122774184073) (lf 1663051) (lf 3391789) (lf 963875885051199534)) (node (lf 819750800901554310) (lf 135804250415315) (lf 16913072323) (lf 16913268936)))) (node (node (node (node (lf 1335429) (lf 85221680873486) (lf 1335429) (lf 1335429)) (lf 130304007577765) (lf 123709622395033) (lf 1008905282241593360)) (node (node (lf 42334217707533) (lf 96766955618324) (lf 42334217707533) (lf 42334217707533)) (lf 135802505339063) (lf 1892547) (lf 7526983236581629083676)) (node (node (lf 117108525670547) (lf 16510779628) (lf 117108525670547) (lf 117108525670547)) (lf 17114325167) (lf 1144050111280234678) (lf 139653010407454)) (node (lf 85837127537679366701088780) (lf 16040845521) (lf 3424597) (lf 139651399974964))) (node (node (node (lf 9463472261) (lf 13960085659) (lf 9463472261) (lf 9463472261)) (lf 105015240155303) (lf 1827027) (lf 139654889340944)) (node (node (lf 7526974222789667537028) (lf 135251742605334) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 105565532897460) (lf 16577781927) (lf 954868684588482588)) (node (lf 47832447000599) (lf 1459208065340948484) (lf 3449251) (lf 15034056780)) (node (lf 86441664369572064459407374) (lf 123709085556937) (lf 109962102767640) (lf 138553498976310))) (node (node (node (lf 4765048839) (lf 16510713979) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 15101304989) (lf 900814493674995736)) (node (node (lf 11745353871) (lf 15839199264) (lf 11745353871) (lf 11745353871)) (lf 1564827) (lf 1067481769849749676) (lf 13423067166)) (node (lf 7895918115861830975622) (lf 119310502125765) (lf 3473693) (lf 138551888281644)) (node (lf 1351717) (lf 121510599237781) (lf 1638563) (lf 123159665180758))) (node (node (node (lf 110510650499207) (lf 96766418747404) (lf 110510650499207) (lf 110510650499207)) (lf 103916265447589) (lf 2089183) (lf 123158725328920)) (node (node (lf 936845489248256140) (lf 135255769268262) (lf 936845489248256140) (lf 936845489248256140)) (lf 16980091061) (lf 139104664461525) (lf 954868684722700318)) (node (lf 119309428007061) (lf 1679437) (lf 3375413) (lf 139651399925806)) (node (lf 1400875) (lf 135804250415303) (lf 83572547584016) (lf 1144030867275546700)))) (node (node (node (node (lf 1597575) (lf 134150821675028) (lf 1597575) (lf 1597575)) (lf 130304812884133) (lf 1008925627771322520) (lf 963875883037933584)) (node (node (lf 95118293049483) (lf 134150350962708) (lf 95118293049483) (lf 95118293049483)) (lf 100617327796375) (lf 1990819) (lf 15033663516)) (node (lf 99516071190661) (lf 869299194305118384) (lf 2089211) (lf 15033810990)) (node (lf 103914386137229) (lf 1071978771065159878) (lf 3318163) (lf 138553498959924))) (node (node (node (lf 10000375941) (lf 15973351579) (lf 10000375941) (lf 10000375941)) (lf 8781505959783715651750) (lf 1728715) (lf 7895909108658213191704)) (node (node (lf 7527046286980976582788) (lf 135253890088982) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 105565532881048) (lf 15906726059) (lf 139650862907420)) (node (lf 100615985504407) (lf 8412634141899923931268) (lf 3211529) (lf 16913186902)) (node (lf 999903581552459918) (lf 1728595) (lf 109962102800412) (lf 117661167517782))) (node (node (node (lf 13355786375) (lf 1062931984558505992) (lf 13355786375) (lf 13355786375)) (lf 16308936883) (lf 16980353229) (lf 1008901984243531800)) (node (node (lf 18143082831885) (lf 135253218344992) (lf 18143082831885) (lf 18143082831885)) (lf 1400987) (lf 16040943791) (lf 900814494077648926)) (node (lf 7896026205551422750854) (lf 119311039013061) (lf 3440927) (lf 1008922876306948140)) (node (lf 810742502000967812) (lf 121510330671253) (lf 1835203) (lf 17047486656))) (node (node (node (lf 900799099506311300) (lf 129754721255436) (lf 900799099506311300) (lf 900799099506311300)) (lf 6936804533563976614036) (lf 123709890961617) (lf 1135019266484568088)) (node (node (lf 12013707411) (lf 15973613744) (lf 12013707411) (lf 12013707411)) (lf 1564735) (lf 1135041812513980596) (lf 139650862923806)) (node (lf 972878684850667668) (lf 114912724082829) (lf 3522869) (lf 1144031964773924910)) (node (lf 11745452171) (lf 9076798002144061571270) (lf 1134990678644949008) (lf 139653010849876)))) (node (node (node (node (lf 7158066364012550996100) (lf 11812429856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8707709976289488486540) (lf 778315) (lf 123158725263376)) (node (node (lf 95118293082253) (lf 134154378444820) (lf 95118293082253) (lf 95118293082253)) (lf 9076653869361651925158) (lf 15906676901) (lf 1008900885000323100)) (node (lf 7822122132367603810436) (lf 106115490054320) (lf 1139548161054703804) (lf 1638592)) (node (lf 990895282651873420) (lf 1071978771065127054) (lf 3187075) (lf 963875885588070454))) (node (node (node (lf 13221666949) (lf 129755526684740) (lf 13221666949) (lf 13221666949)) (lf 97318524526737) (lf 9224371956932425629850) (lf 900806797093486616)) (node (node (lf 87420906365063) (lf 114360349671456) (lf 87420906365063) (lf 87420906365063)) (lf 94905178124558540946620442) (lf 139104127639725) (lf 139651399778332)) (node (lf 100615985488019) (lf 14430052551) (lf 3457297) (lf 1008901985585709100)) (node (lf 18144022437905) (lf 14430134419) (lf 138551552606236) (lf 954875284074168396))) (node (node (node (lf 13355901063) (lf 101166882029576) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 6376054815) (lf 1135006072344838168)) (node (node (lf 1224996691971784712) (lf 15973679136) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 4094074909) (lf 1144045712696983726) (lf 900818892124225566)) (node (lf 18143619768329) (lf 7969930299079227113608) (lf 3195173) (lf 1144013273075974190)) (node (lf 1368103) (lf 9003002017000365523092) (lf 123156980588590) (lf 138552693817428))) (node (node (node (lf 11476770955) (lf 675618011578810382) (lf 11476770955) (lf 11476770955)) (lf 1499191) (lf 123709958062288) (lf 1008923974476415000)) (node (node (lf 7748434236364146507923) (lf 16510714040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953575607) (lf 140204310421719) (lf 138551888166942)) (node (lf 253979) (lf 130305886822541) (lf 3547567) (lf 1008906384169156660)) (node (lf 1351112876580225060) (lf 9076798002144061472918) (lf 900806796556615696) (lf 85221278220296))))) (node (node (node (node (node (lf 1106053) (lf 85221546655756) (lf 1106053) (lf 1106053)) (lf 130303739125925) (lf 123709622509721) (lf 16912613392)) (node (node (lf 1155085) (lf 135255769071630) (lf 1155085) (lf 1155085)) (lf 101717107957911) (lf 1876163) (lf 6346391615862070296604)) (node (node (lf 46732801187861) (lf 16510730448) (lf 46732801187861) (lf 46732801187861)) (lf 12819292319) (lf 135805189939383) (lf 1144030864188538910)) (node (lf 1286173) (lf 14027415695) (lf 3391821) (lf 954873084245606452))) (node (node (node (lf 4630585349) (lf 12349472923) (lf 4630585349) (lf 4630585349)) (lf 97318524510375) (lf 1810635) (lf 1144031962760658960)) (node (node (lf 112711552835717) (lf 114359275880470) (lf 112711552835717) (lf 112711552835717)) (lf 106115288719513) (lf 16040911047) (lf 1135006072613273628)) (node (lf 1237015) (lf 1663171) (lf 1148555360443547838) (lf 1835208)) (node (lf 86441664234464075638292494) (lf 15101206729) (lf 109964250185744) (lf 139651399991350))) (node (node (node (lf 1543577607) (lf 16376496283) (lf 1543577607) (lf 1543577607)) (lf 864788446912544912) (lf 15101305045) (lf 13423018008)) (node (node (lf 10671480971) (lf 108863999754272) (lf 10671480971) (lf 10671480971)) (lf 2056381) (lf 139104127393965) (lf 139653010391068)) (node (lf 118209782210711) (lf 15503909063) (lf 3375389) (lf 123158188621868)) (node (lf 1368227) (lf 119311307530389) (lf 123156242350110) (lf 123159530963028))) (node (node (node (lf 1188963496839159814) (lf 135255769022472) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 101716973740181) (lf 1827031) (lf 123158188458008)) (node (node (lf 114910844559501) (lf 16510779424) (lf 114910844559501) (lf 114910844559501)) (lf 16980123837) (lf 9224480056519836713138) (lf 1135007172259135518)) (node (lf 101715094462613) (lf 1679563) (lf 3457325) (lf 123158188638254)) (node (lf 1035927981531652258) (lf 119311441748119) (lf 17047290051) (lf 17047486664)))) (node (node (node (node (lf 1597573) (lf 96767426281486) (lf 1597573) (lf 1597573)) (lf 103915728511117) (lf 1008925627905638600) (lf 1135006071807967248)) (node (node (lf 42334217805837) (lf 114359141662740) (lf 42334217805837) (lf 42334217805837)) (lf 101717107859607) (lf 1990891) (lf 7895918118056491204636)) (node (lf 86321931657349) (lf 17114325151) (lf 1112522164304265398) (lf 139654889455646)) (node (lf 85837127663781805736280084) (lf 16040730767) (lf 3539285) (lf 1008922876843819060))) (node (node (node (lf 10000343173) (lf 16846028976) (lf 10000343173) (lf 10000343173)) (lf 131403519221927) (lf 1827019) (lf 5829873772398985314328)) (node (node (lf 7527046280383705464964) (lf 114361558548502) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 864792845495992472) (lf 15503777959) (lf 963875883843239964)) (node (lf 47832447049751) (lf 1459212463387459588) (lf 3482023) (lf 16913104972)) (node (lf 855771350710796430) (lf 114912724066449) (lf 109964250251288) (lf 139653010604086))) (node (node (node (lf 9597689991) (lf 16846340332) (lf 9597689991) (lf 9597689991)) (lf 3691421747) (lf 14832804045) (lf 1008900884731887640)) (node (node (lf 6420178585566483398790) (lf 16376070176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 2056383) (lf 1135037413930401964) (lf 117658348077086)) (node (lf 7896026205551489900690) (lf 119311039013063) (lf 3522845) (lf 139651399909420)) (node (lf 1315075282931302404) (lf 134704738771141) (lf 1638595) (lf 138552827969622))) (node (node (node (lf 110511187370119) (lf 114358604791820) (lf 110511187370119) (lf 110511187370119)) (lf 101716973625493) (lf 1826975) (lf 138551888117784)) (node (node (lf 936845489248256136) (lf 14497022128) (lf 936845489248256136) (lf 936845489248256136)) (lf 12684992669) (lf 139104664461493) (lf 963875883977457694)) (node (lf 119309428007049) (lf 1495245658989871116) (lf 3424565) (lf 1008922876441165870)) (node (lf 3154485291) (lf 119311441649815) (lf 6346364587667236257808) (lf 1144031966787190860)))) (node (node (node (node (lf 1204363) (lf 138005085061140) (lf 1204363) (lf 1204363)) (lf 130303739076749) (lf 761939) (lf 123158188392464)) (node (node (lf 112710479093899) (lf 101166882127892) (lf 112710479093899) (lf 112710479093899)) (lf 135801968418967) (lf 8929278100447367282850) (lf 16912711708)) (node (lf 99516339626117) (lf 106115624304824) (lf 2056435) (lf 16912859182)) (node (lf 846763051944411276) (lf 999913480043151502) (lf 3514795) (lf 139654889635892))) (node (node (node (lf 11074117765) (lf 16376004763) (lf 11074117765) (lf 11074117765)) (lf 8781505959783715651726) (lf 1728667) (lf 1008892088638734360)) (node (node (lf 1171471) (lf 135254426959894) (lf 1171471) (lf 1171471)) (lf 516157) (lf 16040943787) (lf 954873082634993692)) (node (lf 118208171548823) (lf 8412670170696942895236) (lf 3293449) (lf 2064608)) (node (lf 8191210140077751713934) (lf 5839167571) (lf 109964250284060) (lf 15034024128))) (node (node (node (lf 10134610055) (lf 1098960781577469960) (lf 10134610055) (lf 10134610055)) (lf 12282388627) (lf 14832738461) (lf 1135002773809905688)) (node (node (lf 18143082831881) (lf 15839395872) (lf 18143082831881) (lf 18143082831881)) (lf 9224227824150015983770) (lf 17114718439) (lf 7527046288075924013086)) (node (lf 1253401) (lf 119310502109321) (lf 3473695) (lf 1008923975818592300)) (node (lf 1026915284114751620) (lf 134704470204565) (lf 2064547) (lf 17047716032))) (node (node (node (lf 900803498022609030) (lf 129756331868172) (lf 900803498022609030) (lf 900803498022609030)) (lf 9002857885867424759972) (lf 1013431976714764496) (lf 1144026465739309080)) (node (node (lf 14161191059) (lf 16510714032) (lf 14161191059) (lf 14161191059)) (lf 4228309039) (lf 1135041812513849524) (lf 918844285750181918)) (node (lf 972878684850667656) (lf 130306155323589) (lf 3359031) (lf 138553498910766)) (node (lf 8633859947400709554314) (lf 8191327264458147414166) (lf 1143997877899690000) (lf 139654889898068)))) (node (node (node (node (lf 1089541) (lf 15838961696) (lf 1089541) (lf 1089541)) (lf 25841409253391) (lf 1007711) (lf 138551888052240)) (node (node (lf 112710479126669) (lf 134154915315732) (lf 112710479126669) (lf 112710479126669)) (lf 9076653869361651925142) (lf 16443547845) (lf 1135001674566696988)) (node (lf 7822230220957885309074) (lf 565315) (lf 1139548161054572732) (lf 1835200)) (node (lf 8117414155484147122316) (lf 1071978770662473870) (lf 3219847) (lf 123158188703798))) (node (node (node (lf 13221798021) (lf 129755660902470) (lf 13221798021) (lf 13221798021)) (lf 106114751783057) (lf 1810525) (lf 1008893188150378520)) (node (node (lf 9731956871) (lf 12349472800) (lf 9731956871) (lf 9731956871)) (lf 1564861) (lf 130307900154029) (lf 7822338307344378200092)) (node (lf 118208171532435) (lf 15503794375) (lf 3375385) (lf 1008905284120641580)) (node (lf 18143888220177) (lf 8929188018558074372242) (lf 10940039198) (lf 963882483328925772))) (node (node (node (lf 13356032135) (lf 135251742490632) (lf 13356032135) (lf 13356032135)) (lf 29140480991253) (lf 15101321431) (lf 1008906382290108440)) (node (node (lf 79724190736521) (lf 16376332320) (lf 79724190736521) (lf 79724190736521)) (lf 4094009373) (lf 16577896691) (lf 1008905283181117470)) (node (lf 18143619751945) (lf 936859236700815496) (lf 3309861) (lf 1008906383766503470)) (node (lf 1324083581831888902) (lf 1761367) (lf 123158389964846) (lf 139652205445204))) (node (node (node (lf 13624254603) (lf 747675606019473422) (lf 13624254603) (lf 13624254603)) (lf 30239992635415) (lf 123709823844560) (lf 1135024764042788888)) (node (node (lf 1220629) (lf 135255769514052) (lf 1220629) (lf 1220629)) (lf 12953575599) (lf 140204310421687) (lf 139651399794718)) (node (lf 1286299) (lf 8117504253868195217548) (lf 3178821) (lf 1144014372990271540)) (node (lf 1351112876580225036) (lf 9076798001593970114710) (lf 12886081552) (lf 96767426232328))))) (node (node (node (node (node (lf 1138821) (lf 96767426265100) (lf 1138821) (lf 1138821)) (lf 130303739125901) (lf 123709622493385) (lf 17046831120)) (node (node (lf 24740957921293) (lf 1062931985363812372) (lf 24740957921293) (lf 24740957921293)) (lf 135802102669491) (lf 1925351) (lf 6641539521041959993372)) (node (node (lf 86321931657363) (lf 16510714072) (lf 86321931657363) (lf 86321931657363)) (lf 17114325175) (lf 1144050111280365782) (lf 1008923974879068190)) (node (lf 18143888187405) (lf 16040730823) (lf 3457357) (lf 963880283500363828))) (node (node (node (lf 4630618117) (lf 107763951951940) (lf 4630618117) (lf 4630618117)) (lf 97318524510351) (lf 2056413) (lf 138553498664976)) (node (node (lf 112711552966797) (lf 129752438669334) (lf 112711552966797) (lf 112711552966797)) (lf 106115288703129) (lf 16040911015) (lf 7896026204447548293148)) (node (lf 30238650343447) (lf 1728707) (lf 1148555359906676926) (lf 2064584)) (node (lf 86441664369572614550798358) (lf 14027399313) (lf 10939990040) (lf 1008918478931460150))) (node (node (node (lf 2617319431) (lf 16510713883) (lf 2617319431) (lf 2617319431)) (lf 105564995960976) (lf 15101305037) (lf 15033630744)) (node (node (lf 96217938911367) (lf 13960151072) (lf 96217938911367) (lf 96217938911367)) (lf 1564851) (lf 1135037413930598604) (lf 139654889439260)) (node (lf 118209782145159) (lf 14430036103) (lf 3391773) (lf 138551351410732)) (node (lf 1400995) (lf 117112149942421) (lf 123158389833758) (lf 138552693751892))) (node (node (node (lf 1188963496839159812) (lf 666609712812425228) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 134702591025331) (lf 17114587351) (lf 138551351246872)) (node (node (lf 114910844559497) (lf 135251742720036) (lf 114910844559497) (lf 114910844559497)) (lf 12685058221) (lf 139104664576213) (lf 1144014371513876510)) (node (lf 119307280507029) (lf 1925323) (lf 3359023) (lf 138551351427118)) (node (lf 1035923583015338118) (lf 122610110881991) (lf 17047716035) (lf 17047716040)))) (node (node (node (node (lf 1138823) (lf 129752775114766) (lf 1138823) (lf 1138823)) (lf 130304007577741) (lf 1008925627905638552) (lf 109964048859152)) (node (node (lf 86321394720907) (lf 118757188173844) (lf 86321394720907) (lf 86321394720907)) (lf 135802102669479) (lf 1925315) (lf 1008893188418813980)) (node (lf 99516339658901) (lf 106115691389105) (lf 1144050110474928310) (lf 15033794604)) (node (lf 85837127663781805736280076) (lf 16040681615) (lf 3359063) (lf 1135023666410192948))) (node (node (node (lf 11074084997) (lf 14496956571) (lf 11074084997) (lf 11074084997)) (lf 131403519221903) (lf 2056415) (lf 6346382606463792283672)) (node (node (lf 7527046286980976582794) (lf 118759605059606) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 101717040857240) (lf 16040960235) (lf 123158188490780)) (node (lf 87421443301523) (lf 112713432342661) (lf 3547567) (lf 15034122324)) (node (lf 999886538786652302) (lf 123709085556881) (lf 10940022812) (lf 139654889652278))) (node (node (node (lf 10134560903) (lf 1062930885046861832) (lf 10134560903) (lf 10134560903)) (lf 12282405043) (lf 16980353237) (lf 1135001674298261528)) (node (node (lf 1187857) (lf 16510287904) (lf 1187857) (lf 1187857)) (lf 1466539) (lf 1135037413527748780) (lf 15033679902)) (node (lf 7896026202252887867526) (lf 114912455614601) (lf 3359007) (lf 7822338316140471222316)) (node (lf 1315079680977813508) (lf 119311307415701) (lf 13691543628) (lf 139652339597398))) (node (node (node (lf 110511187435657) (lf 130851279208460) (lf 110511187435657) (lf 110511187435657)) (lf 134702591025317) (lf 17114587295) (lf 139651399745560)) (node (node (lf 936845489248239752) (lf 135253219213382) (lf 936845489248239752) (lf 936845489248239752)) (lf 16980091053) (lf 139104664330421) (lf 123158188507166)) (node (lf 828746454143238280) (lf 12249052438445024641036) (lf 3473717) (lf 1135023666007539758)) (node (lf 11745468587) (lf 135804250415255) (lf 900803498021683216) (lf 139653010784332)))) (node (node (node (node (lf 1597579) (lf 85222217744406) (lf 1597579) (lf 1597579)) (lf 6936768500368374268044) (lf 1007709) (lf 138551351181328)) (node (node (lf 86321394720901) (lf 118759605043220) (lf 86321394720901) (lf 86321394720901)) (lf 135801968320663) (lf 16443613413) (lf 864785696924467228)) (node (lf 117108525670533) (lf 106115624304816) (lf 2056427) (lf 15033860148)) (node (lf 990878240020267148) (lf 1071971074081079438) (lf 3482023) (lf 109964049170486))) (node (node (node (lf 13221601413) (lf 16510222491) (lf 13221601413) (lf 13221601413)) (lf 8781505959233624260750) (lf 2056395) (lf 1134992878205108248)) (node (node (lf 25840603766799) (lf 135250936365088) (lf 25840603766799) (lf 25840603766799)) (lf 499763) (lf 9224444023324234301610) (lf 123158725361692)) (node (lf 100615582834823) (lf 8412670172895966150788) (lf 3375377) (lf 2080992)) (node (lf 18144022470681) (lf 14430150867) (lf 123156242333724) (lf 16913072320))) (node (node (node (lf 13355835527) (lf 129751499145224) (lf 13355835527) (lf 13355835527)) (lf 16308953267) (lf 16980353181) (lf 1144009973064646680)) (node (node (lf 18143082815497) (lf 16510484512) (lf 18143082815497) (lf 18143082815497)) (lf 1548349) (lf 16040911023) (lf 1008900885134540830)) (node (lf 18143619768341) (lf 119311039013001) (lf 3490079) (lf 139653010522156)) (node (lf 1026919682161262724) (lf 8117540287063797563540) (lf 123156846370860) (lf 138552156946508))) (node (node (node (lf 900803498022609028) (lf 135253890007052) (lf 900803498022609028) (lf 900803498022609028)) (lf 9002857885867424759956) (lf 123709958095064) (lf 1008922874964770840)) (node (node (lf 12013723795) (lf 15839396024) (lf 12013723795) (lf 12013723795)) (lf 4228309023) (lf 1103514964915290292) (lf 954873082769211422)) (node (lf 972878684850651272) (lf 114912724033677) (lf 3359035) (lf 139653010538542)) (node (lf 1417261) (lf 9076798002144061571222) (lf 900805697044971536) (lf 139653010866262)))) (node (node (node (node (lf 872488965) (lf 96768030367780) (lf 872488965) (lf 872488965)) (lf 34637770711055) (lf 680011) (lf 139651399680016)) (node (node (lf 112711552868493) (lf 135255769120788) (lf 112711552868493) (lf 112711552868493)) (lf 9076653868811560468630) (lf 16443547813) (lf 1144008873821437980)) (node (lf 7822230218758660702340) (lf 581699) (lf 1139548160517701820) (lf 2064576)) (node (lf 1302559) (lf 14027432137) (lf 3416479) (lf 138551351492662))) (node (node (node (lf 7231862348606289805445) (lf 15839395995) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751766673) (lf 6241820749) (lf 1134993977716752408)) (node (node (lf 10671497359) (lf 13960085536) (lf 10671497359) (lf 10671497359)) (lf 1548467) (lf 139104127590605) (lf 1008918477186629660)) (node (lf 118209782145171) (lf 13490512007) (lf 3408153) (lf 1008906383632285740)) (node (lf 303139) (lf 1744981) (lf 107215269904414) (lf 123158994092108))) (node (node (node (lf 1122313) (lf 118759604944904) (lf 1122313) (lf 1122313)) (lf 11363464594523139899412) (lf 1843423) (lf 109964048924696)) (node (node (lf 97316511015053) (lf 16510550048) (lf 97316511015053) (lf 97316511015053)) (lf 12953559221) (lf 16443662547) (lf 1135006072747491358)) (node (lf 1261025489527685140) (lf 972891882211819656) (lf 3162407) (lf 109964049104942)) (node (lf 1324087979878400006) (lf 1540282755446358038) (lf 13423370432) (lf 138552828035158))) (node (node (node (lf 11476787339) (lf 96766552965134) (lf 11476787339) (lf 11476787339)) (lf 11437260579116744491030) (lf 1892581) (lf 139653010358296)) (node (node (lf 29139004497941) (lf 135255769530438) (lf 29139004497941) (lf 29139004497941)) (lf 12953575583) (lf 140204310323415) (lf 1008918477320847390)) (node (lf 1302683) (lf 8707854109071898132620) (lf 3195205) (lf 123158188687412)) (node (lf 97318390292645) (lf 123709622509781) (lf 13422952464) (lf 118757658787848))))) (node (node (node (node (node (lf 1204357) (lf 129752775098380) (lf 1204357) (lf 1204357)) (lf 97318390243469) (lf 123709622493337) (lf 900814493138124816)) (node (node (lf 42333143965709) (lf 1098960782382776340) (lf 42333143965709) (lf 42333143965709)) (lf 105015777091751) (lf 1990887) (lf 864778000342958108)) (node (node (lf 99516339626131) (lf 16510730476) (lf 99516339626131) (lf 99516339626131)) (lf 12819226783) (lf 1144050111280365750) (lf 138553498779678)) (node (lf 85835946946058649289785356) (lf 14027382927) (lf 3391829) (lf 138551888347188))) (node (node (node (lf 4630814725) (lf 108863463579718) (lf 4630814725) (lf 4630814725)) (lf 131403519221931) (lf 1810587) (lf 139653010292752)) (node (node (lf 6346382602072256233604) (lf 134150485180438) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 864792845495992472) (lf 16577781959) (lf 109964048957468)) (node (lf 47830836387863) (lf 1613893) (lf 3187075) (lf 2080968)) (node (lf 86441664369572614550798350) (lf 15101206673) (lf 107215269855256) (lf 1008923976489680950))) (node (node (node (lf 4764803079) (lf 16510714011) (lf 4764803079) (lf 4764803079)) (lf 105564995944592) (lf 16980386013) (lf 16912678936)) (node (node (lf 10671480967) (lf 14497021984) (lf 10671480967) (lf 10671480967)) (lf 1564843) (lf 1135037413930598572) (lf 98966650126366)) (node (lf 6715326495144419672198) (lf 8486466154191170060422) (lf 3440925) (lf 139650863038508)) (node (lf 1466531) (lf 134705007239381) (lf 11544059948) (lf 139652205379668))) (node (node (node (lf 84122371432583) (lf 936830095748923404) (lf 84122371432583) (lf 84122371432583)) (lf 134702322573461) (lf 14967038111) (lf 954873082366558232)) (node (node (lf 7674638247921714299016) (lf 135255769251876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685058205) (lf 139104664576181) (lf 109964048973854)) (node (lf 119309428007063) (lf 1663115) (lf 3506479) (lf 138551888298030)) (node (lf 1035927981061849222) (lf 122610110881943) (lf 5756068777307456864272) (lf 1008922878454431820)))) (node (node (node (node (lf 1204359) (lf 96767426330644) (lf 1204359) (lf 1204359)) (lf 103915460010125) (lf 977398781112287384) (lf 954868683783176208)) (node (node (lf 112709673787531) (lf 129752304451604) (lf 112709673787531) (lf 112709673787531)) (lf 135802102669463) (lf 1990851) (lf 1134993977985187868)) (node (lf 117108525703317) (lf 869299194305118384) (lf 2072827) (lf 16912842796)) (node (lf 85837127663780156267462668) (lf 16040648847) (lf 3424599) (lf 1144030865664933940))) (node (node (node (lf 13221568645) (lf 15839133851) (lf 13221568645) (lf 13221568645)) (lf 7010555477762724118670) (lf 1826971) (lf 900805697581842456)) (node (node (lf 7527046286980775231620) (lf 134154378461206) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 105565532897432) (lf 15906726091) (lf 138551351279644)) (node (lf 87421443301511) (lf 8412670172896167502018) (lf 3178761) (lf 15034138710)) (node (lf 999903581552459926) (lf 123709085524113) (lf 107215269888028) (lf 112163609378892))) (node (node (node (lf 11208302727) (lf 1098959682065825800) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 14832803997) (lf 1144008873553002520)) (node (node (lf 9346855575561) (lf 135253084110880) (lf 9346855575561) (lf 9346855575561)) (lf 1466523) (lf 17114718443) (lf 16912728094)) (node (lf 7896026205551489900678) (lf 119310502125705) (lf 3408159) (lf 1008918478260371500)) (node (lf 99517413499013) (lf 134704738771093) (lf 1835171) (lf 16913268928))) (node (node (node (lf 684626317392527492) (lf 134149814091788) (lf 684626317392527492) (lf 684626317392527492)) (lf 134702591025301) (lf 123710025179345) (lf 1008918476918194200)) (node (node (lf 10134659219) (lf 15839396016) (lf 10134659219) (lf 10134659219)) (lf 16980091037) (lf 1135041812513980628) (lf 138551351296030)) (node (lf 972861642219094152) (lf 114912724082885) (lf 3506485) (lf 1144030865262280750)) (node (lf 11611234443) (lf 135804116164759) (lf 1008889889078575120) (lf 138553499222100)))) (node (node (node (node (lf 1597587) (lf 96767426347030) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 778323) (lf 139650862809104)) (node (node (lf 112709673787525) (lf 129756331933716) (lf 112709673787525) (lf 112709673787525)) (lf 7010591510958326464662) (lf 15906676933) (lf 900814493943431196)) (node (lf 117110136348821) (lf 106115624272048) (lf 1139548161054703836) (lf 15033876534)) (node (lf 990895282651873428) (lf 1071978771065159822) (lf 3449251) (lf 954868686333313078))) (node (node (node (lf 11074183301) (lf 15839199387) (lf 11074183301) (lf 11074183301)) (lf 106114751783085) (lf 1663131) (lf 1144000077459849240)) (node (node (lf 87420906365067) (lf 891803990382395424) (lf 87420906365067) (lf 87420906365067)) (lf 417835) (lf 139104127639757) (lf 138551888150556)) (node (lf 118209782161559) (lf 179225160597510) (lf 3408145) (lf 2081020)) (node (lf 18144022470673) (lf 16309215443) (lf 123158389817372) (lf 17047290048))) (node (node (node (lf 11208417415) (lf 135249057284104) (lf 11208417415) (lf 11208417415)) (lf 8929043885775664726162) (lf 1826911) (lf 900818891721572376)) (node (node (lf 1224996691971784716) (lf 15839461408) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 4094074925) (lf 17114718383) (lf 1008901984646184990)) (node (lf 13745439023113) (lf 972891882211819716) (lf 3178789) (lf 1008905284254859310)) (node (lf 8412526040113556504708) (lf 9003002018649834406036) (lf 123158389948460) (lf 139651668574284))) (node (node (node (lf 9597722763) (lf 135255769055244) (lf 9597722763) (lf 9597722763)) (lf 9002857884217955877012) (lf 123709958095056) (lf 1135023664531144728)) (node (node (lf 14161207443) (lf 16510550200) (lf 14161207443) (lf 14161207443)) (lf 4228243487) (lf 1135041811574325428) (lf 123158725378078)) (node (lf 237595) (lf 130306155323533) (lf 3391803) (lf 139654889586734)) (node (lf 11068316684945203691532) (lf 9076770979996205891734) (lf 86871082516496) (lf 17047716064)))) (node (node (node (node (lf 1409359877) (lf 129753379201060) (lf 1409359877) (lf 1409359877)) (lf 11142112669538808283150) (lf 1827037) (lf 1008923973939544080)) (node (node (lf 95118293049477) (lf 101165136347158) (lf 95118293049477) (lf 95118293049477)) (lf 106115288719541) (lf 15369543845) (lf 1008901984511967260)) (node (lf 7822230220957683957892) (lf 1614019) (lf 9335178535360133824700) (lf 2080960)) (node (lf 18144022421519) (lf 15101206733) (lf 3383707) (lf 123158725574710))) (node (node (node (lf 1105927) (lf 15839461531) (lf 1105927) (lf 1105927)) (lf 864788446912544912) (lf 6241820701) (lf 1144001176971493400)) (node (node (lf 11745239183) (lf 15839133728) (lf 11745239183) (lf 11745239183)) (lf 1548459) (lf 139104127590573) (lf 1008922875233206300)) (node (lf 100615985488007) (lf 127008023060679) (lf 3424537) (lf 109964049088556)) (node (lf 319523) (lf 1531274456545771540) (lf 109962102816798) (lf 138552156880972))) (node (node (node (lf 1188959098322862084) (lf 135253889974280) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1387141674136125460) (lf 17114603743) (lf 954868684320047128)) (node (node (lf 97316511015049) (lf 16510713888) (lf 97316511015049) (lf 97316511015049)) (lf 12953559213) (lf 16577880275) (lf 1144013272002232350)) (node (lf 1261025489527668744) (lf 972891882211803272) (lf 3375405) (lf 954868685796442158)) (node (lf 100617059360903) (lf 119311441748167) (lf 16913031360) (lf 139652339662934))) (node (node (node (lf 13624270987) (lf 118756785520654) (lf 13624270987) (lf 13624270987)) (lf 1396149973036711958) (lf 1925349) (lf 139654889406488)) (node (node (lf 46731190542357) (lf 16376496336) (lf 46731190542357) (lf 46731190542357)) (lf 17114341567) (lf 140204310323383) (lf 1008922875367424030)) (node (lf 1269907) (lf 14027415751) (lf 3162439) (lf 138551351476276)) (node (lf 97318390292621) (lf 119311441764553) (lf 117657408552976) (lf 129752775065608))))))
set_option maxRecDepth 524288 in
private def p15311 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1476287887a83b71474294418b82ee062a0d0c1790341069e0bc81a6839b114c49741bd837a07320c6c1770319063e0bb818e830f05dc0c3418982ee06220d4c179035106960bc81a4837f06fc0ed454b8af2152a2a0c5930a81160e2ca85848a73165429c456b8b2e15aa15cc59d057115de2ce85828ae7167c2b942b98aee0ae2488c169132d14961fe898c8387070c4a7404980920c7218cc50f063112ae17d84aa89c705ec48840f982fe03e20f9c51309c507160e281f28a43144429045238a22148a28dc5110a4907960e181e483c7070c0f1419382f6064a0cac17b0329066e0bd819a83af07040eb41d5838207520e9c1c103a507860e181e0866b0c7c19a45198a1e146a28bc50f0a310d1e287851684af0c841a341c7838e095a1ddc325077507460e081d0835b05f40d641b382fa06ca0d5c17d0355147e287851e86630c7c198432f863e0cba100c1c50401140618285008163144405849c9876a0fc24e3c12d00312716227811c9387108c1cb49c1895a13124dfc41f08460e4a4d4c49713510a0614082d292170d8c1be4587895a242a1e8c43107f5079e0e181e703ca0a0411143c58b3a161a195c3d107890c6e18d832a840312c410049bd819e017a4ddc0470a4d26e603d843888570b7418a43c3878610e21ccc36308710e561ca842b073126be0b389ae936f0d8c1f349b588be11da2bac59f0aea0ae24d9c2ff062926c626d85048b1f070c2c74333863e0cca4d4c31f006a26a24d7c3ed051e052a4d6c26f079e13d24d5c363072d0a261428289041526a61bc8330934f0fb40a64201844a080403e81f292a710ac23b4065802602ba031c4ad09910006031800100c9058e0b18952934b02fc07549a38a8a153a4d0c191023d07760df81dc933f070c0f3499d82d601ca4cdc30b08da06ba105c20b03fe0b4a4ccc57d0b01265e001800f12370f3c137811c8af7142428584a10a510cde19b857a87f3122c26c43e787ce0f8c21c43f787ee10a41fc4591863e246a299c5910a65265601480db12d1264e0038003028d26460018148931f118c19c83f0931b110c4c5c45b08e5163e02d858e928b117423b44f3875213ca0a7c3091289052e0a7800f029526260e0803303a113de1b1839289e7110c2028472899b13dc24084f28997133423f84ca930f11d41aa84768ac716542b1498587320e4403f80ca930707ac11043c5878a10e24c0c4ad09b125fe03b80a683630b0415d8461036125f6061801892f70c0414b4491892200624bcc0ef029125de23e847f09b125d6216839292e7022435e497185fa0c4a4b7c0ef023925b603b80ca92d7118c21c496980ee02aa286c4db09e9142628484870a19259e17e8314925305f4494843888f7107c211839088f311ec20f847881930c1c064419982f606624b2c0770151258e0c0817b015125861c684388b3307140f780188aff011c2cc430f85f60c3a293c52f066f149c2bf831d863a0cda4afc24d05a5257601c811892b70b0421c495988ba0e4a4a7c4a5009e07922ccc31d066e017c2bf85990a5d16262cb85889263135c065839286530c6c19445578aae23162cc857e839706f40e548c3809601441c9487f8a2621fa45cc36306f522de10082d291431174239487f89ba10e243dc4ed0a3521e60778118816311b41858524815b02b400280b082630c0c09845018a22119428085228a7f05e417a8125034913a627484e5092506be0be81ae8a3b144417f845f0a46128417184470a3a12b4090452988be145628882ff0a49068e22c81790372049c0d183dd87ba12d629485508633114428e431786ca145423484cf0a4a0b1c25a41218a1e146c28e84db092a124a08dc11b000e048203ac31905760c5a039c075000601ca1b8c07b06e202aa255c23712610a2e2cb853e807f010c0228047007e035425588a1116e0a2c25488d085170a2c46144ab81aa010c02084ab11460e1c43c44ab81aa011401f887b117212ac14588c490f703540228041007e21ec255894f070e21fa145c1c30515253e190894e85170a2c0f3495789b60a3c285495584aa0b4a14cc24d0531254e077814c90f70e1c43d459b889610e22acc59b0ab1254626d850a929f0fac1a58346845303c4169408183020202111c22904460b4a118c4a3095608c24a6c44506c60e7c1bd494b81ea051a4a4c3a908e524462248910821304540848018821f113c087494788960f52064c46b02fa03240d8493d82f624f24a2c51108d2135c292494385c20c524a0c44507520dea49dc2e3062915c60bd893a8a5b14b42b8493f8a1e14722bec59b0af9163e25581e68b1b167c2c645618b3a1582294c5290b1d24de0bd8936927b114c49dc2e1033124ae16f892a9227114c48949398ad6165c2a3493788aa0bbc0cc493588fa141a499c61d036e1bea498c2df061d24be0508198925b07140e382d2925707b410c452b8a5614e406b45458b3a1512494c0f7035d249e1918325087124961d983be92470ecc1ee492185ce0434486491f83320654173811c923b088415b827e826305f409881ae9237126c199455d8b3215722b2c59f0ac924660778018922f05f40d8454d8b3e15322aac5930aa9245616e830e922705ec052891185d60662487c177010a06340cbc0d70a8a167429b410f82f6043c0cb490d82f6065a485c3650721) (q (ReplayFast.packedGroup 6 0x243404180fb021a1e2416b821b0f46092c3f2825f13c615b417d856313b21da24f3c2e304352796170821a93c71a5c18985b102d2278a239c39f08e5278e1bb84788d2f0b8c49f46078c0e06dc34b874b0a971124170890d05fe117c2a5831292f70b741528312880f1c8c2d487248793101c1e447e385fe0c4a2d9c49903a516c628c893f037f12540df84c88acf159c0b285bf0b6206e42d943df87be0e6a1fcc48707f116ce170817b0b661124135890d0062278430e851105fe117c4da84750a460dc421c83c307c21ade07984df077516ce30c85c10fc20b8422a8519127e26243f145b18cd20b840bd844904d62434018866b0a1e146449f849512f60ddc26485a9095a12bc144896908ba0f3c1cd83df081d16a6223889c8acf16fc2b385a9036a16ae2d985b10d72076c35b45a98b5216ac33681db0cd52786224889c8fc71f8c4efc4690a29159e33481b50d6915562aa856686eb110c1ba45bf8b7e1be237bc49d0932147a2e0c09b127916fe37b86e70b7e17040ed86fa93b307ac0fd49bd85de24fa424c37110912686177810e856f07ec15b825e93131254031497b88ee11e422d83cf081d077e0ef897a82cb05944c486fa933b02fc117498982ca1b9c2e085bf0dee076c37c4919847a0c5248ac24b04bd24261528074920f01d416f88e88b1706dc30687b5088e1edc22f83a708ed0a0622382ed08be0c1449f85230a3612e4140423983da08e405f84d7061208ca199c497066514b6296858a920b111c28c490188920a2247ec4470f691656224859491f7116409589228fbf117c23a459589c624340188091020a00622a5c16908e90f2622f83c882cb059438c420b85d6082a140c4a10241098e2a5858a84171124140416585be059411e89b30e4d059613182df0b2a082c22385190436220c20188f912661e8c3ef85090d7204ac48688e902ca22a247cc52905fe117c29184a112a1082e2ca87e5041623ce35b81b70c35082e16f89b302f609ac224820b121916562ca87e30fc20bfc16f88e9062916562ca861891d324dc22a820d127d239e16f82370a5d23161da83f28133026449b489d874e2512441c447051117d622d840308e90a2622e847484c70b7c2fa8883047a17b40db862f0cd205ec1358449121a19b4105c2df0a220bfc22f820b0a460c4c27080f104c60a240e348838bea0b7c4d9866c8beb054c0da88830bea231443b889d08921eca462c23d118a26cc3f148c5847a26cc35c809904d517d60a98883036a06e42fa86190c1a05ec22484e308ba243446281ff0c3a144417f852305a60c4c1428263055923160dc8153110618344d9861c913b220c43b82810cba1b9c0dc860c91070b7c17588778d4e19740da86e690c71184098484b85c61572424c87f09e9211607e818a883310641b54591822e24322aec23b0a5f0bec18a43c1878210e21e6c44913950dd622d8374831f0b5c21e808b0206063a1e4c44308e90dd61fe8474850302640cc427985f20a7c48a426b889215c210ec4490331086e17c82a30625078e29c855283bb0c04140823483a305844bc405b81de059401883c88093014c48c403f83a20b4a000c061007e000200fc907003e0e2c480404188be148a00fc01f11f201040b48904808323e44ce88631106010402488fb0046078c02f852f0aba016c47481dd04f20ab447c899d10c6220c020804911f6008c0f1805f0a62156400f825904d6277a0dfc48b09e9012602d88e9133a218c4418041108a2124024837511ce00844c48021008214c429785590aba072c0de81bf03ba092c16b821b043a15d42af81fa86eb007c48283cd009221dc11583751201012600f803900921644484484784b205a408d404980b623a44ce8863110626f429788c5120a0d2402444b38066074a00fc01f1139078e2598882803f2674431888303c62674431801f11fa24041c289068093012447e44b3933a078c431449f88ce245a02dc05b11e511fe01889a0803f007c2bf422b893e00ec19a41d18966071202dc88300b626744318041137a21dc0e888e7004226220e8c84b108e00cc0e8405b933a218c441804100b50796245847f09e9016e29788c5120e08ac25281e500b60c7447e49bd803a01044de41d584da07521f2c37f07bf0f941ef84389313078c02f41d183a223e246fc24d05350a1e07781ae8447111c49f420781c6091a0f1c0d311bd07460e8820703a6262423e847f04c2079c111800d03c6071414382d2933b267447941d184d207424ccc369063a2664194496b883e0fd2107c3b512d5074610781d0933b24144ec899c93bf06f4473499d933a039448049dd809e01ba1f8c46307e1276e23581ae93b30d54480499d933a23e24e7c04b00dd0f261e7811c87870f241e14205840a12c44e749d7849a09c24eac4a903c90f4e1e9833493a7121426249d18966273e03c81c48b2f0bf42cb49cd860a0b4a141c28302991c8617d83128d9311b448b46438c861c8409386c893970b84486499785fa06aa07cc24f01f126360278070838708ac0e1494f88c206b2497c497121516461e98590836711b40d9491f88d606b212bc4a304ad10a621484310725246e0468018921f118448b487b889206522cfc46b0616245a2cec149029a0c0c2cbc46b122d16560db86b48b2705ec48f458585b6243a2bcc1691235) (ReplayFast.packedGroup 6 0x17a60cc890d006225a22e6c25105a5171e35f80df0fcd1206240847d0a1506f619181bc8b7700d419a45b3802605322d6c4690a4101f603e81c484c3098416945a5822e066a27dc4fb0925042622781088b4311640d34595816a04940d0459186060b4a239c2e708e515fe09584590349156e173890c8aaf118c1cb437388660dca1b7c45106dd0dee1b1837a8a67011c18e453185da23a2293c2d910890a0e07a82828a1b0b6c217449188ba0f2a109c44504250ef607183bc88ff0b8c3f141d1809a0742239c44f0b21112e22387de886f0bf448741cd82f60732087c2e1021d01ae24d806a84470b8c111437388da02c418d81310942142a1b7c50f06e60dbc4ad893e88670bf42df442f888227ca1f4c19913e202aa084c90d033201dc08443dd887e0b5a06fc44101bd0dee497837a87a70bac2ca43cb888a11ca1d5c3dd03490b260b2830b05910cce22c812703490cc6235832b817a245a18dc46d0616148a164c91702c9084e1b1839f06f9072e17f87b311fa0bfc3d982c90396197420187de83970bfc0e587af06121d7418586e70c1a02d4182879502ca0bc415d81250342154c29c821285930bfc0e587af0616059417f86e705e20c243ae860d016a1ec422c81a70aa614e415d821381ae020c04381990d4d072e17f87b308be11140e0c39f08ed033e0678396836700e4195833281cf130c18c40df810e0632067c96d00aa0e42036c30b03650196018819100ca11fa035c03907a5019e2258363041d017e02680ef02c20532022c3e90a1100ee1d58803019e2022012c4970075006e00d80250ffa01ac022804b01bd011603581cb004a0754033800100be01144fe406982fe06042e58212808b072c21b817f085e060403681c1008a2062033c42f086605f40288069009a019c1f98643102d01ae0e581d500d61434000406b81ce072c01281d5085e10cc028806b009a0fcc164850d01a10b260be85e90bee17fc093881681cf039c06885fc81cf072c03881cb03aa017c18d4025804a039a109c5c90031072e00180290001039e00d87fa80bf03841984027804e072a00ec42f0592146a00dc491003a075441884ad03aa209c023801b01ce017c298855904260cbc1bb8828842707540fa821303962072073c17b0302039a00dc04703aa05ec0c080cd0796006c01180a906f220921e5c0cd03aa0f2c286c33110510f2e066817b006620741e58035133220921e5c0ad03ea072c2ab831c81cf006c0118021104a20741bc8213015d0076073801d104d09b621782c90a450076136801d100909b6068857e81cf000402e80550796039c136449190520f2e1c28830877b08341bb80ac866f05ec0c083368757034c06a880082e304dc0b8435182c201ba19bc20d014d0cc61bb896281bf036c06f800085a300b4168432f8582109c26584c9092a146218dc437085e230a168c2090b6507564fa883d066e0b4441d8047063620e40ea881f004e0cbc030805f058205ec213817d103624fc0dd81b90d1d0cbe16889bb10750b464fa832f107907564fa883d0662075401687ff008e149c16881d5005a1ffc023801b00bd0b460ea802d0ffe00cc40380cf05a2203219bc9f70ffd0cc641d832f869620fa0eac837108612740ea431b93ea20f41a8883e85a320f41c58840852b00c4053426d81a21804217842708ed034640c8001100a035406887fb0096202a0e0c01906420e4a0dec321072101160bd817d0b4a16b40da85ba807b13e4291403b86a20dcc1e5832e800320b400080258a6620a2000c001004a006c41688050ff6011401e803b104500f64fc805e807714c42ac8835038200ec01e883309b609b427a403d803605ec40e803d108e06f201dc01b007620740de82590a1a20ca0e0c57d00360ef418d89ff104901160bf817d008e011402188271042205c1f58151052a20d2012c82f092a20ca000c17f0302070400c8483030205fc41681c100320c844138829105e0cc441285330ff6011c402802500020ef419b831a800320b4414882f0922000441941c19052201416882c1038208540bd85c90b8e16b4042808b0b420eac2e6453382fa0d544fd40018662209440284f513fa0d543fd882304b200940bf817d04da15e440e880f037a156c2998835000226bc0ab8816892305fc0c0848f09210cc624b835106e60cc24ffc3cb106527f60be89fb82ca20624fcc0d5103127de1aa883e93eb05f40b2881a8a3b1134174851c93e7022c0c649f1926e00c435c49ef8276050400c49ed87ee0fec1da841093d7139c275849282870c0c2338143035d27a6243847d09e921de2338133035916fe2338133035d0f4623183d107350b5e16d80850319059616b85bf02ca1ecc43b84490cba06e444e860c93c70f8421c416585ae05943d946b988aa1ae24dec4690a45212622a82ef0a31162e22a89bc821b1154086416585ae16fc2c582d702ca1a9c4f087b711f211240bd845f0f6a0bbc49b86b911e6043c49f8519021612544244933889211da47cc4491241043608686b891e7111c4da46b985de24322b6c2ef0ada24da303c169110515b61bb8318832b026c0ca456785fe25ea0fcc1c903f10b5e16b87228a970bec12042d7880e159c2df82d70a9623cc17184470a321f7c4f3840311f10b5e0b285bf0ace101c30389330d720b84087844904d6))) (q (ReplayFast.packedGroup 6 0x11a429a851b0a46256c26984cf0d7a11440904177810a0b6c10f800902ee1b6c3ab80b503d608842af89d882ef05dc39982e303f60bfc2ed85d9010a0b6c234851b0a46134c26781210876113416b876b0a92151c08185630ad60ada0fdc77502ef087c399824f05c60bfc234851b0a46134c26781fb02ee0bdc2e185c5024210ec2c241fb816a170c2e2812108a211340fd424f843e222438480b502ed089e004877c843f087c38d417783d602140bb853701ad05de042854502ee105416b421f8e660b8c17e89c7062907de4ec87af085d077e26d89e90a0d05de16d81770a8a158415c818704b607da0ecc2f50ae6153413e81a103b202cc1174181923a151a0bac2f7043d05be081825e82db0b6421f81030315054617a857e822311f427840a79272097a038c007001e01ba004c9f9001220fc0384009801227e40ef80cd00e20a7c1508247107a0334004807103be0a7c12389f680e303340ef8721048e22ea004c27b019209ec41b800900e2077c4fc893705d21464228897310dd01c613d814f00121c844fc807109da09bc4fc893703be25f44238864801327e4390883f03be27e417480cd015a114428c89f900e21c84276826509d6139c06681df015a0d8c4fc845113e627f413d82fb05d2143c49f8315077a0de4053822709a20b4c0048336814f029c40d840d06bd029e20888d880e327e40868071125e1ab40ef8743010a0334123886880e31c6c4fc810d05d2077c06682a500e20604167829480e327e413d82fb054a0ba4066810d03be02b4228850f1006093c053807100060444014817502da26dc0a840a7819a077c13d89f90a1e0ba408682fb054a200c128892d015a11444fe80a70a3e12f426840a783be03344fe89f904f613ac2684071819a27e408681df014e00344bf827b0a1e0ba417d82a510060944166892d015a114411a899f08fa01c428f83770ffd01c606681df04f627e428782e9021a0bec1528803049e0944166892d09da099c053800d12fe08d44cf847d00f602b43ff858f073a118c038840b02a205ba401c803052912964ff84a501550e6e257839a9403000c08c45d785d2175c28f44b390f2074a14ac295096527fe0068003015527f600a800b014d27ee17484ed089a147a3ffc97f014e1ffc00a84d093f309ec0a787f693eb0b7414f83128e4309ec16e87208b1f163c11a492f84f60db617d897a864f0c9c1b644298672118c21445cd8252049438241e383c6068226ac48b090a142a0e9c271093a074a268c4d109aa124a215c13f02720062186c5130b9908ce186823284f71ccc06681df125e09ec14f823f054227d213dc71b03be0334120827b05fe10aa13dc27b0e3527d60ef892f019a20fc4fa89f7815a25cc43449f5907e20f61748451107a146213dc92f0fee0ba40ef851d107e09ec388497392e61a64043874e84f70334120831505fa09ec38649f3903a00a400680a6938f0334120499988aa05ec2c58595095a02c24b9c08512e525f6361867d01fe1fc249ac4db126a13ba4b6c3b90871106e23589270835087e2a685650342087c09181d9052d154648e855092b7022406b44b3893a12cc138492f819a24bc0ef824311751276138849d04e922fe26588be8b2309342c8492f80ea03340ef82408baf09cc24c85d68b8f00ac08c41fb85b602140f585c70f5e07ea2eac4690a36133c26985d4923b0a2c0ae48fd92da000c4bf48e985fa245a110c2f70aca088213dc8890e121b0c0f582db04f6150c1ee87f084f709ec3d545c785b60f742e348c39062277a444c2f70e11211e36180850ea921162368926878b0f141df484387660eae22c83aa9063133c4184809887e2022420c96d0006259241fc6b904de212241ec6630d5a09bc276888901fe1f0a2c7c58f073520ee097891e906f053c3e8480981fe062a186c4d5133e08ba0efc30d0e3504d609a81de8b2b143c18d80b108da1284403430d91ce1c4441b829f0e2e0bcc15286450e660b9428e80e70e5a1ca421e883b061a14c434880ff010e06242a1854d0aca15cc2ca86cd10121cd241dc2e5062a0bfc39a483981fe249241bc733106b11fc39a48338016005c08c44fb88d2146c29184cf09f520c626989ea905f0b9427584bf0a2d20b60438188905302440404827818e247a19dc33b072920962358823835e014c48b482185ca044c04f8192903f01bc40e802b03252076014806e828f01340a3481b8672118c1c84819816a1bb240bc2631249203e12782d2901b01340a6480b878a14f2252c0070299013e119822f094a013c4cf45a5889e1692214c42907e5202623681af122e048c059891c8837031c48b435986720d6213dc54d016a09ec20d81a6900f249c09048058e2202d4366416782ce06ba401c1f105a5200619c839486830d041fb47ff872a163c11a427b82f215342b2827b0ae91ff609789c689ff029427f47fb8d1a02d434f46c9861602cc364452b8a56154a063c0c712f91f8e0a78762818b0bdc0d340c1818a03022d0c0b505ee16823d7c5630a9101b6059806c8f4f25b400189688d7f13bc13a465d820e044c00c4643825205722ffc679025618ea060c0c1003117f632d87a7024e1b820f9c25103e5175e1398275006e074a2eac5d50bae124a13dc21f04f6068227fc453033513ee27f84fa8bef24340cc80310155) (q (ReplayFast.packedGroup 6 0xc7c0eac1d5124d0c7e2388390851f123424184c7091e1cb423884ef11fd08b611680cb00220a3c2e885cb00021444192844d0d2e1234197889d05930c7c4fe894c851f172c2e884050bc108b623480008197032c000401180020044065c7110ba100ee42483cf0d7100462e8801100020e9c0c788f30bbd004600085cb09ae174411682c9091e0b7c23482ff0a460c84008800b002a0c4c147806f0b620e4406583a308e20e7c2ff80a90ff200ec2d142c988d20bfc29182df091e0c4c16483218806086c2bd42c988d20bfc2918011002a0a3c2d8839101960e8c164422d8bbe1af41c883a30bb901a622385fe80030004244848d09b201a419083230ba211742228393045a006c415892680031794000845d0ba100062878489091a1364034832106460e4c11680bf0002249c22385d080d3172c008800b071217441d184710bc2143c0348926864b0c8c18f832507860f0438a473981fe163a0e2c2db03891c5e17183108b97172c2e8439188d20c840088323002a24c41c84131863604c438b472d82fa1cb2397c1290b691cb628888448e5310fc492472182da098c1df419b85de066a13ac2dd04e90a3e00b8011051e269a38bc489091e142c283830b0b7d065622981948e2b11341ec4275849a0a7c13a45bd849a0a7c17c82968b4f16f42d381b50b5d1af6223850f06460c9435e40018022002c4b180008e2305ec22485fe8e1b08dc49546bd82fa1af22e5c4790746172a1f9c45b07e5127e17e849e8d93118435fc44908e91af623084388d3f119421c41bd88ba06f2344c45d08711a0e11d82788bff144422f8926890b11f424284c882130b8408445bb888e16ea2fec50f0e49176e216842508ed0d460268350886b10d44ba45d98a1e144439b45d580e204722e6c0e500e512a625485048b8b198c2e1c6ed036a1ab22ddc2e30a31047e08c897b023d16de17081928b6b03fc0c088088b6706bc0b245b188c20bf40d7459b86c6166a2d2c02b131916560078a008b230e8c450458f888220b20d4c2f5035115fe22385b08ae702f40754013815e004c08c456385b61d122b0c00d000602ba2a5c49b0669015e02b8978818b02d406244d188c60fca1bcc37909a11516064823e8a77004c00380aa89ff03cc08c44f188aa147a187c2dd061d13ae17385a489d305f42c843e988aa24dc03b83e889cb03fc0ae41d38232074a270c0870d05025e04b8018878f09341828296800b001400180ca87830f1c1e044d1892e16ea25ec02b04ed09a604480850d1109861348260893b144412689cc88ff126c277443b893a1afa1bbc00d0b650d7e4d18150856b02f443b41a988b204ac0d4428586060cc20fbc0bd0b3d071604581f6814f029c38a418f85fe10ea053c73508d2145426784d305fe148c28880a702f60b84496835e814f1cd417f842f08761cd423482ff0a46145426784d3038a17442e786910e2e1c3416c824b0e660b8c09082b508a21cb43948103014e063a0e2c735029e11a428a84cf085e0bfc291851106ee05ec170894304360c4c11e8285007e0b4c4e881c50326066400289c4877b0bdc19943778e6a053c217832b0a021b3434887110e5e0bdc1bb82a308fe1cca1bbc6cd077a0ddc322443b85be2462217c03d0c01102e42489890b150ef636681b50c890ad622684e90a3109fe0ae853b0a7a15cc2a2827f056a20221bbc0fd06e7049c2a88332865711ac17e832a807b1c6c39a82ff0a2200f4170817b125a11a42918515099e134c1afc73305af05ec16b425384a617f216bc455100d0ae617f89bc84a717342ff403f8026094c01f42b7861605ec28882ef125a2662150c09f0527042c0c941c78526071a01ec71b007a0adc39a803d05720b7c17f831308da0c5415082d70e650cde038880c863300b403742d785fe148c28a84a105be14440be81af08660dcc4ab84e1116e145a167c013001e032a15cc71b0e6a0bfc39982e305720c520e3c0f509c2071a15cc735019a053c12042b78d2206dc36642a18c8a06ec348429585d613fa0ecc12503b109f602b894a84f70bf44ed42678a960c4a113c0c7107600620d3c2f50f55065e170896682ef0014009811c81bf1ae44f8811c807b05dc01e80df05da1cca0c6c38b0b3d039e16c80e681bf037c0cb86ac81cf069c0b640df832e00243be819701be0b6407387630dda1ef405a818c81bf065c356819701be089a073c03d01ce1cca12dc30b0a2205f4496825b127d099607e815c81bf065c3998735007a0b6407387bd010e037c2a485390d92035a0cbc03d11ce00f416f80090e66039c13286910e2a1ca440282d9031b11040438197031909963998735007a0024132843b089a1cb4348871502da040c16c85470ad6162413389150e2d099e28089250e5d099616f82ff0a2205f4496869704b712e42ca424f883e270a110c013000e02a210fc013015107ee17680e6834f040c0534029805202a201ec03d02ef053c39a403d8e6605dc39c821f0daa02d40d386990eaa00f43a141a780121cec34c82d912e61d3c0cb80de807b0bfc17180090e76114418c8519097a00f42a7854502da1d4427285d4807b0bdc05a85a1034e1d4c22b803d0ba905de0bb8763043e05dc06682430d5a0334042886911fa206443e41778e660b8c10f81770b6e1a342da869f0ff607ac36182ff0442) (ReplayFast.packedGroup 6 0x6ac27689fb022e13ac4d483d8866b119c24f82fd126e1ae41e081ae835711541da84ed022e0ffc1eb413b88aa06aa07cc3b90276041c07c41ab88d2145205cc1ab016f02e405b801880d711a4031403585de115401a819b007201ac19a8497072d1c5e17e832913951c561c5843688df11bc22489cb02f61444294838107851c4601d88828d7b0be44fa46b3847a09e2350c99b07da0c6a179c0b501ad03661798125016a03620f1c56d11e503660f180d8891b0bac2718091121a027c24644ef89de167a32bc105044d13be27788f286130c2420d462f8a12007a131c263101117fe1d185dc8bcb111c23b45e385de106a2e9c44512910c16182841a8b9b0b744af452b810e031405a852a8b330414034421f8062087c08c458188c20c840d74021937600822bec4cd11951566235836308a6031c0d982cb058606bc000890c836705ec0d9843887d30bbc1f4406385fe0b8c22880628aa30bac0cc45338a66154431781030ccd154607e81010d6514ce350865701fe1e0a1cdc4ad07350e4606d881c80c7018c1c8451580c6145228fc0630bc5141603185e48783018c1e0449d80c615421bec06306f9084603182108937018c28f448d80c61662215c0630935106e031848c873b018c282406980c601a2047c063011d000603180008213018c084432380c60c8a16bc06305ad0c860318320844f018c113431f80c60c7a164c06305910b0603182c086ab018c20d429b80c60a6a14cc0630531031e03180c68183018c060434b80c617fa141c06305050a06031828084cf018c133428f80c60a3a0edc06303b50486031812080c3018c030401980c60062194c41f035d0c761e1840e83eb1184499416b8886227204dc2e909e9018e21585d2808f026c229846b017a0eb2013c2e5093900962048590804710044c5401f91aa008c00f834b11b9007e011839d004a215c4688047063a007c2c04025804623541aa88dc80470094467816b10ae008c299857d06520da400fc55911c6230400f88e1092a018c01288cf03ea082401388b48a6716040b5885711aa23841c2853311a105ae46e88c1119a05ac2e688d4804b235446e88e3004a007a278c6b910920f3c225439785de13c20d5c1ad0356107c1cb465d800e000c0a642038bb2080a2e8c2f50ba1062621f818889fb040c3944393888613f21a8c02b06a10d961fe8364840308041c941bd85f206f22ffc50f100d0b5e28782d6883705f420d457f85c615fa01fc17f007d12961bb84a484c31764130425b85da096a14cc3050531155e1b183a10aad1796232851f0a45178e232851585c60bfc1c8c3910a29178615d83308bbf0ebc2e7c40908f110ae21585ce8b9310042c8442b88ba111c23b83a30b910ece1d9842a8bbb100423c45d18256210a2e5c1250b6916e60428186833711540cd44fd880a16420e0c445038108ce42e815b112908060bd850f05de24b202cc4fd0945014e0298059137d02a6119800d000602a200bc2fd08c2208c2d8843702fa143c171822312760c4c10080168aa3003400185508b5f0c1c48745a78742242a2d1c0bd123d1666183849a8aa3118418f80b903590e461c88522838311740e0450585c2112410e85051219147e27e84f900c114162d883c1086d13ee19c84d089df0e2c05844d988be0bfc29144c78106138a251c4650a41126e230890f000206ba249c44708e906962a881a4891f0ba428c448d88be111c29183910a35122622487de885710fc2154483875e11e2215c1030e410f4e09388428423134c26780608407080c10882d2878301dc0188000875b245c1cbc2bb03310e4e223846105de243410e89f1121e06bc03b80008723128449f84ad02410e2615888ba86fb12b4251806086cb116c4e4432f888a0eb423b432588d20d9426783968093142c24e8504806b00d41bc83350936147a000c0010091042600081088647000432e4321800210aa113c001044d0c7e00087fc8593000441342c1800220c214dc00111850a6600084fa818f000406340c180020302147c00107a50a0e00089ee850300044f5426780020a020f0c0010b31076e00081da8243000409040618002124a00cc0010031010e4ea829b03c10086010804300c108b6015804d01de0534292811c836703cc49482bb12190656224817b0a22026c0d98194831303fc0c441b386c60e84234809786fa06cc45c408f8002023c04b40698002025448d400b800e2642000c5d108ba002c223800108ee0e8c2f140018002007403441d588be14820b3c16712e1047e17c811e837b0a7c14c418585fe1c5a098c2db1011047e14f88de802f0a0c169401184ce01d2005c001037a0e8c2f040018002172c00b800b0022174438885a7002b10240b24011823e004400085cb0ba207542238069058224fa005c5d10016000400885cb0d7a0752005c00106161cb4236811f002e172c00580150ba21c4419884430262111423880a9106621cc44b81850b5d047e008848d0906131c26485d10002032e1cf88f2802f1744147822d0196000417f80110b96123424180170016005408f85a9098e22742228471015e21cc44b81d5030a16e2147c22d0196004400085cb091a120c14785d104460b2426441d5891a120c263851108be075423888d283ab123424184c703a90a3e2468483098e14442e8845f051e)))) (q (q (ReplayFast.packedGroup 6 0x26d20fec1bd0cfd079e12b83df08ba0fe417e84370b62032441181e7084e17c433b867f0c6a021c29484d909a60e2c20d80fb0206196416e830d13660c4c12082cd03fa126220dc4d908360b7418689b3062609040ff829f02c6219a20dc4cd023622621fcc5f10c7a06dc31a43df8892079e22e894503ce11d212bc01703b6095c38883d78be618dc0db863e84af111c22e89450926079e1d1840e80f309ac2dd8223092a111c171850f0bee1214264807900f6122c25681e6849f0ce423d802282d705ac3208645000a0cac1d38479033f10040b2416b8c8219140b5818f0b5219fa0b5c6410656001432285a90ce227842d486350cf619fc326863d01160b6c0a7845902d6194c33b82f713b2157c2b2858d1306067c49140538b4602f4029824f04ae26fa1abc40106ad0eee1fc83ba87a30ba420d40b988ce02e211ac2bf03e217da083c2e70ab6041c0348198800b00141e880050c8e08d433783df0c6612ac325823d07ae19f2255c4b30cf911362e8867887bf00143238235027619f21e8c03d0bdd08d633180058c8e19040ed86730b52001411a88e708ba076c223850f128a11d431b85f30882021c226863f02fa10dc2d88017041b0e0c1f34005844608d4135820d12760be403a820b11ce20fc1ce83cd04d605ec2dd8223092a076c223850f08ba251435f83a3007626b402d840f000a077c1fc83e507a108d60ed867307be143c22382e303b6088c24285bb092a132424584ad095e12c411a86550c6e071432743df83b619cc287844705c6088c24285bb092a132424584ad095e12c411a884b015a12ac436423584d6079e0f3839d079a09ac0bd845d13c210e435f83c30a761e9c1ef83ba83cf05ec17d855d062a0c4c4ff85e903ce08d2074c3a7017a03a21acc3a308020d62259c1c5029e1942255c4ab0112021c31644ab8bce022c2f5444d8caa03142f941bd89b2117c294851102f611240de86bf136a0e044f141818302149a1d5c44d09da175a018c2f50755004e0188012830303f40c040dd81ba24da251c29f13ad002e16e814b0016093414f84b28933255c13b42878a1e11544f882870d7111be4f8896f0d71112e05280de850311542c5848505010fae11d846e83af02fc0eb43a584820f5a1c8c08909c10a4e003829286fb0fe41be42338466231a1aac2d906a90a4617c85cc84fb0a4413e402588920092187c04b07210b5e11b830e84c312ac0f682fb046e006c16f8260845b0584116428385de0b5a140c2e9050214620ebc3a5100103e6140851681730a0c0d7408188ce03e40408095011a02dc14181ac8103119c07c808101720a0c05b803683370e9440d408185ce044c0c94037922e0b1c04083ac8067075c01b803303350df64bb837c87ab0fac1ea806e853b08dc0f682df053909861308214841f143c226820e8833144434f43d5805e00ac1ea43eb809a014446242cf867226fa14ec70d053a085a114c47d13a505fe0bf8228823b0fac4df4005859e001408e42198432126410a43678a2601821aac24b01fa097a02cc4d300b10b26058831b09f20842156c99310f10aae24d84a2853b00cc4b24295876e188a052c17f12d9025e14a817b08a602941b1809683c310844b54061898212ec03041dd8122027c1414081884602020a0c0910cad03c6163882303c1031e07c88210592031c0a0828303c20d9a008c7311092012422a86970022043c49083b9007a03c40e081be81e3012439883b9002200f435c85310c0e01d2008c73113e21ae422a80490ae205ec171850f07720aac34b8849092a004441f82ad05f20c54120803d03ba15b423c803b00b615e44d6891113d203c426d81e70539077622a817b0a1e0fa42fb84c900f212b40ee42ab8e6201241718531062a01d417c883f05590a3e01585d4850f11ac14383548093012439885d3051e0ee43e686eb0372198400a844a851f174c39884ef0f99032e2b6847880931f3402487310196174a024c41907721eec39885d30ec21adc37580490d560366220853480931f3422386eb05de0c1449f88490092036427881bf089627c435c8849051e14c40078579117503663cc86eb0cc2052c15581250ab222aa024c2ef060a1e6420d82c71092117c0bd88f90a3a0b042738661006a148402480d9094e1ec402e83a306b51ade3b087310ba61eec3e68447056e096c35581c50e81195e04f801889bf137c07b83ba8c4712fc25c80608c43094c44f45d3807a0ee2073c24b01cd0a8620485d2801b112415082eb051e2434006865685430bac150461f814224f2308c41f0bd106360fa84610616063428d4581829a1294077887a8a27144c4aa448d8892123229bc2eb093d14d604381b7018910660a787cc818b02d406b85350a6e15342bb8419018915661d187b08a5f0b9c24f436786ce20a228ac4cd11b50c36186804888df0b8429741bd879a11240bd851108be14a426c89b509120e0423786b70871015e08f80570379127e224821d121a00c424bc3030b0201dc48743ff8d720f0449b43d785fe24ea1dcc6230c3e18840ed861082cf0bb420d401788c20bf4171801702ce124a149c06905250d2e1d089aa83e70edc0f9401d8a22146c00e82bb069610e4257893e8143024c0508018872f119c1da844f02f606b448b83ad05060b2c4dc41ab8186156208bc3b5089e) (q (ReplayFast.packedGroup 6 0x23e4097800d0efd018e00680630eae04343b94063801a018c05082fd019e043404940cf850e1e42050c00d0065024e01e862480c70034050809300c60434383816b0c49028600689e50065024e019810f0f1604343f740638c121de40ae86da80671f3c086877c804b253c0d78021857617a2006c025019e218c1ce811707b61424230806304b2054c3e986b9126e27c400681050126244c050831f01ba00cc12188a900aa012c47288ed0042216a006c02510c60f6c284839d003e1ae4006824307d2253c440816101a6216a08bc025031a033e01e8063804a018c1ce8615056e185a031c0250c4a0adc3134025804a045c03180cf03821fda067c93d08a6272c082810f07b605ec28780cf007a189a031c91305c20bfc0314117804a045c3e787d308be0a843da4117804a114c1ed817b0a1e0bbc08b87d11342087435c81050fa2033e1b1845d073e10e41dd80ce822f078c0964025804a0b84087821b02a2045c0b7870b0eee1fcc0ae87ac82df043c0de87070ee61fbc0b5c7a902bb02d40d44151804a0964053813b8d7204144f8884908aa043c1448579120e15fa012c0250f9e1f4c24484090f6900960968259025e00943db412f934221242c5849508aa05ec22f88f313d2079427a828310fe0e040ea412d807a184a08bc629037a1892088c2bb035d041e287844a81f307b411b82df0e1a006c1b340e3809a052206ec31f035902ee21f883881670e9c2b9401d803a1482052c1b70a55027611d89a48133092c0b7408f872209a4369402d805a12f2045c51108d20e62035c2e9062e03e2021c0430b7901a6243811080cf11ac17081cd035623a2031c241062900de05e846b0662168c15d812d025e01a41498037044d00c60018732801f03bc4ae40038006003c018832b00c5017e02f85a280c700c401fc1f70fa100c60188735031e000a018c7d1007e054c03582af0062171445d88c9007e054c035808b00c61474001882f05da12e403382090a0a227c16282ad04e1022e0a5862080cf048c001806b007e054c033825280d7018c00186b30fa2018c166800280c7029c3e880630472000a031c7d100c61ef4018803f0f361ab4220806b03ee170a035c77d0d5a03f416c818b0a8e15ac1aa406788c612fc24d8067082227b41fa83430529019e231833907f610c41db82110335018e3e88763061a1df401f8153033a0bdc01886ad0b8a03f41b9835e807f000c007816b0e36000c11e8909014d003e04e84c3001d00c604c8002801703fc21f881680071c6c001800b03e5003e22885a680071c6c19580030062003c322403183e620fc01880750e3500c649b80e301ba07cc38d85c108aa041c2058395067a1c8a007c6cd036a1a42001c00306561f440fb800383e6000c38d800b854a20d2001c0030eaa002c00187088017002c007823b000600c4287867d0f56049401f85c10d860b6c2da87f10036019c317403f84761fb400d83eb0d860b6c286819f0882022c2da85490fea1fc42c1820f06c20daa007c003001600c4007867d034e1dd43d58125007e170436182db0b6a14743f8403f824a1fb40e286c308aa11cc35c81070fe203ec05d85d1034a1fd422b834505020e6c2c540318016003c341800b001e0a7c12682f905c6000c287867d0eea07ac44480310d860b6c0e287ed08a200fc2a1855f02621fc427681f904e500fe3ba854d02ea0ccc05987f50aae00fc0524031853e143c0bd8291126e0814464400f814e002e3e8800383e6000c3a186d50c9604ec34c851d0ea203fc005873d05ea049413f400b8a3a04ec32586d5053e140420687530016049c456400383e6000c007813b0a3a00c431d868d0dfe04c407f854705160f5c23280630dfa07140a786d6806307cc0078003006201ac23280630a3a04ec0a7869105b6023c0e281e70b961daa047c7a50b961f9a035c00f00d6003c00181f305fe0ba423489df0536148c267851709021322018c51d02d6196c33a84510a3e1132007c00303e61bb4007876300620d2c3de403184ae198c3cd80310f92135c0eb87b28063115409282f50ba205441b980310f86153c07d841d0762104c27584ed0aee0f640418326801f1bb433180030f3604940f9850f08d2003c04787c90296174401887c3076220542cd400f8cc61e6c09282f50f7a0714356800f0f92045c3e1843d0d7203ec0d2815d082e0f1429e400f8ba214743e1400383e60ba4126871b053e04ec28083ab030a002c11d83c7023e2754007800303a507ce053871a82df13f4296816e814b118c1d0855709ee0df41a283de811f1194228850f06c60e8413680a50176023c485837b096e07cc155426d88ca11442878363074226ac27b80a5064a0d14047837b0422126c1db826d08310fb62aa8982869711a405f834a87bf023c48543d78dc2190c382434b89ae0d2a019c2ef08aa1bdc01941a991f612d40d4416f85b205ba1afc5010f910c360fb86ec859b20bc14c42578d5a1d0c0e287e283e7133c1608211093607ca0f3c73d038a1d6a0cfc7090f561d541af850c800b0014322864102d6079c0cf84370b6205f40fe820d0cfd093e1d1824e841b116c28784470bca083424941fd8a5213641c583ed08f1067e0cf83d703b60fe20cfc1e708b6067c35f41e783ce095c33841e784ae079c0fe83f90cfe10dc22185290716) (ReplayFast.packedGroup 6 0x76c045811d0df5022e06280fb03b6151c2c485430a9a005c00681070116147433687db01fe10fc1df84170a7e055a045c0c501f6076c0458788826f16a406240fb81f600cc2a1854d026e1c9c06286f9029e1d9c1de817e82af1af4078413781f600cc045854705161e1c35e80f1001a041c37c87d9024a139207dc0c501cf1c9c21b85b103fa039629480170e2a034a045c08b0a8e0a2c06280970133076c3934097818a005c00681070cd61f741328123024e16c437c408b818a116c006810705b2151c2b58017011603c412580e7012e0d5412f866701f60ff429283b5128e0dbc335409781e2005c006810706aa0012045c0c504b2005c006804102de046c00f88910a06079426682e3088e0482020c375018900ce0628185002f031400b83750066100c219847902ca010404582a50ace232c49a801e8117005c2198165018a100c01983750a29010617c82a3043604dc0b88075057a05cc14b80e50b49005e39380c50082218c0b282a313ce005c12c83c90af9010600b80c501e201041e481db001a041c39880990fb10106062862f02d6059200bc01702ca010404589e70f0d022e3c280170db2059406280f10c5e17441e48782802f031417e801712f61e1a020c6bd0ace18ba01dc0530c010036006803b037a1c9a01dc00d007617040ab400d801a00ec3d981950f6d003630687b30076114c0bd845d073e05d40b286e709221edc288814f0396022c04b875d00821cfc1f0800d002100ee01d80c582ba1f8201dc9e100761f94224828902f614440de845f0396183423b851b0a46005426b838b070200143ae859f08721b9c1d883e1016a068c398403b93c200ec0e585e2807705a449b808313c21124144803b0f6e1f5c3ed861d023a10f437d807911ce03143b4418b848a12341234185838200120bfc3750fb905e63b387b5009e186a0bac39f03e905be07d83cd0a6505ae00b87e482d3059400087b680d701ac35d80850e99041e35385ab0d69019e033822509d2197200cc20b003103c63cf87950f42076c3d140c788ba111c06380f1020e0e34053415d807a000c30c4157807a1862021c24d05f2010a09cc2dd094503c64f88467072e11bc0d640bf85ea05e42ba81e903b101fe03f83c2813b0c0c27481af027203c2027c23b05f60c5415f815705f608ec05f83a7009e02720abc2fb0476055c03a8315051a05720acc88702b2213a0b0c1591099057615f899c80d301a44d841578062136417d823b12761cda099c447000504b622283630d1102e61d185fc814f002412780b10e4d02261fe8365038e2312035c087011202e2004c03d007e184c053800902ae04b4001806b0012053c1d2406b801204b4099805900d504b601e812d0c4904ce25f82c8825b07dc004c00906561f42004c627025a04cc00080090d8606ec33e4133886604cc201815c8267058423c816110ee04cc1c384d1084217d20b0c43302bb0ad4096415783ee04b20a0c8a510aa055c447413f838200c209dc0310b521f4a084c10902170e9c018410988f200c2061c0310b5208f406440c18846254a05ec447091d00fe195803e80a7030405e80528183000c3f040b7893a11842248599021602dc1d640bd874e02f423c40b98d321a5434e81db0d35019e0be8225101e0302006c2f7016a0fb42d0400185fa0cc4006839d00020cd4312400d873a00f2000c32b00220034061827b06ee02e409d82e100ce11ac2528001032502e617e82e106260bf44ed82e105fa030c084832b073a165c1e080b90c0104ee061832b0022003417e82e10cba07344cb8611035d04260cc813b083e208a061c2fd13b60cac008800d027204fc2ce832b0022003409c813f0c3e00141ce83ff0212030c2db8141132a1034119829f02a21334430815b1135030e09f839d01860c8c053413b832606640b1832880030bf44748001035d02e6066809105fa027c05c8011001a272c38b841f0642208c0a6813b03fe065a0a8c40d0a2904ee17e82e102f604ec47481af01ea00041698425139504ee17e82e1083e10b40bf89ca826b0b6c2dc412f87fa124208ec17d002e16c41068436821f1abc04387be821b0d741ad84050455034e22f80d308f103760a787d2805301dc06d8028817b116c2d180bd023a11da029c461074e014c23b40d3881e110c23b40c98f6a037406486650f9e0ebc3e5810d080a043c3778127025e034c3578595036a25e445140d38f9e0ebc069412f8192199408687cf080a1f1408786ef075e04bc06986ae825f06d407f888a822f117c197410f83ee1f4a086c4830f9d03763e783af0bb9034e3e780d308be1f4a069c9330f9d033e1d18944819706d40c440c98bbe1f3a050c4490ab5018e2d48002804300340088877004216fa019c45b0806124a00cc12d002b112400685f50021003600a800d06da005447c825900650056217800d002a0b8417d83cd062605a4480401587b600640318509085e003406482a9003e005447b4019801a10bc00c80630fa50066180844902f60bbc4d086b913e221242c58105092a13d412a851303da07c411a80190196244409a40938382132a031c14f001b003403188f90142024c0de87588143018c04981bd001a02844f288f9073a043c36f878f02ba1dea050c06311f2003430581c10275024e0498063001a23e43c0409380c6))) (q (q (ReplayFast.packedGroup 6 0x31e063803082db2564018412d825a00c2027c04f0061047608e803081830304018410d821a00c2067c0cf006105ae2e4803082d30d6401841678bfe00c20b2c5e5006105860de803082bf1774018415d860a00c20abc3090061008e011803082a30e4c018414f86ca00c20a0c42b006104de2c88030826b0f3401841318b7600c2097c8f3006104ae1118030822f26d40184115851200c2089c57b006104462798030821f261c01840f383b600c2077c94d006103a64a0803081cf116c01840e187fa00c2066c405006102e62008030816f117401840ab888600c2050c3a90061027e1d18030812b11dc018409188ea00c2046c4710061022622280308103018c114407f842600c203dc0b9006101d62ed803080bf2514018405b920200c202ac2dd04ed011e405815e808304a4372403f8062112405b8944807b033401e8041085d00f622a82e10a32143c066817b007a09ac1e681bd002a27c42988075127620fc17c845d128a11d41d183cf00b6043c2bc840f03be03cc1fd40198f86111c00c825b0f8d00663e380630c1e1f0c01f80bf0032197c0dc82ed04ce059c184879705e21d7c09280b50342154c29c84c705e500fe05f87c300c6183c17686a90f8e07ec18487b901b21d7a01dc37107cd00de185805e8043015400b40098012011c2178175001300040048037003211842248021011221ec4868095011a0c7c0884037801200f401b86008013039c00480a1007600fc07080090142044c29782e7043a11240bd8091004a17a405584a511d6243c03d82cb07cd00fe004852f022d00ee04980810075002603f80010012033401f809f054e22ec070c0010315027e004807f007e033400083030a6e0804074403f807a002603f80010012024c0704009801201fc000803f013e0ac40008545117500fe30084490012125c01f89ff004a25a42c081b1072e25bc486403f82561802004c00909c600fa074c247117d002649b807f007e1544227800902a100fe000803f0a8a000403f8388807f03a401f40e191760a14153407f81c20244073802501de01fc22485e9032204c400280010562039c0488001025e081c0fa40ef8122039c012844908c200040d885af075a127c48685f7047e27fc29d82a7029a05dc1fe88ea804b11242308024814f1b24073407f8266039c224846108ea21ec077807f014e0eb203fc21d05860aec2308449075a21ec0be842b00fe164a053c44908c211d408a80cf0716029c207413383ea039a098c131009a0d4440e887a826311844a781af00960aec40f40e181ce11242f0849f043a243405980e1061e08b44a740b381ce024c059412f90b2056c44940918062138c048809f05d61124486842b0616000438f412b841600042fd411780020aba087c37f07ca0c72083c18f11e61c72074c09301d1032601884090019024e03180930191014e243847d090a014a082c141020a056c0aa8850820b058444240fd81fe040434240fb8d8203f407cc78d01fe1a8a078c4490061039e01e803f0c0103960c2803081a703dc0a340a9815a07b405440c393c200c2049c0630656024c01880c30d9e1c3c4f0869301a6191c2ef872481a706d40e281c10e5503460e08030812700c411d809304461c4a049c0630062030c04940cb88da018204cc401013103161d1833906ad02fe37487010dfe076c381407d891601f205ec60111e602de1d1800c81630e8c2e74061933602c418d859f00c2258204dc52908f21f7c1c2842107e502662c883a3059d025e23c803080870a7c021408b821e01e2044c105016d020e160800280f3032430a406187de137a001c0bd0005017e1e8800280a724fc04d83468083070403c403b850a017c0594003800610ba019c133088e10ba018c03d0062180200bc35b001b1c64020803302ca003408380170cd206ec01d4041808200cc0b280e50e4d0106020803300120592020c03302ca0bf423385b302fa047402983cb00820f8c09640538066059408e8017001a041c00281bb00a6186a020c5110fc900ce06280e70066026406240338066010407d808b018a0034083806105b2149c0b680fd082a11043ec81870faa020c06981350e920b7c065876705f608dc0f6870d01a208540e48203049209742b4856f017e1504078809701f2116c1188088819700cc045800d020e018429384410faa05b43ec80fd01f6032c06240d38066022c006810700c2149c22087d502da1f6407e80fb018a05e4065c2f7025e0dcc3ee40618f0e010606280170082018400281170cd9018602080c50d7a03c407d8125026e005c3f280cb031e0182065c3a701a5018606284d905ba010409b806108b60cbc26588a5135e235a030c31305fe1f92020c0410116031400b800d020e01840ed80cb0c3a1f6c07f81310b1e1d2c0fd87d68197003408380050cce17b40fd83dd0c91018602080fb0116031400b800d020e19ac30d87d9101203fc09880cb0566163c3a480830faa1f9426c852909420f4c3ee84f900c1010635e812b008218ba095c0c509b214a425081db01e203ec00b837512a21cc40a5812b114d03ee07d86f880c3018410940fb802e18e4045800d020e053c36c851d0dea03fc09886d103f61bcc2c780fa829f005c31c808b001a041c16c852701fa11040c386f303f61b4404280fb826e17e2045c0c501f6) (ReplayFast.packedGroup 6 0x125427380090de20064041807900b2016c1f0801c80330014005801500121bc4068803505d2055c0ae80371092139c2c5849500f213540c28281094e003404f8020802b002c00380050d0e00dc358400b800a001c005868702f6034401980151092162c4f481e5037e188c08280e70b5a0e0402f4015800a1bc4005c50f0066002c00a80df123e043c1c180c0801705f4287803301961ac4003c00b004a0034013804901ca001c00c80e302021f1a00cc747010a003407287c102a201043e34007801600340138049000e039408081510031002e01280270092001c07282d505b20b6c092816f0f021d1c27684c300321f040058090804b00340128006804f003404f8177000f1f4c0068167000a1bbc185800d000e03940c1802702a21f1407f8005013e07bc377888b117a05040ff80a3011621aa013c049001a02bc00286ef02fa001c07283b30efe009c3ce872f02520acc032401b81ca03fc02380ba800f001c00d80e30019006e3a28085030602b426580c310e5001e002856301ca1bbc3e287d30b6a1d1421f812300da03b2002c007007e001434940078066030c02f4005801a001c002809f030d00160c1808d02ce027c0c587310036027c03f80d9030602c4002804f00d621aa00dc0d10995001e0688087001a02d4395817f000a021c00380c708b2013c0a880a50ed9001e220817f000a027c04380d90306067411b82fb00361cc40938181008a098416b829f000e02a200dc23700360bec0f682df02fe027c19c80c900c608bc21a827d05a5032611b81ed05be045c00381330432131205ac00d01a2021c05a872b0eca029422c80c6816b034406e8087801a00cc04f812f026e032406680b9000a03ac47380870ee2033c3f5408781b2013c07785530a721dbc05a87e9010e035a077c0f90edd03ae00c804f0091031e0b387308147028c19680ee816f000405b40218c460844063802101d502de0b0870a80f308442d6406180c201e2048c73900f1020605b80808097012c048407b80f601e201ec03d00f102a602580a8813b02dc04e406b80d601e209fc04b13b9023e04780788277012c4e74133816e161a08bc04b0539044e02582208223012c14740498096012200ec0b7003902960528078821f02dc0d9410b8096087a084c04b06a101c60258070820f012c18c4105816e0a0a07dc04b066d035e06b807881f3168403c40ed8b0a01e2075c04b016e2612074c0b7021d039e05b887e80df012c0374085810a01e205ac0b500f1021e0438078815b012c05640e5837601e206cc1b700f1033e06c807880e7012c0394079809601e430240bd8172003203cc04b00f203cc30140798096185c03c804b0179009604f812e803f0094067801e804b012c01240a1817205141a04095816e0224050809481c702dc08840538066014a02bc17f00ad013e0da804e802b005423740df802a037a070c17f0b8d036e05c84fa80c7027c03140c7813e0cea059c0b9131d0056025801480cf0c1c033408d80960344056406581fe09fa030c0b704b205fc08d84cd01f2019440988111132226c046889103721b14030868e80cb096407c84cd02fe046c0dd8890800709bc0014023869a008a020c1890a8e16242a4858308820dac20e80ff077d007e064840e80231424032801f007605fc020804b00220ee40dd80e680cb14240bf814b00ca14240bf814b1161019604f8065116501de03b80fa8127012c03880e28103012c05583b507a9018e05c8428809f0f4c1598100809704fc08580930096018c097804f01d603b4003871c80c704fc085804b0126013c07580ed000e04ea025c407009602ca027c00d00970424085834f01b6013c0258108809f018c1b4815b0216024c04084cb018e063c027898111e1031e08581070fa5012e1a9810b018203a4031872a807705fc072402180960082012c0c90002009435087d2804b04cc07089f1126e15b401d80c70049040e019816a8203098c05d4029818600a2057c1510f89025e26d811281230124098873080ef0404081862a80cb03240ba40458efe00a600980ab022e1e4a009c02902fe196408d80f90d461334448817f00261962014c1610f25004e0da81bb0dba0cac305400780be03c401480ab02fe01dc00982dd05be01942b080af000e01140af8148808b02dc0b2805f015613340bf80050122224402f80ab01e205fc00280b702ca03e2009c05f01e200a4055817f016e059403b8045015a02bc0098093062a132c04b40918122056204bc17f05f2264c0828004808b017c07880290156025c473884101260c54163804502f208ac10b404581260c5417c818f012e005c1c780451205057e0af800c8317033404b41878066017a0c2c49509b626c414c850a82ff032406ac0970187027c006407b81aa007a008c0c3002100ee03d80f102fa042c0ee803a8083049c020417986f203344d440d590ea035442f41778066008a07dc0ff0d09036e06080da81f303e412c810101f505d6207816d819a003206dc0db02d9056e085809311dd039e31880e70d4905561da84fe824300cc0904125806624fa073c129024a1a2a048c15b02aa214a018c0e709a210840484025804a00c2083c10700610316062803081330264018409b813600c2058c0b1006105ce441803082e31f7c0184015802a00c20b7c9050061)) (q (ReplayFast.packedGroup 5 0x4d4000834900be0224030810d0a960154009400581aa002400280bd0021001600380f3000a1b3a004c00f002a001c004811d000604d4030800a802b001c004814304f6165c08e817d0006054c16e829f027209342ec82790522019c00a807d0875002600280bf000e000c09a80090d02001400c800301ca223400680b90d8e0ecc3654019800a001c001813501f9002635e80068007000c0a980090236003e055816d022900260028009000d000e00280070006002601e80b6800700340a880050012003c137804b0006001c14f800d02a616540b1827b0dc604a404f88ae801f003404a8153000e0b744b88009001a05442ca8979001e0b5c021801101e60ae44ef84811382027c47a400f801200340a881530216001c16e8971001e03cc0988053002226c402b400f800a023c2658870801300340a8800102a60024007816880130004004803902d100260a9815501b5000600c8151000a000400380090262006c15c870a8037001400080bf000e002400e8135003e012c0028007001204c4000805d00361a3a00fc005000e007409a8001017e002400c81530172007c03b889a803f006405c8001000e002400e815300e209d40a3809b02a601c40008007003a002413a814705ba006405c801f005a0944283833f0061007e000815300e2051c00c80b900de0144018401d8002054c038800700320444084802b023204ec09f81610b7a0264008400982a6002400c80b90102007426d801f08fe031200fc0190206002600e8019001202ac066801f004205c40344021803200240668172803f001c00e809705f2136c000815305ba0a7c01080930b790026003801d012e0be426d800905ba007c2de829f004312a44ef81c30621007e003801d0012025c0008153009a07440838138801327a4004401d8002054c00e8093003e001c00082b9003a004400c811f099a00cc074401f8032027c0c58018803b006400e814f069a062a00ec01d003202e400f83f703c2008a00fc0010032054c06980b2803b006400380a1003a133408f813d000e0a7c16e8153007e041c07089d6803b006405c8007007a04ac0bb8495069a0fdc1f8813d09ba038427a813905a209e200cc15300e5002626681e505c60482000c15300e60024003811d0002027c0c5806080130064004800705fa209413d815302da02040848107027203ea004c009000d0066003859705fa209413d815300e6042409d8107005e001c13d8153001604e4062865c8017001c08e8012801304740144007801a054400280090dde0024003800b0d5d005617285d9039e0272005c0f1003e029a004c005002a002c019858b1092) (ReplayFast.packedGroup 2 0x76030c03a8007000a09ec004815305fa209406a800d0172053407b859702fa00040058017071e277c09680d5001a02e4004850902a6001c00282fd104a09ec0a68003026a0004089807a8017001c002827b0012054c17e882501aa003405c814d01ea1974066811d0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15311 : (runProg 6 (evenMask 217) (s15311,get4 s15311 0) p15311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h52 h56 h60 h64 h80 h84 h103 h120 h124
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u56 (R u52 Z2633 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2639 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2645 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2646 52) 56) 60)
  have u55 := (R u64 (R u56 (R u52 Z2845 52) 56) 64)
  have u54 := (R u64 (R u56 (R u52 Z2851 52) 56) 64)
  have u40 := (R u64 (R u56 (R u52 Z2857 52) 56) 64)
  have u24 := (R u64 (R u56 (R u52 Z2858 52) 56) 64)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have good : Claims4 f s15311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6030,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1125,Z2273,(R (R (R Z4794 u20 20) u48 48) u84 84)⟩,⟨⟨Z244,(R (R Z7116 u24 24) u59 59),Z244,Z244⟩,Z1388,(R u113 Z2508 113),(R (R Z5057 u20 20) u84 84)⟩,⟨⟨Z475,(R (R (R Z7810 u40 40) u54 54) u59 59),Z475,Z475⟩,(R u93 Z1590 93),Z3044,(R Z5296 u62 62)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u103 Z2006 103),Z3644,(R (R Z5607 u32 32) u63 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6402 u24 24),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1172 u24 24) u55 55),(R u109 Z2314 109),(R Z4892 u62 62)⟩,⟨⟨Z291,(R Z7298 u80 80),Z291,Z291⟩,Z1442,(R u113 Z2612 113),(R Z5117 u36 36)⟩,⟨Z511,(R u113 (R u65 Z1701 65) 113),(R Z3258 u128 128),(R (R (R Z5376 u20 20) u36 36) u84 84)⟩,⟨Z745,(R u103 Z2060 103),(R (R Z3986 u20 20) u84 84),(R (R Z5670 u36 36) u62 62)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6674 u54 54) u55 55),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1250 u84 84) u120 120),(R u45 Z2338 45),(R (R (R Z4941 u20 20) u32 32) u84 84)⟩,⟨⟨Z340,(R (R (R Z7432 u24 24) u59 59) u80 80),Z340,Z340⟩,(R u93 Z1487 93),Z2779,(R Z5176 u62 62)⟩,⟨Z556,Z1800,Z3437,(R Z5458 u32 32)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2165,(R Z4216 u36 36),(R (R Z5724 u32 32) u63 63)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z6866 u44 44) u58 58),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1335,(R u109 Z2412 109),(R Z5006 u32 32)⟩,⟨⟨Z392,(R (R (R Z7484 u55 55) u59 59) u80 80),Z392,Z392⟩,(R u93 Z1529 93),(R u113 Z2934 113),(R Z5253 u48 48)⟩,⟨Z593,Z1871,Z3528,(R Z5536 u32 32)⟩,⟨(R Z983 u84 84),Z2218,(R (R Z4584 u36 36) u62 62),(R (R (R Z5781 u36 36) u48 48) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6110 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1134,Z2286,(R Z4833 u48 48)⟩,⟨⟨Z263,(R (R Z7190 u24 24) u80 80),Z263,Z263⟩,Z1393,(R u113 Z2513 113),Z5064⟩,⟨⟨Z492,(R (R (R Z7846 u54 54) u58 58) u59 59),Z492,Z492⟩,(R u93 Z1594 93),(R Z3048 u124 124),(R (R Z5306 u48 48) u63 63)⟩,⟨Z693,(R u103 Z2011 103),Z3710,(R (R Z5616 u36 36) u63 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6462 u24 24) u40 40),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1179,(R u109 Z2318 109),(R (R Z4903 u62 62) u63 63)⟩,⟨⟨Z295,(R (R Z7341 u24 24) u59 59),Z295,Z295⟩,(R (R Z1461 u84 84) u124 124),(R u113 Z2616 113),(R Z5141 u32 32)⟩,⟨Z522,(R (R Z1735 u36 36) u50 50),Z3333,(R (R (R Z5385 u20 20) u48 48) u84 84)⟩,⟨Z750,Z2067,(R Z4082 u36 36),(R (R Z5700 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6683 u54 54) u59 59),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1254,(R u109 Z2359 109),(R Z4956 u36 36)⟩,⟨⟨(R u103 Z346 103),(R (R (R Z7439 u28 28) u54 54) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u93 Z1491 93),(R Z2783 u120 120),(R (R (R Z5198 u20 20) u36 36) u84 84)⟩,⟨Z560,Z1846,Z3455,(R (R Z5471 u36 36) u62 62)⟩,⟨Z883,Z2175,(R (R (R Z4274 u20 20) u36 36) u84 84),(R (R Z5738 u32 32) u48 48)⟩⟩,⟨⟨⟨Z174,(R (R Z6934 u24 24) u80 80),Z174,Z174⟩,Z1344,(R u109 (R u103 Z2422 103) 109),(R (R Z5016 u36 36) u48 48)⟩,⟨⟨(R Z403 u80 80),(R (R Z7625 u54 54) u59 59),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u93 Z1533 93),Z2989,(R Z5261 u32 32)⟩,⟨Z607,Z1924,Z3563,(R (R Z5550 u36 36) u63 63)⟩,⟨Z1042,Z2223,(R (R Z4735 u20 20) u84 84),(R Z5801 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6222 u58 58),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1139,(R Z2294 u124 124),(R Z4853 u32 32)⟩,⟨⟨Z281,(R (R Z7199 u58 58) u80 80),Z281,Z281⟩,Z1400,(R u113 Z2519 113),(R (R (R Z5083 u20 20) u48 48) u84 84)⟩,⟨Z499,(R Z1654 u128 128),(R u109 (R u93 Z3147 93) 109),(R (R (R Z5335 u20 20) u48 48) u84 84)⟩,⟨Z714,(R u103 Z2024 103),Z3756,(R (R Z5645 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6478 u24 24) u55 55),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1196,(R u109 Z2322 109),Z4915⟩,⟨⟨Z299,(R (R Z7375 u40 40) u59 59),Z299,Z299⟩,(R (R Z1465 u84 84) u124 124),(R u113 Z2714 113),(R (R Z5147 u32 32) u63 63)⟩,⟨Z544,Z1761,Z3352,(R (R (R Z5406 u20 20) u62 62) u84 84)⟩,⟨(R Z774 u80 80),Z2083,(R Z4150 u36 36),(R (R Z5711 u32 32) u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6774 u54 54),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1287 93),(R u109 Z2363 109),(R Z4974 u48 48)⟩,⟨⟨Z355,(R (R Z7459 u59 59) u80 80),Z355,Z355⟩,(R u93 Z1496 93),(R u103 Z2829 103),(R Z5212 u36 36)⟩,⟨Z564,Z1855,Z3463,(R Z5489 u48 48)⟩,⟨(R Z930 u84 84),Z2180,(R (R (R Z4296 u20 20) u48 48) u84 84),(R (R (R Z5746 u32 32) u48 48) u63 63)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z6987 u28 28) u54 54),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1354,Z2472,(R Z5027 u62 62)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z7663 u24 24) u40 40) u55 55),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1553,(R Z2994 u124 124),(R (R Z5267 u32 32) u63 63)⟩,⟨(R Z614 u80 80),Z1954,Z3570,(R Z5576 u63 63)⟩,⟨(R u93 Z1082 93),Z2236,(R Z4749 u62 62),(R (R Z5846 u48 48) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6302 u24 24) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1145,(R u45 Z2303 45),(R (R Z4863 u36 36) u48 48)⟩,⟨⟨Z287,(R (R Z7269 u40 40) u58 58),Z287,Z287⟩,Z1408,(R u113 Z2555 113),(R Z5097 u48 48)⟩,⟨Z507,(R (R Z1658 u80 80) u128 128),(R Z3206 u128 128),(R (R (R (R Z5363 u20 20) u32 32) u36 36) u84 84)⟩,⟨(R Z721 u80 80),(R u103 Z2028 103),Z3866,(R Z5657 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6550 u54 54),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1230,(R u109 Z2328 109),(R Z4927 u36 36)⟩,⟨⟨Z331,(R (R Z7415 u40 40) u80 80),Z331,Z331⟩,(R u29 Z1483 29),Z2769,(R (R Z5156 u36 36) u63 63)⟩,⟨Z550,(R u103 Z1796 103),Z3395,(R Z5426 u48 48)⟩,⟨Z782,(R u109 Z2122 109),(R Z4184 u62 62),(R Z5718 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6818 u24 24) u28 28),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1307,(R u45 Z2395 45),(R Z4989 u62 62)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z7470 u44 44) u55 55) u80 80),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R u29 Z1506 29),(R Z2835 u120 120),(R Z5237 u36 36)⟩,⟨Z570,Z1866,Z3489,(R Z5520 u63 63)⟩,⟨Z936,Z2187,(R Z4402 u48 48),(R (R Z5772 u36 36) u62 62)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7053 u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1360,(R (R Z2486 u80 80) u128 128),(R Z5042 u48 48)⟩,⟨⟨Z455,(R (R (R Z7725 u28 28) u54 54) u59 59),Z455,Z455⟩,(R u93 Z1580 93),Z3037,(R (R Z5275 u36 36) u62 62)⟩,⟨(R u45 (R u29 Z634 29) 45),Z1969,Z3620,(R Z5593 u48 48)⟩,⟨(R (R Z1117 u24 24) u54 54),Z2240,(R Z4774 u36 36),(R Z5970 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6042 u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,Z2275,(R (R (R Z4797 u20 20) u62 62) u84 84)⟩,⟨⟨Z247,(R (R Z7165 u54 54) u59 59),Z247,Z247⟩,Z1389,(R u113 Z2509 113),Z5058⟩,⟨⟨Z478,(R (R (R Z7813 u40 40) u55 55) u59 59),Z478,Z478⟩,(R u93 Z1591 93),Z3045,(R Z5297 u63 63)⟩,⟨Z671,(R u103 Z2007 103),Z3672,(R Z5610 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6450 u24 24) u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1175,(R u109 Z2315 109),(R Z4893 u63 63)⟩,⟨⟨Z292,(R (R Z7299 u40 40) u80 80),Z292,Z292⟩,Z1445,(R u113 Z2613 113),(R Z5125 u62 62)⟩,⟨Z512,(R u113 (R u65 Z1704 65) 113),(R Z3260 u128 128),(R (R (R (R Z5377 u20 20) u36 36) u48 48) u84 84)⟩,⟨Z746,(R u103 Z2061 103),(R Z4012 u36 36),(R (R Z5671 u36 36) u63 63)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6678 u54 54) u58 58),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1251 u120 120),(R u109 Z2356 109),(R (R (R Z4942 u20 20) u36 36) u84 84)⟩,⟨⟨(R u103 Z341 103),(R (R Z7435 u28 28) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u93 Z1488 93),Z2780,(R (R Z5186 u48 48) u63 63)⟩,⟨Z557,(R u103 Z1808 103),Z3451,(R (R Z5459 u32 32) u48 48)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2166,(R Z4234 u48 48),(R (R Z5733 u32 32) u48 48)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z6876 u54 54) u59 59),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,Z1336,(R u109 (R u103 Z2419 103) 109),(R (R Z5007 u32 32) u48 48)⟩,⟨⟨Z395,(R (R (R Z7486 u58 58) u59 59) u80 80),Z395,Z395⟩,(R u93 Z1530 93),Z2942,(R Z5256 u62 62)⟩,⟨Z594,(R u109 (R u103 Z1899 103) 109),Z3531,(R (R Z5537 u32 32) u48 48)⟩,⟨(R Z984 u84 84),Z2219,(R (R Z4588 u36 36) u63 63),(R (R (R Z5782 u36 36) u48 48) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6122 u24 24),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1135,(R Z2289 u124 124),(R Z4836 u62 62)⟩,⟨⟨Z267,(R (R Z7194 u40 40) u80 80),Z267,Z267⟩,Z1394,(R u113 Z2515 113),Z5067⟩,⟨Z496,(R u93 Z1595 93),(R Z3049 u124 124),(R (R Z5312 u62 62) u63 63)⟩,⟨Z694,(R u103 Z2013 103),Z3715,(R Z5633 u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6464 u24 24) u40 40),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1181,(R u109 Z2319 109),Z4904⟩,⟨⟨Z296,(R (R Z7345 u28 28) u40 40),Z296,Z296⟩,(R Z1462 u124 124),(R u113 Z2617 113),(R Z5142 u32 32)⟩,⟨Z531,(R (R Z1736 u36 36) u50 50),Z3335,(R (R (R Z5388 u20 20) u62 62) u84 84)⟩,⟨(R Z771 u80 80),Z2069,(R Z4084 u36 36),(R (R Z5701 u48 48) u63 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6684 u54 54) u59 59),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1255 29),(R u109 Z2360 109),(R Z4961 u48 48)⟩,⟨⟨Z347,(R (R (R Z7441 u28 28) u58 58) u80 80),Z347,Z347⟩,(R u93 Z1492 93),(R Z2784 u120 120),(R (R Z5202 u20 20) u84 84)⟩,⟨Z561,Z1849,Z3458,(R (R Z5472 u36 36) u63 63)⟩,⟨(R (R Z906 u20 20) u50 50),Z2176,(R (R (R Z4276 u20 20) u36 36) u84 84),(R (R Z5741 u32 32) u62 62)⟩⟩,⟨⟨⟨Z176,(R (R Z6938 u40 40) u80 80),Z176,Z176⟩,Z1347,(R u109 (R u103 Z2423 103) 109),(R (R Z5019 u36 36) u62 62)⟩,⟨⟨(R Z404 u80 80),(R (R (R Z7636 u24 24) u28 28) u44 44),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u93 Z1534 93),Z2990,(R Z5262 u32 32)⟩,⟨Z611,(R (R Z1948 u40 40) u54 54),Z3566,(R Z5567 u48 48)⟩,⟨(R u29 Z1044 29),Z2224,Z4736,(R Z5806 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6224 u58 58),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1140,(R u45 Z2298 45),(R (R Z4854 u32 32) u48 48)⟩,⟨⟨Z282,(R (R Z7227 u24 24) u28 28),Z282,Z282⟩,Z1402,(R u113 Z2521 113),(R (R (R Z5086 u20 20) u62 62) u84 84)⟩,⟨Z502,(R (R Z1655 u80 80) u128 128),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5338 u20 20) u62 62) u84 84)⟩,⟨(R Z718 u80 80),(R u103 Z2025 103),Z3763,(R (R Z5652 u62 62) u63 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6482 u24 24) u58 58),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1198,(R u109 Z2324 109),(R Z4916 u48 48)⟩,⟨⟨Z300,(R (R Z7381 u44 44) u59 59),Z300,Z300⟩,(R u29 Z1468 29),(R u113 Z2720 113),(R Z5150 u36 36)⟩,⟨Z545,Z1762,Z3357,(R (R (R (R Z5410 u20 20) u48 48) u62 62) u84 84)⟩,⟨Z776,(R u45 Z2084 45),(R Z4152 u36 36),(R (R (R Z5712 u32 32) u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6776 u58 58),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1292 93),(R u109 Z2364 109),(R Z4977 u62 62)⟩,⟨⟨Z358,(R (R (R Z7463 u40 40) u54 54) u80 80),Z358,Z358⟩,(R u93 Z1499 93),(R u103 Z2830 103),Z5213⟩,⟨Z565,Z1859,Z3464,(R Z5494 u48 48)⟩,⟨(R Z932 u84 84),Z2182,(R (R (R Z4306 u20 20) u62 62) u84 84),(R (R (R Z5752 u32 32) u62 62) u63 63)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z7011 u40 40) u54 54),(R Z192 u84 84),(R Z192 u84 84)⟩,Z1355,(R Z2483 u80 80),(R Z5028 u63 63)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z7680 u24 24) u54 54) u59 59),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u29 Z1564 29),(R Z2995 u124 124),(R Z5268 u36 36)⟩,⟨(R Z616 u80 80),Z1962,Z3572,(R (R Z5579 u48 48) u62 62)⟩,⟨Z1091,Z2237,(R Z4750 u63 63),(R (R Z5852 u62 62) u63 63)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6330 u54 54) u80 80),Z35,Z35⟩,Z1160,(R u45 Z2304 45),(R (R Z4866 u36 36) u62 62)⟩,⟨⟨Z288,(R (R Z7275 u44 44) u58 58),Z288,Z288⟩,Z1409,(R u113 Z2556 113),(R Z5100 u62 62)⟩,⟨Z508,(R u49 (R u1 Z1669 1) 49),(R Z3207 u128 128),(R (R (R (R Z5368 u20 20) u32 32) u48 48) u84 84)⟩,⟨Z722,(R u103 Z2029 103),Z3868,(R (R Z5658 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6582 u54 54),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,Z2329,(R Z4932 u48 48)⟩,⟨⟨(R u103 Z333 103),(R (R (R Z7423 u24 24) u28 28) u80 80),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u93 Z1484 93),Z2770,Z5158⟩,⟨Z551,(R u103 Z1797 103),Z3432,(R Z5438 u48 48)⟩,⟨Z788,Z2133,(R (R Z4190 u20 20) u84 84),(R Z5719 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6827 u24 24) u59 59),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1315,(R u109 Z2409 109),(R Z4997 u48 48)⟩,⟨⟨Z380,(R (R (R Z7471 u44 44) u58 58) u80 80),Z380,Z380⟩,(R u29 Z1508 29),(R u113 Z2921 113),(R Z5242 u48 48)⟩,⟨Z576,(R Z1867 u116 116),Z3495,(R Z5527 u48 48)⟩,⟨(R (R Z959 u20 20) u51 51),Z2189,(R Z4404 u48 48),(R (R Z5773 u36 36) u63 63)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7069 u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1374,(R (R Z2487 u80 80) u128 128),(R Z5045 u62 62)⟩,⟨⟨Z459,(R (R Z7761 u54 54) u59 59),Z459,Z459⟩,(R u93 Z1581 93),Z3038,(R (R Z5276 u36 36) u63 63)⟩,⟨(R u109 (R u93 Z654 93) 109),Z1972,Z3632,(R Z5597 u63 63)⟩,⟨(R (R Z1119 u24 24) u54 54),Z2241,(R (R (R Z4788 u20 20) u32 32) u84 84),(R Z5982 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6054 u24 24),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1131,Z2279,(R (R (R Z4798 u20 20) u63 63) u84 84)⟩,⟨⟨Z261,(R Z7183 u54 54),Z261,Z261⟩,Z1390,(R u113 Z2511 113),Z5060⟩,⟨⟨Z486,(R (R (R Z7825 u44 44) u54 54) u59 59),Z486,Z486⟩,(R u93 Z1592 93),(R Z3046 u124 124),(R Z5298 u48 48)⟩,⟨Z682,(R u103 Z2009 103),Z3675,(R Z5611 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6454 u24 24),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1177,(R u109 Z2316 109),(R (R Z4896 u48 48) u62 62)⟩,⟨⟨Z293,(R (R Z7302 u54 54) u80 80),Z293,Z293⟩,Z1451,(R u113 Z2614 113),Z5132⟩,⟨Z518,(R u113 (R u65 Z1705 65) 113),(R Z3261 u128 128),(R (R (R (R Z5380 u20 20) u36 36) u62 62) u84 84)⟩,⟨Z747,(R u103 Z2063 103),(R (R Z4058 u20 20) u84 84),(R Z5675 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6681 u54 54) u59 59),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1252 u84 84) u120 120),(R u109 Z2357 109),(R (R (R Z4947 u20 20) u48 48) u84 84)⟩,⟨⟨Z343,(R (R (R Z7436 u28 28) u40 40) u80 80),Z343,Z343⟩,(R u93 Z1489 93),(R Z2781 u120 120),(R (R Z5192 u62 62) u63 63)⟩,⟨Z558,(R u103 Z1809 103),Z3452,(R (R Z5462 u32 32) u62 62)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2171,(R Z4236 u48 48),(R (R Z5736 u32 32) u62 62)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z6902 u80 80),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,Z1337,(R u109 Z2420 109),(R (R Z5010 u32 32) u62 62)⟩,⟨⟨Z398,(R (R Z7510 u24 24) u59 59),Z398,Z398⟩,(R u93 Z1531 93),Z2978,(R Z5257 u63 63)⟩,⟨Z595,(R u109 (R u103 Z1911 103) 109),Z3536,(R (R Z5540 u32 32) u62 62)⟩,⟨(R Z985 u84 84),Z2220,(R (R Z4732 u62 62) u63 63),(R (R (R Z5788 u36 36) u62 62) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6150 u54 54),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1137,(R Z2291 u124 124),(R (R Z4849 u32 32) u36 36)⟩,⟨⟨Z275,(R (R Z7195 u44 44) u80 80),Z275,Z275⟩,Z1395,(R u113 Z2516 113),(R Z5068 u48 48)⟩,⟨Z497,Z1637,(R Z3050 u124 124),(R (R (R Z5322 u20 20) u48 48) u84 84)⟩,⟨Z695,(R u103 Z2019 103),Z3716,(R Z5636 u62 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6466 u24 24) u44 44),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1184,(R u109 Z2320 109),Z4906⟩,⟨⟨Z297,(R (R Z7346 u28 28) u44 44),Z297,Z297⟩,(R (R Z1463 u84 84) u124 124),(R u113 Z2708 113),(R (R Z5143 u32 32) u48 48)⟩,⟨Z539,Z1751,Z3339,(R (R (R Z5398 u20 20) u48 48) u84 84)⟩,⟨(R Z772 u80 80),Z2071,(R (R Z4126 u20 20) u84 84),(R (R Z5707 u62 62) u63 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6759 u54 54),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1281 93),(R u109 Z2361 109),(R Z4964 u62 62)⟩,⟨⟨Z353,(R (R (R Z7442 u28 28) u59 59) u80 80),Z353,Z353⟩,(R u93 Z1493 93),(R Z2786 u120 120),(R (R (R Z5203 u20 20) u48 48) u84 84)⟩,⟨Z562,Z1851,Z3460,Z5474⟩,⟨(R (R Z907 u20 20) u50 50),Z2177,(R (R Z4278 u20 20) u84 84),(R (R Z5742 u32 32) u63 63)⟩⟩,⟨⟨⟨Z185,(R (R Z6942 u55 55) u80 80),Z185,Z185⟩,Z1348,(R u109 Z2424 109),(R (R Z5020 u36 36) u63 63)⟩,⟨⟨(R Z405 u80 80),(R (R Z7658 u24 24) u59 59),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u93 Z1535 93),Z2991,(R (R Z5263 u32 32) u48 48)⟩,⟨(R Z612 u80 80),(R Z1949 u54 54),Z3568,(R Z5570 u62 62)⟩,⟨(R u93 Z1070 93),Z2225,(R Z4741 u36 36),(R (R Z5810 u48 48) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6234 u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1142,(R u45 Z2300 45),(R (R Z4857 u32 32) u62 62)⟩,⟨⟨Z284,(R (R Z7241 u28 28) u44 44),Z284,Z284⟩,Z1406,(R u113 Z2553 113),(R Z5091 u32 32)⟩,⟨Z503,(R (R Z1656 u80 80) u128 128),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5347 u20 20) u48 48) u84 84)⟩,⟨(R Z719 u80 80),(R u103 Z2026 103),Z3830,(R (R Z5653 u32 32) u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6486 u24 24) u59 59),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1200,(R u109 Z2325 109),(R Z4919 u62 62)⟩,⟨⟨Z308,(R (R Z7409 u59 59) u80 80),Z308,Z308⟩,(R u29 Z1469 29),Z2731,(R (R Z5152 u36 36) u48 48)⟩,⟨Z546,Z1763,Z3392,(R (R (R (R Z5411 u20 20) u48 48) u63 63) u84 84)⟩,⟨Z778,(R u109 Z2110 109),(R Z4170 u48 48),(R (R (R Z5715 u32 32) u36 36) u62 62)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6788 u54 54) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1293 93),(R u109 Z2365 109),(R Z4978 u63 63)⟩,⟨⟨Z364,(R (R (R Z7466 u40 40) u59 59) u80 80),Z364,Z364⟩,Z1500,(R u103 Z2832 103),(R Z5217 u48 48)⟩,⟨Z566,Z1862,Z3465,(R (R Z5502 u48 48) u63 63)⟩,⟨(R Z933 u84 84),Z2184,(R Z4350 u48 48),(R (R Z5759 u36 36) u62 62)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z7014 u40 40) u59 59),(R Z193 u84 84),(R Z193 u84 84)⟩,Z1356,(R (R Z2484 u80 80) u128 128),(R Z5037 u48 48)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z7707 u28 28) u40 40) u54 54),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1565 29),(R Z2996 u124 124),(R Z5270 u36 36)⟩,⟨(R Z617 u80 80),Z1963,Z3589,(R (R Z5580 u48 48) u63 63)⟩,⟨Z1095,Z2238,(R Z4758 u36 36),(R (R Z5856 u48 48) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6354 u24 24),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1165,(R u45 Z2306 45),(R (R Z4867 u36 36) u63 63)⟩,⟨⟨Z289,(R (R Z7285 u54 54) u59 59),Z289,Z289⟩,Z1412,(R u113 Z2557 113),(R Z5101 u63 63)⟩,⟨Z509,(R u49 (R u1 Z1675 1) 49),(R Z3208 u128 128),(R (R (R (R Z5371 u20 20) u32 32) u62 62) u84 84)⟩,⟨Z724,(R u103 Z2057 103),Z3875,(R (R Z5661 u32 32) u62 62)⟩⟩,⟨⟨⟨Z87,(R (R Z6610 u40 40) u54 54),Z87,Z87⟩,Z1241,(R u45 Z2334 45),(R Z4935 u62 62)⟩,⟨⟨(R u103 Z335 103),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u103 Z335 103),(R u103 Z335 103)⟩,(R u93 Z1485 93),Z2777,(R Z5160 u48 48)⟩,⟨Z554,(R u103 Z1798 103),Z3433,(R Z5449 u48 48)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2136,(R Z4212 u32 32),(R (R Z5720 u32 32) u48 48)⟩⟩,⟨⟨⟨Z141,(R (R Z6832 u28 28) u44 44),Z141,Z141⟩,(R Z1328 u28 28),(R u109 (R u103 Z2410 103) 109),(R (R Z5002 u32 32) u36 36)⟩,⟨⟨Z382,(R (R (R Z7472 u44 44) u59 59) u80 80),Z382,Z382⟩,(R u93 Z1527 93),(R u113 Z2927 113),(R Z5245 u62 62)⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1869 u116 116),Z3498,(R (R Z5532 u32 32) u36 36)⟩,⟨(R (R Z960 u20 20) u51 51),(R (R Z2212 u44 44) u59 59),(R (R Z4516 u32 32) u36 36),(R (R Z5777 u36 36) u62 62)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7070 u24 24) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1381 u28 28),(R u113 Z2506 113),(R (R Z5050 u48 48) u63 63)⟩,⟨⟨Z471,(R (R Z7789 u54 54) u59 59),Z471,Z471⟩,(R u93 Z1582 93),Z3042,(R Z5280 u48 48)⟩,⟨(R u109 (R u93 Z660 93) 109),Z1974,Z3633,(R (R Z5603 u32 32) u48 48)⟩,⟨Z1122,Z2269,(R (R (R Z4789 u20 20) u36 36) u84 84),(R Z6002 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6082 u54 54),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1133,Z2281,(R Z4803 u36 36)⟩,⟨⟨Z262,(R Z7185 u58 58),Z262,Z262⟩,Z1391,(R u113 Z2512 113),(R Z5062 u32 32)⟩,⟨⟨Z491,(R (R (R Z7844 u54 54) u55 55) u59 59),Z491,Z491⟩,(R u93 Z1593 93),(R Z3047 u124 124),(R (R Z5305 u48 48) u62 62)⟩,⟨Z692,(R u103 Z2010 103),Z3708,(R (R Z5615 u36 36) u62 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6458 u24 24),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1178,(R u109 Z2317 109),(R (R Z4897 u48 48) u63 63)⟩,⟨⟨Z294,(R (R Z7304 u58 58) u80 80),Z294,Z294⟩,(R Z1460 u84 84),(R u113 Z2615 113),(R (R Z5138 u32 32) u36 36)⟩,⟨Z519,Z1712,Z3318,(R (R (R (R Z5381 u20 20) u36 36) u63 63) u84 84)⟩,⟨Z748,(R u103 Z2065 103),(R Z4080 u32 32),(R Z5693 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6682 u54 54) u59 59),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1253 u84 84) u120 120),(R u109 Z2358 109),(R (R (R Z4950 u20 20) u62 62) u84 84)⟩,⟨⟨(R u103 Z344 103),(R (R (R Z7437 u28 28) u44 44) u80 80),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u93 Z1490 93),(R Z2782 u120 120),(R (R Z5195 u20 20) u84 84)⟩,⟨Z559,Z1815,Z3454,(R (R Z5463 u32 32) u63 63)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2174,(R (R Z4254 u20 20) u84 84),(R (R Z5737 u32 32) u63 63)⟩⟩,⟨⟨⟨Z172,(R Z6909 u40 40),Z172,Z172⟩,Z1343,(R u109 Z2421 109),(R Z5014 u36 36)⟩,⟨⟨Z402,(R (R Z7559 u54 54) u59 59),Z402,Z402⟩,(R u93 Z1532 93),Z2979,(R (R Z5258 u32 32) u36 36)⟩,⟨Z601,(R u109 (R u103 Z1912 103) 109),Z3542,(R (R Z5549 u36 36) u62 62)⟩,⟨(R Z986 u84 84),Z2222,Z4733,(R Z5797 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6186 u24 24),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1138,(R Z2292 u124 124),(R Z4852 u32 32)⟩,⟨⟨Z277,(R (R Z7197 u54 54) u80 80),Z277,Z277⟩,Z1396,(R u113 Z2518 113),(R Z5071 u62 62)⟩,⟨Z498,(R Z1653 u80 80),(R u109 (R u93 Z3141 93) 109),(R (R (R Z5325 u20 20) u62 62) u84 84)⟩,⟨Z696,(R u103 Z2022 103),Z3719,(R Z5637 u63 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6474 u24 24) u54 54),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1195,(R u109 Z2321 109),(R Z4911 u36 36)⟩,⟨⟨Z298,(R (R Z7374 u40 40) u58 58),Z298,Z298⟩,(R (R Z1464 u84 84) u124 124),(R u113 Z2713 113),(R (R Z5146 u32 32) u62 62)⟩,⟨Z543,Z1759,Z3351,(R (R (R Z5403 u20 20) u48 48) u84 84)⟩,⟨(R Z773 u80 80),Z2074,(R Z4148 u32 32),(R (R Z5708 u32 32) u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6761 u58 58),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1286 93),(R u109 Z2362 109),(R Z4965 u63 63)⟩,⟨⟨Z354,(R (R Z7451 u59 59) u80 80),Z354,Z354⟩,(R u93 Z1494 93),(R u103 Z2827 103),(R (R (R Z5206 u20 20) u62 62) u84 84)⟩,⟨Z563,Z1853,Z3462,(R Z5476 u48 48)⟩,⟨Z926,Z2178,(R (R (R Z4294 u20 20) u48 48) u84 84),(R (R (R Z5745 u32 32) u48 48) u62 62)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z6943 u58 58) u80 80),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1349,Z2466,(R Z5024 u48 48)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z7662 u24 24) u40 40) u54 54),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1536 93),(R Z2993 u124 124),(R (R Z5266 u32 32) u62 62)⟩,⟨(R Z613 u80 80),Z1951,Z3569,(R Z5571 u63 63)⟩,⟨(R u93 Z1076 93),Z2231,(R Z4746 u48 48),(R (R Z5845 u48 48) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6246 u24 24),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1143,(R u45 Z2302 45),(R (R Z4858 u32 32) u63 63)⟩,⟨⟨Z286,(R (R Z7267 u40 40) u54 54),Z286,Z286⟩,Z1407,(R u113 Z2554 113),(R Z5092 u36 36)⟩,⟨Z504,(R (R Z1657 u80 80) u128 128),(R Z3205 u128 128),(R (R (R Z5358 u20 20) u48 48) u84 84)⟩,⟨(R Z720 u80 80),(R u103 Z2027 103),Z3861,(R Z5656 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6514 u28 28) u54 54),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1229,(R u109 Z2326 109),(R Z4920 u63 63)⟩,⟨⟨Z328,(R Z7414 u80 80),Z328,Z328⟩,(R u29 Z1477 29),Z2768,(R (R Z5155 u36 36) u62 62)⟩,⟨Z548,(R (R (R Z1788 u36 36) u39 39) u51 51),Z3393,(R (R (R (R Z5417 u20 20) u62 62) u63 63) u84 84)⟩,⟨Z779,(R u109 Z2121 109),(R Z4172 u48 48),(R (R (R Z5716 u32 32) u36 36) u63 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6791 u59 59) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1304,Z2382,(R Z4981 u36 36)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z7469 u44 44) u54 54) u80 80),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u29 Z1505 29),(R u103 Z2833 103),(R Z5230 u48 48)⟩,⟨Z567,(R Z1865 u116 116),Z3488,(R Z5516 u48 48)⟩,⟨Z934,Z2185,(R Z4352 u48 48),(R (R Z5760 u36 36) u63 63)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7029 u54 54) u59 59),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1358,(R (R Z2485 u80 80) u128 128),(R Z5040 u62 62)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7716 u28 28) u44 44) u59 59),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1567 29),(R Z2998 u124 124),(R (R Z5272 u36 36) u48 48)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1966,Z3591,(R (R Z5586 u62 62) u63 63)⟩,⟨(R Z1116 u24 24),Z2239,(R (R Z4768 u20 20) u84 84),(R (R (R Z5868 u48 48) u62 62) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6382 u54 54),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1169 u24 24),(R u109 Z2313 109),(R Z4889 u48 48)⟩,⟨⟨Z290,(R (R Z7296 u28 28) u80 80),Z290,Z290⟩,Z1440,(R u113 Z2558 113),(R Z5110 u48 48)⟩,⟨Z510,(R u113 (R u65 Z1695 65) 113),Z3209,(R (R (R (R Z5372 u20 20) u32 32) u63 63) u84 84)⟩,⟨Z729,(R u103 Z2058 103),Z3881,(R (R Z5667 u36 36) u48 48)⟩⟩,⟨⟨⟨Z88,(R (R Z6634 u44 44) u54 54),Z88,Z88⟩,(R Z1248 u84 84),(R u45 Z2336 45),(R Z4936 u63 63)⟩,⟨⟨(R u103 Z336 103),(R (R (R Z7429 u24 24) u54 54) u80 80),(R u103 Z336 103),(R u103 Z336 103)⟩,(R u93 Z1486 93),Z2778,(R Z5173 u48 48)⟩,⟨Z555,Z1799,Z3434,(R (R Z5454 u32 32) u36 36)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z2159 u44 44) u58 58),(R Z4214 u36 36),(R (R Z5723 u32 32) u62 62)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z6861 u40 40) u59 59),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1330 u28 28) u58 58),(R u109 Z2411 109),(R Z5005 u32 32)⟩,⟨⟨Z385,(R (R (R Z7481 u54 54) u59 59) u80 80),Z385,Z385⟩,(R u93 Z1528 93),(R u113 Z2933 113),(R Z5246 u63 63)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1870 u116 116),Z3527,(R Z5535 u32 32)⟩,⟨Z979,Z2217,(R (R Z4548 u32 32) u62 62),(R (R Z5778 u36 36) u63 63)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7075 u44 44) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1383 u28 28) u59 59),(R u113 Z2507 113),(R (R Z5056 u62 62) u63 63)⟩,⟨⟨Z472,(R (R (R Z7809 u40 40) u54 54) u58 58),Z472,Z472⟩,(R u93 Z1583 93),Z3043,(R Z5293 u48 48)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u103 Z2004 103),Z3642,(R (R Z5606 u32 32) u62 62)⟩,⟨Z1124,Z2270,(R (R Z4793 u20 20) u84 84),(R Z6010 u54 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15311 ok15311)
