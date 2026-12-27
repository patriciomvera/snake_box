import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s21995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319460928) (lf 57349) (lf 57349)) (node (lf 131403519221927) (lf 1130533258372415502) (lf 131403519221927) (lf 131403519221927)) (node (lf 184723389907016) (lf 9076626836764408348708) (lf 184723389907016) (lf 184723389907016)) (lf 136905775538391)) (node (node (lf 1155085) (lf 95663954444318) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 96767425773616) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 8560181064089500958776) (lf 1810643) (lf 1810643)) (lf 3227907)) (node (node (lf 12416376981) (lf 954862082686713908) (lf 12416376981) (lf 12416376981)) (node (lf 12685058221) (lf 138005084799064) (lf 12685058221) (lf 12685058221)) (lf 6778560549) (lf 3506491)) (node (node (lf 7046832167) (lf 698136016694919176) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964745) (lf 738667310071709708) (lf 48933166964745) (lf 48933166964745)) (lf 15906480301) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 963880277192015907) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450159) (lf 1107970730417373204) (lf 1450159) (lf 1450159)) (node (lf 64327135043605) (lf 8707908128071660404772) (lf 64327135043605) (lf 64327135043605)) (lf 66528440295513)) (node (node (lf 11745222795) (lf 783720899605282860) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 1044936279022436408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 130849266401360) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 10478164998020038606860) (lf 9150485880549023481910) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543153) (lf 6493884492663606050824) (lf 4362543153) (lf 4362543153)) (lf 7047274535) (lf 3293511)) (node (node (lf 10920940896786848186376) (lf 137997836746760) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 128106595147913) (lf 8560027918612425900046) (lf 128106595147913) (lf 128106595147913)) (lf 16040927409) (lf 3441021))) (node (node (node (lf 13221666949) (lf 136347495694403) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 882795697320525860) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106488855) (lf 882796792335859750) (lf 48934106488855) (lf 48934106488855)) (lf 136905708437736)) (node (node (lf 1543675923) (lf 900814489917128748) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297269) (lf 1062957274601717828) (lf 136901614297269) (lf 136901614297269)) (lf 778327) (lf 3522845)) (node (node (lf 6778363941) (lf 963886874261880896) (lf 6778363941) (lf 6778363941)) (node (lf 117111747322053) (lf 9076545756577952743432) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959) (lf 3359063)) (node (node (lf 59926403915789) (lf 747682759690207244) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162635) (lf 6789140491931134230550) (lf 59928820162635) (lf 59928820162635)) (lf 68727597867123) (lf 10939531292))) (node (node (node (lf 13355786375) (lf 116553870213148) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025301) (lf 91269867700262) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 882802289357127728) (lf 48934106603593) (lf 48934106603593)) (lf 974959)) (node (node (lf 30238650327059) (lf 95663954591790) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056371) (lf 1130537660177088582) (lf 2056371) (lf 2056371)) (lf 1990885) (lf 3506477)) (node (node (lf 6912598055) (lf 963880277863219272) (lf 6912598055) (lf 6912598055)) (node (lf 12027736550504384708614) (lf 882780299124572168) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9224444023324234301610) (lf 3162467)) (node (node (lf 8707709976289488486540) (lf 1098963530625744908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 7231916400593078714404) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 136905641205973) (lf 94564442988588)))) (node (node (node (node (lf 155655) (lf 10939531328) (lf 155655) (lf 155655)) (node (lf 7010555477762724118670) (lf 747682760227078164) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 8560172045895129923620) (lf 5839167571) (lf 5839167571)) (lf 136905775308983)) (node (node (lf 9887797121270128132100) (lf 112155286831134) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730988573316399126) (lf 1130531061630828592) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 9076861034940148318264) (lf 1827027) (lf 1827027)) (lf 3318163)) (node (node (lf 1220745) (lf 1135006070465888308) (lf 1220745) (lf 1220745)) (node (lf 4362592311) (lf 1071984265065775208) (lf 4362592311) (lf 4362592311)) (lf 15638241445) (lf 3408193)) (node (node (lf 3825606693) (lf 738675560167014408) (lf 3825606693) (lf 3825606693)) (node (lf 44535120437257) (lf 747674509326467084) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 3309941))) (node (node (node (lf 2483101701) (lf 954875276826345507) (lf 2483101701) (lf 2483101701)) (node (lf 3557187603) (lf 1130511268676403222) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726246480931749908) (lf 7231916401692590342182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121131097)) (node (node (lf 9597722761) (lf 810742497369554988) (lf 9597722761) (lf 9597722761)) (node (lf 1515577) (lf 1130534360702631992) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 9076870070726705397868) (lf 8389369941) (lf 8389369941)) (lf 3178773)) (node (node (lf 10551960965571011592206) (lf 1135007169977778230) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 614467) (lf 6789140484234552836104) (lf 614467) (lf 614467)) (lf 7986798663) (lf 3195211)) (node (node (lf 3154468875) (lf 1130531058946473992) (lf 3154468875) (lf 3154468875)) (node (lf 1044945627757707400) (lf 9076861011850404134926) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15973843120) (lf 3359103))) (node (node (node (lf 1006706695) (lf 6442696732) (lf 1006706695) (lf 1006706695)) (node (lf 31339638464533) (lf 1062939682415673380) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 1044926379995103270) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 136905708339384)) (node (node (lf 46731190509573) (lf 954857685445673004) (lf 46731190509573) (lf 46731190509573)) (node (lf 11584834534455200006170) (lf 1130537660042870852) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 53332690018385) (lf 3473695)) (node (node (lf 55528894341157) (lf 117654187327552) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 792708306576998408) (lf 125908377247941) (lf 125908377247941)) (lf 16712016103) (lf 3211609)) (node (node (lf 90673421238057828838834188) (lf 828747552983023628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 8560027923010472411158) (lf 44535388872717) (lf 44535388872717)) (lf 68727329300565) (lf 10939269150))) (node (node (node (lf 13355901063) (lf 138546787123228) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 1062940781927301158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882121) (lf 891809489148756016) (lf 66526426882121) (lf 66526426882121)) (lf 1024065)) (node (node (lf 47832447049751) (lf 7822320302841473335342) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 127553751547984) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1990887) (lf 3457327)) (node (node (lf 127005875298439) (lf 954875277631717452) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503909063) (lf 891787498916200456) (lf 15503909063) (lf 15503909063)) (lf 68726792429613) (lf 3178857)) (node (node (lf 26941189349391) (lf 698139315632504846) (lf 26941189349391) (lf 26941189349391)) (node (lf 13624729743) (lf 8560081973902582349860) (lf 13624729743) (lf 13624729743)) (lf 139104664461493) (lf 98966985769012)))) (node (node (node (node (lf 1106053) (lf 136347495456832) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 137998642053140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309215443) (lf 8707755005684329529380) (lf 16309215443) (lf 16309215443)) (lf 9150697582724241866934)) (node (node (lf 13758472325) (lf 138546787123230) (lf 13758472325) (lf 13758472325)) (node (lf 135802505339063) (lf 1130534360165761072) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 107758045757508) (lf 1728715) (lf 1728715)) (lf 3178761)) (node (node (lf 101165137297544) (lf 9150539922645040398388) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228309039) (lf 1108013062084804712) (lf 4228309039) (lf 4228309039)) (lf 16443547845) (lf 3227973)) (node (node (lf 7046897701) (lf 1130500272620437512) (lf 7046897701) (lf 7046897701)) (node (lf 57730333810761) (lf 6051207674188580175886) (lf 57730333810761) (lf 57730333810761)) (lf 1958123) (lf 3277175))) (node (node (node (lf 4630683653) (lf 1117004870861127756) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 1130531059885998102) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 8560081975002093977638) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528305946681)) (node (node (lf 11879440521) (lf 900814488306450476) (lf 11879440521) (lf 11879440521)) (node (lf 4362543159) (lf 1130512371275055172) (lf 4362543159) (lf 4362543159)) (lf 8389369885) (lf 3211543)) (node (node (lf 352291) (lf 109957605818432) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 8707601867903835865096) (lf 1728707) (lf 1728707)) (lf 16577798375) (lf 3178833)) (node (node (lf 15772000427) (lf 1130534357481406472) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 6789140490831622602772) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 7986913395) (lf 3473791))) (node (node (node (lf 1543626759) (lf 95661806960668) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593337380) (lf 1130500274633703462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 7231952435987167510576) (lf 135804116066455) (lf 135804116066455)) (lf 2056427)) (node (node (lf 12147925139) (lf 810743594733699118) (lf 12147925139) (lf 12147925139)) (node (lf 1548443) (lf 138001997496390) (lf 1548443) (lf 1548443)) (lf 12986944728738600517712) (lf 3260711)) (node (node (lf 810742502000967812) (lf 138546787385408) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 8781442887394336833544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835899593) (lf 3391835)) (node (node (lf 97318390243469) (lf 85221547048972) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 7231871364596804927524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104933028083) (lf 6442999838))) (node (node (node (lf 1122439) (lf 112156629106716) (lf 1122439) (lf 1122439)) (node (lf 1499191) (lf 1098969578946330662) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 9076861030542101807152) (lf 66526963769417) (lf 66526963769417)) (lf 8389599329)) (node (node (lf 14429642899) (lf 954858784957300782) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 138004682096720) (lf 4362575901) (lf 4362575901)) (lf 1876069) (lf 3359031)) (node (node (lf 1035927981061849222) (lf 1135019264605683788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 8707908112678497615880) (lf 44535120453701) (lf 44535120453701)) (lf 16980484331) (lf 3309929)) (node (node (lf 61026049810471) (lf 1130504671069667342) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783528134) (lf 9076590807967389319204) (lf 130856783528134) (lf 130856783528134)) (lf 9150688575524852891828) (lf 100060054945846)))) (node (node (node (node (lf 1138823) (lf 138551552344128) (lf 1138823) (lf 1138823)) (node (lf 4362477615) (lf 1130531059751780372) (lf 4362477615) (lf 4362477615)) (node (lf 48933972369429) (lf 1071946878650286116) (lf 48933972369429) (lf 48933972369429)) (lf 66528440393833)) (node (node (lf 25840603750411) (lf 136347495694366) (lf 25840603750411) (lf 25840603750411)) (node (lf 100617327796375) (lf 1130511270958104632) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 108857557385286) (lf 1663131) (lf 1663131)) (lf 3293449)) (node (node (lf 1269907) (lf 918834384642506806) (lf 1269907) (lf 1269907)) (node (lf 516143) (lf 1108015261108060268) (lf 516143) (lf 516143)) (lf 1892455) (lf 3162439)) (node (node (lf 7046832137) (lf 1130511267736879112) (lf 7046832137) (lf 7046832137)) (node (lf 99135754491495030974873608) (lf 7231862345302922264590) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1958063) (lf 3187075))) (node (node (node (lf 10000375941) (lf 1117009263874179107) (lf 10000375941) (lf 10000375941)) (node (lf 16308920467) (lf 747687708499165220) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653250196) (lf 8560118003799113007142) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 66527500640313)) (node (node (lf 1450125) (lf 94564442964012) (lf 1450125) (lf 1450125)) (node (lf 8120639541) (lf 107762542116932) (lf 8120639541) (lf 8120639541)) (lf 138553297895628) (lf 3391773)) (node (node (lf 1400995) (lf 963882476215304256) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 747672310303211528) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911047) (lf 3375445)) (node (node (lf 1417261) (lf 1130481581190922252) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 6789194534027151147028) (lf 1925323) (lf 1925323)) (lf 16577880275) (lf 10939269148))) (node (node (node (lf 4765048839) (lf 100059853537308) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 1130511269750145062) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108003719927611542) (lf 8560118009296671146032) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1139548161054703836)) (node (node (lf 14295408773) (lf 900815587818078254) (lf 14295408773) (lf 14295408773)) (node (lf 1564827) (lf 1130531063107223622) (lf 1564827) (lf 1564827)) (lf 843811) (lf 3522857)) (node (node (lf 8412526040113556504708) (lf 918844281589432392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504451858498) (lf 828737104132898824) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7449960523) (lf 3375457)) (node (node (lf 130303739076749) (lf 1044920335097200652) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 8560036937906308562980) (lf 121509793800333) (lf 121509793800333)) (lf 139104664576181) (lf 918828892922937388))) (node (node (node (lf 1646729) (lf 138546787385372) (lf 1646729) (lf 1646729)) (node (lf 34638441930775) (lf 882802294390292528) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900407449987481672) (lf 8560172056890246201400) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3162371)) (node (node (lf 118209782145171) (lf 7822239241346715402292) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 138004279394392) (lf 8389107765) (lf 8389107765)) (lf 7047258149) (lf 3359035)) (node (node (lf 2617548809) (lf 9298276023513268551766) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852103) (lf 6125057699778824273932) (lf 48933703852103) (lf 48933703852103)) (lf 15906676941) (lf 3162479)) (node (node (lf 91277957943849737030778894) (lf 85221681332238) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130856783495310) (lf 828752497295687716) (lf 130856783495310) (lf 130856783495310)) (lf 8121147447) (lf 112161125400640))))) (node (node (node (node (node (lf 90117) (lf 117653516083264) (lf 90117) (lf 90117)) (node (lf 131403384971431) (lf 1098963530759962638) (lf 131403384971431) (lf 131403384971431)) (node (lf 184724396580940) (lf 7305793448880598712356) (lf 184724396580940) (lf 184724396580940)) (lf 136905775538359)) (node (node (lf 24740957888523) (lf 98960341893150) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424633159703) (lf 138000521101360) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 101160975990840) (lf 1810635) (lf 1810635)) (lf 3260675)) (node (node (lf 1237129) (lf 963869282075672628) (lf 1237129) (lf 1237129)) (node (lf 16980091061) (lf 138005219033176) (lf 16980091061) (lf 16980091061)) (lf 15906709733) (lf 3522875)) (node (node (lf 3825524745) (lf 1130481580922486792) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 738667310608580620) (lf 57729259986953) (lf 57729259986953)) (lf 139104127590605) (lf 3539315))) (node (node (node (lf 1089541) (lf 963880284506996808) (lf 1089541) (lf 1089541)) (node (lf 1450157) (lf 747682760361295894) (lf 1450157) (lf 1450157)) (node (lf 102762974726248130400632900) (lf 9076843009546522525732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528440295481)) (node (node (lf 1171595) (lf 810742495222071340) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651925142) (lf 1130531062167699512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 1108015258624950352) (lf 8389402717) (lf 8389402717)) (lf 3211535)) (node (node (lf 85837127663780156267462668) (lf 918834385984782390) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779568176) (lf 630578719991365640) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986864231) (lf 3342663)) (node (node (lf 1400875) (lf 85221278679048) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 9002749776382260445198) (lf 128106595131529) (lf 128106595131529)) (lf 15906709681) (lf 3473789))) (node (node (node (lf 13221798021) (lf 138549404860512) (lf 13221798021) (lf 13221798021)) (node (lf 29140480991253) (lf 90170356006948) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254295) (lf 8707745999584586399782) (lf 65426915254295) (lf 65426915254295)) (lf 1121531563521933496)) (node (node (lf 7748434236364146507923) (lf 7822338316140471222316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1130533261996294212) (lf 16711622839) (lf 16711622839)) (lf 6376054815) (lf 3359007)) (node (node (lf 3557072901) (lf 116554675683392) (lf 3557072901) (lf 3557072901)) (node (lf 125907840344261) (lf 6789194527430081380360) (lf 125907840344261) (lf 125907840344261)) (lf 9076870068535266164902) (lf 3408215)) (node (node (lf 90671650296583557193433100) (lf 1130494775330652172) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 7231862349700968775702) (lf 44535388921869) (lf 44535388921869)) (lf 68727329415253) (lf 6442999836))) (node (node (node (lf 11208351879) (lf 117653516058652) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 137999850078246) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882133) (lf 882802289893998640) (lf 66526426882133) (lf 66526426882133)) (lf 1720439936224313406)) (node (node (lf 47830836371475) (lf 1116988373153087534) (lf 47830836371475) (lf 47830836371475)) (node (lf 1400987) (lf 1130538759688732742) (lf 1400987) (lf 1400987)) (lf 1876163) (lf 3359023)) (node (node (lf 88859811120685952352403462) (lf 9150548940839411433544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 882780299661443080) (lf 14430052551) (lf 14430052551)) (lf 1941613) (lf 3195235)) (node (node (lf 8707709974640019669132) (lf 1130537656284774412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 7305703376888051138596) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 136905641205941) (lf 95668450885678)))) (node (node (node (node (lf 286739) (lf 6442999872) (lf 286739) (lf 286739)) (node (lf 8781505959783715651750) (lf 792718756500865044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 891802891542118436) (lf 14430150867) (lf 14430150867)) (lf 135805995245751)) (node (node (lf 11610988683) (lf 117653516058654) (lf 11610988683) (lf 11610988683)) (node (lf 101717107957927) (lf 1062946279485440048) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 891820483728162884) (lf 1827019) (lf 1827019)) (lf 3326211)) (node (node (lf 1515669) (lf 7527172400960118521908) (lf 1515669) (lf 1515669)) (node (lf 4362592303) (lf 1130534363923857512) (lf 4362592303) (lf 4362592303)) (lf 16443613413) (lf 3547567)) (node (node (lf 3288637449) (lf 747682759421771784) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745221) (lf 792710506137124876) (lf 57730333745221) (lf 57730333745221)) (lf 7449960495) (lf 3162487))) (node (node (node (lf 4630585349) (lf 112161125564492) (lf 4630585349) (lf 4630585349)) (node (lf 7717953587) (lf 137998776270870) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400518164) (lf 7305703377987562766374) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8121131065)) (node (node (lf 1171597) (lf 9297969755648862617644) (lf 1171597) (lf 1171597)) (node (lf 35737953558581) (lf 1130537659237564472) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 9076897092324469669996) (lf 6241820701) (lf 6241820701)) (lf 3195157)) (node (node (lf 10551960982613777399830) (lf 918844280247222336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 680003) (lf 738665111048454152) (lf 680003) (lf 680003)) (lf 7986798631) (lf 3293515)) (node (node (lf 7181033515) (lf 1062934733338279944) (lf 7181033515) (lf 7181033515)) (node (lf 1044945627757707400) (lf 6051207677487115059220) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15973810352) (lf 3383707))) (node (node (node (lf 1543577607) (lf 94562295316508) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864341) (lf 1071946881670430756) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 8707908129171172032550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905574121656)) (node (node (lf 46732801187861) (lf 963864884700430380) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 1107993270875504708) (lf 1564861) (lf 1564861)) (lf 6510338129) (lf 3490079)) (node (node (lf 99517413499013) (lf 1117010363385823296) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 792708307113869320) (lf 117111747289221) (lf 117111747289221)) (lf 15638257865) (lf 3277145)) (node (node (lf 97318390292645) (lf 882790748511567884) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 9076861016248450646038) (lf 59928820162573) (lf 59928820162573)) (lf 68727329169461) (lf 109962102112286))) (node (node (node (lf 13356032135) (lf 918844280247222300) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 1130533259983028262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 96762929479728) (lf 53332287332425) (lf 53332287332425)) (lf 991329)) (node (node (lf 10256777031044682629126) (lf 900815589428756526) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548349) (lf 138004279394384) (lf 1548349) (lf 1548349)) (lf 1892547) (lf 3391797)) (node (node (lf 819750800901554310) (lf 9298113888429124780108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430036103) (lf 74772696924168) (lf 14430036103) (lf 14430036103)) (lf 68726792233005) (lf 3211625)) (node (node (lf 26941189316623) (lf 738668406630473742) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845511) (lf 8707655926492527198244) (lf 16040845511) (lf 16040845511)) (lf 139104664330421) (lf 98960543318068)))) (node (node (node (node (lf 1204357) (lf 136352529055808) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 85222083985428) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 90165859713060) (lf 14430134419) (lf 14430134419)) (lf 1112522164304265398)) (node (node (lf 13758734477) (lf 1117002666804314142) (lf 13758734477) (lf 13758734477)) (node (lf 101717107859607) (lf 1130537658700693552) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 1044942872669454404) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 1269787) (lf 1116991671688233012) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 1130538761970434152) (lf 4228309023) (lf 4228309023)) (lf 16443547813) (lf 3260741)) (node (node (lf 7046733833) (lf 828747552714588168) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852041) (lf 6125057700878335901710) (lf 48933703852041) (lf 48933703852041)) (lf 16040943791) (lf 3309943))) (node (node (node (lf 10000343173) (lf 1135019269370642508) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 1062934734277804054) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 7231952430489609371686) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121032793)) (node (node (lf 1450127) (lf 918828887084367916) (lf 1450127) (lf 1450127)) (node (lf 66524816023607) (lf 107757508788251) (lf 66524816023607) (lf 66524816023607)) (lf 14832804045) (lf 3277079)) (node (node (lf 417827) (lf 1117002666804314176) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 6494001586253917896712) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 3211601)) (node (node (lf 11745452171) (lf 1098963530357309448) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 7305649324896429572116) (lf 1679563) (lf 1679563)) (lf 13651122103080490516530) (lf 3506559))) (node (node (node (lf 4764852231) (lf 95663954444316) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337364) (lf 828753601303609382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 7305739412282139934768) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389566573)) (node (node (lf 14295408787) (lf 810743596881182766) (lf 14295408787) (lf 14295408787)) (node (lf 2056381) (lf 108862053744710) (lf 2056381) (lf 2056381)) (lf 843877) (lf 3326247)) (node (node (lf 1026919682631049378) (lf 1135043453861691456) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 9076590792574226530312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16712016073) (lf 3440987)) (node (node (lf 130304007577765) (lf 137998105182220) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 7305658340891777351716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136905641320661) (lf 94562295316515))) (node (node (node (lf 13490004103) (lf 116554675683356) (lf 13490004103) (lf 13490004103)) (node (lf 31339772796967) (lf 1130537658029604902) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210438565960) (lf 7305793459875714990136) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 8389599297)) (node (node (lf 12282159239) (lf 963865984212058158) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 138005084799056) (lf 8389140541) (lf 8389140541)) (lf 7315726437) (lf 3408183)) (node (node (lf 8486322024707295297670) (lf 1117009263874277460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 9076861008551869251592) (lf 48933166964805) (lf 48933166964805)) (lf 15906726093) (lf 3195245)) (node (node (lf 61026049777679) (lf 882790748645785614) (lf 61026049777679) (lf 61026049777679)) (node (lf 122059348295822) (lf 7231952429390097743908) (lf 122059348295822) (lf 122059348295822)) (lf 9298262528114529304756) (lf 900819991971561526)))) (node (node (node (node (lf 1335431) (lf 918844280247222307) (lf 1335431) (lf 1335431)) (node (lf 4362477613) (lf 1130533258775068692) (lf 4362477613) (lf 4362477613)) (node (lf 64327403610181) (lf 1098968476817162276) (lf 64327403610181) (lf 64327403610181)) (lf 66528440393817)) (node (node (lf 25840603750407) (lf 138546787385374) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802505322663) (lf 1130512370469748792) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 1044943972181147718) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326217)) (node (node (lf 1269899) (lf 100062001102902) (lf 1269899) (lf 1269899)) (node (lf 516127) (lf 1130538762238869612) (lf 516127) (lf 516127)) (lf 7449944167) (lf 3211591)) (node (node (lf 7046897673) (lf 891797947497889800) (lf 7046897673) (lf 7046897673)) (node (lf 99135754527527676485877768) (lf 7305649321597894688782) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040911023) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1135023667417153620) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 792723704772952100) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8707691956389057855526) (lf 1761367) (lf 1761367)) (lf 136905775554793)) (node (node (lf 1450121) (lf 1116987273641459756) (lf 1450121) (lf 1450121)) (node (lf 8120705081) (lf 138001863344196) (lf 8120705081) (lf 8120705081)) (lf 6510338135) (lf 3440925)) (node (node (lf 1466531) (lf 112156629106752) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 747672310840082440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 3391829)) (node (node (lf 26941055082509) (lf 698139315498287116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 9076861015148939018260) (lf 1663115) (lf 1663115)) (lf 16577880243) (lf 4496818204))) (node (node (node (lf 9597689991) (lf 100062001020956) (lf 9597689991) (lf 9597689991)) (node (lf 103916265447589) (lf 1130512369261789222) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 8707691961886615994416) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1139548161054703804)) (node (node (lf 14295670933) (lf 918829986595995694) (lf 14295670933) (lf 14295670933)) (node (lf 2056383) (lf 1062958374113345606) (lf 2056383) (lf 2056383)) (lf 106994141370981130044981282) (lf 3375405)) (node (node (lf 1368103) (lf 9298077857433082495048) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 8560117987306438590472) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16040960235) (lf 3408225)) (node (node (lf 6936768500368374268044) (lf 1130531059214909452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 8707610890496253411364) (lf 130305886822541) (lf 130305886822541)) (lf 139104933028069) (lf 918841537910636588))) (node (node (node (lf 1006739467) (lf 94562295316510) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 1130511270421233712) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 9076680890955053170744) (lf 761931) (lf 761931)) (lf 3187075)) (node (node (lf 963870385950048390) (lf 819754094670823476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 129752774836312) (lf 4094009373) (lf 4094009373)) (lf 7852630117) (lf 3391803)) (node (node (lf 7046750245) (lf 1135043453861691488) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874311) (lf 6493992581253686394892) (lf 57729796874311) (lf 57729796874311)) (lf 15906676909) (lf 3211631)) (node (node (lf 97318524510375) (lf 1044920335231418382) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978770662473870) (lf 8560118002699601379364) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7986798647) (lf 112155286855744))))) (node (node (node (node (node (lf 155653) (lf 117660831105088) (lf 155653) (lf 155653)) (node (lf 131404458746023) (lf 1130537656418992142) (lf 131404458746023) (lf 131404458746023)) (node (lf 184724396580936) (lf 882795692287361060) (lf 184724396580936) (lf 184724396580936)) (lf 136905775440087)) (node (node (lf 24740957888517) (lf 98962489376798) (lf 24740957888517) (lf 24740957888517)) (node (lf 93696104730989123407855654) (lf 96767425839152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 1044936275599753272) (lf 2056413) (lf 2056413)) (lf 3285391)) (node (node (lf 1515671) (lf 98962489475124) (lf 1515671) (lf 1515671)) (node (lf 16980091053) (lf 1062977065811017832) (lf 16980091053) (lf 16980091053)) (lf 16443580645) (lf 3350935)) (node (node (lf 7046897703) (lf 698139315229851656) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852101) (lf 8560027917512914272268) (lf 48933703852101) (lf 48933703852101)) (lf 139104127590573) (lf 3195253))) (node (node (node (lf 872488965) (lf 109964249792584) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 792718756635082774) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 9076861023945032040484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528440164409)) (node (node (lf 1171591) (lf 7527082324569524437036) (lf 1171591) (lf 1171591)) (node (lf 9076626847213796245654) (lf 1062950677531951160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 1108015258624950360) (lf 6510321693) (lf 6510321693)) (lf 3244303)) (node (node (lf 34636696838159) (lf 954863183003811894) (lf 34636696838159) (lf 34636696838159)) (node (lf 565315) (lf 6125057697579801018376) (lf 565315) (lf 565315)) (lf 7449927751) (lf 3539273)) (node (node (lf 3154485291) (lf 137997836812296) (lf 3154485291) (lf 3154485291)) (node (lf 127556839325892) (lf 9076536752677232869390) (lf 127556839325892) (lf 127556839325892)) (lf 15973843176) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 138546787385411) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987412517) (lf 137999715794980) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 891803991590617126) (lf 65426780905495) (lf 65426780905495)) (lf 136905708437688)) (node (node (lf 1220629) (lf 918828888426643500) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 1130534361507938372) (lf 16711622837) (lf 16711622837)) (lf 778271) (lf 3408159)) (node (node (lf 6778429477) (lf 1117009263874179136) (lf 6778429477) (lf 6778429477)) (node (lf 112713432342661) (lf 7231916385199915925512) (lf 112713432342661) (lf 112713432342661)) (lf 1908841) (lf 3424599)) (node (node (lf 90673421238059478307651620) (lf 792718755963994124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710733) (lf 738672807629848598) (lf 59928551710733) (lf 59928551710733)) (lf 64329148440629) (lf 95668450738206))) (node (node (node (lf 13355835527) (lf 6442975260) (lf 13355835527) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 1044926383417786406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 8560172052492199690288) (lf 53332287348809) (lf 53332287348809)) (lf 1024121)) (node (node (lf 30238650327047) (lf 1135002771931004974) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056363) (lf 10402594896) (lf 2056363) (lf 2056363)) (lf 1876131) (lf 3408175)) (node (node (lf 100617059360903) (lf 1117002666804510792) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503794375) (lf 8560172030501967134728) (lf 15503794375) (lf 15503794375)) (lf 68726792478797) (lf 3228003)) (node (node (lf 8707709976289488437388) (lf 1107970729880502284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 792723699739787300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905641074869) (lf 954858784151855150)))) (node (node (node (node (lf 548883) (lf 13087014976) (lf 548883) (lf 548883)) (node (lf 8781442908838841073806) (lf 1130504671472320532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309199059) (lf 891802892078989348) (lf 16309199059) (lf 16309199059)) (lf 1117028513516142806)) (node (node (lf 13758472331) (lf 6442975262) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669491) (lf 1130533260654116912) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056415) (lf 891820484265033796) (lf 2056415) (lf 2056415)) (lf 3449251)) (node (node (lf 12416360585) (lf 9150485879449511854132) (lf 12416360585) (lf 12416360585)) (node (lf 4362592287) (lf 1099005862830047336) (lf 4362592287) (lf 4362592287)) (lf 15906676933) (lf 3178821)) (node (node (lf 7046832165) (lf 1130494775062216712) (lf 7046832165) (lf 7046832165)) (node (lf 48933166948361) (lf 9076861010750892507148) (lf 48933166948361) (lf 48933166948361)) (lf 7449927727) (lf 3211639))) (node (node (node (lf 1409392645) (lf 112156629106755) (lf 1409392645) (lf 1409392645)) (node (lf 7717969971) (lf 85222218203158) (lf 7717969971) (lf 7717969971)) (node (lf 134704470204565) (lf 792724799251415078) (lf 134704470204565) (lf 134704470204565)) (lf 66528306077785)) (node (node (lf 11879440525) (lf 819749694476828716) (lf 11879440525) (lf 11879440525)) (node (lf 3825655861) (lf 1130538758749208632) (lf 3825655861) (lf 3825655861)) (lf 8389369933) (lf 3277077)) (node (node (lf 10551960982613777399822) (lf 954873077803057216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 738665111585325064) (lf 1614019) (lf 1614019)) (lf 6912794663) (lf 3375437)) (node (node (lf 11745468587) (lf 1130533257969762312) (lf 11745468587) (lf 11745468587)) (node (lf 127556839325832) (lf 6125057704176870785044) (lf 127556839325832) (lf 127556839325832)) (lf 15839592624) (lf 3408255))) (node (node (node (lf 2617319431) (lf 963864884028997660) (lf 2617319431) (lf 2617319431)) (node (lf 64324987297813) (lf 1107975678689460260) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 9076843010646034153510) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072827)) (node (node (lf 46732801122309) (lf 1116987273641721900) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548467) (lf 1130538759554515012) (lf 1548467) (lf 1548467)) (lf 53332555800657) (lf 3522847)) (node (node (lf 125906229502117) (lf 1135024762163740736) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 8560081958509419560968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136904835915977) (lf 3342681)) (node (node (lf 130303739125925) (lf 1130511268005314572) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 6494001601647080685604) (lf 59928551661581) (lf 59928551661581)) (lf 112434676557187077582389332) (lf 112161125400606))) (node (node (node (lf 1122313) (lf 109957605818396) (lf 1122313) (lf 1122313)) (node (lf 9002857884217955877012) (lf 1071947981182058534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 1044931877553176624) (lf 66526963769429) (lf 66526963769429)) (lf 991297)) (node (node (lf 10256777044238822162438) (lf 7822338317239982850094) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 129752774836304) (lf 4362575925) (lf 4362575925)) (lf 1990891) (lf 3424565)) (node (node (lf 1035927981531652258) (lf 963882476886474828) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466154191170060422) (lf 1044909887320621064) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13429788191944845590604) (lf 3228009)) (node (node (lf 61026184060967) (lf 1130494775464869902) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966907023) (lf 8781442902787499622436) (lf 14966907023) (lf 14966907023)) (lf 9298276040563618513108) (lf 98966986031156)))) (node (node (node (node (lf 1335429) (lf 138549404860480) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 137998642118676) (lf 3288719405) (lf 3288719405)) (node (lf 16309182611) (lf 1044925280483409956) (lf 16309182611) (lf 16309182611)) (lf 2039929)) (node (node (lf 918828891447050372) (lf 112156629106718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669479) (lf 1107982275759226928) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 1044942872669519940) (lf 1728667) (lf 1728667)) (lf 3227913)) (node (node (lf 237595) (lf 1135006070466150452) (lf 237595) (lf 237595)) (node (lf 516151) (lf 1130534364192292972) (lf 516151) (lf 516151)) (lf 15369543845) (lf 3293509)) (node (node (lf 3825606665) (lf 1130504670667014152) (lf 3825606665) (lf 3825606665)) (node (lf 57729796874249) (lf 6493992582353198022670) (lf 57729796874249) (lf 57729796874249)) (lf 1958119) (lf 3342711))) (node (node (node (lf 11074084997) (lf 963886874261880867) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 1098963531296833558) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 828753596270444582) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121032761)) (node (node (lf 1155209) (lf 954857684640202796) (lf 1155209) (lf 1155209)) (node (lf 4362543157) (lf 107762542051396) (lf 4362543157) (lf 4362543157)) (lf 16980353237) (lf 3326231)) (node (node (lf 1351843) (lf 1135017065582231616) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 6789149491433807593480) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 3244369)) (node (node (lf 15772016811) (lf 1130537656016338952) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 738671708118220820) (lf 15772262603) (lf 15772262603)) (lf 16577896691) (lf 3539327))) (node (node (node (lf 2617434119) (lf 98960341893148) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025196665124454420) (lf 1130504672680280102) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999917328870719638) (lf 828759093828583472) (lf 999917328870719638) (lf 999917328870719638)) (lf 8389501021)) (node (node (lf 117110136283283) (lf 819750793988456494) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 138001997561926) (lf 1564851) (lf 1564851)) (lf 942181) (lf 3424553)) (node (node (lf 1026915284114751620) (lf 7822338331533634011208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 7231952413996934955016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1117020816129425608) (lf 3539291)) (node (node (lf 103915460010125) (lf 85221547114508) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 747687703466000420) (lf 130305886871749) (lf 130305886871749)) (lf 136905641320629) (lf 94568939257900))) (node (node (node (lf 1122437) (lf 117654187327516) (lf 1122437) (lf 1122437)) (node (lf 31339772796951) (lf 828759098861748272) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691900403601495457864) (lf 882806687403638840) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 8389402689)) (node (node (lf 14429642887) (lf 1116988373153349678) (lf 14429642887) (lf 14429642887)) (node (lf 4094074925) (lf 138005219033168) (lf 4094074925) (lf 4094074925)) (lf 7852597349) (lf 3424567)) (node (node (lf 3288653861) (lf 1135023662652194900) (lf 3288653861) (lf 3288653861)) (node (lf 57729259987013) (lf 6051171644292049518604) (lf 57729259987013) (lf 57729259987013)) (lf 15906726061) (lf 3244397)) (node (node (lf 91276186993368266130636814) (lf 1130511268139532302) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130855441318030) (lf 7305739405685070168100) (lf 130855441318030) (lf 130855441318030)) (lf 2023543) (lf 109962102112320)))) (node (node (node (node (lf 1597575) (lf 918844286085726280) (lf 1597575) (lf 1597575)) (node (lf 11879702701) (lf 1098963531162615828) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1107975676206120996) (lf 48933972254741) (lf 48933972254741)) (lf 8121147497)) (node (node (lf 1215988393071165446) (lf 783720897457799212) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 135801968320663) (lf 138001057972280) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 9076861042636729712710) (lf 1810525) (lf 1810525)) (lf 3178765)) (node (node (lf 10478020865789331144716) (lf 1135007169977516086) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292335) (lf 1130538762775740532) (lf 12819292335) (lf 12819292335)) (lf 7986815079) (lf 3227975)) (node (node (lf 10920940896786848202788) (lf 1130512367248523272) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 128106595147973) (lf 738668409583337486) (lf 128106595147973) (lf 128106595147973)) (lf 16040960233) (lf 3375485))) (node (node (node (lf 13221601413) (lf 1117010368419266646) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579237) (lf 1130500274499485732) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587159) (lf 8781478932684030279718) (lf 48934106587159) (lf 48934106587159)) (lf 136905775456441)) (node (node (lf 96766553849992) (lf 1135001672419377196) (lf 96766553849992) (lf 96766553849992)) (node (lf 11511308769138242404404) (lf 1044942876092203076) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 794719) (lf 3473693)) (node (node (lf 1351717) (lf 1117004865827602496) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 8560036922513145774088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781959) (lf 3424597)) (node (node (lf 59926672416805) (lf 1130484879725854732) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 6125057705276382412822) (lf 1679437) (lf 1679437)) (lf 9224480056519836713138) (lf 117653515821084))) (node (node (node (lf 10134560903) (lf 109955995140124) (lf 10134560903) (lf 10134560903)) (node (lf 101716973625493) (lf 91269867634726) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 9002839867066505691184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054572732)) (node (node (lf 954862087049461892) (lf 954858784151830574) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 1130533262130511942) (lf 1466539) (lf 1466539)) (lf 1892581) (lf 3391789)) (node (node (lf 3691372583) (lf 7896161336625625464904) (lf 3691372583) (lf 3691372583)) (node (lf 12027736542807803314182) (lf 8707691939896383438856) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040943819) (lf 3473761)) (node (node (lf 8707709976289488486564) (lf 1062934733606715404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464516) (lf 9076545771971115532324) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104933028053) (lf 963864884028997667))) (node (node (node (lf 5033271307) (lf 94564442800158) (lf 5033271307) (lf 5033271307)) (node (lf 65424767508519) (lf 891809493645049904) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765570287955020955674) (lf 891813886658396216) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3195139)) (node (node (lf 1237141) (lf 900818886352961588) (lf 1237141) (lf 1237141)) (node (lf 8389107757) (lf 138004547862616) (lf 8389107757) (lf 8389107757)) (lf 7315693637) (lf 3440955)) (node (node (lf 3825606695) (lf 698134917183275016) (lf 3825606695) (lf 3825606695)) (node (lf 44535120453641) (lf 6789140486433576091660) (lf 44535120453641) (lf 44535120453641)) (lf 16980484301) (lf 3285391)) (node (node (lf 105015240155303) (lf 1130531059349127182) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395977) (lf 8707691955289546227748) (lf 53331750395977) (lf 53331750395977)) (lf 7986667575) (lf 116559171977280))))) (node (node (node (node (node (lf 286725) (lf 6442975267) (lf 286725) (lf 286725)) (node (lf 131403384938639) (lf 698140415546802196) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791060552) (lf 882795692824231972) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 136905775440055)) (node (node (lf 42334217805837) (lf 109955995140126) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 1044931880975925296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 8707908139066776682552) (lf 1810587) (lf 1810587)) (lf 3293443)) (node (node (lf 12416376969) (lf 1116991671687970868) (lf 12416376969) (lf 12416376969)) (node (lf 1564735) (lf 1130533264412213352) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 3375425)) (node (node (lf 7046750217) (lf 698140414741495816) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874309) (lf 6494001588452941152268) (lf 57729796874309) (lf 57729796874309)) (lf 9298226494919463764140) (lf 3277173))) (node (node (node (lf 1409359877) (lf 1117002666804314179) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 882790749182656534) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 6789194543922755797030) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131113)) (node (node (lf 1433743) (lf 7896017206044386557996) (lf 1433743) (lf 1433743)) (node (lf 9076653869361651826838) (lf 1130533261190987832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 9076861061328427384936) (lf 6241820749) (lf 6241820749)) (lf 3260687)) (node (node (lf 10551816850382935736334) (lf 1116992771199860790) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 581699) (lf 6493992579054663139336) (lf 581699) (lf 581699)) (lf 7449927719) (lf 3162443)) (node (node (lf 3020251147) (lf 1044920334828765192) (lf 3020251147) (lf 3020251147)) (node (lf 110514207752328) (lf 78071231807502) (lf 110514207752328) (lf 110514207752328)) (lf 130857723297968) (lf 3539325))) (node (node (node (lf 1105927) (lf 4295213084) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 1044925283906158628) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151174) (lf 91265371340838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1121531563521933496)) (node (node (lf 46731190509587) (lf 7896161321232462676012) (lf 46731190509587) (lf 46731190509587)) (node (lf 417835) (lf 1098986071620747332) (lf 417835) (lf 417835)) (lf 1827031) (lf 3440927)) (node (node (lf 29140078338053) (lf 1135023662652096576) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111478853765) (lf 7305703361494888349704) (lf 117111478853765) (lf 117111478853765)) (lf 13282196222757368004680) (lf 3178841)) (node (node (lf 90673421238059478307651596) (lf 1130500272888872972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 738672808166719510) (lf 59928820162629) (lf 59928820162629)) (lf 66528305913909) (lf 100066497314846))) (node (node (node (lf 11208417415) (lf 136347495432220) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 1130531060959739942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 891809488611885104) (lf 66526963769431) (lf 66526963769431)) (lf 1024097)) (node (node (lf 47830836371463) (lf 7527172397661583638574) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056347) (lf 16845045840) (lf 2056347) (lf 2056347)) (lf 1925351) (lf 3440943)) (node (node (lf 127005875364007) (lf 1135017065582428232) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512007) (lf 891787498379329544) (lf 13490512007) (lf 13490512007)) (lf 68726792478765) (lf 3309923)) (node (node (lf 1433647) (lf 1130538755796418572) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 792723700276658212) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 139104664461525) (lf 954870335063883822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136350381572160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651726) (lf 882790749048438804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 8560181053094384680996) (lf 14295916691) (lf 14295916691)) (lf 1117028513516142774)) (node (node (lf 11610988677) (lf 136347495432222) (lf 11610988677) (lf 11610988677)) (node (lf 105015777091751) (lf 1071953478740197424) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826971) (lf 8560181070686570725444) (lf 1826971) (lf 1826971)) (lf 3514795)) (node (node (lf 1515657) (lf 918833286473154612) (lf 1515657) (lf 1515657)) (node (lf 532543) (lf 1130537662458789992) (lf 532543) (lf 532543)) (lf 15906676901) (lf 3195205)) (node (node (lf 3825508361) (lf 792718755695558664) (lf 3825508361) (lf 3825508361)) (node (lf 57729259970569) (lf 6051198666989325418510) (lf 57729259970569) (lf 57729259970569)) (lf 1648378493627318318) (lf 3252619))) (node (node (node (lf 4630618117) (lf 112163273048140) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 1044920335768289302) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 792724799788285990) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528306077753)) (node (node (lf 1171593) (lf 819749696624312364) (lf 1171593) (lf 1171593)) (node (lf 66524279136309) (lf 891820488761327684) (lf 66524279136309) (lf 66524279136309)) (lf 6241755165) (lf 3162391)) (node (node (lf 319523) (lf 963880277192015936) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 8560027915313891016712) (lf 1630403) (lf 1630403)) (lf 16040927463) (lf 3457357)) (node (node (lf 11611234443) (lf 1071941932593037320) (lf 11611234443) (lf 11611234443)) (node (lf 127556839309448) (lf 6493992585651732906004) (lf 127556839309448) (lf 127556839309448)) (lf 1990771) (lf 3441023))) (node (node (node (lf 4764803079) (lf 94564442800156) (lf 4764803079) (lf 4764803079)) (node (lf 93089501971846011145191444) (lf 792724804284579878) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 9076861025044543668262) (lf 135804116164807) (lf 135804116164807)) (lf 2056435)) (node (node (lf 10182981059645083369476) (lf 1135001672419639340) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 108862053679174) (lf 1548459) (lf 1548459)) (lf 6510288977) (lf 3211559)) (node (node (lf 125905692565637) (lf 136347495694400) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 8707655911099364409352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16712016101) (lf 3359067)) (node (node (lf 103915728511141) (lf 1130512367516958732) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 6789149506826970382372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 112434528969722038816768052) (lf 117653515821086))) (node (node (node (lf 1188989884648439812) (lf 954875276826345500) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002857885867424645268) (lf 1130534359494672422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865737) (lf 1044931877553242160) (lf 66526426865737) (lf 66526426865737)) (lf 794689)) (node (node (lf 12282159251) (lf 918829987938271278) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 138004547862608) (lf 4362575917) (lf 4362575917)) (lf 8929278100447367282850) (lf 3506485)) (node (node (lf 1035923583015338118) (lf 1117004865827766348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 1044909887320686600) (lf 1646665) (lf 1646665)) (lf 13429720636300764741676) (lf 3260777)) (node (node (lf 61026184060943) (lf 792718756098211854) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040648847) (lf 9002803831672416895012) (lf 16040648847) (lf 16040648847)) (lf 9298276040563618513076) (lf 98962489499700)))) (node (node (node (node (lf 1597573) (lf 138546787147840) (lf 1597573) (lf 1597573)) (node (lf 35737416622125) (lf 1044920335634071572) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 1062939679261327396) (lf 1744981) (lf 1744981)) (lf 8121147509)) (node (node (lf 1171471) (lf 963886874261880862) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 1130538758212337712) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 9076861041537218084932) (lf 2056395) (lf 2056395)) (lf 3260681)) (node (node (lf 253979) (lf 900819985864589366) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 1130537662727225452) (lf 4228243487) (lf 4228243487)) (lf 9003074085041038983332) (lf 3342661)) (node (node (lf 7046897713) (lf 882790748243132424) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745161) (lf 6789140487533087719438) (lf 57730333745161) (lf 57730333745161)) (lf 16040911023) (lf 3449251))) (node (node (node (lf 13221568645) (lf 116554675683395) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 1107970730551590934) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 828753596807315494) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8120901689)) (node (node (lf 11879424137) (lf 963864884029161516) (lf 11879424137) (lf 11879424137)) (node (lf 66524816023605) (lf 138001863278660) (lf 66524816023605) (lf 66524816023605)) (lf 16980353229) (lf 3375389)) (node (node (lf 1368227) (lf 954875276826345536) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 7231871349203642138632) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16577847527) (lf 3342673)) (node (node (lf 8633859947400709554314) (lf 1107970729612066824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 738671708655091732) (lf 13758980235) (lf 13758980235)) (lf 16443662547) (lf 94568939094044))) (node (node (node (lf 4764917767) (lf 98962489376796) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593222676) (lf 882796796832153638) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553951382) (lf 828759094365454384) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14020088509751603462204)) (node (node (lf 12147925125) (lf 819750796135940142) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 1044943975603830854) (lf 1564843) (lf 1564843)) (lf 942183) (lf 3457321)) (node (node (lf 1026919682161262724) (lf 7896125307828606435400) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 7305739390291907379208) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3318163)) (node (node (lf 130304812884133) (lf 137998105247756) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 747687704002871332) (lf 130306960629957) (lf 130306960629957)) (lf 139104664576213) (lf 94562496806956))) (node (node (node (lf 13490004101) (lf 136347495694364) (lf 13490004101) (lf 13490004101)) (node (lf 65424767508531) (lf 1130504673351368752) (lf 65424767508531) (lf 65424767508531)) (node (lf 12691900407449987498056) (lf 882806687940509752) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 8120967233)) (node (node (lf 14429905047) (lf 1135002771931267118) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 127553751547992) (lf 4094074909) (lf 4094074909)) (lf 7047258181) (lf 3277113)) (node (node (lf 3825524773) (lf 1135024762163822678) (lf 3825524773) (lf 3825524773)) (node (lf 40136939708425) (lf 6051207673089068548108) (lf 40136939708425) (lf 40136939708425)) (lf 16980484325) (lf 3309933)) (node (node (lf 91277957943850287122169894) (lf 137998239399950) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130856783528078) (lf 828752496758816804) (lf 130856783528078) (lf 130856783528078)) (lf 8121147479) (lf 109964249595968)))) (node (node (node (node (lf 1335435) (lf 918844288233209928) (lf 1335435) (lf 1335435)) (node (lf 11879702701) (lf 1130537656821645332) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610133) (lf 1044925280483475492) (lf 64327403610133) (lf 64327403610133)) (lf 8121147481)) (node (node (lf 1215997189164187654) (lf 7527055302971760164908) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 7010591510958326464662) (lf 138001058037816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 127550328864848) (lf 6510321749) (lf 6510321749)) (lf 3195149)) (node (node (lf 10478164998020038606868) (lf 7896107283534492270646) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819284142) (lf 6051162634893771505672) (lf 12819284142) (lf 12819284142)) (lf 7047274567) (lf 3260743)) (node (node (lf 10920940896786177097736) (lf 85221278613512) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 110514274869385) (lf 738668410120208398) (lf 110514274869385) (lf 110514274869385)) (lf 16040960177) (lf 3416479))) (node (node (node (lf 11074183301) (lf 136350381572192) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579221) (lf 828752501791981604) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254343) (lf 9076626837863919976486) (lf 65426915254343) (lf 65426915254343)) (lf 136905641238713)) (node (node (lf 1204243) (lf 7527172396562072010796) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 1130531062973005892) (lf 12416639157) (lf 12416639157)) (lf 6510338079) (lf 3490077)) (node (node (lf 3557138469) (lf 1135019264605519936) (lf 3557138469) (lf 3557138469)) (node (lf 97926681115943859833552900) (lf 8707610875103090622472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781927) (lf 3539285)) (node (node (lf 59926672416781) (lf 738675560435449868) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 6493992586751244533782) (lf 44535388921925) (lf 44535388921925)) (lf 2007157) (lf 6442737692))) (node (node (node (lf 11208302727) (lf 112155286831132) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025317) (lf 137999850012710) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 7305793455477668479024) (lf 53332287348821) (lf 53332287348821)) (lf 1139548160517701820)) (node (node (lf 1237015) (lf 963865983540789294) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 1130534361642156102) (lf 1466523) (lf 1466523)) (lf 1925349) (lf 3457325)) (node (node (lf 3154436103) (lf 9150539933640156676168) (lf 3154436103) (lf 3154436103)) (node (lf 98531217821732469624815622) (lf 7305793433487435923464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943787) (lf 3514795)) (node (node (lf 8707655931444491223180) (lf 1130533258238197772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990904631520952460) (lf 6789194542823244169252) (lf 990904631520952460) (lf 990904631520952460)) (lf 139104933028021) (lf 94568939520044))) (node (node (node (lf 7453250302387237781643) (lf 95661806960670) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 1130512369932877872) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 891813887195267128) (lf 1827037) (lf 1827037)) (lf 3219847)) (node (node (lf 10134659209) (lf 918833285130879028) (lf 10134659209) (lf 10134659209)) (node (lf 8389107741) (lf 134150821412952) (lf 8389107741) (lf 8389107741)) (lf 7852564549) (lf 3473723)) (node (node (lf 3288653833) (lf 1130480481410842632) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745223) (lf 7305649320498383061004) (lf 57730333745223) (lf 57730333745223)) (lf 16980484269) (lf 3309935)) (node (node (lf 97318524477583) (lf 1062934733740933134) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513262256791060552) (lf 8781478931584518651940) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 113038991888536552793096246) (lf 116553870237760))))))
set_option maxRecDepth 524288 in
private def p21995 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ec27e8c1b180a16d41ce8c13181635a4307461189e204dc29a81710aaa09c46b18c1d06ba2fdc67a8bc51ae2301427e8611182d35c61ce8c131ae2302a6b1c535026e05c40fd8295182e2fdc27e8d631ae70cec6024d6f809e3522001c003182935466a88bf71ade04dc29a8d5c9ae314a46b24d6b8c7a2fdc6a8c1951ad5000e6a880029adf2f540bf8d6b8b462f926b3c79b0ec6136a6a8c1fb183a18462ce8d5e83f714c42d18be5032a05fc5fb8bd5052a037609b81708007000c06e81fb183a18445ea8d4782fe29166b58be48d131a2438a478b8f321e2a308c00301ba07ec299813702e20d741618bf683f714cc1978a450c7a2fdc0c1819517aa2f9409b817102de351c304860303f60db42a88d5109dd0376001861101ba2f540bf8d6d17c903760018611183a0cec6028c130a66305c09b817106ba09c45fb8cf5178a110c06e4611867630140158c130c222f54026818317ee1a946944d5b8d2601ba308c533026e05c4308816e867714cc1ce82618a0e155206ec04b064a00ac03786930d221e6c3cc870f0d5e343419d833d01da306c1e68417083a02fc5c08bb50072098406e435d832a2f946a3835c8c230a5430846a59a2601ba308cbf7032a08845f24003982e302c30880030a5e14c41aecc190cc23072001c615009e304c0018bf70c7a18fc6b38c1d18362f542948d49087e16c4329871b0e421e6c3ab87850f2617342ff841f0506356c5da4003809e0c9c0c1819517aa2f9409b816f1a8e079c0ff8c19173a14941ae87190e3a1e643c786910d4a01bc001809e8c23302c60b8d6317ee359c5ea861109d2137429785311832155c60e852d025e013c1938c131a921c6c38c879b0f321d8c34884db00de16c40158027183630145da842d04c217c2308cc171826359c5ea817f17ca18446b6cc1d1ad716846afc661183118466b38bd50a5a35a4097804f064e18440378027176a357c1af871b0f361d8c2d7860e8c230c9c349869b0f361c143b187230b5e18441af4d6984e2013c6b28bc5052e30746a487190f321a44080c06f004e04045da4d65809e0c9c2208d6506bd352e38d8d1c8b5f16bc26d85a11a95359e0278327026e14d467a8171178a09c414a8c1d1a7611146b2c7190e3e1e643be86910d660016037800501d9358e605804f064e060c0ca8bd517ca04dc29a816f1a8e079c60c85570a4a0d7439087570eff1dfc2c74d09882e34226b0c29502e1357e2208d5a9abb0b0c0b84d599ab207b460c4d5b82022f12694c32500560cf4686841d1a52306c1308bb49ab30fbc5ce81eb0b422f926abc451178935560858bb49a13106c20f8c051a122ed26a9c6b90d8935461dc85609a27344c3874d4f80563432694c02b067a343420b8c1b0a0a34a26a6c53519e9184621d86109a97155c60c4d49864e14a421f835e9a8f08046784d4582162fda686c32509fe106c19e435b864e0d6a22dc32f073e343222cc4590912116a6a1c40b08ad35060848bb49a7f107419e4d3d9a7634f40764761865a1d8269ec26f0e3d34ee294844506bd1a663ab8698854f14f4030836c854b0a9416a82a69a73102c21a4d378a0a18fc2aa4d3580a201ec0074d338f1e1a92137c77d0d6509ae13782cd04d5334e0358cd291570bcc17682ef115534c609a803b02a134be1d983f29a5b1e8c36fc7810dbd0a4628a8158851b0a4414682e89a570c7414f4d298b6a17c20b9c53f02e51ed63da870385921c2c3814d27850e1ebc37ac7970de9349620685bc9a471c6c690c79b0f09347e09c81af004134762968d1b864e0d7268cc32700b20d7a3c3c77d0f0d345e09b853b09dd345629d805f02dd344e3cd86929a231c643cc86909a1f186457a47a18f421cf63cb873c9a1b00dc1a94d0b89de193c2dc849a9a1301041a94d07864a0cea1acc32706b134163cc87189a07121c24c83de8b6f193c2db4d01864a13dc1c3833a8b6f16dc24d447b8bd619721e9c5e70bae13ba1e7c3cf08f60f4a225c44b19ff1a34363465f896e197a285c64d0cba197c2da850b09dd33f609a80350a26097c0ab4cfb80820d3a33fc00f0cfe19f267cc507069933de671869699eb04dc149817099e714d40b84cf1826e14d40b7474b89660f8a342c6850e9611d237bc77d0ded332e1968135008600823c4c4b309350006004800119951aae3cd86aa8ef31e643bc46898d121e22677c51500860d42676c7570e29332e0678ccb08e933ae21d847480ff046c03f41fd83fa07ec1744ce38efa1d2a488c24b12211b0e67186c299d314fc0b84ce780fe0082672c13702e5338e3d5875899c30edc03f40d981a603640104cdf896610c266ec1370a8205ca66dc7130d5b1df435647758f1e1dd266cc5b50bd9332e66586aa99af193432f4cd58f361c3a669c54102e133463ba878f0e211d063d587408e8b1ae43ad46dd8f3e1b72346c68d0e89333e23a8ccd8e1e332e3cd874899931bb43cb86ba998f1c3c3cd876a998b14dc3074cc3827204ec1744cc1835a078265ac309196932fe38486b98f3e1ae2375c79f0dd532f62318409084d32ee204844a997308bc0d6830105d132de08a84b1023d32d611382868ec314441a9467b8cf61d8426d46e98f021ba2371c7ab0dc532ce205843299631c1c657c7ab0d851b2e3af86ca8f531eac3d4468f8d1e1afa656c3b507b9) (ReplayFast.packedGroup 6 0x141c2828503180a306c60b8325083605f45f28631183a16c43bf852b0bfe1e343cd87630e1e1e1426d833f0aca17323bfc02f016e2e02318c27b17aa2fdc60a844f0a0a306c6098507180a106c1b0805d00060dbc299832f0d6201841b6827d0c120424318444f97ee09ec5ea8c15089e30740be8a44889f1ac40848c1300ba0cbc001836f06c2305431d8c1b1a1214cc358806106da18242278bf704f62f5413e8631006e116c1a886cf896610ca318cc1b17ee2ed41358435049623e21b0c05d182a14cc001836f0aaa1ac45fb8c130d9e306c3188c150a0e0d82367c05d182a14cc001836f1ae11ac63bf827b982a0174299832f00060dbc09b806b06da09ec0b781710c1230742cc8d5e8cfb09c44af427b80ba000c1b78c150a662fdc13d8d6b0aaa141460d8c130c620d86084867c83f7304c02e8c1503f6000a13dcc1500ba2cac0018c1303f70e346b940058a46001202ecc1518160c9c358804703f618545218b2b00ba017c5e28bd50a5a09ec5fb863d0c7e304c60e8c1b08820a0c1b0427b8d62290c595805f17aa01745e2827b181614b4097805b173a011c1938c15182611044868be50b4230640f986ce86c316c42ff83610f212436358805f1219290e60580030702304a3b9c79b0ee51ac660580030d62304c1c08d828d6307ec605800318260e0459580bb0d611b3e36781628d6330545fb8be50d6214d448646b197ee30540018c1306e630141b7838116562f9452186b1121b05f45ea47158766126a358c32d0a0e00dc1a98351026e05bc0b886b10e2a19142e984ef0b2615cc2d44715826e12cc31d8603086613bc24880b507f315cc1f143f587ea122c1fc452789fe10842e741fb98160c9c0018c150a4e304c1c0837303f62cac6028bd504c201642968531020e043460e8bc5176a10fc060828301da1acc1b0c77d0e3e0d8237cc09f0d431e6435046d3837e13f41e685ae8a4f302c0018c1518260e041b98b2b180a149c13085311ad91b3e36987050e460d82293cbf70a4e35ec5ea4527982607ee0018c1507020dcc5958d6b1809002e3d586f9059100162ab85ff0f1a1e543cd87050ec61ad426d800b01d9000e60a8003008e07ec035806900c22f545e28b2b121a149c30a863d0c7e304c60e8c1b050614ac22185b10bfe1e443ca877d0e0a1a5c35a80048a4f24340328b9d00c22cac0358bd50a66011c609817f17ca0cec6028d6d064a168c60b84fd1a521c54387879b0eae1b3c3b38526921b0184035877f97aa243459541fb800630543bf810f03f534d6060841d0062033a0fdcc1503f6000a679c41f08e91c662da860c83f71dfc0828cf317aa1dfc0238bc51656302c2968327182611041af87190f321a440fd806e99e71dfc023806718162f145958c1308823554488c02712211dfe605877f00be2f542968bf700ba2f1413d8327008e34d2488c91100dd134e2698d1a92231a6c382872306b51dfe595877f00ce2f54486c18317ed1fce222827f1a791dfe5e28bf7008e006c6058b2b1826060c5ea877f032a2f923bfc4410a6a0c9c2d185a1182e306429285571aca0d7c138872102da1d5c0f3877e8cfb304c6028bb5083a2fdc60d826b086a244221ccbb517ee306c13586311219000e0018b2b182a10e40878533065e0e841b6867d17ee131c07b80f112be2f5413e87f300ea05f40108be501460eec673c5a107ed257e09b8cd28cfb19f429983a11afe0cbc1b684c7148604dc0b78cd3063a1824151845705ba08d42488075016a02bc67347938c120a9233ec10f1afe2fdc299832f07420db46b58555180a141460d8c130c62106c4af81091a7110e60018b2b182a302c6ba8615087218f431f8c13183a306c21f85b11b0214a419380571a761c843ab87930bfe09c41418bd5026e33ca21cc1030cf910d621a84810871361634485ce8cfb2f14605867d17aa2fdc13d852d00ae0c9c69acc1308820d7c38f877d0d6603b40608d408cfb302c5e28535026e05c4138867c99c3182422c46b1865a141c1a8835301a600840d9808d0142338233ec057064e042405a80af18262ed45c08b9d0882030401680ed0d621acc3cd877d0cfa1c7c69a84d906bd360e0878b2a9aeb30540018b2b021e35d26c0c107178935de19683529aeb35d427880791aed35f604f8d330e3935de5fb85550a6a35f45ea4d759aea35dc6bfcbd517ee35f605d8d7b82fa2f926bcc4ef036a164c1074d4b8e1e1e6c02c8d4a9aef302c6098535026e05c41388d6b180a0c9c02b84411ad23502486c24b121935d60818bc49ae314142aa4d6b8a6a09861d182609ad300c420e80c1067a03b438686af8f321aba6b1c49108a51356196803d09a9357609b8d5c9aaf0ecc1fb427d84fa09ec6ab8c1c8e931c3c20e879b0e9211e22d7c5570add149e09785a11832149c0f985af02c609c43074d51818203b2308c1ff19e113561ed835086bb131c24d41fb804e3552080c5251a35000e60a8003020207ec6a88c1683f707ec08084fb183618fc5fb818306ba2f520fdc1010c7635ac60d84fb182d04063088bd502fe2f94080833b180a168c27e8c16820307ec3088bd503062fdc6058c1d009a13542698c131a9210fc39087190eae1e643c986911ac63074026828302022f126b1cc130c3e17fa0fdc61117aa060c5fb84f109a614c40fd8555182e)) (q (ReplayFast.packedGroup 6 0x1d964b180e9124115765e48bbf03022ef2130c0610e41006e3c18061003600dc3b285071aee0d44259832d07ea14bc130859d07c612442ae84ef0ba6042421947838eca1c8401b850706a235dc3b3c4b307ea0ecc2ce83e28ecb000c3b280610e4d1d9605d8003021e1c9c3b287250ece1d3c0c08bfa8f030edc03f44d389a6341a3bfc391070a30223bec3bd08011dee29c836c8ecf2f5c1c88bd88ecb2f9c1c88be88ec70f24680475f8c9616d432447578a1a0d423aac6250c72308a3a9c48909220fca3a8cd770a222e8a393c727181a0dec60f474f8e762fa40be8bd88e7706140cb8bcc8e6b0804397c53b02dd1cae3958c0d06e2301a395c38506f2300a385c47f0e151ca6356800e8e4f0e441bc8c0e8e4b15041b647218a660db2385c48307e511ee326847a823f045408f4127822e049a096c1170259048608a812082470454091411d822a047219bc325066d0ce619283388e0b0aac65a412b822e04aa094c11702510d7e193835e87db0e2c1f646cd8e161b32360c70b0d811a2e382868a8d371c1434d46b38eae1aca343c7570d0d1c3e3ab87208e031e0439746d78f021b5a376c7970dd91b563cb86d48d7f1e7c35f46838f3e1a0a368c7ab0da11bc63d586f08dff1df43c846fd8f1e1cd21d8c79b07611a7e3cd869e8d6b1e6435a46798f3219e22d9c7830b65136e3b384da8df71d9426d447d8eaa11f236cc75308f91b463a7847c8d7f1d4423e43b18e520ec235ac72707611ace39583b085931c0416446b18dfa0b22353c6ff05911a0e37d82c8801f1a0c00746818d02003a33cc679001d1a1e343800e8d171a2c007410180a60402153c32f054d19f61c08d6e852304d4148465f8c9e349232ec0591a39196e326865e8cb30cb467d4631865a33e2308c06719e9030e08c80c28b7b193c2de41b7827206da0b7c13702dd05b609b816c82b304d40ac4157826a055a0a9c13502a5055609a815482d704dc0b5434f865a0d3a1aac32d06a9158632885608b9b193432e452b8c9a196a291c64d0cb10db6197836c82a304d40a84351865a0d421a6c32d069907ee03381fa8873019c6a641e580c61842076c06b19b901561968cee800701540818bc501da015c6058055000615040288b9d0a562fdc02f81370b9a05bc0ff8be483bf077c16781e484f7120c1fb40ed80aa350402a80ed0a5609ec1b780030a82017c197836d0c622e7421c843b178a3544359877d0d4e03b42a0805500be04dc0b781e7016a148a318c0af00a9182e2cc85a68873000c33e80ec800714ac5ea8003030a2fda13dc00317ee09ec6098bc517ee000c31c805501da018419781370a821ac4669816f04e208040ff863106da10ec26383f709220ee422b86090c16209c27784f102122ed421c8d690a223012318c6b101da01545fb839f180a000c27b813701da150402a806102de080460c851b182618e42a386310ed51ac65fb8003032e2f92318c79b0e1e0fb46a045cd832e000a1f6c03107d9135628684d4840b0c7465c42038d7e0b243af870082e3017c09b8d150a76080c10281708acb017c00240ed80aa0424076417182e20a2c17440ed81da14ae0878054853b0ecc1f140ed80062fdc13d8c0b00062fdc609837f176a147c1938055026e017c14e8bc501821104076835f183a1c7c29f877d0d6635441388170853b040c02a41fb826e0a7467440ed864e1fca02ac0031656066c5fb80ed009e015460540ed9656000c0cd8bf7030e2f54076806b000a30740fd8be5026e15040b782011abd148e04f807b1701113e0f3809e81db000c595819b17ee04140764361826e0a5429f816c81db2f140768bb500062cac0cd8d44867f04dc0b8816f051607f2076c0031656302c0c38bd5026e066c5fb81fb17ca03b4031833f183a0a5429f836102d90cfe0018b2b0706111448840ed965603040018c0b07060c9c0c38bd5026e066c5fb81fb17ca001460e8d3b088a1c7c3be86b301da09c419f8170800b04dc00243f98f3e1cea1f6c32509ee34fa1cdccbf0645058e19381628733108419ec32506790d8610083f486a70c0c174433f82d614ec0ff83f482e7019c09b829d02e509f628f8d1a84f706145ea41fb80060664595400d826e00320b1c44106bd01560268055026e2f5202ec137052a334a02ac04d00962f545e2800d8526334a002c53f1ac1000e13d8005178a000c0838b2a8007305413d81fb0c7a30746a38002800b01745f2827b182a07ec31e8c1d00060a0c29580550c7e306c2d886151826110c2ff87950e0a1ad4076800d0b42168c60c8c1709f6001202ec00300aa09ec60a81fb0c7a3074295812f050618fc60d85b10c2a304c22185ff0f221df4368805d02c507ee13d81fb1b05017602e8d591829067e1f6849a800709ec60a805d0a662f5409b806b02e20b0c02e8c150a66000c1b7832f17aa01ac1b684c704f633d409b8171052a0d5c13e82a9033e1b6438587250736115c2058d3718360e6420d84ff064a307430d85b102de079c2aa88390b32140c60c8c170a46155c2c784db0ef61e6c3b1427d84f6305402e853300d604dc0b8829500060dbc197836d098e33d46098457071a1204248840b08223014283835319f213bc01e83f884f7305402e8533065e000c1b78bf704f62f5409786b100c20db421d827d18260d8430a844f09e2) (q (ReplayFast.packedGroup 6 0x2c6c58c8b7d0a822ea419f8049039e096c03781530d26144c66a8399195504066548101171a07f4227cca500e62dcc1c98ca283fb01cc5b9802516362c645ba8c9d03fa2ea4024806f0d261a4434f86a1089e329c0c3819b0332064c6278c8918e230940358541067e1d460e7825b02a1113e0398b7300f601243a88c2502f2313c035844f19e11d460398b73004a14240aa81b901120ef43a88c970792328a3a8c39d06a107f60398b73004a2df465381fd18e2328c0f28c4f02f201340c18c2500de322428486930d2e055c66a8ce304ba097c5dd8cab16fe185465284cf0ea12dfe19d8c971a1a32925bec06500e62dcc0c38199189e31c40ff8b778a8205ba5bac07303aa2dca0fec07316e62c6c58c817f0316313c612806312c50756292804f004a2dd468d410180e62dcc0808c25031602e4638410180e62dcc0fe8c890202313c0c3817f03a907f60398b73032a066c0eacc71194e074447c410199522c6c58c81d518e2040465141d583aa07440aa8d3109ba137c12c833f03fa00640b681b7051e0ba2080c07316e62c6c58c8199194e14244b18157008e01ac031825d193a2ea45dd837d004e04045bacd1100dd075612d81d496571cf436c49eb8a26055a3bec22f07cf0c74151417188fe115a039c0bb00e601840b885a70a72329c638860b02de27aa0b8c07307ce309401a80bb18e22c6c58c8509074214cc5be81570aaa313c1628b7482c7036c659410781e2030a039c0b50efa0f9c6128035171a01cc0ab8301165501ce6528c9d00e6329c1bf851f07ce309405d8c710a2a144c64b8cab02e200bc686870d1a0a058c0834b2b8efa02ec66081e100e6329c1f38c25006a31c44f582d705ba017c0b5816f057e0a8c27580ef1a3d01ce64e8ca500e60de465140739656328c1f38c25006a14240ab877d00e6327409a80bb016a2dda5bec03500be258a5bbc053060231c45c681e100f60b740d88827195214bc2aa84d3192e0cb46bb84ef0bca197a3bec073193a0f9c6128035194a02bc05a8ba919462e3402983790efa329c47cc50902a91df628f8d1b09a61c7464b86fd0efa01520b8cca7032e3222039cc9d02e201cc1f38c25006a02ec6388b1b16320e944b18509189e055c47c8b7582fa322247cc171192e0dbc1f38c25194a33f412e8cab177613fc01888f8965702bc5d4417186de0f9c6128035017631c458d8b190a2a0e8c0ab8155194e0c040578ba9016a2e340cb818100f63224627882702e232a21aec40b06b90f9e05d83e718e12916259829c9487107419e41d583aa05424f5c181189d0f9e0c483e692c714d4284820581ba05bc0ab820502a9258628a815692bb14540aa495783a20552490c16308821a16342871e820f041c5e5491f806a0542488c031064a03043948d34921b131c6ab48f9883a352c19e43e7821e32221f0c3e109060f9a3c7c0310f1d224e2a080a702dd20e62c085a6840f081c29d8ce48e5f081c397416380ae058a37fc5b11a1a17fc37f871289a700bc1e484d28e631b7c35344d388021ccc3988cd51a0a134a413c053020207bc6be4821845e09923b7c5470bfe1bfc3b747f3846e197a3d5c1b509dd1e7e244849107ed1e6e3b585468f33123c24c83f28f2f0efc3684795998e151a00dc07900351e461e38d0084ff09fc2004475883a11d23c7c41d06711e361d983dc8f07338c38f47639a9210fc3b1477f899e000a3b3c4f30a8d1d8e38f8ce308ed1d263a483ec8ea3107c23c474f8c6e2f7a39dc0e30cfd1c662cc85a881ab0354061470b805e1d8a366c4ff06791a065f3844317e11576351809e899b00dc2838350899314c431e855484f314c431d8718803702d400d40eb8e9e2fec5e7818117bd006e00d8103000603ac13c8b7517322e445cf83c909922e6c220895702122e3c20e847d12b9132603087210f1e2e8223ec4b3083310c424883de84f3042413c82610006006c07581030e161d4c2188283083230346038b83178e2edc1938053005e01ec1e480c110361a0220cc10904c211f420c8441099e258220ccc0316fe10645d9447d96ee2f0c5d58419879210744aa428387660f7a13cc003003609e414183f4854f017c39a428381d61cea13fc6fd0e2109e6001801b01d6040c03082a70e4a042408782a504f21e0c028827f18462f64141878c84ff09fc5f98bb118022f3c19284f70506106213fc18517a22eb45ee832509ee09fc20cc4431ad109e65e48bc1030a2ef2075c72b00c21c843bf8c07070e307a00dc1030aba2dd400d803700062e7c0758767174103ae5c889eb006e1e3c5cd832700ae110428f882106be1c6c38f826f19c61d4426484cd0212043c5c78b97018200b46a8863901d619fc13c847500fa04b420c86cd08f91d4623b84730c5a105c3a8478f972201841538725174a2e4c14184430c42247c4b182c30549157601b855d0ecf141c1a88d7704c21d9a3c6c443123d15762ae801b07ea1cee3c7878d021e1e4403d80bb0f2a2f6439d8bce8f2b014c32e871d1a66027c0f58bdf030a2fa23c8cb8516f206145be478f821e303c5fa818517a61e3602f87858a761d962cc816e8d031a043b0c6fd08011d56286829c885b10b43b0455d80c21c94153801b020602ec08782a50c9215743aa876511251d563aa878397f2307c0c28bd68eab1d54600862117f5) (ReplayFast.packedGroup 6 0x2924284849905c60b640bf819514d22a9429a816f148213bc2b083991af11f6e02180370fb62922369c1bd00ea1b4a452c8a5021e0992369c2d105c607840de86d313a22722584c07b011127464d181bf05a20b8c0f08499090e0f8c4cf83cb099e23124e4c499090e25f401b803500660f943ec89d11376272c243849513aa26fe218841d11851b4e58486d3181e06644ec852f13b206f400a801705a20b8c0f082d902fe062c0ca89c1137e27240b7850909da35e2607c17f07322702605c18b148d2c262d68b0900da30240df81bd05a20b8c0f084990232121c24a811b199600fc28483e5032a302c5f9843702fe295c5048a71079a10844614c0b82fe294a584c6d3073201b405e4a4185be12540028a4093930b7c24a89bf13b227242848535000a13bc520cbf30b791b4e17182d90da6029c107489f913e010c01b8988913f265c01a8a408da71b4c44f8b09131230240cc816f0a6a291a584c89f0da630240c5818d02de14d44d34a6d8096354244fc07503791b4e0de80350da626bc0bf819914da33c458446d3890e126408d811919960f940de803500460b4417181e10da625f40bf89c102de14d40cc89d88da706fc60583cd09fa1b4c44f877703da33b46838c0f13160e2452e4c0f82de14d42d34c0b932e05fc52b816f0a6a066455e4bf7872e2ae23edc18b13551f663ec8bf713b91f660dd81bf149106f616882e303c2126424381bd151627143ed83e3147607043ec83cb1501300e0bc898e8fb70b4417181e10fb506f616882e303c2300c0de8499090e303c1f18c0a8fb7046408d87da981f27040ba8181137e23e44ec4c0b8232046c0df87d913a20f2c6658a5d02ea000a3edc155026a138c01047d98232046c3ec87db004127464e883cb078e272a4e8c9d1079a2ad2604cc0902ea062c4c54c09947205fc4c44c05980a06340c08a38980b291c0ba8a6498070b4417181e1037a046408d8a691806008409a8c0498070b4417181e1037a29a46018c0582ea2922601c4e302a906f624c8119090e046c09b8021065a138c1f281bd13ba300c0aa8a4898070cb456081bb0fb60f2457641bd890e126419683e51806121c24c832d07ca06f43ed8c0513960f1c4e84c05865a0f341e58ab49807138c1968c03037e1f6c1e681551481300e0aa89be97ef06f44df447b896a0c0c23d4685887e1a146a44bf384be054a5f2c087024115ce2b9857909dd0cc6198832f08a92f760d9820e97ab15dc2b884ee97a717642f484ee891712442458456978f02941b583f484230bbc10b8bc6841b084416b820c97a3131c07884569797029c2cc8221041d2f2610a8bc7834a071a5e2c56319ad2f0e29f816c9783172c1294bbd8826030a5ddc36b1a5d2ede031816a976b257c1fa4bb38dda09425d8c2f5027e0ae412b4bad8a1e05525d5c00b0db607125d4c50f02a52e960ae81f48a1715c42854ba38ad612b432b4ba18b32029c1fb4b9f8bbe17321ddc3bb014601fa5cec15b0bea0a925cdc1651a552e662bd857509dd2e5e047808b00412e4e1df84229723036c2194b8f8dea1b1a5c6c53b02d92e16031820e9703103c0614b7f82f230c239fc6c10e7d2df6205845496eb0da42774b7382ba0a1258dc57f19ad2c662c0809303c11a9e113815d0d4e1ed637481f68eaf17f411387568ecb14dc30647578f6a198a122c24503911d4617a84a7010e1cee06581228e5f144c0a946f9886610bc02087568d9b00fc0a846a18a12054a349c15302a21374008816e867b10740188ccf06791a4628485f1806a0552130c3a104c10d4e2f885ed045e0d4a2afc6d10e7210a2103c063040d01ce3168cf2807310843664029805200e41cc8073189d0e66031872e80e700e40398b73030e05fc1cc8ca68a03002c36d81c6851f009c1c68a42805301cc5b98029189e0a3c0c38ca6885b1454216428f80720a3c1ccc5a118e10a3e0148c4f00e605fc5b9428b807e0e62131c03f0a26098c0ab41cb8e86111a0dbc51500860d52014cba9036e31c401c853b0396329c65187650516322421c8bcb005201cc5b98049002201ac64e837d03163094284839902ae01bc5dd823b04be1a4c34a80c119561aac37e80cf0802105c21083bd06aa325a145c073032a2dca0e5c07303322dca0dbc0390a7601cc5b98b1b163208040b7816d003200442d08ca70336064c6448c25051e0a2c3a882e90396157c0db409d80de1a4c3488d050d42346c1ad809d09b21cea227c25f02ad10b60218d7687d3084c2d343e7808210b20cfc3e9033d0ed637e8694805301cc5b980230052009c6128bbb0733142419fc25d02ad07f611283e683cb0ddc68d41cf81b609a2080c3b50ac100e6654807316e6040401181cf194e113c0fe8b8d007a00ec01c8c97184a2eec0bc818b0a02313c63881e517520124037869319aa290c65241fd839e329c011807316e607f4638817f032a062c6278c89184a10e40218bcb192e012c03786950dfa328c1e4840083fb073c6538023002201cc5b981fd189e05e46128043007e325c5dd81fd189e01cc5b9804d00de1a4c66a8ca307921e3c65241fd80e62dcc0f28cf11752079c024807b00de1be434841cf804600440398b7303263094021803f0076325c5dd8b8d071e073c5ba8c9c839f13dc0398b73071e064c612819918e2066c6448187189e)))) (q (q (ReplayFast.packedGroup 6 0xcc100c06b07e5027604b8499091e0fdc3ed802500f620f410080490e6a1ca40338adb14660c9c04e484d8b422c12227c44f02ae0974219483d87262bea3edca69012e126424787db02fe339c545482f86de01ba3f2c4c502591f6e534818716091e3e02d80b10379142e24c848f0e520fc219ec547198e1c2a0a5c14b067a00cc032850a8f0b2a1c1c18a7c8e5301ac5bb43b58e120c8a0a5c14b067b0cf42cf803300e202f219ec59f0066167402d8063008e06ee0dd8a4f033229920ddc17f030e2a1a0a5c499091e0fda034c0a50179011e019801105c60b44023898100c601a40a581e1076a263a0a5c0690066011c4c08065029501a601980471302018c4c58069131d011e4c78033067a266c035898b008e01a60c089a6808f263c019833d133601ac03482d9012e0b8c104898b03d606ec097898712fa01ec023801105a21e1428183b503b6055c11d8487092a0a2c12f89a3130a10cc4d9841f018200b43f28729019d1e164c78033067a266c03582e300220b440f083b591f2302219ec357154906ee4c5817d132500ce019878500660b8c16c883d0a1500ce0dd8032818f046408d832d006e0082019c033018e06f424c848f180a16741fb40c7818e126408c848f023604d401a8021065e0fcc0ddc0af018f00cc0de833d076a031c0a5c499091e16741f840c789320464243811b13b2269c5748ad7004a0df4193804f0f1e052c0dd8a47026a332c1ef83a9157a21ac40d881f0106008401f8a171ab6335433f80c70671052e4ec89a715d22b5c3c7804f06fa009424c8119090e046c0c58a47026a332c1ef83a9157a21ac45f881f004200fc0a58a171216032c0378d1306711e3e08c811b07921f6c55e43b5867a00cc08c811b105e269c3ed8033067a20bc57489a713b2046c08c832f0f1e04dc0108023157a0e241e4884d076a28ba426c00d104520be0de859d105d20f65bb8893041d0ed60258401076a01ba417c48f09320fdc449878e904f19844db478f8f1e262c4cf897d104e06f4019849905c6046416c8487092a046c0be8c091326332c14583df132e261421889a3079210742ce820b135e07b4476478f904e00cc08c811b02fe065460489c114ba294c6658025051620bc52b8a0914c20f243c78717020a1a6c511804b00dd20be52e838914ad209e19e8033134e05fc5324823832a2a823edcccb18151f6601c8d4f14251b4e0c58195147d0cf619e86d3133e0e444d146d3872e0e54572467d871e2fda19ec03303320cf44d1450b8932123c1f844e780f6209a1d5c3ef01790cf6019811902360cf41d58997199611d60c6898887570664019433d806618cc0cc819709ee25f44c9802f031a06044c4898b067a0fb4686898504c626ca19ec005136e14743ca43318ab6345a019c033150e0cc453a833d0336263a19ec033150e0cc453a833d026a0eaa19ec033150e2a141988a750cfa11d431c811902360084196832f14f229f427b81090206282c5128441067911d601a83ab832228ea198c33100662a1c54284750cfa041451281190236043c2738021065a0cbc53e83ab0882208a273c4e7150d0cc60198a8708ea041408c848f02360cc401084e7826a04dc51d817b149d11d65428033150e123c24a850b149e001454a86d3144a115c23a836f06fe1c9453e44758886188423a810f131d11d627381190236064c51d8ccb007e29e4505828f199a11d2369c119091e1254149c29301f60034229467d87222a02285c17b030e28ec01a898e89f3064c51d44e789ee13e453c804314751116027804d009629f4527800d144909be222883c8067271424c8119090e046c019826f00420cb453c8a8107be0f245428a81099e20ba1f2c5dd0b9909be0de8499091e09bc4c7859d015e0fda137c135147604dc0bc8a4e806709bc53c8033131e2a141c68015002e06f44e28a811a060f241f2859d09ce2a3c5408a8505a2121c2a984cf12de19843328a950a1625c2273ca81150a133c4ac43e58932123c297853307e100ce1378033150901de2738586806729e40198a0b138a121c24a841d08622a0468183c9070a01dc4aa426f808600dc0208a3b131e282c2478495031e05e453a8a4f000a10e429a80dd152a2894138804b150a115c2218d5104de1c7c33e8a7d073a1c820dec2e305a207840de86d3151627141f28a79006e263c0208a0b150a010c51d81c1091e12540c9818f02f21f645438a75149e001421c8535152a115c51280dd0886213446380cb057e229a3ecc037131e010c51d8041090e12541a384330326063c0bc8a8714ea293c29a8d3687cb1b4c4e28a8b037a008c27e83e5038228ec01a803f131e282c542838d051e1c5c34d806f009e01340248a7d149e224c4f743e5890e126419983e50da6271454583cd037a0b4417181e10fb200fc5058333090e12544df8a848fb3121c24c833307ca1b4c4e28a8b079a06f416882e303c21f64022810b131e28ec0c78a748fb328ec0198a0b0fb209240878a748fb30b4416f88a48da706f416882e303c2126424386d313ba1f6c1f28ac1139226ac01a87d913a201dc56d8aed07920dc445f4aa5812e1e62520c48f07e5274636981bd139226ac01a8a49091e12540ba8189031a29a45528b05001a159422b826093931b4c16882e303c206f400a80171392066458249c98316) (q (ReplayFast.packedGroup 6 0x192a41ec461197520d607484c3064632c4095482785620c8a108c21110471b7c35e481d85760ac449347dd8b62186434447db80ce05ba3ecc5ed04d115be668856e8f9f0b7416782e30e491ef616e82cf04cd1eae11985bc8d131a2401c478f84ce09a401f8154895b12b425888708ac30ee42b04787846200823c2c5e30c851a8e25983410d4610ba3aaccaf02591d2624883f08e2f082c38b820e8e4b330c3d582e88e47018c002471780c6037238ac5530b55049e074812683c7078c13646ff85d2330c0d884ee8da7017c0b546b586820f7212cc25905d11ace261812c8d5300ec4ab46a581d2130c09546a389220f7234fc0db0869078e16e81e28cfb170c6b345938c06181c27745278b22165427744f9898e0fda26cc1ad03b9134e2c9859709dd13361b884d289330e2c3a4420187660802247c51b0ecd11d62098bd08897088c58c41d586fa07521d8c3290761111619486b287f70ca435a429385f60a4a092c3030249044e17f811287ab144c5f9439b871a353a01cc03100710d8617e8ba286bb0cbc3c742df8086257216cc3a309990a5e03587248523010c1484293895e2f92147c4af07362f92139c6030c0e15ca100c75507bd07d64eb89d509350796225812a8377025c096414b8bca2e42092c5df0a55044e258812081f7158c2d4409f84e607d203dc3d507ae126a039c261098e0e84283845b099a12cc2058714808f12cc1d9835c806f00dc5698acf070a2aba01bc03715720de455a403786e60dc45724023806e008c03980470376027c063803300d601cc023809f018e00cc0dd806300f5027e04f84f9150d027e0cc8c0a80f7011c24c848f00f60fea023c0730fb6011c4c789a7018e11d203dc55b00e60b7c24a81bb0a7603ec30881130332062c56b89fb145e291c193804f0a1e031c01989d9003a0044012807b1a2e055c0aa825d04be06e450b85bd01820d840f3809f0d4634cc34f867f0e3a1a5458484d903ca01bc1de8abd06de0152089c07301f61e1453e8a87088a064c28f8a3b1a36031c39189c50d36009403740fb81f6066c0cc8a7481f7208c543407380e6052c063c03b103901ce3ed8073018e263c4c48189132616744d780fb104d031e3ed8073018e28ec369859d01f6292c3308a4c818f063c0c58a750b3a031c07dc2e305b20d845c28004818f2a542ce8661151d01ce6048a4f180628ea011c0370b46008a028c0430379008e01b87db023220f4100813d0a1e06f40e9803f17e60044011804302a608ec0288073113e269c4d18985136613dc1c58a43083a18b438986ad19c61e1c69a8527130e16c44db829719d603ea039c0c700e6044c0828a2e8227061c0828a22818f2bdc0c38a6080e701cc50b8b0d157a13fc0924073830e19f45048a710226295a028c0370402143c0e98153047620f45f981bd008600fc21a8023002200ec09e82130fb6123c24a8293018e001422b8051051e01cc4fd89f913d2280c4f9867d0227044c6a7428f945e289c5038a2d146e28d431084f7051e10742d88d8480e701240398af715722bfc33e86a50fb101ce039844316222b2c51084f7024b0a3c089ccdb1a6901ce0898073026204cc3ee87bd0f9e0bec0928baa80e71aa4510807313c91aa602484350d52285c50e8a0f137619f428e86211a9e106c37f832500f61c5c44b80e10d151aa603989d913c2272c33e86211a9e16c43444073809201ec4888abd158e19f40398cf700dd0146247849508ae008c44f89a3130a25f44c38981136e0c9469a841d018201ec02884430d5220d433c42018fb612642478893018e08043ed8893018e01ac3cc42938232123c24a806703f60a4a41ec7db10d6213441e88be909b264c42689a690d71f6c0de886b00221cd4452486b90d6269c4c58185132522962478499018e0fda449c8a71126269a344c6890a4d21ae43588a4917f2a840c98a3e907b066c41e48a7914e29940bc8a46914f061c0c98a38914b2a840c38a529127262c0bd898890d7066c0c18a64909b06440cd8988907b269c0c78a46903b143c0ec81548fb702ec05a807100651a1601a81bd83a62eb201bc03715d902763128684806f00dc4ee80b5037a02723c7c119023604dc0358020813b02743cc41bd935602740de8a490932123c0c58179151629a403582018e6a0fda0dec03713ba126408c8487023600ec0de8a690402332c1ee809503a22a2c3c780a902fe26aa3c7c03713ba046c01d84990232080409a8021065e2902100c2010932123c1f9803713ba1e3c0568a8a8f1f016c4d581bd02fe29a2285c09707e5080603089ab037a29a401b89dd0a1607440bf8a8a837b126424781bd00c60802285c03b0932121c08d809512ba0f720dec03713ba00ec09a84990232123c08d8021065e0fcc04ec0370156277201bc081006e27fc04e8a6900c6031c0de409d813a26ac0bf8a8b006e02cc4ff40c783fe018c39a850a813b00dc4ff80810f1d00de0638499090e02041f1809d1356123c04b83f3006e2b041e4836f07422c1413f870a818f1264243808107c602744d5848f012e0fcc01b8ac1079201840de832f07ee1f6c53481190236031c0108035149205ec42640c7903a16841c38b04806f018401b80c7073e13941a847db813a26ac04b84990102123c02f81bd054e0fda04ec0970932020424787db013a) (ReplayFast.packedGroup 6 0x12341f94c0f852e0fd21fbc48d092e0fda605c4c708a92ed62a084ee89f313e41b64b5783f6114a4dbcb5506ea2d5a28bcc7906ee32021a7cbb518de2d2c0cd8c56829b178c0a6404180820d3a0a6c14d0a2d06c627781b1136d302626e836c980b0bec08f4b3985aa0b2c13349ab82ea062c59c4139826a04e212cc9d104b22a244c8818714a1266e4d5899a9807123424b83f098030bfc45e40d5881e0352509c38f192126ae4d5819503322a8a4e4c9c914252ffe178812097ef2fdc64a8377193504e609c81dc97ef0e0c1c78c8c97e7128424f893697cb19ac4994bd198ae2d2c0c78be69783143c2c34bb7885a0f82083c413020d196602a834d0cb214441354bb5976a06540cb8b6e976b2d640cc8c8490df1294250849f10dd01060218040970b0bec10d828e967b11fc5c24b3597ce30bc0bc8b4a9393272459e8181032e2cd259ec9c9167a05f45ad4bb38aee15f41aa4bad975a2cec0ba8b2c975b062c0bf8bd682e705cc2294471925e11c44a542318122008206ac23101a92e8e28785f0820f08c4083407789ba01da37fc3010dfd2e7e1fc8422973b24f445d829310cd1f3664c8c9f07062daa3e5c7cb07fa1f325c7cd6307e12e36286834c8d870414061425b8d8604aa12cc25b04b127865c68b91171e05ec0c989e097232e340cd818513c12e3e5948187179d2e365c68b8f02ee063c4f04b8f987205e45ad4b8d97f62f640c18b2e83c7078c5c6817b03262cea5c6cb2d030e2f5a0f1cc1f16de05e46244041860200f402081e29427284c6138c3103362cca509ca13169a06145a14a13830e060c62c446d9426252c2368940971308c406880c2899314242644b8589060fc2507c56b141d2dde5bb894508d624ca5bfc30905092dde238846d12592dce1888b729427119c22f89448fb3284c3ec4b758976111a59bca491aa61a9251fc5d3147d2c661d980930e951cc625a873096232ffc3308c008dc7131465787a90dc604ac33181f701be2e72586c215034a07da584c2df17522c1669883e095ff12d41e985cc8b37059c2cd820c948f032c5238a4882cb089c54340f381e6059415245ef8a2617ba57dc351086905662878158952b2a5448a45db856a0ae44a745858b0a176c2954aed97ce18cc5f44adb844e0a1e18982868e770bdc255873a95af045408b8848849317940e7423d822a08f41248122959f04146a14a21862a2882565c22704a52af63008abc8937104424d4ac78c0210442294ac18c0218145cc4abd8c0a15ca55ac53d1a15056e33187e502b60a12543c1a505ea1a0a15bc2f90cad094e17b82531491080e1138202855f0abc4828a8711f50abe1578a87056d0abe4a782af123509461138250955f19a444d427b88fe09ea552c4150b792a861548644944313045104a95855624a2512c6090c91210e51288429487290c48a43e5896a0f92129c0cb04a52a3e11a82a2951715f42914a8785560acc48942b7856e249a542cbb30d6129f635c811c8b0712dc2c14a798bba19122c1c5830bb6148a53ac53309dd29c652488c894d319b443b4a65896e15f414e47318bba148a124c249047e1cc40e1423d85ea08f2121c243038508f635b86bd00161b7c163823d03850a6614c820894c308dc52ec5d30cbd229630480f71149295e2b183e094a716fc3224a4f81ee131c6a14a4d81962f02525c5050be5292617b84ab0196047a352c3130d4925860218960948f1aec376824e850f03a42618287171e04aa521c6691209290652088fb056a246a520c2ad05622412129ccc904a528fe2f084ee935f12c417f89af022528e60f081dd13d700ec4f54a37898a0c6c09547e586361f92511ca23006a099251ac5991aad28ce1848322945f0d8c0b5c4c702d5056e0ad8589012e0832516cbb50419289e1a08cde93b315244ec4a258cd22022511c26514260552510c5fd0cc5262e1818b9e9217262c4854a1d8b8219ea485c90b12a1262e334898a942f104c24d43b987ee0fd41dc8b74942709942898268941f0bf40e38a0b9a5a195a504c8b9140f19a446742c98d960b223c7c2670a1e1e3a411c823038d280e16f83e093ff06940e149fb917227e633688cc93e719b447a49ef89660f724f4c8230385027e36286c90d061ba404f49e5832230c24d7c6c1135d278659a8b2503222cf2218c47f0861277624984850861276629f864283cb102426181e493a327445f48b7f169927464e8818703262f324ebc179171127563ba876c93a32c9c0bd8b3293970c042f485850a5527260ca819902fe30e24e2c17d166d270617f8cb6937f154c32549bb882218042ea87aa936f2e642b084ee932f0ecc4cb429f845e0a7a4d9c335192126be3d386569357266c4ca81971351266e4c88a7703362a224cbc363098e0fc20edc2dd03b51d2626387489327040c151498b8cca253a4c4c5f50cc5261e5c78288930b2e344c2416b8ea61152033cbc301da05ac0338458930b03b45db83f49303168c325497d8606196a4aec3030bbe04942bb878e92af131c14b49558bca036c13549118a6e184a485c66d12f523b62bf8124918f16040ef48bf86ca0e9a3a4c74908a91c5e38b853f0415196e2be865a914f0d8c1fa47a38f460d823c3c13b0f0d2296152872919c1227e32881b105d1225e2a9864691270d8c1d6486b8baa09a2426c5e30a9e))) (q (ReplayFast.packedGroup 6 0x13bc00b8157067a1c8c21c82c115ea28ac22e861704dd0cf65418a9d064218ac19e87f6851700bc5798cb104fa167457881d31506016c22582e505b612142498a5f041607b40be8a9d0516284421b842111d21f9c689427d86ae300c0178aef0a12112c32882e50c9e0b4c32681350a5e13bc00b88f90b422a0c0f0827d153a0c8440c87f70cca0cf62a9881284fb00bc02d84850c9a124c14589eb142210dc57984210ca620ea017c05b1962112c328864f026a1c3c01785090a5e13bc2ce864d04fa0f1c38e427d8b422a3421f839914d605fc0be89ad021e2a9a017c05b005e0f1c1e4827d160e031c4ed427d84fa1c3c02d802f079213fa13ec05b005e0f1c1e48cb10896074c58389df0d5202b42898a01162e197413e402f8e1e32c4017833d018e074c4ed8407099a26e227fc357092e12341f984cd8732133427f8a51033202a44c644ff830e06040548990899b271c0c089c2867b00bc3878357092e12342d68d1d067a101c26680ad1386061c058897e899b27b40c381851306043c4f8440786ae125c246850a867b0d5c24b848d13b6014e05683f2805f1c3c02d83570896125c246802f0b5a34740298b0714ce13f46a58cb480a7123424b83570e1e347402d805308961c2c19e870d19aa34143b586150896193c30e8ca50876101c3b28aac880f18740c3861500b613dc28f844b0bde101c0588cf31369101e3138a04805f016c029802f0e1e32c4225850f03a6133419e8a89080e27f41cc8a66880f016c658844b090a1934249817f02fa26a45518cfd067e13fc58784371432341c210871112d61bf43338406867b147c27b833c899b32c40e9850f0e1e207c30e84cd030e3372266c61d099a060430689a88c3b185453386270c6a29cc2f78a548c1b1854225818102fa2a8c67e833f161e187450c860d162513365448a51132206143138a7719fa2a4a029c0530999207e1ab87dd892e123468e471d903e20cc2a9866510611a1611d87dc80b70d5c02d8abf0d0a343456146858d0a1c3e1ab8c028d0b10fc2b1805b157e142432882e50c9e0b4c09a852f09de005c0aa86850b420782342c05b157e14241cc8a590d5229ec0bf817d1332043c54c443f86ae125c609405b956e32c4225851f00b627d413e871d0e1e1bf43b8843f14f6074c56187670c2a188c5668401139a1aa42898ac90c5e2a643428cf71332161e0c38a5888030f2c20041d38ca2193428781d30b0d1a16225868519fa2b0c56486270ecd10fe22581970332060454c899914b233f402f800519522b34311854680b7147c2258d2514f6065c0cc81811532266452c805b19fa00146548acd0c46151c3b48d0506b210fc55d4d2586ae02c44cc818714b20e64601427d80a609f268ec39907e534662978c0293bb2774327864d0bda17cc30a863b0c7e08ec5738af5153a107400041f595fa031c0fa4d179a2e300a68acb0704f200a2689c6510c9e04d4284854b09dd344658b80c713c513fe27b84ff161d32d60178cb49a1b16746014d0b878e0f244deca1b018e26f2684c10d143d33a62898ce899f7144c1318cf984be27742f947958f2a00e2000c43f00020272306c60d157d33de327853f052a183a32ecca90a3e1c3c3b88cf28c1b00e43868d050c1a14fc32e8a668c1b193c306860f08760a546528a6699eb043450a4cf38c4e151a19fc03f067d33be30a861919d22c02675caa7033626b230ec61d0c2e2c3a674c64f0c9a098c4ee85ec9963125c24283df018e0f7256ac3e300a9112e1b78cb105ca0b4c2258ce919d62b541b88ae699d70e141b98ad099d32ac455b83791575334e17282d302a2055c28781e099630dbc6698ce719620dbc17282d30895339e66882e505a62afc225c2df08960152670ccd1026a14545da8a6719bb05fc54443e3892e12140288ca707c52c0e55a8b028c4718543118619153217bc5644995830a265266dc98d03022642669ccd3066632c2669ccd115d60e1457c4cd1826a142453a4ccf80561e425dac6510c9e0cbc5da467d8ee619f42b64cc786ea00e24d2c62d134917be327864d0bdd32fe564862d157517be12f85ee94eb1944327832f14e932ee328849705ce12342428acd156232e61978ab4996f06145354cb5879a341a658ccb115760e1c5734cb187160e4455b4aad8c6a1874556405994be01645684cab8ca2193c09a832d0a2a13ba27dc4fb08360f1c19b4ca989ee13d4564429985ba0a623c4c3b30f1127ae12f89ea994f074416f4ca58a5a346263acc7d06e631d2651c21b064532762488483085d2f6e5ed8b3116ba05dc59f4bdb993a063c0c18bda993b2ff40bc8c3a992f06540c78bea991312cc2174c8580be05ba640c2970c12257a63cc0b907c11d163a284d098e327046a9812a839f08bc15f81ce989f15f43984c49827e000a600c2f7023d13e627c83f48b0b0bc460044ad860a1612093c313024d128e25184ac954b08e45524c3185c6008c2b182d103c11a9e18886a68eaf0c543ab428f85f60a3a612c31511a92cd65d68b34971f131c5c747cd97ee1f345b7cb63070e2dba611c26707ce099260ec2fb0241306e07b8ce098330b2c1514c0185f630024aac2c512a9006600c80110129305e14988ac820f03440834b55969205e461649c5938a30cc0bf8b54938b06544e24c15968a30a40c18c509827) (q (ReplayFast.packedGroup 6 0x6040e84031806a07b401880b713bd00c601a803903da2c5401884f700a61c2c66a876b0896151c29081d183a229aa0f6c32f1962194432781350a1e074c5da84ef0a722a440c08a6e80730cbc328864f026a2b0c562850f0a7213ba01accb1026a00d4561850f03a62ed453d818114b100d628d8053089613dc01885470ed63354385803907da00d46888263137900e624b848d090a124c0fa40358896146c02984f70062151c3b58cd50072106c19b81091a1500c61978cb10c9e04d430a8ce9006218b43108b17163a09bc29e8b9880630cbc328849705ce1234242813515fa2c0428786191605001e002832f00a632c4225865105ca193c16d8135160e2afc4d480c70a1e074c4ed8bb509de2a241e48a670a722c2c10581ed00f2239a002c32f00a6112c328864f026a001c01a8005157e2c2c29c84ef0a262c3c57c84fb0e261ab40818109021e28c450c8aa3049634d2002c031158a001452c810f030a2a62002c1350c9e1944197853909de144c65f8abb159213cc030844b12be0a9c138827d001a00145148acd0a3a16c4221876e84fb29ec0cb8a9880630184018872904fa0cf639a81ff07ed09f601885630b4e07462cc8728806300c4537810f030a2aa2018c053078e13cc1978cb10ca2193c09a853909de144c018810d94e612143268493085e10e453140318a42061409a864f0ca20cbc29c84ef0a26014c22580311a0233543b585470c66189c5804031889600c40868cd503a21dac2a3862d1a120f32086c44b066e074420d8a1f021a0cf20e8ccf5153d00d60038563065e014c22586510c9e04d44d489b1133214e41e384ef0a2626d44d280350ece1d843b64035935214844c6806b0e6a16b2003c0530896001c4d48999006a26440e8897f0e161c4437e840083a3162405683f6806b16242b183e8800f0f5428d84f300a6155c22580350a2607440038ac9197e123c3b587690ee61de413e89f5015a27341e586530ad909f62c781e703e61ca452c4007889600d428981d107aa146c003827d0ed61d9c08783cc84fb112c029800704fa335438580b713c509f613e84fa800f124c242842f00a60f1c192851b09e6155c658844b0c9a2c040038337105225ac3868cd50cf61dac2e08766800f0f1c192851b09e6155c2258421142a043454f862f091e1dac66a867d000e1e420e8c5890ac6169a01ac3d5006a16242b1815503a200d40aa81b909e6014c017844b026a101c65d89cd0c460f2c24789d50b5d101e01a8155037212341978135090a194424b82e7156a146c279805308960f1c2d787770ee633b43b5870b0ece279c3108cee87ab00d402985570ac6112c55f84fd078e0f54544843f02aa1aa40dc840713b510fe2898b0f00a62afc1e38cb1090a19342498af9085e10e620d865312d50f562c483e8825f146429785310a6a2b7c5718a5b0aae16c4097867a879b18b431c8aaa867b2a6454f8aab07da098c506428b8c9e193467d427d99aa18b43b5848e84bb15144cd405b833229fa029c02f026a32c45688cd115d6014c577850f03a62ed4541818114bd014e02d8ab7005e2b446688aeb09ee112c2b1825d15e6014c13e8af1091e1dac66a8cb513a607460e885a684fb00bc5688cd115d60a2c13e8a9c851700bc5688cd115d609745798053156e13dc225828b14be257c0068271052a28ac57a85b10a3a151c3b4878b0bfe110c573428b805e2b4412e8af3156e0a2c6688aeb030e04344d0428b99a22bac290805309ee112c3ca8a1084bb00bc5688cd115d6193c32681350a26098c5da8cf914be061454e405b805e2b446688aeb19620b4c170813500b6274c1378aef04ba2bcc289826307aa1cbc5da8a2314be061c4d0427d832e066c0c28a8313420a9c52f426f8ca219345e0425d956e0f3432985bf156e1214326849315ce10bc20d896a80b700bc5688cd115d62adc225803b1a62055411d851315e6014c137825d00b62842137c02f15a2334421f8aea80b713dc01c868919aa135c3cd40538c5a2b9a017c44b06ae32c402d802f04de2bac28f84f704fa2bcc19e828b0872274c698843f04ba28446638cd50ed6014c54181990302268452f85470aca343a029c357092e1234029443f953a066c0cb89a1016e2a0a21cccb100b600bc1378aeb06ae09f4579833d05162bbc27b851f064e112c24b848d196a33543b584390d9a097454e81850c5e297c2478d1d15e110e627b8cb519aa1dac67683cd15e612143268493142210dc21088c3105225ac2b384db0b82151a19ec44b018e143c0e98a830332065c0c089a1153a297c01a8565067e334c57a868514210a2e0dc805b005e09bc57584f708962bbc1458af10aae0cf44e983cd080f15bc65a433d805e2bbc1378aeb05162bc41ab8cb100b609f4579844b03a22a0c0cc81970302268454e8a5f0aca2bd430c848f0ed6335401c810d14210a2e017826f15d60d5c24b848d1a3a297c0c381851342043c54e427d89ee112c24b848d0a260a2c54181d30d522bbc4e983cd196a1c443ba833d037216bc5788d1d14be061c0c2827c867b144c0aa83d5006a2a740cd89a0851706640cb827d934233f454e426f805e016c225850904de098c4ee8a1084df00bc2258cb10a1209f42ce8af103a62a0c06389d309ce27dc32883570c9e1234249813515e60a2c29a806301ba) (ReplayFast.packedGroup 6 0x2fdc1c08397071a323a01cc37306fe2d92004c009065e0cb401c8b6316d20dc45b54039865e0cb401c837d0712323201cc32f065a32441bb8c9880130024197832d006a2d7c1bc8b60806b0e141b98b6680130e34004403180f20e9a016c9c518290026197832d07260e046454007881610c45be40058bd6073a000c005000200e454e8007082e06dc1f18a8303a2065c5754007800200e454e8ae7000a32ac225800715d6334429885350011001e0008039153a2b9c0028cab0896001c57885390a7614dc004cad100b2027457a4007800200e454e8007032e2a0a003c001000e098c5088035000a258411d844b194e01444e98aef005a123c3b587710d561a640678009018201bc51581031341001e0008039153a00d457380051956258411d844b15e613d40188af100a6123c0cb800715dd014e000844b000a32ac4b0823b15ce00d457984f505a600e417082690a8a14643b58d210b9e16c457a853d0a7e2b4452f8921030228ac54180ff075a2b5201cc03500022b9c0028961047632ac28a82df08961214249825f067e2bcc2198a11036e107c1f181d115d613d441c80318a7214ec29b8ad100b200c457a403580022b9c0028cab12c200e454e825f15e618b430d80348073189431c803595ea14c4575402f8c0a114a003c051150500060028001005e001c655803500722b541cf8c02807300e42a08c02807300e40294035805e000401a8005195614ec01c805b00a2014a02dca6b030a2a9a017c05b000e001428a8485092633f4017405b800a1454003845b1806001428a832d0c9e04d4293405394ee061452840398302065c52a40318b62352469185ce8003001c01a80050a2a0b7c242849300020e8c583803119fa0cfc2198581036d00c6003800500020e8c01a8b0700a22a240188515065a19443278aa302fa345c5334001800e00c401a80051956258416f844b00aa10b456a80390002160456e400181b6105c11d82d3091a0b84249826900a614c422985811a2a2a9c50d800115f9014e5518a8914322be40be8a670a7e2c4c000c625000100e6002842d00aa001c28a849319fa00e2018c00506660e7c6734007806a001402980c7000e00c46688ce100a22c1a018c00519562b7456c80510a6a29fc0bf8a5a800f031c0028053006a001c56e805100b5001e05b8005006204d40028515176a151400380c7800a014c01a8515026a26b44ce8051021902de02980050a2a04d405b80c7133a04366688bb519b626a2063c0b700a600140638ce114fe065454d40c784ba02de0298035000a145409a805115ba2a9c6688bb5196e2c1a029c035000a32ac0298051135a02dc5538ceb03062c1c29a8a6a816f0014018c3e3006206da029c3570ca20014196864f0a2a345c01a80051956014c08680b7151a2a24063852f138e075454840b7800a32ac029810d025e14bc05b412f806a05fc5358a6f018e07544e1410d86ae34644d44007800e2582029c545000a25840038cda806b00146558497091a158c029812f03a2074c4d48991021a0fc429d803483a7001416f856305ca0b4c09781e103a6125c24680a907e5074e00282df073e024c02a41d1800a0744655412f800a32ac09781d199a23462097c00505be087c09783e3036e2b5465582db05c200c41d681d10a7e264c36941d1800a158c65581d10a6e16920e8c005025e32ac28a832d0c9e04d42938542825f00141f181b715aa014c28a8135176a0e7c4c68031132a26a2029c563000a32ac036805315aa152c0214053800a32ac0298cd1021b14e42d34053800a32ac68c80050a2a0cb432781350a4e169a021c365075900e619f86ce8063001428a8043090a124c227402f867e10ca003c06d05ca0b9c16d899b03320962002c00700621ca4035833d026a001c0188bb509e200bc668800500a6112c0868abf005600e2086c135000e00c45da851309e2257c0178cd1000a01b4029844b021a333c66a876b03322a4c4cd8295152e147430c8546821b00140cc8a7a816f05fc5334031805e001c668800500a6112c0188abf005613f401cc3c704fe341a018c0050b0e014c017800519620f1c0c3819b14aa0a2c086402f800a01b40038cd1075e001c66880051962125c01781d3160e061c53587290a8201ac39a81ff09f100be017800719a2001409a8a89151a061c2878bb514a100be0038cd1065e0014658864f026a06640bf8b0714ce09bc2a08b98800f0014658802f000e2b640188add03a6016a018c02f1562001c56c84f700a6001403683a9064a32c42258497091a19341e38ccf12b6206c3868cd50336061c3b58a9b14b60a2c68e8ae115be155c28d8a1d091d001e002802f156200ac0298cb1089604d4284800715ba13f41e38d070e221dd401c81b90b5e00c456f4039805e2ac4029800715ba0f1c002802b089613f4683870d0a120c94328864f026a1a8447c801709de14d40978a5b15c2060c12f8a9a800b014c658802f089604d4002850919a22ac40038add078e300c018c6510c9e14bc277864d0e39001e0178cd1156214240298cb108961944327864d026a031c2ce89cf15be0f2438e84ef0a6219845714005805e00144ce80bb005e2b6453f80070fba300a003c18114b500166588135000a001c01889ad0a1e074c5da8cda806b06044c64031806a07b458a8031151a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7a242c137026a086c3f482e5027e2c7c0bf8b78883f07fc0e0832f816e04e400a801f189e0252175c30f06361f2214cc2c512b902de00a80b7053207fc5d9857d08f6088c110821303820f94175848483830cbc0e040b7816e02e414e84b703fd02de14c84e5002a0d5405b84b503fd02de00a829909ca0d541098221044607fc66b841f08f60bac05b4299853207fa20fc32f024a0c1a197c66f083d0a6619782230442084c63c829905d60c0c242c307016f1fe43dc87d505ca1f8c3f48293034a02da183c30f0cde0c1a21cc2b517090c1e3f682b5090d0a661978c79016602e405d8223042604dc09a8cd704f60a642d08307087219bc2478486887304dc09a880905ca10e426781e2865f088c05c80bb0166158c109848504420cbc3ea87f90f721f8c172829305f60694411432f826a04dc2d1848f0442084c197866f090f1f043ef828f10550846043821105251216141859f04f50cbe185830d0f890b963ea87b9010e1fe2171cd770f1907fe0ff8842853312142438cc283ff19bc0ff420d8442083201fc2df007e10d2106c599005e131c27f80a70816083414c895f09fa2df214cc20d0c120c746a1820f0c220a6416782e305ca0cba017c40b098e0da4017432f836a297419783650a9e191a27fc599026e092a27ec95f16ad13ee2d5855b0b5913de11a8bbc89eb1c0c2d9444b80d6112a11bc603046e0a8a279c4b50bba1cc42bb85710b9a190416685490cbe098a278c40d0f1113be10f8cc089d7046413f8c3089cf25841f04123818a048a271c609149d13662f289bf0795135e25986b486f7117c1bd42e980020ba20cbc0cb032d0a6616a8298889700044b143d38446112a1dac2c307a50cb625a83b4800b0c0c0024129898a04a216bc2d70659134e0008a3c899b0c64371423d85f608f204fc311013d0cde2638336892f13043ab4041971a01020d8c3310361124e17f8a4c891f0aa45c84249858a0922246c2c314490cb6172832c8237011c3cc811b02320dac0c680210696340a237c2370b79114e2638a34889f255416f801c82730c1409c444b8126231a221c2ef05e21eda09cc57f02710276182809c887f1ff423587f4887304dc09a8b2313ae000a218c2c3114910ae17884af023d107e336883e838307044074407842e0c8a200c4b715150fde18683090f8d0fce10b828e83ff199c40a41c18cd620220dfc137026a07040df81fe87db04dc09a8b87164205e45bd41ff964e07fc0c18bcc87d307fc5a18179184d0f8e2fe828687ab1ae438482b506450f4e07b8792876b177465943218d060ed204ec21f013908261558ada82c70aac56540518bd6058a01cc20f0642082201ac0510f9a00d401c8b5e879b131c1b18d2e8797007402a895484d308bc15f8268877312a435f43ab88de0cd4253842a871f2e4c368438386c6302a063c0c7023d033e25580cb019d0ba60e681d705d10dfe16f8ba307c10dee20484bb0891096e25f825b09a1001e00386fe8363001c0d84377800e1e1a1bac00715fd0d960038a3e867f001c55e433d800e2b0219bc00707710cc60038526865f001c392432d800e1f3a139c00704e50c86003833085cf001c5cc42e1800e134a16dc0070b25036600380d885a7001c5ea42a7800e15ca145c00717a509fe0038b9684fb001c68f426f800e0f4a131c00709dd0086003802084bf0884106425d808e0d4212cc04f07021d8a02fc05f09ba05ba118c3ab0b4d087616e82cf04c90636003808d046100de335866f1279005e15f877c800f00dc3378017000e1fda0c5c1ad043a083a0bdc17b17d62ff40ca8b3082f705ec5ae818b18b505ee64b8189169d03ae075817b031206340ba8c3882f705ec0bb89e48497029c1064205800626ac5aa41ff979e2f7c0bf8b2882f7309c0bd8c5883eb02c400d41ed816602ac01941e1812e020405e41d58e8a29220e9c0e903c90746380875c832f12ac2e38cbc82ab0c142bf852a825f0c1458d410d827e086c5ef40cf9492031e39f842680a7014c28b8b5a818304ac6a98a48816f1af436f813f038502762bf84d880df12dc4c5405b8bbe0166181826880a726dc1c1838f18e500de0038017104900c62a985ac803b179434f4017865e0cb401840098be6192a003c009003a005c197832d02060424406846508d620140038800803b005c00e832f06e60e14004805318fa0c8405d8c66803b0cbc19680170012014c00e8321006e0de405d8c5e80a7043c0044037864202ec630401d865e0cb463a837918e5005e1b784eb09c60cbc00e801700b200040ab805b00a61554162803715a631fc102817d188900de1b78017003a016402d805309c6055c2758555058a01bc1b88001065e0cb401b8c83040a05f4623406f89c6005c2758001003a0cb455c8c77040a05f46204053865a014c196832f191a01bc64d405b802e138c02c8155065e0cb4111805b18d10166004832f00b2027405d8c68813b0dbc27184eb065e016404e8c9b0aaa3034275832f003a05d40c48c451aba31fa04ec32f00b20cb4646806f870e326202cc05900120cb405d805b98d60dc46314059865a014c1b784eb09c6155400e84eb065e0cb402d83710e5601640ba82c301ba310202dc4eb003a000c0ba8189188e35746414059980e062463b405380a632441ba8c9e80a70dec1b88c9480a3) (ReplayFast.packedGroup 6 0x121a2d8c66710d1068e0d18bca86230c440ae8b0c8b5f0a4c1fe87448b272f1416d458f87fa13422c3c9cb0bb215ba2b9c13f034a085404381c28adf06fc2d442db8526021c411424585fa15ac14980870d6e1af44d7800b0dbe0912121c155095a090c16d456d87fa07520a6c53f1376010428a85950299059618c81648a9721340df453b8a9616aa290c53b0b5513c66508c6b03de2e9a250c64f09e1112e1768520860b0c14250421f91da087a030c39f00c10d761ae844a8ab7175c2f3854c8aaf16543028369171d117618d8363098e32bc3d4812d0256025c06f88a70ea616244c4845c8aa3199c48e454d837e07022a3c54f0b59150e0f4800a89ef305c42c44378cce23921d2c66b10cd05ce07681731815019e218806682e703b40b9438384f610da07ac0f5074909f61b4855481e303c41c140c385ba030c13e407b882201ea07cc0f909ed14de62b8c6f030a30ba169c3f704e619120bcc53702f20b4a2a0c63d0b5914fe263855306c616ac2d68ac70b2a05fa004c75f001114de0bc8b3a8a4f16dc525452185f20bdc43441d5894a11ac0ea451b8cce242228cc667127d145e1cb838b16c1014625a80508a2b16ac2d4854902fd14460df83690a150d3629e8531075901061a685110081144e1b187488a1f00bc0d8449f894a127c430450b87660fc219fc4c706c6154c19f89968a13199c4a344ff8cce24d208cc119142d05c6240817089fb0c3c18c8c2489e715342a8809489df0da4302845889d7104422b44e581ee005a078c0f501e112862bf84ee829b05fc0d8854f0299052e20584b30295121e333889081e303c401043cf8b2a16aa10fc3050afe087c0aa41d1894211ac19a84d103a20f3a121c5d1037d052636e82ed061606941218a86828f051c0a4805888b70bdc0904445888a121a02cc45b090d003e02c800e89b7016434544cb80b219e2247c0590df5121e02c84da890b01646b3445b80b21a1a224c0590cfd106625485cb056d0f462ea85e3037d0d961998422866f19bc4a6432d8ac60842195c2c316210ca62b18267027a072201fc1510e5e00fa193c4b3031a0d2c20c43258a9204ea0e5c4b5016e148a02cc3d10cde01641e8866b10210166224833707a2129408a832b065212f433386d1102e1adc1968803064a1ffc1b28059039617f43f84325866e12d4627812f0ff60a4c3eb4059866e0f4425283290656045436887390d6e0c941938a49084603143f585bf00b10cb619b83d1094a0ca419581150da21adc22d833707a2129423d832d0fd60314600445b8ffe292421f87ea889319bc1e8443f937604942ef82c50276181432244018e6200542bb857107ef1814300809487a311241fb884110160cdc08a832506560ca43348845087e20b425786d10d6e1cb439c84010fde049447685630fc2021c1e84401866e12bc22d87e1025e055425a85bf080220da22dc337095e0c9419480870ea20f4441b85630e6110fe4058669108a11241fb8841066e04541958329189e12dc2be88371316148c25587ef0b7e1b4421f4449898a1f42221c08114c910fe39c8400883f04ec2d44401866e0c9419580cb08510fde336880a87e727844e4822305bd0fb61a082e4874b0dac60543758f4210a21b2c80308be1ffa19fcac7074a0d0c0df43378f7619bc3e14327864a0cac194849f066d01860308c0908b5016616080588403032c21241cb86560c9c0e541ed867e04aa08dc2011aed011e023811b014a07b219fccff08910cf62d485d102f90b9e18583f283970b9c0e5433796561092198ccad016d0cbe03c81108643242c337890b0cce19ac4a943078a660fd2175c30f034a0bbc1904059845e016210fc1ad043e28e2173c32906561afa172c553075d0196032872085c72ce414f42e18cde22720c4c177031230b216dc57f0b5105e616d8b5902f22fe216dc17703062cb2169cbd7031e30da00ac01509e50a9e00a84ea8237005408d418d802a0632145c01514e906c600a81b084ff00541ba4273802a0d92137c0151971098e00a833e83ff005419e41c1802a0cda0dfc0150661060600a827282ff0054173417d802a0b820bdc01505b5036600a80d8827700541694139802a0a9a09bc015051504d600a827e816f00541374095802a098a010c0150041007e2a98d76802b070400f80b703fe04e404a880902fe00540c0843f09ca35dc3fe87d502760a643f4813f0fea04dc09a8be717ae301c0be833517f205ec3fc418189ca00542ee8c4f15f5007e03c801e82ff042400f4095816e04dc09a817f01d6154c0ff81390276257404a82eb037e060415a866f0fd906fe00a81ff09ca12dc627857d05c5060605b8c57016e121c2678c5482ff043c00f417b896e15f42d6863f0a45025610d848e803f02dc0ff8139091e07040bf80b7026a04dc4e88553003e0fb409d81ff02720a6410280bd012e0254154863f05861004172844307ee0c8c24387070f96132c3aa4095826a02dc0ff8139037e05ec2be830705c9007e00a8135026e02dc0bf89d10aa613940ff832f1aee04e400f8095096e15f43c6417f83fe02dc09c848f0436107c05b81ff027204dc09d81351012070414c87e9027e13f40bf8181090a2cba27ec137026a2c940cc8bd9090b154c21f8bac883f07fc05b813908f6107c2478485189e0702247c7d50cde)) (q (ReplayFast.packedGroup 6 0x19b402388e102660c7411080a71796166c167827e808f0b5408a82f5008e253c10b83c512de299404081490e1205d420341478d8a08fc543404782660b543368215063222340a3857d096a19340238a6507661e344a480b909ae0a444988469045304fc5f340d3846a034c5c04147828e24ea0fac91f03e9051e2628807034a045417a86330d6e32bc3d4800b0fca08ac114809b01320b74331858d0b1607bc0a3860c85bb17d42fb8a4f12910b5643b866d10c9082e3848406826704cc0b3c167120904ce099894f1286082c432413385ea0c3c336887712e604cc2558c010d721c240ba8ca2858f131c08cc11903190aee11084b70afa160c19e8522857322a4450884f11920c2c25342b3862a0ae417a8215034a199214cc31b01d217f46938a2084cf22e44328623022a1402063c4ab045e208413380c50b7e031a127c0e9130e1a92105c5c7019629246648bb083d3187c5f841e78f6a1ec20d3c34b07bd052635c8149023905d62ed82bb122504de01c805b044615fc0aa85a90b2a164409b81678cda244a091c57f0446161c0aa405b807215fc111805b019b12b40aa85d10add016e01c8a6903d204bc25a830d0cda23d425389728073016c0b38287019a00e430588a8807300e41108885058a177c09282990aee0b5416e8233027605f44ec820a8073048c11082930d6e32bc3f2809702ea290409282990aee0b5416e8233007105d6091830f1709048e3058856819b059c02d8287019a048c43e88af0556089c176830f0cba0f8c46584011192032c0b18a490b7e1adc35d8caf0de21bb451b87e5049e037c04b817516fe17d422c81710c82257c291859d04bd048e09180cd909e2124091828702ce016c06682ab10b5033618781e710b61efc09f821b056610044398227022e0bb419187070e1232bc00586eb146e1f940d3824f01ca038406642b390b621d42fe80e90e0a1bd43d785b314410a1e4fc816703d20a1c5344225844a0b1c18183290a550a1e186881d170907a63368898836b0c3421c416780b6088418e816705860a8c2e081b503d222a44428087050e18120f4c22105860a8c2e081b5063a07a443e88c914920a1e35b8caf146e1f9406f8097046e09a6110859b0b32107a0f4c22105860a8c2e08123036b213c4398857027e086c15a8bdf0d9a0b7c3978bb918a2108462e416780b629a40e189f9061e0c741108b85055219b44898899060608bc26282930d6e32bc3d48a370fca037c04b8017802e0a7c5cd85f502ce198c2c4820f17ba06d4315813704d1070e4fc8a6902470c3c21c405b80b6070c46b89f303d2234c16285df087e11ec4df88f311e2048c47541e991ae22844f9885305de089c15581e9080223c413ac75101961aec376813f049d07a646b82ab044e23cc2fe82871101070e0e188d30b8227ca0e1c30f114210e4429405b838607a402d88af11520c0c4fc82c50bbe10fc1f289bf1196232446081238cb2118419a82b118ed016e0e181e90c8e0bc425781150616085c0d2808704ea197c16281250ac6071c28086e1044a1a3c091805a84eb070c0f48647065a0694178830b05ce0acc08a829311321adc657800b04ea28da32fc2170616197a196c8fb065a19b4493464790b6215c1818a69058a177c21f815d07ca26fc43a887310da19642fe8335056231ec5e18c32865b0cb409241e98386191c457884f0cda07a44664665844e1a9c35886610dea2dca32ec2ab05da0f8c19188cb0e12100435c8a7083d30454155822705da0c2c43e83e3119610044648a490d6e1ae4657800b0e121f940f483228c8f08ec0e1830b042e197456b8646851f045c32341c383860f1414788a90b8227e2147c28f0cda22642e08884851f069410b82f106160a4c14782110c1a19b435b82a90ac632bc26687e50b1219840f980970cca10c41fa827b031e169439482610a4609e45a0466592260c0c13d8cd6878b0f14185866d119a0a8c46484a784320f521e2c30b0871070e42481c310ae170453441c3909e070c336843110ed070e336887705460ad40e142a385861cc41518a78838721d443984a7081213140d2821705da045c18583230e0e1c2436886dd027e07141e281c28cbf215c32eca41051d191e175885a8c6b243c52489688c670a4c432462f814a0082007c6f7001d0f5617883d4832f1cec39f81968c5b01c4010462b81a2035c010462784320aec19141af835e0eea311c8b9010e2192099c913019625ca098c1310266002a122c1a5048914ee29d86a48c3b153c2bd85ac8c370c2c10c88268a2b06fc28a4619898a117230bcb8d0c6216b21f1c22707c5184611083030b9a335c2f485d902fa04ec2d5853504bd0f561ea8a488c1b021c4f482928c17262c23f848317410bae10b82ab044e0baa302c4af17fd17fe6498c9f071a2db22f9c46103c9101e177830b080d17be458829310b90b6e17f856b034a0b6a139c2730c8117ae10a89fe8b9f0c6454345c18606177c09282c1045e1e3a2dec66712991576335894a8a771b2c3d98a2084ff06d413f42a38aee15c40bd42a18c920a8c15085490fb500c6018853b09f615dc09d83f70ba219021aec221014e16641fa860b06ba097a224c66f0cce22f2066c0cd089215722d9c5890b6516de337866b1175165e2cc85b28a77165c29d45b38442029c51644878cde) (q (ReplayFast.packedGroup 6 0x11ec0f741258392073c09281ee83eb154c1d64125897e0b1418185df0b9a049425b8563137e0b8433788dd10a2236c46c81d1810e0ff40e841ef8cde23920e7c66f10fd0726335866f11c5070e47685c08347025c486419d8cd6241a0cbc47108ce11944994187973e1d0a0c2ca0304d505d622f84651259056e1d9815b09ae355c28580650b4d05860498581176e0f4a058c3010161056e2ca83b3094206fc09c834913dd05262df8364819b180c53040b1858a179412481cf0c8a192c11985490c250276049858109ce0f4a029ca0b0389011e0778a8e807300145218039111a045c26282231172088447081a5063204fc0028951008e0ef410983210292014c1548431129207d405882350006027432a86530ace100c3998865047a020c04083b107c229141998943019610242af409d864202745ed8b310aa61ca40ba837d182102c615485a303021922029c0050426088c1108149064200e44468117098a22e447081a506320bd409f8951100e011c1de8053046a000c05886530ace15a4542822b08061ccc24281610b1a2c3437386e90daa1ec40ce851d0cc502c61618bfc80a700141098223044205241908039117204fc023859f175206041954039856a00141118221042628241908149027e19a401c85a1091a011c11180051412084c110814911ee014c11a81f506420b0c0c24039808e088c0028a090642084c110814911ee014c11a80030b4a154c0ba8431058607d401c4053834a22ac1098563038a1b7410540478446011c35085a302b6088410980050642290c5048553027e014c0018bfd019a02ec01ccb2900720e4c3948178808f056c1108223042600141908a43141204fc0a48053008e247c0588a250035014e09f82f5056a24ec4708951111a0c640d2856b022e2eac0e282410dbe1e8a023c0050426088c110814902b6290c504813f064210c40c282911752054434983af0b4a0044023877b00a603320c2c9e117f62ca40018729072a0eb40bac1751261052652081488077016c01d415b8552001419082130446088416181499486056c18788ab140e19a444d88f7029224a20adc8b905ea056a031c06307e905d6334896682b722e44708905111a246c18c8149834a04de08b8664819b23044b3856b12b1011e02380cd030a066c59f40cd9896060c5b8409d813a03340c7819116e103365ae8193190d02765fe8c2103362cc202dc05b0a2e17fa02dc38507220e4c5b24047990e2d740c38c3a80772dbc5b5403996520df45fa40178f3e0e0a002c0050afe005c01c8123000900e600282230afe0334002857f00720274182803b06b900e601c8005096a04ba01cc04700b6253c48288651276250c2e380cb007202040cb873b12921adc35d873d075618644984039800a016c43289051286032c4a785c70bb60bdc111857f03be04f412b86ef0d1e00e202dc30f026e21c448788ef094e25a2023c88d008e225201cc039026e18d4438404780b6221201cc943120a29244324017812612dc14e4005808e0c0c32d815b008e00142e08017062a177c16289bf087e0c0c1f28039112a25a44b6814912b100e602380050b82005c18a85df058a26fc21f830307ca00e44468949128624c40a4c0e90bfa17ca00bc91b0072248a002c149002e2384002891b129e22342fc893b098a0c4c023886505261adc65787a90fca198c04b858902cf09ec0b340178292001448d894f111a17e449d886505f606942628313008e0c0c14986b7195e1ea43f28663012e16240f7827b0b2500160a4888d129e24ec4328623008e00144a182bf05f60c6c262822f06060a4c35b86bd195e1ea436f812b0fca037c04b817511c2088418e801682eb32bc3f28097063613143a08117008e069400582250bd217640df83f503820d5c4a485f70812118c2234167814e18420b1c0a704d104ce11085990495011e02381331172058c62782bb0571058e099815b917200e44624133808e04cc0ad801f8afa12dc29185d1189e160c532878d037e024400f85a482b7241401c890e8267011c09980150bea1cc42b18c4f07ca0b3c16582a308022b5c0ad888d1276252448d822702c623841108a410532162438b4163844e0c6c17a81a502ca125c13386c503de049a0adc039112a25b4104892282670bd40238133096e15f415d8ad70a4616fc0ad84fd1482058c48d88e1044e069409f8a8482c713f40b3821b02ea235c0b188f082eb2b5c17583d51249059e424828f10a5056e0238133096e15f429185d10cb60b3c15d8583058608d40b38943111a219447084ab0636069409f821502b6110c11e4167846a0b0c09f82b502b706fc2b0817b162104ce17a815b0266250c49d891b044e2194520827482b70bd409989431276219431187510d7a1b7c09f85eb11c2088418e815b0ac61c620adc2f503460722099c039061e25a4438821b07a9011e4fd8167008e04cc56b81c3129e246c0ad857d056605d4470415b808e070c48d8227111a09fc11088651276246c4a782af0bf2131418982930d6e32bc3d486f102b509fe0e1886512760bd4470823f834a04fc10a860c838704cc0a4857d038605d611081748387011c56b866d124e0bac47a4149850e19b44b740478266011c0a4894f11ea08840e1896f0afa05d211ac291160905d625a85230b52179c2eb817c8293) (ReplayFast.packedGroup 6 0x217c430885d07fa0cd420484d10eb60fe42128423049a091c12180410006212c14888511566173a042c66f0a3501062cc8133014e303a01fc6dd02ad003e3378321087600fc007801d12aa02c416f400f864200fc162804104961294046808502c2003a042c40908be154c03c89bf075a19241d785bf06ae17d4199818716e9003e01f80410642003c11085990b2e029c38c825700de1e7c0c0846e801f023422f824b0b0a1124190803f058a08ec2438615022a12ec092831b02221adc35e8caf0dbe1a94095812d01c6039c04b80990176040410a80b51716315c0988085001d040619080bd01020b1410a85eb027a2f4205dc0bb0426121c18d84bb0496044435b8caf025a025c35e86df0292112401f823b024a0694046845f0b0a099c19082c50082129405c815902ae09fc3de81790c9619144c2860302010446243824b008200fc04684490b0a129460e8081023e03140a4831b04ce0c84162815902220dfc0f7826a82230b140884159858a02ec088c40908be12ec08880df0256079436286c70bea0fe4346864506f616fc1b88422829300fc11d8125090e0c6c046845f0496161419082c5097605220abc13d085a295c0e2400f801e0af20a4c4a509a21d6c35c811f018a096c06f816f0176044201fc04104961294190843b0a360274225844902920234143826708ca0a3c1d98437034a055c35e86df02b200fc1144159842604fc0e280b903a1055e1908287065602746008c1d018a0204159874b02b204fc10a8be70b4602ec393829703c505261908041013a112428d824b090e129425d843b08be102459b8a490196033c35b86bb0d7216fc2e58caf0e7a1d6c48e842509a21f941618097041226fc09f826700360e24596404184960c8428c8157058a07ac046845f02920a4c22482230082154c03c834e80830234133804107fa26ca0f5c2c509b1052635c875b0d761cf412584a5064212ec22f840909a20ff4133855300f226fc0a483ae82af092c190851b065a088c19e808d03d6133c23282670aa601e438a861d075a13ec1d7853904e60d1c0bd815712be08120f5c24b090e146c19e808d065a112c25d818b0642088c18d8437011618740b783fd04ce154c03c8715075a13ec1e781bf07de0d9c13985bb0b721d7c05e813501b21b0a0b7c4a509a21d643ad8caf0d7204b40908097010231ac05e84f103d601c42ca816f188d0cf625281150976117c2048a4901960cc635b86bb0d721cf43ad84250f2e1342196c24b094a0c8425d844905261ae43ad832d099e1194133855300f20ebc1488c48865b0c8426883fd04ce154c03c83af052208aa195c20918910a6622f822a84631d643ad8caf0d721a9414c41f587fa24b20e7c66711ca059448e40138026073a0f0c09304461604522809302c2160403c8553046207d2078c79d0f4a32bc347812d03c2116a009c01301e1062e2cc80a703160c742cb43298b022c640b042438446090a193c08b0c5d03c620980f08203153c080432585ee291a18ac2fb0c190c161858626856700441594209813a2c220d7c0a50411014611d80508117022c0d742b380260c9a147c0a7056505460a88d310d9a0a3a173ca490d6e32bc06f8a36818312fc06042e180f20b92115c0790aa608ac1d642dd80f2154c1d78291075a240c22f822a84a30bd409f8250846b257c4e8422b846a08ac0f14251855a09420d3c0a3014a069c06c8341081e337a11ac553069e0b0c11a40d381de034a16ac22705921a9215cc079068222fc259857d06621a8a159c07f146a04cc2cc845309120fd414b8a2706ce0362157c8fd08ba240a086c2b5021908de11b81628457088439440f381e622d452488a281e70a4c1158937019623fa023c2c301e60c740238020853313dc48c428f868e10d43978044850f01e41f64229842a08a213fc3b307a20f9c13d83de84eb0c0c2ef85cd090214ac32187ab064909a64ab8ba08367154c03c889281bb182427240a192be037429a83ac811b19bc284407f836602841db808d00fd099e33784fe84af178c2ea817d00dd092e33785b0849312cc6448c9d07ba103409c4235875a0ebc4af82df166908ae17d84a5023d089627084dd0c2507be2ea83d100dd069e25983b3014a028c0c681a7004107462b1874a838306fc03741018a9216842d18101012906ee03a862c829706341dd406f8b5216ac2a4813880a301bc028814b0cde222c49c84bf0b7a053616283030bbe23b423d852b137e22dc43189410ac60744497414b8cde1574028c06f024a0144337814b087e0b144dd84bd090e21340a685b1062e112414986b7037e32bc0dd81c0829b088c0f7814c829719bc0a541ef858a17941e580db0aa601e4197889708a20eb20a5c43f0a310146337814b00de07bc028832083df07bc091832083df2fcc01b84bf0cd62e7435b86b908ba1d6c5bb858f1265052e337866b111d01be0a581ef0cde01bc2de41ef829607bc33b867512fa25e20f7c14b129619c44be894c82970894092866f04560cfc0a581610cce08d404b81ee846b25f42248317097e04b436486e9086224740d28215174908ae4be8320844b25f424341cf86c601e41e683a7014a028c0e7420b8bde24aa104c4c717750496092866f11a107be16289bb0a962432092c6670392049447681ee839f0d140104125824a)))) (q (q (ReplayFast.packedGroup 6 0x233a05ac00b117102c60058864812b002c201408d80160ffa043c00b11c1020e005889a806f002c4b3403180162592012c0b50075007e0be82d7041d005600589508013193c3288094800b002c04e8865120a252444688e105ee0054002891b0bfa0c5c01b80310a7500160058905000a223447083170642130c4a884b105ee00e4161808b03c2187400480d3037603c400f80cd0add007e2b185750cae05ec5294009801624ec4a88115120a250c0658409011a00242a98931066a118400f40158016027444688e1062e00144a8890510ca0bdc08a89491172069400a891b044e03a42fe81650162125c3798086802b002c04e8865000a223447083210586002c482800512a2045445c8317048a24ec0d28949098612c401c88070176082410a800f17be000c593823d002a100c012808301ce038c26d8736813b002c00280e101ca19a44bb8971113602e4161800b000a245401c809d0412043446740e58016038401c800501ca045417884af061e19a448a89771136130405c82c3036a0ad4467818b11ee08641918c5718aa1c1c3848caf0d7204ac07986048173002c48a80b907c624a2079c43d07861b42072c00b000a19a443c40e18642033e00580048183002c557405b8016281a01dc03b00b603042ff8389192903061ca8a128177002c45c813f1209018e076806319c902e60058a94816f180c23740b1822e0be411382c9024d023625485cb011a1b64368873d0f3a10a41e38418811b12a42e583c1077e0dd420c40858aa616642d5401985560062018c1f1006101460df890c806f045c16a4031844e0c4c127401985da28ca007c0af0035002e337800b0642003c2ae8019096e193453283b3035e0b1a00cc00f00160c8400c819d00a2029c2cc8166803319ac007800b0aba0c844478019096a04bc5ce86b7195e1f9451b809701be102c25a8a2f0ab61be429140198016223c25e8867006e003c2ae80bb05ce292435b8caf0fca025c2b68a2f17c9002e337800b001e0214046821f057602c4200843f1202215447f88a3006212f400c88fc816312f4481814d127102160058085016100c61108553006102c6005808d001e165c43182a3063a0b0c4a0888b0636030406f8236811b003c2de800b010b165c24683b501ee306c3048553091609a202cc0a708a5007e30b8c90801719bc0428243010a007c06780850802003c02884bd0016220c42a8901114623fc14986b7055e006623580f28017033c21880850802002c44e885111aa02dc46e400b819e10c4042840109fa0064425887b115a1f4c05c88b5022a0bdc11386b70182057415686f100160394070832504a60a140d481ab028a050c2e285fb00b10066067843109fa069417a801910be246408a821501610066067843109fa0694046801910b1023617a81a5042a04fc1568315026e211a042c0cf001e014404281010446027428c824b097a131c29f861d04ce0ff40ea808d005e143c2768601159e0b4a080c0cf0862154421b800f00a2021427e84490202092c08a84bd090e073c36286e5025a025c4868589062104060078051010a112417a8437034a033c21884fd0a32092c08a82450526080c48e40cf801e040400f80ce820319bc00780cf00a2237c49c88630486240c45b82f5047d033e33383368173212c52488b4816f04fc11382ad064902c61568664815b0b3460c408783e60a2200cc13f042a0c5200ac317022a04ac0a38c70801f19bc007801512fa006423d886f097610ec05d846d074a102404381230b6d021e23d80bb12fa00dc17d808705261af435c86df0eb6134405682930d761cf435b81150b7e0e3a056c3030b9a14ac23f84830ac62e845e481c88033003c00a80190cde23b42ef81c308f625f416289bf04ea02b42fa817510de10ec02084fd016224dc48c81d3111102c625d83fd01e61344118887a815b082c48b86b7195e1a944434019801e005423d866f10c225f442f85df058a26fc42e833507fa196422f8c90802b19bc00780b1096a04bc00a8019099e033a00cc015001e02c405682b900f20e9425a812f0b6e00dc043819d02a204fc5c18b2d003202e45f38b35032a06640508bf9183e0a5467881630bae1fca056c00f016200541d284bb0876065c5f284b5025e16dc07980370afa148c2eb85e70cb60b3c532856f037e158405685a5060e02da079c4a50b5d033e0ce85b7027e000c0a98ba909ba137c0e54015801e02c425a843b0bba0a8c00a80cf00f226fc1a68613081a042c21940cf8162003c00a83e505a21cc42b885770546177462784b508761be42448491081a09bc48883f08163003c21d80b1096e15f429185bf01e611b405d83a50812033a079c00f003e02c6007843b016211b405d8409074a03cc2db81550b7e033e067819c81e702c41d281150176102421d846d006e127c25d866b120e032c1988750817719ac4a240b1893e003c21d80b10aa601e412183af066606dc05d80f30d761cf4080845f0812080416e4101920222d409f877f045502ee14c88608163127c00780b1048605d425d843b01e61adc35e86bb0d721b5c36f873d0eb6134402080bb0812045408083fd11fe22cc46d82f70196033c09f8215034a0c64212800b070e0e2412081a0820324ac45888fd11b20bec2b940bb83ea24da058c175093e003c25d843b10aa) (q (ReplayFast.packedGroup 6 0x540668123028a000417580b8805f045c24784450dfa026404a8129013e30d2016c30f0632021a010c5490a9e002200ec5790a2204e200cc0cf0171005e09e82f1061220d404140078a0e14342d64001819e0c8400e830100022134111800700321452003c01d000e07ac111818b0002213404580c5021218ac06b8017014a0d54016806b130a05a41fa875303620f4405b401d819e0c84010800b0002062c00e80048043001c01780e5016212bc06980cf002a002c25c81110b96292406586bb0d82005c39e87a708520adc2048563020216a42d683210b2a153c010402f8016000400380cf013a0c8400e85570c3a12e4010c1b1098e022c327860108222b1c23a80f5037604d4153819f0179007630e802f05a613b40d84013810e057409240018026000400282c501c1004e00081ad0b32029c0998bcb0082043c1fa831d06ce0282000c223020a042c08784c70026000400e836906d616a41f780bd026a104c5de80f908ae08e42a0860e803b131c0b584550e92104c2088327029e06fa000c001098e158c2bd857503b2075c0e68023017a007422a84590e9210441fb828d19890076263836906c60fbc0bf841108ae13242d54013820a042c08780070042004c00e857b0b3a1d24289827c803b077c055808f02d60dac00e81348043131c27780210a82077c23a845906d604d2010c1ff09d605fa009c8930b5a033c00984d5007600dc07186730061004e263808b017a004c0348bbd004201145c68b7d07de16aa00ec413177a030c16681dc80270b340ed40078652001c1118093011601e400980bd013a0072003c1550116024c11180610652069c03f80a5014e01f41808c31019e0d141a18377004202240008091065e03bc05f87d9063e0c0444f800709e6010a05fc0930446033c180807d00320c82048c2bf020a2e24240829d063e0ba2044c26d04ca0b1408285ed082a2e2203fc08b0126088c0578061817a040c0dd810717120354240875300c20a0a03ec08b01ae03440dd83270179009603c80710376041c3bd401d803a160458c401d814a029c0a680f10146025c0aa83d30222033c00a80b105fe12c4043831703720ef4073842d1996004c05f81010986102435986c50d921ae435f86e9023e048403e80c901121a741fd84cb0ab206ac0af81f8803308cc162886a802f033c0608025002e016c00c801d0cd204fa00ec0cf064219a419982e1019e007401b809d066a0834086405b819e011e02d813c8033005c33482f1061a045c067813f028a10ac35b86b9195e1c24023801d013a03342188123044e00642a187e4808f0c140a1401d8666033c170801d006e0cd408640178666033c00a80e50946005c088833501c601e406782e50641005e06780150162270436087a70d6e32bc17f8333002e0d8432b80b50ac6088c023832100fe10d2023c0cf02160c84111804700ff17842e9856e808f1914325807f0a62153c0d840178b7e033c00a80b113821af436f86b7195e0ccc32980170b32029c13d879f085d005e067801501620bfc043801702a62f2405a4017810e0c5c04580470122040400286b301b6025c00b4091978e036421a40478446033c2c885950642007421a861d000a042c16940258182011c19980cf002a0c3419082e1006e009404885f5023a048c0ac826301e60274074801d0be604320accc790b510476301818118f201ba048c0cf05c200dc00a813d05e20244079809d058a007408684ab0812118408f86bb0e7a294c2134091819e055405c8015027a0bc404886b7195e068c3f24091980a047424e84ab010204341ef847d01fa122a012c0cf02aa02e400a813d05e2009436286b9180a047424e8081050500962c480cf05c200dc2628015027a0bc41868a3701be0094079809d058a007408684ab0812118408f86b70d761ea439e8663084e17d452940258b1200942fa82630cc60f843d6808114f90096245817107ba0f7c2ce8024808f0ccc0aa80470cd202442c4805b13821b043d386bb0dda1af436f86b70f5232bc17f84b1019e0c84262831b146e198c06f85f502b216b41f0852f010205842df863f03de02d406980bb04a217ac12a812503fa021a0b0c5f513821aec376864505520b0c1628249024a034c0888281092505662b1859d0cae16fc32040918b3e31e2023c33300b6270435b8caf019e0c8402386690fca025c03f806f18f204e429e83f480ff180c300815880b719a40584047819e0ccc0aa832109620bfc4e086b70d721b0465787090f4e0584110806f0b52158c32b85bf154a011c186805b04362a84191404780fe06ec11087e5146e025c06f825f017a02440c6804700d6049422c86a5020105864e086b7195e0ccc067832105c219a43f28a37012e037c48683f5000a040414b82c50d4a0a94092415982021a9409240c1819e030407840dd81ba10c20aac0930b020f820a4c639029100e614b820d0e51002e005803882a7002c3114151801609620a6c00b15ad05260058498828f002c4504145801623da0a1c00b12f504fe0058970827b002c43c4137801611ca098c00b08ed04be00584048257002c23c41258016246a091c00b125104460058942821b002c4ba410180162522079c00b12ed03c6005888c81cf002c40340e5801624ea071c00b1261034e0058904819b002c48a40b98016) (ReplayFast.packedGroup 6 0x135400784c700f618c401c8204801f019405e400d8cc22d42003c007169202c463340078142030c5a3400397ce003c59380030c2a001c04d80b1006e2fa45f1833b17c1001e003800f164e012c0248bbe800f000c5f381e9001e2c9c003800d17d2000c014800f164e2f9c1ce8be100262fbc1cd841b0e26338c0774013801a2fa4282800f164e0e745f0802b000600a430a8be70076105c02380ee801b000c2a28aec8007003c593801317be000c0cd8be88007003c593800d177e012c5f3800317e21a040a88be3005e038c1ce874d17c21a6c015882e8007004c5ef800f164e2f9c0c18bcd000602c401b8be317c2320419d4003801e2c9c0098bdf03062f342988be709a628ec00d8027073a257c3948be100060a6c015803117de14142da82d7003e0d4c20b804f079202ac5bd401b97ce003c593863b17de00c400d8be0804f2f9c0078b27001a2efc0258be30882010a009c00f164e2f9c016800d177e042c5d7800f164e009c0098be300962f9c022839d17c2107406b80478e9a1a6c4174045801e004c5f1800d177e011402e8680808b003c593810b175e004c5f1800d177e2f9c07187470d5e29b41388234801b2f9c0078b27001a2f8401b8003005601145bd83c90092011c4174049801e2c9c0248b95009a2f340fd8bf1073219845f64045801a2f84022800f164e00ac5f38037105e01240558b94808b2f9c0078b27001a2f8401b869719c6011406b40478d2a1bf4046400d801a2fa40078b27003600be0078b2717ce00b6061800280370e74003c00717c500360078b2717ce15144e8819b03f62f7c5f8800d02a22f8a009c00f000e2c9a007c02d00260e7c5f183a317d2147c0078be700362f7c31c8050803700bc0168013073e2f8c1d1800f00ae011a009c02d0026006c1d08aec8037004c5f1801b17ce14a42968bf1179a15943a74045883a011200dcbe300361c7c6718be1001e00b45f38053083a03ba009cbe1001e00b45f3806117c6004c028c01b00a21c7a00dc00f01a600b2009c02d17c201845f18103002628bc00d4061805a0e845f48be70212043c5d7814917bd014667180e2801f10ec007404f81ae333406c402d97ce00b45f180a1000500b60018be709a628ec049809517c201cc5f4402995da2f9c060802d07422f8c2208028805b2f9c0168bf10d0218940278bbe805b2f9c0608051164e001c5f1839d005a2f82028cbe717d218845f88be9164e0144593800717c6017602e89d080a704245d7405183362f7a016cbe7006e000c21d827917de0e6c38886fd01b5001e5f380b117ce00b40038441177e07ec5e68183009f04145ef404581fa2eba017c105177d001e027800717be2f9c31b8042800f00b40178be1009e2f9c023863d000e105c022404797ce2fa4576851f01c61e0c06a400797ce001c01d8bef0c52010e02180e2808b03bc021c7471a0a033201dc0cf19b100b65f3802d17e100c620d839b199a035a017c35700da0ccc1d3402d8c3e0542014c103177d004e292852d17da0e645e6400b818a03cc05f84a9019e08840168081000200c4070800b0426004c05a80e7024a021c0d2804300520ef41628047022a00ec02881010982102403580450b1a162c242871b130a03c4074802f07721b1403040518016038416289bb109a02cc028403b810e084c2fa86610bfa07dc08086e500ce1a0c32482770b4230f2014c001016a03cc072856b0442021c0d28081019e004c05f84a9082e00b401880e10016084c162803b0052045c2df89bf00fa19645e18981188500a610980290b4601dc321816d0b7e30fc626819100a500ee05a81a50cc207dc37286dd0076071a05fc00101c2002c062844f02210206110800101e6033c1098047018a03e406280f1001603841108001098a033c023802d058203cc01880dd089e040408880bf0d6e27040408112818b19a407940818102031406f859f07a2061205fc2c1195e04b404b80bf0b420f4432540f3819e002c0708221002e051400080b9002a0c2c17782130106131406e844f01e6043409e80c701bf02cc05f40c7821a12ac0d282c10b120f4426689bf0d6e1b6c1498c05024204fc062808102ae09aa05fc40901ba0b04110800107ea0d5c394811d017e031c06f81ec818f0b04152829f0c0e0b2c1b680c7002223e40de85a4823b01e4170839d07e5045e05a80e50076283a07cc0b501ca0b6c04340f5985e30ac04f8c2881df0dbc09b40e386de04c206dc36f025d03661b7833881af0dbc09540d586de0d7a069c36f06b103361b7835a811b0dbc0464037871a00da065c38b006d03261c4803681870e4c01b40c188d200da05fc461006d02c61c08036814f0df401b40a186f200da04fc373006d026e1cb803681330e5401b4095872200da045c22f01150076263801c80a70bf40294093870a00da048c21b0432051a047c60109d500262bc81390012126a03dc07b0271022e1608c22811308943c2407f800e35da01ac3a9006a00da03ec335006f038c33480cf006d01ae18c81e70cc501a62a381c080c31d0c093844d107a026c68d40458b8608b427a4043828217242b480528077054c072403185e60bf405a4017819e00c42cb8145002a048c09e82f1010619b40a182c50562086430d80170e0e03cc65789bb0fca213404b854c8063033c2cb813d022a))) (q (ReplayFast.packedGroup 5 0xa8400b82cb0115005e00280e1001a0024160801b0016008a00ac26b01fe0b8a009c00501c2003400482c10016006c62a800300260fa45a187290326314c62c8553014d004e009800501c2003400482c10016006c62a807900ea01fc628809318ad004e002844f01c10016006800901c210c4002400d8b2e0384017803a800f001c5a580a718d10026067832100120004005859700362614009820513a2154c00b800c8027165c000801b0012002c16f82e1001d002600080090026165c4c2801b00f2043c005802b021e0072009c59700e201e403a810f00120004002844f00260f4400e826b0f7a03440a5862a8027002c00984e909ba0702009c3b306da13e459e80a902360f7a004c0190026243405780590002155c0d7801b076606cc263800b001e00240108027006601ec2d440098016007c2d383d70011004e00c8059000206bc00d83b30366131c005801307de005400780bd004e0f6c01085ac802b0fbc00d80150016043c012891f0052000a012c107004a06343c0837f02120872009c4c700162b1c00940198366155c26380010b2e006403180ed040e1d4c0b940198016006c00c810f00561a4416f802d0a6d00ae00180eb05b200ac01b809318ae05dc617403783123152015cc5102ee30a200cc00f00aa0034102801781862cd200ac017019e006400a802f0139006600b80cf002a000402d8585064200bc01d802b00020064067802f007605140d282bf0106002c01c81ef006e26fc04b80a30156029422787e50c561b1401f826a8077002c0428040807307ac067813f00b6020c0058211018e03ea01bc02f0002006402d82bf019e020c00581ef137e01042278145018e1e7c05b806e8047008c0bb80f4805f131c07b80e109c60b0c2468609011e13bc0b8848b015a115c322802f092a03742934031974616b200fc01f00622ba404d899e8063030c04a89a6803f007c4d1402f8276335a016c02d0126032c636402d98c20254632402b8172085c0a2400d9666000c4e88177168600345a540298cd202ea013c3d90231008e6288c53013e315a00fcae501322bda00ec91f0d2202242f8400f801e318c63580c91695006e0488087042a02d2009c01d00d100360068007001e141c145801b0186263c0118013003d008e00d80c3131e003c283800d0046001a00dc00f0a0e00340038a810036008e39080111aee0d442d483eb02b5006e00680070036007e05e83ef0b51006e540800f0a0e0a2c009c03d04ba35da006c0070a66140c0068554801f003c06180931689003e5a4803718c10036003863d001e2d4c2ce800c801f140c1458563004614cc061803718c2) (q (ReplayFast.packedGroup 2 0xd447c801119e1001e02f85f08007003400d800b0006004c0c8818f002e001c5a685211909001e00680170e52006c00580030026063c0708553002a001c5a44017801a006c0058003002605dc0c7800501c2002416080eb16660056006801b0016000c00280e100120b0411785530a92098464280150c76) (ReplayFast.packedGroup 1 0x1001a03840048431000a038400680090582006c0058003000e003c01889c8801f0b7c2a98691001d001e16f8729000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21995 : (runProg 6 (evenMask 217) (s21995,get4 s21995 0) p21995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h72 h76 h80 h103 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u103 (R u72 Z2066 72) 103) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4528 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1181,Z6152,Z1181,Z1181⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z7520,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,Z3028⟩,⟨⟨Z247,(R (R Z5230 u79 79) u112 112),Z247,Z247⟩,⟨Z1376,(R Z6462 u104 104),Z1376,Z1376⟩,⟨(R u109 Z2314 109),Z7699,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3321⟩,⟨⟨(R u76 Z594 76),(R Z5601 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1531 93),(R Z6644 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2532 49),Z3595⟩,⟨⟨(R u20 Z996 20),Z5958,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1827,(R Z6951 u104 104),Z1827,Z1827⟩,(R u120 Z2776 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4565,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 (R u72 Z1237 72) 120),Z6226,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨Z2156,Z7552,Z2156,Z2156⟩,Z3060⟩,⟨⟨(R u72 Z329 72),(R Z5426 u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1408,Z6510,Z1408,Z1408⟩,⟨(R u45 Z2331 45),(R (R Z7799 u104 104) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3382⟩,⟨⟨(R Z695 u16 16),Z5669,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u64 Z1624 64),Z6719,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u49 Z2579 49),Z3649⟩,⟨⟨(R u20 Z1015 20),(R Z6000 u104 104),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1854,Z7089,Z1854,Z1854⟩,(R u120 Z2873 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4699 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1311,Z6362,Z1311,Z1311⟩,⟨Z2198,(R Z7590 u108 108),Z2198,Z2198⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z5468 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1443,Z6550,Z1443,Z1443⟩,(R u63 (R u45 Z2394 45) 63),Z3458⟩,⟨⟨(R u20 Z896 20),(R Z5732 u96 96),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1749,Z6816,Z1749,Z1749⟩,(R u113 Z2617 113),Z3716⟩,⟨⟨Z1114,Z6050,Z1114,Z1114⟩,⟨Z1927,Z7309,Z1927,Z1927⟩,Z2947,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5141 u78 78) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1349,(R Z6422 u108 108),Z1349,Z1349⟩,⟨Z2244,(R Z7644 u104 104),Z2244,Z2244⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨Z524,(R (R Z5537 u96 96) u112 112),Z524,Z524⟩,⟨(R u93 Z1495 93),Z6592,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2508 113),Z3533⟩,⟨⟨(R u20 Z943 20),(R Z5774 u112 112),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1791 u39 39),(R Z6840 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2731,Z3765⟩,⟨⟨Z1145,Z6090,Z1145,Z1145⟩,⟨(R Z1973 u104 104),Z7502,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2986,(R Z4351 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4534 u96 96) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1195,Z6182,Z1195,Z1195⟩,⟨(R u45 Z2084 45),Z7525,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3035⟩,⟨⟨(R Z270 u8 8),(R (R Z5259 u79 79) u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1386,Z6472,Z1386,Z1386⟩,⟨(R u109 Z2318 109),Z7725,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3326⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5606 u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1554 29),Z6658,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2552 113),Z3615⟩,⟨⟨(R u20 Z1000 20),Z5974,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1831,(R Z6963 u104 104),Z1831,Z1831⟩,Z2787,Z3848⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1260 29),Z6256,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2161,Z7568,Z2161,Z2161⟩,(R u64 Z3064 64)⟩,⟨⟨(R u72 Z380 72),(R Z5438 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1413,Z6520,Z1413,Z1413⟩,⟨(R u45 Z2335 45),Z7844,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3412⟩,⟨⟨(R Z746 u16 16),(R Z5700 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6795,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2589 49),Z3663⟩,⟨⟨(R u29 Z1056 29),Z6008,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1867 u104 104),Z7165,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R u120 (R Z2890 u104 104) 120) u128 128),Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1321,Z6382,Z1321,Z1321⟩,⟨Z2211,(R Z7612 u108 108),Z2211,Z2211⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z477,(R Z5489 u112 112),Z477,Z477⟩,⟨(R (R u29 Z1483 29) u61 61),Z6560,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2440,Z3464⟩,⟨⟨Z901,(R (R Z5738 u96 96) u112 112),Z901,Z901⟩,⟨Z1755,(R Z6821 u104 104),Z1755,Z1755⟩,(R u120 Z2659 120),Z3726⟩,⟨⟨Z1120,Z6058,Z1120,Z1120⟩,⟨Z1937,Z7314,Z1937,Z1937⟩,Z2963,(R (R Z4210 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5146 u78 78) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,Z6430,Z1356,Z1356⟩,⟨Z2250,(R Z7653 u108 108),Z2250,Z2250⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z531,Z5544,Z531,Z531⟩,⟨(R u93 Z1499 93),(R Z6606 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2512 113),Z3540⟩,⟨⟨Z982,(R Z5797 u112 112),Z982,Z982⟩,⟨(R u103 Z1808 103),(R Z6849 u108 108),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2752,Z3793⟩,⟨⟨Z1151,Z6102,Z1151,Z1151⟩,⟨(R u103 Z2016 103),Z7506,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2990,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4543 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1199,(R Z6204 u104 104),Z1199,Z1199⟩,⟨(R u109 Z2121 109),Z7534,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3049⟩,⟨⟨(R u72 Z286 72),(R (R Z5266 u79 79) u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1393,Z6480,Z1393,Z1393⟩,⟨(R u109 Z2322 109),(R (R Z7741 u104 104) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5635,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1564 29),Z6666,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2556 113),Z3635⟩,⟨⟨(R u20 Z1004 20),Z5984,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1835,Z7054,Z1835,Z1835⟩,(R u120 (R u103 Z2816 103) 120),Z3855⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4612,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),Z6272,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),Z7572,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3068⟩,⟨⟨(R u72 Z385 72),(R Z5454 u96 96),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u20 Z1418 20),Z6536,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u45 Z2339 45),Z3424⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5712 u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6801,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2603 113),Z3689⟩,⟨⟨(R u93 Z1077 93),Z6016,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),Z7204,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u49 Z2895 49),Z3884⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5104 u78 78) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1329,Z6404,Z1329,Z1329⟩,⟨Z2235,Z7633,Z2235,Z2235⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z488 76),(R Z5510 u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1487 93),(R Z6572 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2457 u16 16),Z3503⟩,⟨⟨(R Z930 u84 84),(R (R Z5745 u96 96) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1761,Z6825,Z1761,Z1761⟩,Z2668,Z3735⟩,⟨⟨Z1133,(R Z6070 u104 104),Z1133,Z1133⟩,⟨Z1949,Z7491,Z1949,Z1949⟩,Z2973,(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R (R Z5160 u78 78) u112 112),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1360,Z6438,Z1360,Z1360⟩,⟨Z2259,Z7680,Z2259,Z2259⟩,(R u64 Z3276 64)⟩,⟨⟨(R u76 Z542 76),(R Z5567 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1503 29),(R Z6616 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2522,Z3572⟩,⟨⟨(R Z986 u84 84),(R Z5809 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1819,Z6869,Z1819,Z1819⟩,(R u120 Z2762 120),Z3799⟩,⟨⟨Z1161,Z6128,Z1161,Z1161⟩,⟨(R (R u103 Z2024 103) u104 104),Z7510,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2996,(R Z4471 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4548 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1206 20),Z6212,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2140,(R Z7542 u104 104),Z2140,Z2140⟩,Z3054⟩,⟨⟨Z314,(R (R Z5304 u79 79) u112 112),Z314,Z314⟩,⟨Z1400,Z6496,Z1400,Z1400⟩,⟨(R u109 Z2326 109),(R (R Z7769 u104 104) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3357⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5654 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6682,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2575,Z3642⟩,⟨⟨(R u20 Z1008 20),Z5992,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1841,Z7085,Z1841,Z1841⟩,(R u120 (R u103 Z2823 103) 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1299 93),Z6350,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2188 u108 108),Z7582,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3072⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z5459 u96 96) u112 112),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u20 Z1428 20),(R Z6542 u108 108),(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R (R Z2381 u78 78) u112 112),Z3452⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5719 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,(R Z6810 u104 104),Z1734,Z1734⟩,(R u113 Z2613 113),Z3707⟩,⟨⟨Z1095,Z6032,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7227,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2933 113),(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5127 u78 78) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,Z6412,Z1335,Z1335⟩,⟨(R Z2239 u108 108),Z7637,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z500 76),(R Z5532 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1491 93),Z6580,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2498 49),Z3515⟩,⟨⟨Z934,(R Z5756 u112 112),Z934,Z934⟩,⟨(R Z1786 u39 39),(R Z6832 u108 108),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u49 Z2693 49),Z3758⟩,⟨⟨Z1140,Z6078,Z1140,Z1140⟩,⟨Z1968,Z7495,Z1968,Z1968⟩,Z2979,Z4334⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),(R (R Z5185 u78 78) u112 112),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1366,Z6454,Z1366,Z1366⟩,⟨(R Z2268 u12 12),Z7691,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3317⟩,⟨⟨Z554,Z5591,Z554,Z554⟩,⟨(R u29 Z1507 29),(R Z6632 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2526 49),Z3589⟩,⟨⟨(R u20 Z992 20),Z5860,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1823,Z6946,Z1823,Z1823⟩,(R u120 Z2772 120),Z3818⟩,⟨⟨Z1174,(R Z6142 u108 108),Z1174,Z1174⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7515 u108 108),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u63 Z3006 63),(R Z4518 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4531 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1187,Z6158,Z1187,Z1187⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z7522,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,Z3029⟩,⟨⟨Z255,(R (R Z5236 u79 79) u96 96),Z255,Z255⟩,⟨Z1380,(R Z6464 u104 104),Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R (R Z7705 u104 104) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3323⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5602 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1533 93),(R Z6648 u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2549 113),Z3596⟩,⟨⟨(R u20 Z997 20),Z5960,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1828,(R Z6952 u108 108),Z1828,Z1828⟩,Z2777,Z3841⟩⟩,⟨⟨⟨Z35,Z4568,Z35,Z35⟩,⟨(R u120 (R u72 Z1243 72) 120),Z6242,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨Z2157,Z7555,Z2157,Z2157⟩,Z3061⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z5432 u96 96),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1409,Z6512,Z1409,Z1409⟩,⟨(R u45 Z2332 45),(R Z7810 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3384⟩,⟨⟨Z696,(R Z5675 u112 112),Z696,Z696⟩,⟨(R Z1627 u16 16),(R Z6723 u104 104),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2586 49),Z3651⟩,⟨⟨Z1042,(R Z6002 u108 108),Z1042,Z1042⟩,⟨Z1860,Z7092,Z1860,Z1860⟩,(R u120 Z2879 120),Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4702 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1315,(R Z6370 u104 104),Z1315,Z1315⟩,⟨Z2199,Z7592,Z2199,Z2199⟩,(R Z3100 u128 128)⟩,⟨⟨Z455,Z5474,Z455,Z455⟩,⟨(R u76 Z1449 76),Z6552,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u45 Z2395 45),Z3460⟩,⟨⟨(R u20 Z897 20),(R (R Z5733 u96 96) u112 112),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1750,Z6818,Z1750,Z1750⟩,Z2626,Z3718⟩,⟨⟨Z1116,Z6052,Z1116,Z1116⟩,⟨Z1928,Z7310,Z1928,Z1928⟩,Z2952,(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5142 u78 78) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,(R Z6424 u108 108),Z1353,Z1353⟩,⟨Z2245,(R Z7645 u108 108),Z2245,Z2245⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z525,(R Z5539 u96 96),Z525,Z525⟩,⟨(R u93 Z1496 93),Z6596,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2509 113),Z3536⟩,⟨⟨Z962,Z5776,Z962,Z962⟩,⟨(R u103 Z1796 103),(R Z6841 u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2734,Z3767⟩,⟨⟨Z1146,Z6092,Z1146,Z1146⟩,⟨(R Z1974 u104 104),Z7503,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2987,(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4535 u96 96) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1196,Z6186,Z1196,Z1196⟩,⟨(R u109 Z2110 109),(R Z7531 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3041⟩,⟨⟨(R u72 Z276 72),(R (R Z5262 u79 79) u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1388,Z6474,Z1388,Z1388⟩,⟨(R u109 Z2319 109),(R Z7733 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3327⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5608,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1555 29),Z6660,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2553 113),Z3620⟩,⟨⟨(R u20 Z1001 20),Z5978,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1832,(R Z6975 u108 108),Z1832,Z1832⟩,(R u63 Z2802 63),Z3850⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4602 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1261 29),(R Z6264 u104 104),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2162,Z7569,Z2162,Z2162⟩,(R u64 Z3065 64)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5441,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1414,Z6524,Z1414,Z1414⟩,⟨(R u45 Z2336 45),Z7846,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3413⟩,⟨⟨(R Z747 u16 16),(R Z5708 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6798 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2590 49),Z3668⟩,⟨⟨(R u29 Z1057 29),Z6010,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1868 u108 108),Z7174,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R u120 (R Z2891 u104 104) 120) u128 128),Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5091 u78 78) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1323,Z6386,Z1323,Z1323⟩,⟨Z2212,Z7618,Z2212,Z2212⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z478,(R Z5494 u112 112),Z478,Z478⟩,⟨(R u93 Z1484 93),Z6562,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u64 Z2443 64),Z3465⟩,⟨⟨Z926,(R Z5740 u96 96),Z926,Z926⟩,⟨Z1756,(R Z6822 u108 108),Z1756,Z1756⟩,(R u120 Z2660 120),Z3729⟩,⟨⟨Z1122,Z6062,Z1122,Z1122⟩,⟨Z1940,Z7390,Z1940,Z1940⟩,Z2965,(R Z4214 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5148 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,Z6432,Z1357,Z1357⟩,⟨Z2253,(R (R Z7660 u104 104) u108 108),Z2253,Z2253⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R Z534 u12 12),(R Z5546 u112 112),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1500,(R Z6608 u104 104),Z1500,Z1500⟩,(R u113 Z2513 113),Z3564⟩,⟨⟨(R Z983 u84 84),Z5800,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1809 103),(R (R Z6856 u104 104) u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2754,Z3794⟩,⟨⟨Z1154,Z6113,Z1154,Z1154⟩,⟨(R u103 Z2020 103),Z7507,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2991,(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4544 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,(R Z6206 u108 108),Z1201,Z1201⟩,⟨(R u109 Z2122 109),(R (R Z7539 u104 104) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u72 Z289 72),(R Z5274 u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1394,Z6484,Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R Z7742 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨Z618,(R Z5644 u112 112),Z618,Z618⟩,⟨(R u29 Z1565 29),Z6668,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2557 113),Z3637⟩,⟨⟨(R u20 Z1005 20),Z5986,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1836,Z7082,Z1836,Z1836⟩,(R u120 Z2817 120),Z3856⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),Z6274,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),Z7578,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5455 u96 96),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1420,(R Z6537 u104 104),Z1420,Z1420⟩,(R u109 Z2360 109),Z3427⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5714 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z6806,Z1712,Z1712⟩,(R u113 Z2604 113),Z3690⟩,⟨⟨(R u93 Z1082 93),Z6018,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7206,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2916 u61 61),Z3885⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5110 u78 78) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1330,Z6406,Z1330,Z1330⟩,⟨(R Z2236 u108 108),Z7634,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u76 Z489 76),(R Z5516 u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1488 93),(R Z6574 u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2490 49),Z3506⟩,⟨⟨(R Z931 u84 84),(R Z5750 u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1762,Z6827,Z1762,Z1762⟩,(R u120 Z2671 120),Z3737⟩,⟨⟨Z1134,(R Z6072 u104 104),Z1134,Z1134⟩,⟨Z1950,Z7492,Z1950,Z1950⟩,Z2975,(R Z4325 u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5173 u78 78) u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1362,Z6440,Z1362,Z1362⟩,⟨(R Z2264 u12 12),Z7688,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u76 Z546 76),(R Z5572 u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1504 29),(R Z6620 u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2523 49),Z3574⟩,⟨⟨Z988,(R Z5844 u112 112),Z988,Z988⟩,⟨Z1820,Z6876,Z1820,Z1820⟩,(R u120 Z2763 120),Z3811⟩,⟨⟨Z1167,Z6130,Z1167,Z1167⟩,⟨(R (R u103 Z2025 103) u104 104),Z7512,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2997,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4553,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1212 20),Z6216,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2150,(R Z7543 u104 104),Z2150,Z2150⟩,Z3055⟩,⟨⟨Z317,(R (R Z5305 u79 79) u112 112),Z317,Z317⟩,⟨Z1404,Z6500,Z1404,Z1404⟩,⟨(R u109 Z2328 109),(R Z7776 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5658 u96 96) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6684,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2576 49),Z3644⟩,⟨⟨(R u20 Z1009 20),Z5994,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1843,Z7086,Z1843,Z1843⟩,(R u103 Z2832 103),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z6354,Z1307,Z1307⟩,⟨Z2189,Z7583,Z2189,Z2189⟩,Z3080⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z5461 u96 96),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u20 Z1431 20),(R Z6544 u108 108),(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u45 Z2383 45),Z3454⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5720 u96 96) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,(R Z6811 u108 108),Z1735,Z1735⟩,(R u113 Z2614 113),Z3708⟩,⟨⟨Z1107,Z6034,Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7285,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2934 113),(R (R Z4147 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5133 u78 78) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1344,Z6416,Z1344,Z1344⟩,⟨(R Z2240 u108 108),Z7638,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u76 Z501 76),(R Z5533 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1492 93),Z6582,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2505 49),Z3527⟩,⟨⟨Z936,Z5759,Z936,Z936⟩,⟨(R Z1787 u39 39),Z6833,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2708 113),Z3759⟩,⟨⟨Z1142,Z6080,Z1142,Z1142⟩,⟨Z1969,Z7496,Z1969,Z1969⟩,Z2983,Z4336⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5211 u79 79) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1368,Z6456,Z1368,Z1368⟩,⟨(R u45 Z2299 45),Z7695,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3318⟩,⟨⟨(R Z564 u79 79),(R Z5593 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1508 29),(R Z6634 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2527 49),Z3591⟩,⟨⟨(R u20 Z993 20),(R Z5866 u112 112),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1824,Z6947,Z1824,Z1824⟩,(R u120 Z2773 120),Z3820⟩,⟨⟨Z1175,Z6146,Z1175,Z1175⟩,⟨(R u103 Z2029 103),Z7516,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u63 Z3017 63),(R Z4519 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4532 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1192,Z6160,Z1192,Z1192⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z7523 u104 104),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,Z3033⟩,⟨⟨Z264,(R (R Z5242 u79 79) u112 112),Z264,Z264⟩,⟨Z1382,(R Z6466 u108 108),Z1382,Z1382⟩,⟨(R u109 Z2316 109),(R Z7712 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3324⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5603 u96 96) u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1535 93),Z6654,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2550 113),Z3613⟩,⟨⟨(R u20 Z998 20),Z5962,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1829,Z6953,Z1829,Z1829⟩,Z2778,Z3843⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4572 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z6246,Z1254,Z1254⟩,⟨Z2158,Z7559,Z2158,Z2158⟩,Z3062⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z5434,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1410,Z6514,Z1410,Z1410⟩,⟨(R u45 Z2333 45),(R Z7825 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3385⟩,⟨⟨Z741,(R Z5688 u112 112),Z741,Z741⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6793,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2587 49),Z3660⟩,⟨⟨(R u29 Z1044 29),(R Z6004 u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7093,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128),Z3878⟩⟩,⟨⟨⟨Z87,(R Z4703 u112 112),Z87,Z87⟩,⟨Z1316,(R Z6372 u104 104),Z1316,Z1316⟩,⟨Z2209,(R Z7598 u108 108),Z2209,Z2209⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z459,(R Z5476 u112 112),Z459,Z459⟩,⟨(R u76 Z1455 76),Z6556,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u63 (R u45 Z2398 45) 63),Z3462⟩,⟨⟨(R u20 Z898 20),(R Z5735 u96 96),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1751,Z6819,Z1751,Z1751⟩,Z2628,Z3719⟩,⟨⟨Z1117,Z6054,Z1117,Z1117⟩,⟨Z1934,(R Z7312 u104 104),Z1934,Z1934⟩,Z2956,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5143 u78 78) u96 96) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1354,Z6426,Z1354,Z1354⟩,⟨Z2247,Z7646,Z2247,Z2247⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z529,(R Z5540 u96 96),Z529,Z529⟩,⟨(R u93 Z1497 93),(R (R Z6602 u104 104) u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2510 113),Z3538⟩,⟨⟨Z979,(R Z5780 u112 112),Z979,Z979⟩,⟨(R u103 Z1797 103),Z6842,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2742,Z3769⟩,⟨⟨Z1147,Z6094,Z1147,Z1147⟩,⟨Z1975,(R Z7504 u104 104),Z1975,Z1975⟩,Z2988,Z4395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4536 u96 96) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1197,Z6192,Z1197,Z1197⟩,⟨(R u109 Z2115 109),(R Z7532 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3046 u127 127)⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1390,Z6476,Z1390,Z1390⟩,⟨(R u109 Z2320 109),(R Z7734 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3333⟩,⟨⟨(R u76 Z605 76),Z5614,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1556 29),Z6662,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2554 113),Z3632⟩,⟨⟨(R u20 Z1002 20),Z5980,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1833,Z7029,Z1833,Z1833⟩,(R u63 Z2805 63),Z3852⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4603 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1267 29),(R Z6266 u108 108),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2182,(R Z7570 u104 104),Z2182,Z2182⟩,Z3066⟩,⟨⟨(R u72 Z382 72),(R Z5443 u96 96),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u20 Z1415 20),Z6528,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u45 Z2337 45),Z3417⟩,⟨⟨(R Z748 u16 16),(R Z5710 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6799 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2591 49),Z3671⟩,⟨⟨(R u93 Z1070 93),Z6012,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1869 u104 104) u108 108),Z7202,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R u120 (R Z2892 u104 104) 120) u128 128),Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5096 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1327,Z6394,Z1327,Z1327⟩,⟨Z2215,Z7621,Z2215,Z2215⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z479,(R Z5500 u112 112),Z479,Z479⟩,⟨(R u93 Z1485 93),Z6564,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2446,Z3467⟩,⟨⟨Z927,(R Z5741 u96 96),Z927,Z927⟩,⟨Z1759,Z6823,Z1759,Z1759⟩,Z2662,Z3732⟩,⟨⟨Z1128,Z6064,Z1128,Z1128⟩,⟨Z1943,Z7489,Z1943,Z1943⟩,Z2967,(R Z4218 u79 79)⟩⟩,⟨⟨⟨Z141,(R (R Z5152 u78 78) u112 112),Z141,Z141⟩,⟨Z1358,Z6434,Z1358,Z1358⟩,⟨Z2254,(R Z7661 u104 104),Z2254,Z2254⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z536 u12 12),Z5552,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),(R Z6610 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2515 113),Z3566⟩,⟨⟨(R Z984 u84 84),(R Z5802 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1815,(R Z6857 u104 104),Z1815,Z1815⟩,(R Z2755 u56 56),Z3795⟩,⟨⟨Z1155,Z6120,Z1155,Z1155⟩,⟨(R u103 Z2021 103),Z7508,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2993,(R Z4450 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4546 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1202 20),(R Z6208 u108 108),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2128 109),(R Z7540 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3052⟩,⟨⟨(R Z298 u78 78),(R (R Z5280 u79 79) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1395,Z6486,Z1395,Z1395⟩,⟨(R u109 Z2324 109),(R Z7748 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3353⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5645 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6676,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2558 113),Z3639⟩,⟨⟨(R u20 Z1006 20),Z5988,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1837,Z7083,Z1837,Z1837⟩,(R u120 (R u103 Z2819 103) 120),Z3857⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),Z6282,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),(R Z7580 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5457 u96 96),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u20 Z1424 20),(R Z6538 u104 104),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2361 109),Z3430⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5715 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z6807,Z1723,Z1723⟩,(R u113 Z2605 113),Z3691⟩,⟨⟨(R u93 Z1083 93),Z6020,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R Z7207 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2921 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5116 u78 78) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1332,Z6408,Z1332,Z1332⟩,⟨(R Z2237 u108 108),(R Z7635 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u64 Z3172 64)⟩,⟨⟨Z495,(R Z5521 u96 96),Z495,Z495⟩,⟨(R u93 Z1489 93),(R Z6576 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2492 49),Z3510⟩,⟨⟨(R Z932 u84 84),Z5754,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1763,Z6829,Z1763,Z1763⟩,(R Z2678 u84 84),Z3741⟩,⟨⟨Z1138,(R Z6074 u108 108),Z1138,Z1138⟩,⟨Z1956,(R Z7493 u104 104),Z1956,Z1956⟩,Z2976,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R (R Z5178 u78 78) u112 112),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1363,Z6450,Z1363,Z1363⟩,⟨(R Z2266 u12 12),(R Z7689 u104 104),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u76 Z547 76),(R Z5578 u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1505 29),(R Z6624 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2524 49),Z3575⟩,⟨⟨(R u20 Z990 20),(R Z5845 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1821,Z6887,Z1821,Z1821⟩,(R u120 Z2764 120),Z3813⟩,⟨⟨Z1169,Z6132,Z1169,Z1169⟩,⟨(R (R u103 Z2026 103) u104 104),Z7513,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2999,(R Z4514 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4554,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u72 Z1230 72),Z6222,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2151,(R Z7544 u104 104),Z2151,Z2151⟩,(R u64 Z3057 64)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5420 u96 96),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1406,(R Z6504 u104 104),Z1406,Z1406⟩,⟨Z2329,Z7789,Z2329,Z2329⟩,Z3372⟩,⟨⟨(R Z692 u16 16),(R Z5661 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1590 93),Z6704,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2577 49),Z3645⟩,⟨⟨(R u20 Z1011 20),Z5996,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1847,(R Z7087 u104 104),Z1847,Z1847⟩,(R u120 Z2867 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1309,Z6356,Z1309,Z1309⟩,⟨Z2193,Z7584,Z2193,Z2193⟩,Z3087⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z5462 u96 96),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R Z1436 u12 12),Z6546,(R Z1436 u12 12),(R Z1436 u12 12)⟩,(R u63 (R u45 Z2385 45) 63),Z3455⟩,⟨⟨Z883,(R Z5722 u96 96),Z883,Z883⟩,⟨Z1736,Z6812,Z1736,Z1736⟩,(R u113 Z2615 113),Z3710⟩,⟨⟨Z1108,Z6036,Z1108,Z1108⟩,⟨Z1924,Z7307,Z1924,Z1924⟩,Z2942,(R Z4165 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5138 u78 78) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1347,(R Z6418 u104 104),Z1347,Z1347⟩,⟨Z2241,Z7640,Z2241,Z2241⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z510 u78 78),(R Z5535 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),Z6584,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2506 113),Z3528⟩,⟨⟨(R u20 Z941 20),Z5768,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1788 u39 39),Z6834,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2719 113),Z3761⟩,⟨⟨Z1143,Z6082,Z1143,Z1143⟩,⟨(R Z1971 u104 104),Z7499,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2984,Z4345⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5217 u79 79) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1369,Z6458,Z1369,Z1369⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7697 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5598 u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1509 29),(R Z6636 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2528 49),Z3593⟩,⟨⟨(R u20 Z994 20),Z5954,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1825,Z6948,Z1825,Z1825⟩,(R u120 Z2774 120),Z3823⟩,⟨⟨Z1179,Z6148,Z1179,Z1179⟩,⟨Z2041,Z7517,Z2041,Z2041⟩,(R u63 Z3018 63),(R Z4526 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4533 u96 96) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1193,Z6170,Z1193,Z1193⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7524 u108 108),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,Z3034⟩,⟨⟨Z267,(R (R Z5258 u79 79) u96 96),Z267,Z267⟩,⟨Z1383,Z6470,Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z7718,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3325⟩,⟨⟨(R u76 Z599 76),(R Z5605 u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1553,Z6656,Z1553,Z1553⟩,(R u113 Z2551 113),Z3614⟩,⟨⟨(R u20 Z999 20),Z5966,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1830,Z6959,Z1830,Z1830⟩,Z2785,Z3847⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1255 29),Z6254,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z7567,Z2159,Z2159⟩,(R u64 Z3063 64)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5437,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1411,Z6516,Z1411,Z1411⟩,⟨(R u45 Z2334 45),Z7835,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3386⟩,⟨⟨(R Z745 u16 16),(R Z5699 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6794,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2588 49),Z3661⟩,⟨⟨(R u29 Z1050 29),Z6006,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7145 u104 104) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u120 (R Z2889 u104 104) 120),Z3879⟩⟩,⟨⟨⟨Z88,(R (R (R Z5062 u78 78) u79 79) u96 96),Z88,Z88⟩,⟨Z1317,Z6378,Z1317,Z1317⟩,⟨Z2210,(R (R Z7605 u104 104) u108 108),Z2210,Z2210⟩,(R Z3102 u108 108)⟩,⟨⟨Z466,Z5488,Z466,Z466⟩,⟨(R u29 Z1477 29),Z6558,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3463⟩,⟨⟨Z900,(R Z5736 u96 96),Z900,Z900⟩,⟨Z1753,Z6820,Z1753,Z1753⟩,(R Z2649 u56 56),Z3725⟩,⟨⟨Z1119,Z6056,Z1119,Z1119⟩,⟨Z1936,(R Z7313 u108 108),Z1936,Z1936⟩,Z2962,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5145 u78 78) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,Z6428,Z1355,Z1355⟩,⟨Z2248,(R Z7652 u104 104),Z2248,Z2248⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z530,Z5542,Z530,Z530⟩,⟨(R u93 Z1498 93),(R (R Z6604 u104 104) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2511 113),Z3539⟩,⟨⟨Z980,(R Z5781 u112 112),Z980,Z980⟩,⟨(R u103 Z1798 103),(R Z6848 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2743,Z3773⟩,⟨⟨Z1148,Z6096,Z1148,Z1148⟩,⟨(R Z1976 u104 104),(R Z7505 u108 108),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2989,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4542 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1198,Z6194,Z1198,Z1198⟩,⟨(R u109 Z2116 109),Z7533,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u72 Z285 72),(R (R Z5265 u79 79) u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1391,Z6478,Z1391,Z1391⟩,⟨(R u109 Z2321 109),Z7735,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3337⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5620 u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6664,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2555 113),Z3633⟩,⟨⟨(R u20 Z1003 20),Z5982,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1834,Z7039,Z1834,Z1834⟩,(R (R Z2810 u39 39) u56 56),Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4604 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),Z6270,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),(R Z7571 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3067⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5449 u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1417,Z6534,Z1417,Z1417⟩,(R u45 Z2338 45),Z3422⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5711 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6800,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2602 113),Z3675⟩,⟨⟨(R u93 Z1076 93),Z6014,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7203,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2893,Z3883⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5097 u78 78) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1328,Z6402,Z1328,Z1328⟩,⟨Z2229,Z7625,Z2229,Z2229⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z483 u12 12),(R Z5501 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),(R Z6570 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u64 Z2452 64),Z3500⟩,⟨⟨Z928,(R (R Z5744 u96 96) u112 112),Z928,Z928⟩,⟨Z1760,Z6824,Z1760,Z1760⟩,(R u120 Z2665 120),Z3733⟩,⟨⟨Z1132,Z6068,Z1132,Z1132⟩,⟨Z1947,Z7490,Z1947,Z1947⟩,Z2970,(R Z4229 u79 79)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5158 u78 78),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1359,Z6436,Z1359,Z1359⟩,⟨Z2256,(R Z7667 u108 108),Z2256,Z2256⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u76 Z541 76),(R Z5554 u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),(R Z6612 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2521 113),Z3569⟩,⟨⟨(R Z985 u84 84),(R Z5808 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1818,(R Z6863 u108 108),Z1818,Z1818⟩,(R Z2757 u56 56),Z3797⟩,⟨⟨Z1158,Z6122,Z1158,Z1158⟩,⟨(R u103 Z2022 103),Z7509,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2994,(R Z4451 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4547 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1203,Z6210,Z1203,Z1203⟩,⟨Z2136,(R Z7541 u104 104),Z2136,Z2136⟩,(R u64 Z3053 64)⟩,⟨⟨Z300,(R Z5292 u79 79),Z300,Z300⟩,⟨Z1396,Z6488,Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z7761,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3355⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5653 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z6680,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2574,Z3641⟩,⟨⟨(R u20 Z1007 20),Z5990,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1838,Z7084,Z1838,Z1838⟩,(R u120 Z2820 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4655 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),Z6286,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R Z7581 u108 108),Z2187,Z2187⟩,(R u64 Z3071 64)⟩,⟨⟨(R u72 Z391 72),(R Z5458 u96 96),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1426,(R Z6540 u104 104),Z1426,Z1426⟩,(R u109 Z2363 109),Z3451⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5718 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,Z6808,Z1733,Z1733⟩,(R u113 Z2612 113),Z3696⟩,⟨⟨Z1091,Z6022,Z1091,Z1091⟩,⟨(R u109 Z1906 109),(R Z7208 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2927 113),(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5122 u78 78) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1333,Z6410,Z1333,Z1333⟩,⟨(R Z2238 u108 108),(R Z7636 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u76 Z499 76),(R Z5527 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1490 93),Z6578,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2496 49),Z3512⟩,⟨⟨(R Z933 u84 84),Z5755,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,Z6830,Z1765,Z1765⟩,(R u49 Z2682 49),Z3756⟩,⟨⟨Z1139,(R Z6076 u108 108),Z1139,Z1139⟩,⟨Z1967,(R Z7494 u108 108),Z1967,Z1967⟩,Z2978,(R Z4327 u96 96)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5184 u78 78) u112 112),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1364,Z6452,Z1364,Z1364⟩,⟨(R Z2267 u12 12),(R Z7690 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u76 Z548 76),(R Z5579 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1506 29),(R Z6630 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2525 49),Z3585⟩,⟨⟨(R u20 Z991 20),(R Z5855 u112 112),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1822,Z6918,Z1822,Z1822⟩,(R u120 Z2771 120),Z3816⟩,⟨⟨Z1170,(R Z6140 u104 104),Z1170,Z1170⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7514 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u63 Z3005 63),(R Z4516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4556,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 Z1231 120),Z6224,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2152,(R Z7546 u108 108),Z2152,Z2152⟩,(R u64 Z3058 64)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5422,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1407,(R Z6508 u108 108),Z1407,Z1407⟩,⟨(R u45 Z2330 45),(R (R Z7797 u104 104) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩,⟨⟨(R Z694 u16 16),Z5666,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6717,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u49 Z2578 49),Z3647⟩,⟨⟨(R u20 Z1013 20),(R Z5998 u104 104),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1848,(R Z7088 u108 108),Z1848,Z1848⟩,(R u120 Z2870 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4698 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1310,Z6358,Z1310,Z1310⟩,⟨Z2197,Z7586,Z2197,Z2197⟩,Z3093⟩,⟨⟨Z406,Z5464,Z406,Z406⟩,⟨(R u76 Z1442 76),Z6548,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u45 Z2386 45),Z3456⟩,⟨⟨(R u20 Z894 20),(R Z5723 u96 96),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1737,Z6813,Z1737,Z1737⟩,(R u113 Z2616 113),Z3715⟩,⟨⟨Z1111,Z6046,Z1111,Z1111⟩,⟨Z1925,Z7308,Z1925,Z1925⟩,Z2946,(R (R Z4169 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5139 u78 78) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1348,(R Z6420 u104 104),Z1348,Z1348⟩,⟨Z2243,Z7643,Z2243,Z2243⟩,(R Z3208 u128 128)⟩,⟨⟨Z512,(R Z5536 u96 96),Z512,Z512⟩,⟨(R u93 Z1494 93),Z6588,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2507 113),Z3531⟩,⟨⟨(R u20 Z942 20),Z5771,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1789,Z6839,Z1789,Z1789⟩,(R u113 Z2720 113),Z3763⟩,⟨⟨Z1144,Z6084,Z1144,Z1144⟩,⟨(R Z1972 u104 104),Z7501,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2985,(R Z4350 u112 112)⟩⟩,⟨⟨⟨Z244,(R (R Z5224 u79 79) u96 96),Z244,Z244⟩,⟨Z1370,Z6460,Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R Z7698 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3320⟩,⟨⟨(R u76 Z593 76),(R Z5599 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1510 29),(R Z6642 u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2530 49),Z3594⟩,⟨⟨(R u20 Z995 20),Z5956,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1826,Z6950,Z1826,Z1826⟩,(R u120 Z2775 120),Z3824⟩,⟨⟨Z1180,Z6150,Z1180,Z1180⟩,⟨(R (R Z2051 u39 39) u56 56),Z7518,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,Z3023,(R Z4527 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21995 ok21995)
