import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s30213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827138327379996) (lf 57349) (lf 57349)) (node (lf 1369119578441187344) (lf 1143993478645547024) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 48934106603593) (lf 9298113870836938735660) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753999134952) (lf 1107975678689460260) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7453250302387237781643) (lf 94562496806956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228243487) (lf 9297942725255005323292) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 1144026463994478644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 1130533262801600592) (lf 3277079) (lf 3277079))) (node (node (lf 115460667555987) (lf 123158389325888) (lf 115460667555987) (lf 115460667555987)) (node (lf 48933703852041) (lf 8264925058224903012382) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 9371954912317672259668) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 1044942872669356040) (lf 3457353) (lf 3457353))) (node (node (lf 126455515504802) (lf 6346391609265000529936) (lf 126455515504802) (lf 126455515504802)) (node (lf 53331750395921) (lf 109955995140136) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 85221680775182) (lf 17114718439) (lf 17114718439)) (node (lf 3441021) (lf 9003056034351061729318) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597575) (lf 1144000075715338268) (lf 1597575) (lf 1597575)) (node (lf 65424633159703) (lf 8265105194513416765456) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 918829986595913774) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 1071947981182058534) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 112709673787525) (lf 95668450803758) (lf 112709673787525) (lf 112709673787525)) (node (lf 46734412161093) (lf 918820090991345692) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 1135019264605519926) (lf 843843) (lf 843843)) (node (lf 3260709) (lf 138005219033176) (lf 3260709) (lf 3260709))) (node (node (lf 253979) (lf 1135017070347386952) (lf 253979) (lf 253979)) (node (lf 5167996939) (lf 1134993975837900830) (lf 5167996939) (lf 5167996939)) (node (lf 1908937) (lf 107762541953032) (lf 1908937) (lf 1908937)) (node (lf 3277145) (lf 1153029266142167052) (lf 3277145) (lf 3277145))) (node (node (lf 3020251147) (lf 900799095143464976) (lf 3020251147) (lf 3020251147)) (node (lf 14027432137) (lf 1008922871206674472) (lf 14027432137) (lf 14027432137)) (node (lf 140753462165712) (lf 1130534357884059662) (lf 140753462165712) (lf 140753462165712)) (node (lf 89619861667856) (lf 936857580050448454) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 4630683653) (lf 918821190502998046) (lf 4630683653) (lf 4630683653)) (node (lf 1564851) (lf 9297870667660967264284) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 9298059828740921819182) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 1130531062973005892) (lf 2105597) (lf 2105597))) (node (node (lf 25840603766799) (lf 10939269172) (lf 25840603766799) (lf 25840603766799)) (node (lf 8412670170696942895236) (lf 9371900838335818137628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1135019264605519936) (lf 7047258149) (lf 7047258149)) (node (lf 3195187) (lf 1130537662727225452) (lf 3195187) (lf 3195187))) (node (node (lf 1302685) (lf 1144026468625399884) (lf 1302685) (lf 1302685)) (node (lf 100344827885064449117683724) (lf 9298077834343338311710) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726093) (lf 138005084798984) (lf 15906726093) (lf 15906726093)) (node (lf 3260771) (lf 140747018534926) (lf 3260771) (lf 3260771))) (node (node (lf 846771849111306380) (lf 9371720687753653223440) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610181) (lf 9371729710346070769708) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549875) (lf 130852286480404) (lf 16980549875) (lf 16980549875)) (lf 918841536031588368))) (node (node (node (lf 11208351879) (lf 10939269160) (lf 11208351879) (lf 11208351879)) (node (lf 4094074909) (lf 774704902110019612) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 4295409716) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 1130531063107223622) (lf 3547567) (lf 3547567))) (node (node (lf 9346855575561) (lf 123151745310774) (lf 9346855575561) (lf 9346855575561)) (node (lf 48933166964805) (lf 774706000950558750) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 8265096218100487585864) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 1044912086343319560) (lf 3440961) (lf 3440961))) (node (node (lf 29140078370853) (lf 1144052854756982908) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040730823) (lf 1135001672419213352) (lf 16040730823) (lf 16040730823)) (node (lf 1957999) (lf 891797947766325260) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 7674737337554715590692) (lf 3309935) (lf 3309935))) (node (node (lf 855780147877691534) (lf 1008885487811067920) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254343) (lf 954857684640202796) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783987) (lf 17181925398) (lf 17114783987) (lf 17114783987)) (lf 711654507528044572)))) (node (node (node (node (lf 548871) (lf 954848888547205148) (lf 548871) (lf 548871)) (node (lf 3557187603) (lf 8265042144118633463824) (lf 3557187603) (lf 3557187603)) (node (lf 778333) (lf 9298167914032467279916) (lf 778333) (lf 778333)) (node (lf 2089211) (lf 882796796832153638) (lf 2089211) (lf 2089211))) (node (node (lf 42333143932939) (lf 918828892922937388) (lf 42333143932939) (lf 42333143932939)) (node (lf 17114325167) (lf 918820090991247388) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457315920) (lf 109955995140150) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 1130538760359821392) (lf 3440925) (lf 3440925))) (node (node (lf 46731190509573) (lf 139648916504640) (lf 46731190509573) (lf 46731190509573)) (node (lf 114912455614661) (lf 86865713987614) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 129752774959212) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 1044943972181000200) (lf 3391821) (lf 3391821))) (node (node (lf 2751782949) (lf 711647910256951312) (lf 2751782949) (lf 2751782949)) (node (lf 12396644407632368042000) (lf 123151745286184) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040960209) (lf 1130494775464869902) (lf 16040960209) (lf 16040960209)) (node (lf 3359103) (lf 7674737355146901635140) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 774706001822973982) (lf 1335443) (lf 1335443)) (node (lf 93696104730988573316399126) (lf 9371954874934276915216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056395) (lf 1144009971319881774) (lf 2056395) (lf 2056395)) (node (lf 14093884496544365527102) (lf 1130538757541249062) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 95118293049477) (lf 900827139535339566) (lf 95118293049477) (lf 95118293049477)) (node (lf 97926681115941660810297348) (lf 1134992876326354972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1135030259721961526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 1062977065811017832) (lf 3211559) (lf 3211559))) (node (node (lf 1269899) (lf 954875276826345539) (lf 1269899) (lf 1269899)) (node (lf 13758980235) (lf 954849988058808350) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 114359611817992) (lf 15906726091) (lf 15906726091)) (node (lf 3490139) (lf 1153035863212032012) (lf 3490139) (lf 3490139))) (node (node (lf 11611234443) (lf 1134986279256391696) (lf 11611234443) (lf 11611234443)) (node (lf 14027399313) (lf 1144031961552699432) (lf 14027399313) (lf 14027399313)) (node (lf 16443662547) (lf 90170355646484) (lf 16443662547) (lf 16443662547)) (node (lf 89619861766160) (lf 140750776631366) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 13221798021) (lf 1134996726899245086) (lf 13221798021) (lf 13221798021)) (node (lf 1466539) (lf 85765396955164) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 8265060175009817395246) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 1130534361507938372) (lf 3162371) (lf 3162371))) (node (node (lf 9731956875) (lf 116559171977268) (lf 9731956875) (lf 9731956875)) (node (lf 12027736542807803314182) (lf 9372080982320913285148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1135023662652096576) (lf 7852564549) (lf 7852564549)) (node (lf 3522869) (lf 1130537662861443182) (lf 3522869) (lf 3522869))) (node (node (lf 1286289) (lf 1008922877850550356) (lf 1286289) (lf 1286289)) (node (lf 112713566560397) (lf 9298122870339612098590) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 17181925384) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211625) (lf 17180590100) (lf 3211625) (lf 3211625))) (node (node (lf 1062952877763625100) (lf 7379481334988652527632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632900) (lf 918828887084269612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549845) (lf 91269867290646) (lf 16980549845) (lf 16980549845)) (lf 963859940119330832))) (node (node (node (lf 40134926016521) (lf 116561319460904) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107741) (lf 7895981168451274506268) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 109955995140148) (lf 15101321431) (lf 15101321431)) (node (lf 3227913) (lf 1130534361642156102) (lf 3227913) (lf 3227913))) (node (node (lf 44531361898505) (lf 109955995164736) (lf 44531361898505) (lf 44531361898505)) (node (lf 57729796874311) (lf 7822194193255813709854) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 9298167929425630068808) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 78071231266824) (lf 3178821) (lf 3178821))) (node (node (lf 88255274414891845003001860) (lf 6346382602065745772560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14966907023) (lf 918829986595848232) (lf 14966907023) (lf 14966907023)) (node (lf 1648386740300103726) (lf 85221547114508) (lf 1648386740300103726) (lf 1648386740300103726)) (node (lf 3277173) (lf 1153035864822644772) (lf 3277173) (lf 3277173))) (node (node (lf 1071961176664227982) (lf 900799095143579664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 1144008871808335916) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 1130511269615927332) (lf 16577781975) (lf 16577781975)) (lf 774704902311346204)))) (node (node (node (node (lf 1106053) (lf 963877533110681628) (lf 1106053) (lf 1106053)) (node (lf 133052920774802) (lf 7896125277042280857616) (lf 133052920774802) (lf 133052920774802)) (node (lf 1827037) (lf 900815587817979950) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 936839992360697894) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 42334217805837) (lf 963864884029186092) (lf 42334217805837) (lf 42334217805837)) (node (lf 581699) (lf 1144000075715215388) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 123151745286198) (lf 15101305041) (lf 15101305041)) (node (lf 3359007) (lf 127553751547992) (lf 3359007) (lf 3359007))) (node (node (lf 30238650327059) (lf 918844280247222339) (lf 30238650327059) (lf 30238650327059)) (node (lf 1044949476249747652) (lf 963857187447668766) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282128667113555558440) (lf 137998238859272) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211601) (lf 140751447654408) (lf 3211601) (lf 3211601))) (node (node (lf 7046766631) (lf 7895918111459421437968) (lf 7046766631) (lf 7046766631)) (node (lf 14027432081) (lf 954873077803057192) (lf 14027432081) (lf 14027432081)) (node (lf 17248919785) (lf 936833944174329870) (lf 17248919785) (lf 17248919785)) (node (lf 3506559) (lf 936856480538820676) (lf 3506559) (lf 3506559)))) (node (node (node (lf 872488965) (lf 86865915314206) (lf 872488965) (lf 872488965)) (node (lf 1007679) (lf 6420178592157042720796) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 963865983540789294) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099733975230) (lf 891820488761327684) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6346382602072256233604) (lf 1008901980485607470) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 117111478853765) (lf 8265042150715703230492) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 954873077803057216) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 1099005862830047336) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663780156267462668) (lf 1008918477656555596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535388921869) (lf 1144001175226941470) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792478797) (lf 16845045768) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408225) (lf 78071231315982) (lf 3408225) (lf 3408225))) (node (node (lf 3020251149) (lf 774698304369164304) (lf 3020251149) (lf 3020251149)) (node (lf 14430150867) (lf 783720896652492844) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 138001863180308) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 79169333936144) (lf 1107999865461997648) (lf 79169333936144) (lf 79169333936144)))) (node (node (node (lf 2617319431) (lf 1144001175226966046) (lf 2617319431) (lf 2617319431)) (node (lf 2056347) (lf 918820090991149084) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 9298113871936450363438) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 140750642700356) (lf 3227907) (lf 3227907))) (node (node (lf 11745239183) (lf 123151745310772) (lf 11745239183) (lf 11745239183)) (node (lf 13490512007) (lf 900806791724859422) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1144031961552699456) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 140753863925876) (lf 3359035) (lf 3359035))) (node (node (lf 303139) (lf 1008923970718318659) (lf 303139) (lf 303139)) (node (lf 130305886822541) (lf 9372080983420424912926) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 137998104690700) (lf 16980484301) (lf 16980484301)) (node (lf 3178861) (lf 140748494503958) (lf 3178861) (lf 3178861))) (node (node (lf 7449468971) (lf 8264925050528321617936) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364932) (lf 94562295398444) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 114359611818006) (lf 2023543) (lf 2023543)) (lf 1008913528579162128))) (node (node (node (lf 9740205152082650513412) (lf 138549404860456) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564735) (lf 783712100559470620) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 123151745286196) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 140750776918086) (lf 3195149) (lf 3195149))) (node (node (lf 5435957261) (lf 112155286855744) (lf 5435957261) (lf 5435957261)) (node (lf 57729259986953) (lf 9371720695450234617886) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 9298113888429124780108) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 140748494503944) (lf 3293509) (lf 3293509))) (node (node (lf 1026915284114751620) (lf 7379400270195359711248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 999913480043151502) (lf 1144009971319816232) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040943791) (lf 1062934733606715404) (lf 16040943791) (lf 16040943791)) (node (lf 3252619) (lf 1153049058962374692) (lf 3252619) (lf 3252619))) (node (node (lf 3154485265) (lf 1134986279256506384) (lf 3154485265) (lf 3154485265)) (node (lf 135804116164807) (lf 9298059827641410191404) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896681) (lf 137999715860516) (lf 16577896681) (lf 16577896681)) (lf 89620667072540)))) (node (node (node (node (lf 1597573) (lf 1134996726765027356) (lf 1597573) (lf 1597573)) (node (lf 11363464594523139899412) (lf 7896161305839299887120) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1810587) (lf 1008901980485484590) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 1044926383417786406) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 95118293049483) (lf 1144008874291871788) (lf 95118293049483) (lf 95118293049483)) (node (lf 1630403) (lf 1008892084880850972) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1008916274136809526) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 130852286480472) (lf 3522847) (lf 3522847))) (node (node (lf 47832447049751) (lf 963880282359513160) (lf 47832447049751) (lf 47832447049751)) (node (lf 127557309112518) (lf 86865714003998) (lf 127557309112518) (lf 127557309112518)) (node (lf 1908967) (lf 90170355646472) (lf 1908967) (lf 1908967)) (node (lf 3473749) (lf 140753058463752) (lf 3473749) (lf 3473749))) (node (node (lf 57727112224777) (lf 774698303698042896) (lf 57727112224777) (lf 57727112224777)) (node (lf 1843409) (lf 1144024264971190312) (lf 1843409) (lf 1843409)) (node (lf 1153052362330144976) (lf 1130531059349127182) (lf 1153052362330144976) (lf 1153052362330144976)) (node (lf 878287698908119056) (lf 1062957271447437380) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 1409392645) (lf 107212987432990) (lf 1409392645) (lf 1409392645)) (node (lf 1548467) (lf 7526983236581629083676) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 7527172397661583638574) (lf 6241820749) (lf 6241820749)) (node (lf 17249067261) (lf 107762542116932) (lf 17249067261) (lf 17249067261))) (node (node (lf 7527046286980775231620) (lf 1144009973803499566) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 125907840311429) (lf 8265060165114212745244) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1144024264971190336) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 140754334580840) (lf 3178801) (lf 3178801))) (node (node (lf 10551816850382935736334) (lf 1135019264605519939) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 59928820162573) (lf 9371846796239801221150) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 138004547862536) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539297) (lf 882783598196326414) (lf 3539297) (lf 3539297))) (node (node (lf 7315234829) (lf 7822194185559232315408) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 7527055302971760164908) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 127553751547924) (lf 68727329169461) (lf 68727329169461)) (node (lf 900799095143686160) (lf 1108015258624950360) (lf 900799095143686160) (lf 900799095143686160)))) (node (node (node (lf 4764852231) (lf 95662008287272) (lf 4764852231) (lf 4764852231)) (node (lf 4362575917) (lf 1134992876326158364) (lf 4362575917) (lf 4362575917)) (node (lf 9298167940976408625308) (lf 9371909855430677545006) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3350935) (lf 108862053744710) (lf 3350935) (lf 3350935))) (node (node (lf 11745222791) (lf 10939269174) (lf 11745222791) (lf 11745222791)) (node (lf 14430036103) (lf 1134993975837786142) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 7822338331533634011208) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 639588113840177160) (lf 3522875) (lf 3522875))) (node (node (lf 1351843) (lf 1144031966183538774) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132620) (lf 900814488306286632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 747682759690207244) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162479) (lf 747687704002871332) (lf 3162479) (lf 3162479))) (node (node (lf 61026049810471) (lf 79169132593168) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098999269653364932) (lf 1135001672419295276) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 129752774836246) (lf 69826975031351) (lf 69826975031351)) (lf 1144003925214478352))) (node (node (node (lf 2885804043) (lf 783720904101576748) (lf 2885804043) (lf 2885804043)) (node (lf 8523358271) (lf 7527055294175667142684) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 1008916274136809524) (lf 1826975) (lf 1826975)) (node (lf 3326223) (lf 138002668650576) (lf 3326223) (lf 3326223))) (node (node (lf 14026940559) (lf 117658683621440) (lf 14026940559) (lf 14026940559)) (node (lf 57730333745221) (lf 7379481342685233922078) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 9298167931624653324364) (lf 16040927463) (lf 16040927463)) (node (lf 3227975) (lf 140748628738056) (lf 3227975) (lf 3227975))) (node (node (lf 30239724216359) (lf 8264843985735028801552) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770662473870) (lf 4295409704) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2089199) (lf 1098963530625744908) (lf 2089199) (lf 2089199)) (node (lf 3219847) (lf 936839987864404006) (lf 3219847) (lf 3219847))) (node (node (lf 4362444841) (lf 954842291477413904) (lf 4362444841) (lf 4362444841)) (node (lf 135254360342726) (lf 8265060173910305767468) (lf 135254360342726) (lf 135254360342726)) (node (lf 2023657) (lf 1130533259848810532) (lf 2023657) (lf 2023657)) (lf 89620667170844))))) (node (node (node (node (node (lf 90117) (lf 918820090991370268) (lf 90117) (lf 90117)) (node (lf 1369129474180055056) (lf 7527172381168909221904) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 53332287348809) (lf 8265105209906579554348) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024123) (lf 140748495478820) (lf 1024123) (lf 1024123))) (node (node (lf 1155085) (lf 107213926957100) (lf 1155085) (lf 1155085)) (node (lf 8523341871) (lf 9371729701549977747484) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 1135030259721961524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 1071971070926241872) (lf 3326231) (lf 3326231))) (node (node (lf 29139004465171) (lf 138549404860480) (lf 29139004465171) (lf 29139004465171)) (node (lf 57729796874249) (lf 9297942726354516951070) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 9372081013107238862932) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 140750642249736) (lf 3244363) (lf 3244363))) (node (node (lf 1035923583015338118) (lf 6420178585559972954128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750363153) (lf 112155286831144) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718383) (lf 137998238908430) (lf 17114718383) (lf 17114718383)) (node (lf 3473789) (lf 1153049059096592422) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1204363) (lf 1144021518205829148) (lf 1204363) (lf 1204363)) (node (lf 11437260579116744491030) (lf 9298122862643030704144) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728715) (lf 954858784151748654) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 1130534359494672422) (lf 2089087) (lf 2089087))) (node (node (lf 95118293082253) (lf 95668450885678) (lf 95118293082253) (lf 95118293082253)) (node (lf 97926681115943860034904130) (lf 954848888547180572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942187) (lf 1144026463994478646) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 17181139032) (lf 3309861) (lf 3309861))) (node (node (lf 1286299) (lf 1144024264971190339) (lf 1286299) (lf 1286299)) (node (lf 12175328511995280900106) (lf 1144001175226859550) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 138001863180296) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 8560181039900245147660) (lf 3359067) (lf 3359067))) (node (node (lf 7181017131) (lf 954842291477217296) (lf 7181017131) (lf 7181017131)) (node (lf 114912724066449) (lf 1144030862041055272) (lf 114912724066449) (lf 114912724066449)) (node (lf 140753327947984) (lf 1130537656418992142) (lf 140753327947984) (lf 140753327947984)) (node (lf 774708755769425936) (lf 8560226107782356140102) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 4630814725) (lf 954849988058832926) (lf 4630814725) (lf 4630814725)) (node (lf 1564843) (lf 9371657643955939688476) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 9371846805035894243374) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 1062957274601717828) (lf 17249050849) (lf 17249050849))) (node (node (lf 25840603750411) (lf 4496818228) (lf 25840603750411) (lf 25840603750411)) (node (lf 8412670172895966150788) (lf 8265105201110486532124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 1144026463994478656) (lf 7852630117) (lf 7852630117)) (node (lf 3277107) (lf 1108015261108060268) (lf 3277107) (lf 3277107))) (node (node (lf 10671595665) (lf 963886874261880899) (lf 10671595665) (lf 10671595665)) (node (lf 100344827939109294114947084) (lf 8265096195010743402526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726061) (lf 135250333057032) (lf 15906726061) (lf 15906726061)) (node (lf 3309923) (lf 9076861011850404134926) (lf 3309923) (lf 3309923))) (node (node (lf 1062952877763674276) (lf 783705503489703952) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 94561624293420) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662549) (lf 138004682096660) (lf 16443662549) (lf 16443662549)) (lf 954852740864573456))) (node (node (node (lf 13355835527) (lf 109964249595944) (lf 13355835527) (lf 13355835527)) (node (lf 8389107765) (lf 7379472334386467536924) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 123151745204276) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 1062958374113345606) (lf 3383707) (lf 3383707))) (node (node (lf 1140973581) (lf 123158389325878) (lf 1140973581) (lf 1140973581)) (node (lf 57729259987013) (lf 774706001621647390) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 9298113886230101524552) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 140746883694600) (lf 3506497) (lf 3506497))) (node (node (lf 29140078338053) (lf 1144052852273938499) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027382927) (lf 95661001654312) (lf 14027382927) (lf 14027382927)) (node (lf 69826438324271) (lf 1130512367516958732) (lf 69826438324271) (lf 69826438324271)) (node (lf 3342703) (lf 936838888352776228) (lf 3342703) (lf 3342703))) (node (node (lf 1071961176664260774) (lf 1134986279256490000) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106488855) (lf 963864884029161516) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 747687708499165220) (lf 16577880279) (lf 16577880279)) (lf 878288799225069596)))) (node (node (node (node (lf 155659) (lf 954870333855924252) (lf 155659) (lf 155659)) (node (lf 7717953587) (lf 9298059812248247402512) (lf 7717953587) (lf 7717953587)) (node (lf 761931) (lf 9371954890327439704108) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 1130511269750145062) (lf 2056435) (lf 2056435))) (node (node (lf 24740957921293) (lf 918841537910636588) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325151) (lf 954848888547082268) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401323098192) (lf 112155286831158) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473693) (lf 140751447654427) (lf 3473693) (lf 3473693))) (node (node (lf 46732801187861) (lf 139646432993344) (lf 46732801187861) (lf 46732801187861)) (node (lf 128106595147973) (lf 900806791724957726) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 85221546491912) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 140750776483848) (lf 3457357) (lf 3457357))) (node (node (lf 22542605918217) (lf 7379409277394614468624) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432137) (lf 138546787123240) (lf 14027432137) (lf 14027432137)) (node (lf 17248936169) (lf 882790748645785614) (lf 17248936169) (lf 17248936169)) (node (lf 3383707) (lf 891820484265033796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 878296495940796446) (lf 1597587) (lf 1597587)) (node (lf 499739) (lf 9372080975723843518480) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 900815587818078254) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 140748629696550) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 112710479093893) (lf 918829992434565166) (lf 112710479093893) (lf 112710479093893)) (node (lf 117111747322053) (lf 1144000075715313692) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1144037459110920246) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 1130533264412213352) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 954875284275494988) (lf 1286173) (lf 1286173)) (node (lf 1925323) (lf 963857187447767070) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 138002668584968) (lf 16040943819) (lf 16040943819)) (node (lf 3539291) (lf 1062926485121859596) (lf 3539291) (lf 3539291))) (node (node (lf 15772000427) (lf 1143993478645350416) (lf 15772000427) (lf 15772000427)) (node (lf 15101206673) (lf 1135030259721961512) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 91269867290644) (lf 16443662515) (lf 16443662515)) (node (lf 79169333919760) (lf 9076861042636729712710) (lf 79169333919760) (lf 79169333919760)))) (node (node (node (lf 1105927) (lf 1134993975838007326) (lf 1105927) (lf 1105927)) (node (lf 1466523) (lf 85765531172892) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 9298077843139431333934) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 1130537660042870852) (lf 3187075) (lf 3187075))) (node (node (lf 9731956871) (lf 116553870237748) (lf 9731956871) (lf 9731956871)) (node (lf 98531217821732469624815622) (lf 774706000279437342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1144030862041055296) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 1108016360619688046) (lf 3359031) (lf 3359031))) (node (node (lf 1843357) (lf 1135023662652096579) (lf 1843357) (lf 1843357)) (node (lf 130306155323589) (lf 9371909846634584522782) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 698136016963354636) (lf 16980484325) (lf 16980484325)) (node (lf 3228009) (lf 140753058463764) (lf 3228009) (lf 3228009))) (node (node (lf 1433647) (lf 7527055287578597376016) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 1008900880973856812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 138001863180310) (lf 16443547861) (lf 16443547861)) (lf 963849490866397200))) (node (node (node (lf 9740061023700435124228) (lf 117660831105064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12684992669) (lf 8264916049926136627228) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 112155286831156) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 1130538759688732742) (lf 3293449) (lf 3293449))) (node (node (lf 5435957263) (lf 109964249595968) (lf 5435957263) (lf 5435957263)) (node (lf 44535120453641) (lf 7895981169550786134046) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 9371954905720602493000) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 1044913185854963720) (lf 3195205) (lf 3195205))) (node (node (lf 88255274414894044026257412) (lf 702640710196887568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040648847) (lf 954858784151683112) (lf 16040648847) (lf 16040648847)) (node (lf 1648386740300070958) (lf 137998105247756) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3342709) (lf 1044925280483475492) (lf 3342709) (lf 3342709))) (node (node (lf 8781505959233624260750) (lf 918813493921497104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 7527172396562072010796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421719) (lf 891802896575283236) (lf 140204310421719) (lf 140204310421719)) (lf 878296495806578716)))) (node (node (node (node (lf 1138821) (lf 1008895937198424092) (lf 1138821) (lf 1138821)) (node (lf 64324987412517) (lf 8265060158517142978576) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 918829986595897390) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 1130517866820010022) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 81000834017446539126980612) (lf 1008900880973979692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 614467) (lf 85766202376220) (lf 614467) (lf 614467)) (node (lf 17248821469) (lf 138546787123254) (lf 17248821469) (lf 17248821469)) (node (lf 3408159) (lf 138004279394392) (lf 3408159) (lf 3408159))) (node (node (lf 47830836371475) (lf 918844288233209928) (lf 47830836371475) (lf 47830836371475)) (node (lf 114362699792580) (lf 1008893184392462366) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282128667113555558440) (lf 10402037768) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244369) (lf 127550328864776) (lf 3244369) (lf 3244369))) (node (node (lf 57727112241161) (lf 8264852992934283558928) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206729) (lf 963880277192015912) (lf 15101206729) (lf 15101206729)) (node (lf 15906709713) (lf 1130517865209397262) (lf 15906709713) (lf 15906709713)) (node (lf 3539327) (lf 8560226106682844512324) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1409359877) (lf 86865915330590) (lf 1409359877) (lf 1409359877)) (node (lf 417835) (lf 711654506521411612) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1008901980485582894) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099197104318) (lf 1130512371275055172) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7526974222789667537028) (lf 1135002774548742190) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 125907571875973) (lf 9298059818845317169180) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 963880277192015936) (lf 1892547) (lf 1892547)) (node (lf 3375401) (lf 1130537662458789992) (lf 3375401) (lf 3375401))) (node (node (lf 14832345229) (lf 1008918473160097859) (lf 14832345229) (lf 14832345229)) (node (lf 59928551710733) (lf 7822320294045380313118) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478765) (lf 127553751547912) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473761) (lf 7674584203072756809742) (lf 3473761) (lf 3473761))) (node (node (lf 59926403964941) (lf 774698305040252944) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309199059) (lf 783720896786710572) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 108862053597204) (lf 2007157) (lf 2007157)) (node (lf 107212047826960) (lf 140751447720016) (lf 107212047826960) (lf 107212047826960)))) (node (node (node (lf 4764803079) (lf 1144021518340046878) (lf 4764803079) (lf 4764803079)) (node (lf 9224227824150015983770) (lf 954848888546983964) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 9371900848231422787630) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 140754334285892) (lf 3260675) (lf 3260675))) (node (node (lf 10671480971) (lf 123158389325876) (lf 10671480971) (lf 10671480971)) (node (lf 127008023060679) (lf 918821190502776862) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1135030259721961536) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 140754334679156) (lf 3391803) (lf 3391803))) (node (node (lf 319523) (lf 1135024762163740739) (lf 319523) (lf 319523)) (node (lf 8707854109071898132676) (lf 783720896249823272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484269) (lf 85221546573836) (lf 16980484269) (lf 16980484269)) (node (lf 3195245) (lf 114355115524118) (lf 3195245) (lf 3195245))) (node (node (lf 3154436111) (lf 9297942718657935556624) (lf 3154436111) (lf 3154436111)) (node (lf 120960574963908) (lf 918828887084285996) (lf 120960574963908) (lf 120960574963908)) (node (lf 69826975260759) (lf 16845045782) (lf 69826975260759) (lf 69826975260759)) (lf 1134996725959720976))) (node (node (node (lf 9740205152083120300038) (lf 139648916504616) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4362592311) (lf 783712100693688348) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 138546787123252) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 140754334302278) (lf 3244301) (lf 3244301))) (node (node (lf 5435957257) (lf 116553870213155) (lf 5435957257) (lf 5435957257)) (node (lf 48933703852101) (lf 783713200071098398) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 9371900864724097204300) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 936839987327189000) (lf 3342661) (lf 3342661))) (node (node (lf 125355399856260) (lf 7526974222785304559632) (lf 125355399856260) (lf 125355399856260)) (node (lf 1071971074081079438) (lf 109955995041832) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718439) (lf 1130533258238197772) (lf 17114718439) (lf 17114718439)) (node (lf 3342711) (lf 9076861023945032040484) (lf 3342711) (lf 3342711))) (node (node (lf 4362461225) (lf 1143993478645465104) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568553951430) (lf 9371846803936382615596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023669) (lf 1044925283906158628) (lf 2023669) (lf 2023669)) (lf 89620667088924)))) (node (node (node (node (lf 1138823) (lf 1134992876326379548) (lf 1138823) (lf 1138823)) (node (lf 11363716799950764785700) (lf 8265096187314162008080) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1827027) (lf 1135002771930906670) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 1130531060959739942) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 112710479093899) (lf 1144008871808360492) (lf 112710479093899) (lf 112710479093899)) (node (lf 1663171) (lf 1134992876326273052) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 1135017065582231606) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 138004682096728) (lf 3178789) (lf 3178789))) (node (node (lf 10256777044238822162438) (lf 963880284506996808) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 127557309112516) (lf 918821190502891550) (lf 127557309112516) (lf 127557309112516)) (node (lf 15638257865) (lf 137999715434504) (lf 15638257865) (lf 15638257865)) (node (lf 3359063) (lf 1108015258624950280) (lf 3359063) (lf 3359063))) (node (node (lf 7046766601) (lf 783705503087001616) (lf 7046766601) (lf 7046766601)) (node (lf 15101206673) (lf 954875276826345512) (lf 15101206673) (lf 15101206673)) (node (lf 140753462198504) (lf 1062934733740933134) (lf 140753462198504) (lf 140753462198504)) (node (lf 734173610343907344) (lf 1098986069003272260) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 2483134469) (lf 900806791725080606) (lf 2483134469) (lf 2483134469)) (node (lf 1548459) (lf 7822131141761518780444) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 7822320302841473335342) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002337) (lf 107760394633284) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7527046286980976582788) (lf 1144009971319988270) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8412670172896167502018) (lf 9298077833243826683932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 954875276826345536) (lf 7315726437) (lf 7315726437)) (node (lf 3211569) (lf 1071986464089030764) (lf 3211569) (lf 3211569))) (node (node (lf 10551960982613777399830) (lf 1135019269370642508) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 59928551661581) (lf 7822338308443889827870) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 130852286480392) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3162467) (lf 936826793724870670) (lf 3162467) (lf 3162467))) (node (node (lf 59926403915789) (lf 7895981161854204739600) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 7822203208151649861676) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781798484) (lf 138004279394324) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 900827137522073616) (lf 9076861061328427384936) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 2617434119) (lf 13086654504) (lf 2617434119) (lf 2617434119)) (node (lf 4362575901) (lf 1144000075715117084) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 9298167915131978907694) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 108859906261062) (lf 3416479) (lf 3416479))) (node (node (lf 11745353871) (lf 4496818230) (lf 11745353871) (lf 11745353871)) (node (lf 8486466154191170060422) (lf 1144001175226744862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 8265060189303468556360) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 882782497342062600) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 1135030262339436640) (lf 1368227) (lf 1368227)) (node (lf 8707854107422429315212) (lf 918828887084204072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1130494775330652172) (lf 130307497500845) (lf 130307497500845)) (node (lf 3211631) (lf 9002758795676143108132) (lf 3211631) (lf 3211631))) (node (node (lf 61026049810447) (lf 900799095143563280) (lf 61026049810447) (lf 61026049810447)) (node (lf 134155184283844) (lf 1144008871808253996) (lf 134155184283844) (lf 134155184283844)) (node (lf 13798732086116386390102) (lf 130852286480406) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 1143993478645571600))) (node (node (node (lf 5033287691) (lf 878297596391964716) (lf 5033287691) (lf 5033287691)) (node (lf 4228309039) (lf 7822203199355556839452) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 1144024264971190324) (lf 17114587295) (lf 17114587295)) (node (lf 3195157) (lf 1044949473161969744) (lf 3195157) (lf 3195157))) (node (node (lf 14026940557) (lf 117653516083264) (lf 14026940557) (lf 14026940557)) (node (lf 48933166948361) (lf 7527055295275178770462) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 9371954907919625748556) (lf 15638257863) (lf 15638257863)) (node (lf 3260743) (lf 891820483057057800) (lf 3260743) (lf 3260743))) (node (node (lf 88858040197222780681601030) (lf 9297861653864642740240) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 109955995058216) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 1130537656284774412) (lf 17114718383) (lf 17114718383)) (node (lf 3375485) (lf 1044926379995103270) (lf 3375485) (lf 3375485))) (node (node (lf 3020234769) (lf 963849490866372624) (lf 3020234769) (lf 3020234769)) (node (lf 135254830145734) (lf 9298077842039919706156) (lf 135254830145734) (lf 135254830145734)) (node (lf 2105589) (lf 1071946881670430756) (lf 2105589) (lf 2105589)) (lf 85766403784732))))) (node (node (node (node (node (lf 548869) (lf 918841536836894748) (lf 548869) (lf 548869)) (node (lf 1369129474045837328) (lf 7822320286348798918672) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 53332287332425) (lf 9298122878036193493036) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040507) (lf 140748495216676) (lf 1040507) (lf 1040507))) (node (node (lf 15944059559947) (lf 900814488306475052) (lf 15944059559947) (lf 15944059559947)) (node (lf 8523341855) (lf 85766202359836) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 1144037459110920244) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375389) (lf 1130534362313244752) (lf 3375389) (lf 3375389))) (node (node (lf 46731190509587) (lf 138546787147840) (lf 46731190509587) (lf 46731190509587)) (node (lf 57730333745161) (lf 9371729702649489375262) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 9298167937122211463254) (lf 16577781959) (lf 16577781959)) (node (lf 3293515) (lf 936857579513495560) (lf 3293515) (lf 3293515))) (node (node (lf 126455045701766) (lf 711647909451644944) (lf 126455045701766) (lf 126455045701766)) (node (lf 1513254010118275088) (lf 116553870213160) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16040960233) (lf 738675560569667598) (lf 16040960233) (lf 16040960233)) (node (lf 3506557) (lf 9076861025044543668262) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335435) (lf 89620801191966) (lf 1335435) (lf 1335435)) (node (lf 11437512784544503578662) (lf 9371909838938003128336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056403) (lf 1008901980485500974) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529086) (lf 1130537658029604902) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 112710479126669) (lf 95662008434734) (lf 112710479126669) (lf 112710479126669)) (node (lf 97926090784102505085681668) (lf 963856087936139292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876611) (lf 1008922871206674486) (lf 876611) (lf 876611)) (node (lf 3326245) (lf 17180876888) (lf 3326245) (lf 3326245))) (node (node (lf 1302683) (lf 1144024269602144328) (lf 1302683) (lf 1302683)) (node (lf 1679563) (lf 900806791725056030) (lf 1679563) (lf 1679563)) (node (lf 7449960523) (lf 108862053597192) (lf 7449960523) (lf 7449960523)) (node (lf 3391835) (lf 1153030365653811212) (lf 3391835) (lf 3391835))) (node (node (lf 90068884478223274941366282) (lf 963849490866176016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027432081) (lf 1008923970718318632) (lf 14027432081) (lf 14027432081)) (node (lf 7986913395) (lf 140747891392526) (lf 7986913395) (lf 7986913395)) (node (lf 878296495001272336) (lf 1153035867104346182) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 11074117765) (lf 963857187447791646) (lf 11074117765) (lf 11074117765)) (node (lf 1564827) (lf 774704900767809564) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 7822338317239982850094) (lf 15101305045) (lf 15101305045)) (node (lf 17249050849) (lf 1130533261996294212) (lf 17249050849) (lf 17249050849))) (node (node (lf 81604190059559036492267526) (lf 109964249595956) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1630279) (lf 9371909845535072895004) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 963886874261880896) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 140753327317100) (lf 3391797) (lf 3391797))) (node (node (lf 1302673) (lf 963886881576763476) (lf 1302673) (lf 1302673)) (node (lf 100344827939107644646129676) (lf 9298113863140357341214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639757) (lf 17181138952) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342691) (lf 936838887815544852) (lf 3342691) (lf 3342691))) (node (node (lf 1062944631225090188) (lf 783705503623921680) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610133) (lf 94562295382060) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576213) (lf 17181925396) (lf 139104664576213) (lf 139104664576213)) (lf 954842291477438480))) (node (node (node (lf 13356032135) (lf 112161125400616) (lf 13356032135) (lf 13356032135)) (node (lf 4094009373) (lf 7527046286976412385308) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 138546787041332) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 1130533262130511942) (lf 3178761) (lf 3178761))) (node (node (lf 44531361898509) (lf 138546787147830) (lf 44531361898509) (lf 44531361898509)) (node (lf 40136939708425) (lf 7379472335485979164702) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 9371900862525073948744) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 882783596853706760) (lf 3522881) (lf 3522881))) (node (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040730767) (lf 95661806960680) (lf 16040730767) (lf 16040730767)) (node (lf 69826438291503) (lf 936833944040112140) (lf 69826438291503) (lf 69826438291503)) (node (lf 3482023) (lf 8560226089090658467876) (lf 3482023) (lf 3482023))) (node (node (lf 1071952929991475342) (lf 1143993478645448720) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254295) (lf 1008900880973955116) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783975) (lf 1130494776941264932) (lf 17114783975) (lf 17114783975)) (lf 89620666974236)))) (node (node (node (node (lf 548883) (lf 963859940924637212) (lf 548883) (lf 548883)) (node (lf 92487031301390908245950482) (lf 9371846788543219826704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778315) (lf 95661135921198) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 891803996086911014) (lf 2056427) (lf 2056427))) (node (node (lf 42333143965709) (lf 954857684640227372) (lf 42333143965709) (lf 42333143965709)) (node (lf 175926223028284) (lf 963856087936040988) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321425) (lf 116553870213174) (lf 15101321425) (lf 15101321425)) (node (lf 3490077) (lf 140751448006736) (lf 3490077) (lf 3490077))) (node (node (lf 10182981046450943836164) (lf 139651063988288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 128107132035271) (lf 918821190502875166) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 137998104625160) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490125) (lf 114355115524104) (lf 3490125) (lf 3490125))) (node (node (lf 57727112241189) (lf 7526983229984559317008) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101206733) (lf 139646432968744) (lf 15101206733) (lf 15101206733)) (node (lf 16040927441) (lf 1130511268139532302) (lf 16040927441) (lf 16040927441)) (node (lf 3408255) (lf 8560181070686570725444) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7158066364012550996100) (lf 783713201077731358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1007677) (lf 711654505716105244) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 918829986595995694) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106334) (lf 140754334040102) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 112711552835717) (lf 954858784151683107) (lf 112711552835717) (lf 112711552835717)) (node (lf 125907840344261) (lf 7527172387765978988572) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1144052852273938486) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 1071984265065775208) (lf 3260711) (lf 3260711))) (node (node (lf 10478164998020038606868) (lf 963882476215304259) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663115) (lf 1008893184392560670) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 10402594824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 140746884317196) (lf 3318163) (lf 3318163))) (node (node (lf 1417261) (lf 6420241635954756255760) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1144037459110920232) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 137999849668628) (lf 16577880275) (lf 16577880275)) (node (lf 107212047810576) (lf 1044949469739286608) (lf 107212047810576) (lf 107212047810576)))) (node (node (node (lf 1006706695) (lf 1135014319085289502) (lf 1006706695) (lf 1006706695)) (node (lf 1400987) (lf 85766202261532) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 9371864819434403758126) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 1130538759554515012) (lf 3195139) (lf 3195139))) (node (node (lf 96217938927759) (lf 117653516083252) (lf 96217938927759) (lf 96217938927759)) (node (lf 14430052551) (lf 783713199668396062) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 1008923970718318656) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 1130538762373087342) (lf 3408183) (lf 3408183))) (node (node (lf 1843345) (lf 1144030862041055299) (lf 1843345) (lf 1843345)) (node (lf 114912724033677) (lf 9298167906335885885470) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1130481581190922252) (lf 15906676941) (lf 15906676941)) (node (lf 3309929) (lf 1108015258624950292) (lf 3309929) (lf 3309929))) (node (node (lf 3154468903) (lf 7822203192758487072784) (lf 3154468903) (lf 3154468903)) (node (lf 134704470319301) (lf 1135001672419278892) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 108862053597206) (lf 139104664461525) (lf 139104664461525)) (lf 963877532305375248))) (node (node (node (lf 9740205138888510980100) (lf 123156241842216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16980091053) (lf 9297933718055750565916) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 116553870213172) (lf 17114603743) (lf 17114603743)) (node (lf 3326217) (lf 140750776483867) (lf 3326217) (lf 3326217))) (node (node (lf 1140957193) (lf 112155286831139) (lf 1140957193) (lf 1140957193)) (node (lf 57730333745223) (lf 8264916051025648255006) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 9372081006510169096264) (lf 7986864231) (lf 7986864231)) (node (lf 3227973) (lf 936838887815544840) (lf 3227973) (lf 3227973))) (node (node (lf 125905692565637) (lf 702640710331105296) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040845455) (lf 963865983540641832) (lf 16040845455) (lf 16040845455)) (node (lf 17114718443) (lf 1044920335097200652) (lf 17114718443) (lf 17114718443)) (node (lf 3162487) (lf 140748494929956) (lf 3162487) (lf 3162487))) (node (node (lf 3154485289) (lf 954842291477331984) (lf 3154485289) (lf 3154485289)) (node (lf 103366625961301253300994070) (lf 7896107278036934131756) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323415) (lf 1130512369127571492) (lf 140204310323415) (lf 140204310323415)) (lf 783715955829489692)))) (node (node (node (node (lf 1204357) (lf 1008892084880957468) (lf 1204357) (lf 1204357)) (node (lf 64324987412501) (lf 9298077826646756917264) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 954858784151732270) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 91269867700262) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 95117487743115) (lf 1135001672419401772) (lf 95117487743115) (lf 95117487743115)) (node (lf 680003) (lf 900805692213346332) (lf 680003) (lf 680003)) (node (lf 17248821457) (lf 139646432968758) (lf 17248821457) (lf 17248821457)) (node (lf 3440927) (lf 129752774836312) (lf 3440927) (lf 3440927))) (node (node (lf 47832446984211) (lf 954873077803057219) (lf 47832446984211) (lf 47832446984211)) (node (lf 1044949476249747652) (lf 1134993975837884446) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059530792) (lf 16844488712) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3391829) (lf 134148203937800) (lf 3391829) (lf 3391829))) (node (node (lf 2751766537) (lf 9297870661063897497616) (lf 2751766537) (lf 2751766537)) (node (lf 1712329) (lf 1008916274136809512) (lf 1712329) (lf 1712329)) (node (lf 17248919761) (lf 85221681332238) (lf 17248919761) (lf 17248919761)) (node (lf 734172510832263184) (lf 1153035866970128452) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 2483101701) (lf 89620801388574) (lf 2483101701) (lf 2483101701)) (node (lf 94905178124558540946620442) (lf 711654507326717980) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 1135002771931004974) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 936856485035114564) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7527046280383705464964) (lf 1135002771931029550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 125908377247941) (lf 9371846795140289593372) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1008916274136809536) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 1108013062084804712) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651873420) (lf 1008918479804039244) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928820162629) (lf 8265042151815214858270) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 138004279394312) (lf 68726792429645) (lf 68726792429645)) (node (lf 3490145) (lf 7674593210272011567118) (lf 3490145) (lf 3490145))) (node (node (lf 3020201997) (lf 7379472327789397770256) (lf 3020201997) (lf 3020201997)) (node (lf 14295916691) (lf 783720897457799212) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415221) (lf 114359611818004) (lf 68727329415221) (lf 68727329415221)) (node (lf 89619861864464) (lf 1153049061915164752) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 1543626759) (lf 94568939094056) (lf 1543626759) (lf 1543626759)) (node (lf 1548349) (lf 963856087935942684) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 8265105211006091182126) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 936857584546742342) (lf 3285391) (lf 3285391))) (node (node (lf 11745222795) (lf 139651063988276) (lf 11745222795) (lf 11745222795)) (node (lf 118210990497927) (lf 954849988058611742) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 1144037459110920256) (lf 16443613413) (lf 16443613413)) (node (lf 3440955) (lf 140753998143606) (lf 3440955) (lf 3440955))) (node (node (lf 352291) (lf 1135024766928781398) (lf 352291) (lf 352291)) (node (lf 8117504253868195217548) (lf 94561624227880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 738675560435449868) (lf 15906480301) (lf 15906480301)) (node (lf 3244397) (lf 1108015258624950294) (lf 3244397) (lf 3244397))) (node (node (lf 7449468967) (lf 9371729694952907980816) (lf 7449468967) (lf 7449468967)) (node (lf 134155184283858) (lf 954857684640120876) (lf 134155184283858) (lf 134155184283858)) (node (lf 65428660084791) (lf 127553751547926) (lf 65428660084791) (lf 65428660084791)) (lf 1134986279256612880))) (node (node (node (lf 9740205152083120300036) (lf 139646432993320) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4362592303) (lf 783712101364776988) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 139646432968756) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 114359611883600) (lf 3162383) (lf 3162383))) (node (node (lf 9731956877) (lf 116559171977280) (lf 9731956877) (lf 9731956877)) (node (lf 57729796874309) (lf 783713200205316126) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 8265105227498765598796) (lf 7986798631) (lf 7986798631)) (node (lf 3162439) (lf 91265370996744) (lf 3162439) (lf 3162439))) (node (node (lf 1026915284114751620) (lf 7822122127965194256400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1071978771065159822) (lf 123151745187880) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958119) (lf 1071941932861472780) (lf 1958119) (lf 1958119)) (node (lf 3449251) (lf 1153055656032239652) (lf 3449251) (lf 3449251))) (node (node (lf 3154452497) (lf 900799095143661584) (lf 3154452497) (lf 3154452497)) (node (lf 122060220809414) (lf 7822338316140471222316) (lf 122060220809414) (lf 122060220809414)) (node (lf 17249001705) (lf 1130531060825522212) (lf 17249001705) (lf 17249001705)) (lf 85766403702812)))) (node (node (node (node (lf 1204359) (lf 1135014318951071772) (lf 1204359) (lf 1204359)) (node (lf 11363716799950764785684) (lf 9298113855443775946768) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1827019) (lf 1144009971319865390) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 1062940781927301158) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 112711552835723) (lf 1144021519279570988) (lf 112711552835723) (lf 112711552835723)) (node (lf 1728707) (lf 1144000075715231772) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 954875276826345526) (lf 827459) (lf 827459)) (node (lf 3195173) (lf 134148673929304) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 1008916280780783688) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 954849988058726430) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 91269867290632) (lf 15638257865) (lf 15638257865)) (node (lf 3424599) (lf 7674485122781442850828) (lf 3424599) (lf 3424599))) (node (node (lf 10920940888539839889416) (lf 79168327188496) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1712273) (lf 963882476215304232) (lf 1712273) (lf 1712273)) (node (lf 130857723298000) (lf 1130533258372415502) (lf 130857723298000) (lf 130857723298000)) (node (lf 711647910458277904) (lf 140750642413636) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 4630618117) (lf 900827138461597726) (lf 4630618117) (lf 4630618117)) (node (lf 1548443) (lf 7895918118056491204636) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 7896107279136445759534) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 138001863344196) (lf 2105599) (lf 2105599))) (node (node (lf 1171471) (lf 1144021519413788718) (lf 1171471) (lf 1171471)) (node (lf 7822338331541218279556) (lf 9371864809538799108124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 963882476215304256) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 1130534364192292972) (lf 3244337) (lf 3244337))) (node (node (lf 10551960982613777399822) (lf 1144026466477916236) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344827939109294114947140) (lf 7896125284738862252062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845393964) (lf 138004682096648) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3195235) (lf 8560226076996030562318) (lf 3195235) (lf 3195235))) (node (node (lf 130303739076749) (lf 8264916043329066860560) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929188018558074372242) (lf 7895990184446622285868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798452) (lf 129752774836244) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 918823943845543952) (lf 9076870070726705397868) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 4764917767) (lf 10939187240) (lf 4764917767) (lf 4764917767)) (node (lf 8389140541) (lf 6420241642551826022428) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 9371954891426951331886) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 138001997561926) (lf 3449251) (lf 3449251))) (node (node (lf 6420178585566483398790) (lf 109964249595958) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1646665) (lf 6420241643651337650206) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 9298077857433082495048) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 891789696731021320) (lf 3375425) (lf 3375425))) (node (node (lf 1400995) (lf 1135030259721961539) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898083468) (lf 963864884028997672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 882790748511567884) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244399) (lf 1153012775078117412) (lf 3244399) (lf 3244399))) (node (node (lf 61026049777679) (lf 918813493921480720) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 900814488306450476) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390070) (lf 138005084798998) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 1144021517400522768))) (node (node (node (lf 9597722763) (lf 94562295316515) (lf 9597722763) (lf 9597722763)) (node (lf 4228309023) (lf 7895990175650529263644) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1008918473160097844) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 1130531063778312272) (lf 3277077) (lf 3277077))) (node (node (lf 114358941237388) (lf 123156241842240) (lf 114358941237388) (lf 114358941237388)) (node (lf 57729259970569) (lf 7822203200455068467230) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 9372081008709192351820) (lf 15638257831) (lf 15638257831)) (node (lf 3293511) (lf 936856480001851400) (lf 3293511) (lf 3293511))) (node (node (lf 88859811084653856798556166) (lf 9371648630159615164432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395977) (lf 123151745204264) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958063) (lf 1107970729880502284) (lf 1958063) (lf 1958063)) (node (lf 3391869) (lf 1071947978161979430) (lf 3391869) (lf 3391869))) (node (node (lf 4362444817) (lf 1008885487811166224) (lf 4362444817) (lf 4362444817)) (node (lf 1108007568553951430) (lf 9371864818334892130348) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007273) (lf 1130534359360454692) (lf 2007273) (lf 2007273)) (lf 107212853215260))))) (node (node (node (node (node (lf 90119) (lf 954852741669879836) (lf 90119) (lf 90119)) (node (lf 3691421747) (lf 7896107262643771342864) (lf 3691421747) (lf 3691421747)) (node (lf 1549287205854937160) (lf 9371909854331165917228) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2072827) (lf 140754334023716) (lf 2072827) (lf 2072827))) (node (node (lf 24740152582155) (lf 900827139401121836) (lf 24740152582155) (lf 24740152582155)) (node (lf 12819226783) (lf 900805692213329948) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 1144052852273938484) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 1130537660848177232) (lf 3391773) (lf 3391773))) (node (node (lf 29139004465157) (lf 138551552344128) (lf 29139004465157) (lf 29139004465157)) (node (lf 99135164195684672269221896) (lf 86865042898974) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 9372081019704308629600) (lf 16577781927) (lf 16577781927)) (node (lf 3375437) (lf 108857557303304) (lf 3375437) (lf 3375437))) (node (node (lf 1035923583015338118) (lf 711647909585862672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513262256791060496) (lf 117653516058664) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 17248936173) (lf 747682759824424974) (lf 17248936173) (lf 17248936173)) (node (lf 3539325) (lf 1153055656166457382) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597579) (lf 774708756708950046) (lf 1597579) (lf 1597579)) (node (lf 11437512784544503578646) (lf 9298167898639304491024) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728667) (lf 1135002771930923054) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 1107976778201088038) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 112711552868493) (lf 107214061174830) (lf 112711552868493) (lf 112711552868493)) (node (lf 97926681079912863791333380) (lf 1008892084880932892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 1135023662652096566) (lf 942147) (lf 942147)) (node (lf 3162407) (lf 17181925464) (lf 3162407) (lf 3162407))) (node (node (lf 1269907) (lf 954875276826345507) (lf 1269907) (lf 1269907)) (node (lf 15772262603) (lf 918821190502973470) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 138001997414408) (lf 16040960235) (lf 16040960235)) (node (lf 3473755) (lf 936825694213242892) (lf 3473755) (lf 3473755))) (node (node (lf 11745468587) (lf 1008885487810969616) (lf 11745468587) (lf 11745468587)) (node (lf 15101206729) (lf 1135024762163740712) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 140754333843470) (lf 16577896691) (lf 16577896691)) (node (lf 783715955024183312) (lf 1044943972181147718) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 13221601413) (lf 1008893184392585246) (lf 13221601413) (lf 13221601413)) (node (lf 2056383) (lf 783712100156768284) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 7896125293534955274286) (lf 15101305037) (lf 15101305037)) (node (lf 2105569) (lf 1071964473856475204) (lf 2105569) (lf 2105569))) (node (node (lf 9961448974183116652550) (lf 112163272884276) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12027736550504451858498) (lf 9371954881531346681884) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 1008922871206674496) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 140753327054956) (lf 3424565) (lf 3424565))) (node (node (lf 1843359) (lf 1008922871206674499) (lf 1843359) (lf 1843359)) (node (lf 100344827939109294114897932) (lf 9371900839435329765406) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 17180876808) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178857) (lf 107758045659156) (lf 3178857) (lf 3178857))) (node (node (lf 1062952877763674252) (lf 783705504295010320) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 900814488306352172) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 90170355646486) (lf 16980549861) (lf 16980549861)) (lf 954870333050617872))) (node (node (node (lf 108862792384647) (lf 112163272884264) (lf 108862792384647) (lf 108862792384647)) (node (lf 8389107757) (lf 7822194192156302082076) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 139646432886836) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 1071965573368102982) (lf 3211529) (lf 3211529))) (node (node (lf 1140973577) (lf 109962102112320) (lf 1140973577) (lf 1140973577)) (node (lf 48933703852103) (lf 7527046288075924013086) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 9371909869724328706120) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 936826793187459080) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 702640709391581200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729743) (lf 900815587817930792) (lf 13624729743) (lf 13624729743)) (node (lf 1648378493627318318) (lf 1130517865075179532) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3195253) (lf 8781587017975575740452) (lf 3195253) (lf 3195253))) (node (node (lf 1071961176664260750) (lf 79169132609552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003799) (lf 1135001672419377196) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783959) (lf 882795697320525860) (lf 17114783959) (lf 17114783959)) (lf 774708756574732316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856087936163868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308920467) (lf 7822338300747308433424) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608356753915930) (lf 95661807009838) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 1130512369261789222) (lf 2072701) (lf 2072701))) (node (node (lf 42334217707533) (lf 954870334929666092) (lf 42334217707533) (lf 42334217707533)) (node (lf 565315) (lf 1008892084880834588) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 117653516058678) (lf 17248821471) (lf 17248821471)) (node (lf 3522845) (lf 140754334384208) (lf 3522845) (lf 3522845))) (node (node (lf 10182981059645083369476) (lf 918844286085726280) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 128107132035269) (lf 954849988058710046) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059760168) (lf 85221680726024) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3178833) (lf 1044949469739221000) (lf 3178833) (lf 3178833))) (node (node (lf 2751782921) (lf 7822131135164449013776) (lf 2751782921) (lf 2751782921)) (node (lf 1712333) (lf 918844280247222312) (lf 1712333) (lf 1712333)) (node (lf 17248936145) (lf 891797947900542990) (lf 17248936145) (lf 17248936145)) (node (lf 3441023) (lf 1153030369411907652) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1089541) (lf 878297595452440606) (lf 1089541) (lf 1089541)) (node (lf 516123) (lf 6346391615862070296604) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 954858784151830574) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 891820483057057819) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 112711552966797) (lf 963865983540813870) (lf 112711552966797) (lf 112711552966797)) (node (lf 125908377215173) (lf 7822320292945868685340) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 918844280247222336) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 1130534363923857512) (lf 3309863) (lf 3309863))) (node (node (lf 10478164998020038606860) (lf 963882483530252364) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1679437) (lf 1134993975837982750) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8255111176) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 9076861010750892507148) (lf 3375457) (lf 3375457))) (node (node (lf 3020251173) (lf 774698304234946576) (lf 3020251173) (lf 3020251173)) (node (lf 5839167571) (lf 1144052852273938472) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 107762541953044) (lf 16577880243) (lf 16577880243)) (node (lf 89619861782544) (lf 1062963868517204048) (lf 89619861782544) (lf 89619861782544)))) (node (node (node (lf 1543577607) (lf 1144003926154002462) (lf 1543577607) (lf 1543577607)) (node (lf 2056363) (lf 900805692213231644) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 8265096203806836424750) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 140750642962500) (lf 3219847) (lf 3219847))) (node (node (lf 10671497359) (lf 117660831105076) (lf 10671497359) (lf 10671497359)) (node (lf 15503794375) (lf 86865713889310) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 1135024762163740736) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 140754334629998) (lf 3424567) (lf 3424567))) (node (node (lf 123155906789520) (lf 1144030866671910996) (lf 123155906789520) (lf 123155906789520)) (node (lf 130306155323533) (lf 9371954882630858309662) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 85221546557452) (lf 15906676909) (lf 15906676909)) (node (lf 3342697) (lf 936838887815544854) (lf 3342697) (lf 3342697))) (node (node (lf 3154468879) (lf 7895990169053459496976) (lf 3154468879) (lf 3154468879)) (node (lf 134705007206597) (lf 1144008871808237612) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980628) (lf 138001997414422) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1008885487811190800))) (node (node (node (lf 79791760605864921497911300) (lf 123158389325864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16980091037) (lf 9371720694350722990108) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 117653516058676) (lf 15101321375) (lf 15101321375)) (node (lf 3178765) (lf 140750777180230) (lf 3178765) (lf 3178765))) (node (node (lf 44531361882121) (lf 112161125400640) (lf 44531361882121) (lf 44531361882121)) (node (lf 48933166964745) (lf 9297933719155262193694) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 8265096220299510841420) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 90165859352584) (lf 3260741) (lf 3260741))) (node (node (lf 125355869642914) (lf 702640711002193936) (lf 125355869642914) (lf 125355869642914)) (node (lf 1071978771065159878) (lf 1008901980485435432) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958123) (lf 1130531059214909452) (lf 1958123) (lf 1958123)) (node (lf 3211639) (lf 9003056033251550101540) (lf 3211639) (lf 3211639))) (node (node (lf 4362461229) (lf 1008885487811084304) (lf 4362461229) (lf 4362461229)) (node (lf 103367511432038389123694614) (lf 8265042159511796252716) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001717) (lf 90170356072484) (lf 17249001717) (lf 17249001717)) (lf 783712101566103580)))) (node (node (node (node (lf 1335429) (lf 1008913529384468508) (lf 1335429) (lf 1335429)) (node (lf 64324987297813) (lf 9371864802941729341456) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 963865983540690990) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 137999850078246) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 112709673787531) (lf 1135014320024813612) (lf 112709673787531) (lf 112709673787531)) (node (lf 1614019) (lf 963856087936057372) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 963880277192015926) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490079) (lf 138004547862616) (lf 3490079) (lf 3490079))) (node (node (lf 47830836371463) (lf 954873085252239432) (lf 47830836371463) (lf 47830836371463)) (node (lf 127556839325892) (lf 1144001175226843166) (lf 127556839325892) (lf 127556839325892)) (node (lf 1621353596925313064) (lf 10402054152) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3424597) (lf 17180590088) (lf 3424597) (lf 3424597))) (node (node (lf 7046766629) (lf 9371657637358869921808) (lf 7046766629) (lf 7046766629)) (node (lf 14027399313) (lf 1135017065582231592) (lf 14027399313) (lf 14027399313)) (node (lf 17248886993) (lf 1044920335231418382) (lf 17248886993) (lf 17248886993)) (node (lf 702640711203520528) (lf 1044942872669519940) (lf 702640711203520528) (lf 702640711203520528)))) (node (node (node (lf 4630585349) (lf 86865915412510) (lf 4630585349) (lf 4630585349)) (node (lf 1564861) (lf 7379409283991684235292) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1144009971319963694) (lf 6510321693) (lf 6510321693)) (node (lf 17249067261) (lf 1130517868833275972) (lf 17249067261) (lf 17249067261))) (node (node (lf 7527046286980976582794) (lf 1135014320159031342) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 117111747289221) (lf 7822338307344378200092) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1135017065582231616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 1130538761970434152) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 1135019267223158860) (lf 1302559) (lf 1302559)) (node (lf 44535388872717) (lf 9298059819944828796958) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429613) (lf 129752774836232) (lf 68726792429613) (lf 68726792429613)) (node (lf 3514795) (lf 7674728318260832927758) (lf 3514795) (lf 3514795))) (node (node (lf 7315234853) (lf 7527046280379342618640) (lf 7315234853) (lf 7315234853)) (node (lf 16309215443) (lf 7379481350381815316524) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300533) (lf 138002668584980) (lf 68727329300533) (lf 68727329300533)) (node (lf 79169334018064) (lf 9076861048134287851600) (lf 79169334018064) (lf 79169334018064)))) (node (node (node (lf 2617368583) (lf 95668450738216) (lf 2617368583) (lf 2617368583)) (node (lf 4362575925) (lf 1008892084880736284) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 9298122879135705120814) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 1130517868967493702) (lf 3326211) (lf 3326211))) (node (node (lf 10671480967) (lf 4295409699) (lf 10671480967) (lf 10671480967)) (node (lf 15503909063) (lf 1008893184392364062) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 1144052852273938496) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 140754334695542) (lf 3506491) (lf 3506491))) (node (node (lf 417827) (lf 1144031961552699459) (lf 417827) (lf 417827)) (node (lf 8707800064226900869260) (lf 94562295316520) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 1130493675819008012) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309933) (lf 7674593222366639472676) (lf 3309933) (lf 3309933))) (node (node (lf 7449468943) (lf 79168461504528) (lf 7449468943) (lf 7449468943)) (node (lf 134154714497220) (lf 1008900880973873196) (lf 134154714497220) (lf 134154714497220)) (node (lf 69826975162455) (lf 138004279394326) (lf 69826975162455) (lf 69826975162455)) (lf 1135014318145765392))) (node (node (node (lf 1006739467) (lf 139651063988264) (lf 1006739467) (lf 1006739467)) (node (lf 4362592287) (lf 7379481341585722294300) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 918844280247222324) (lf 2089183) (lf 2089183)) (node (lf 3244303) (lf 114357464399952) (lf 3244303) (lf 3244303))) (node (node (lf 114908697059469) (lf 116553870237760) (lf 114908697059469) (lf 114908697059469)) (node (lf 44535120437257) (lf 783713200876404766) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 9371909871923351961676) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 1044926379994693640) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 7895909104260166680592) (lf 1368103) (lf 1368103)) (node (lf 1071978771065127054) (lf 138546787024936) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040911023) (lf 1130534357749841932) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 1153056755543883812) (lf 3187075) (lf 3187075))) (node (node (lf 4362461201) (lf 918813493921579024) (lf 4362461201) (lf 4362461201)) (node (lf 135254830145746) (lf 7896125292435443646508) (lf 135254830145746) (lf 135254830145746)) (node (lf 2105591) (lf 1062939682415673380) (lf 2105591) (lf 2105591)) (lf 107212853133340)))) (node (node (node (node (lf 1335431) (lf 1144003926019784732) (lf 1335431) (lf 1335431)) (node (lf 65424633258007) (lf 9371900831738748370960) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056415) (lf 95661807026222) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 1130533259983028262) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 95117487743109) (lf 95661001654307) (lf 95117487743109) (lf 95117487743109)) (node (lf 1613893) (lf 900805692213428252) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1008918473160097846) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 138005084799064) (lf 3227941) (lf 3227941))) (node (node (lf 237595) (lf 1135017065582231619) (lf 237595) (lf 237595)) (node (lf 7181279307) (lf 1008893184392478750) (lf 7181279307) (lf 7181279307)) (node (lf 1908965) (lf 137999849668616) (lf 1908965) (lf 1908965)) (node (lf 3539287) (lf 882782498684698636) (lf 3539287) (lf 3539287))) (node (node (lf 3154485291) (lf 79169132494864) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556937) (lf 1144026463994478632) (lf 123709085556937) (lf 123709085556937)) (node (lf 140753462198480) (lf 1071941932995690510) (lf 140753462198480) (lf 140753462198480)) (node (lf 878288798419763216) (lf 9076861041537218084932) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 2483200005) (lf 918823944785068062) (lf 2483200005) (lf 2483200005)) (node (lf 2056381) (lf 8264852999531353325596) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 8265042160611307880494) (lf 8389369933) (lf 8389369933)) (node (lf 17249067233) (lf 1044942876092203076) (lf 17249067233) (lf 17249067233))) (node (node (lf 17043571204107) (lf 4295393315) (lf 17043571204107) (lf 17043571204107)) (node (lf 8412634141899923931268) (lf 9298113862040845713436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1008918473160097856) (lf 7047258181) (lf 7047258181)) (node (lf 3309873) (lf 1099008061853302892) (lf 3309873) (lf 3309873))) (node (node (lf 999903581552459918) (lf 1144026463994478659) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 100344237589254090412032012) (lf 8265060166213724373022) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484331) (lf 134150821412872) (lf 16980484331) (lf 16980484331)) (node (lf 3228003) (lf 1098956382189322254) (lf 3228003) (lf 3228003))) (node (node (lf 130304812884109) (lf 9297933711458680799248) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 8264925065921484406828) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 138004547862548) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 918813493921603600) (lf 1153056760375722092) (lf 918813493921603600) (lf 918813493921603600)))) (node (node (node (lf 4765048839) (lf 13086670888) (lf 4765048839) (lf 4765048839)) (node (lf 4094074925) (lf 774704901304713244) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 9372080992216517935150) (lf 8523620447) (lf 8523620447)) (node (lf 3514795) (lf 1044943975603830854) (lf 3514795) (lf 3514795))) (node (node (lf 1187857) (lf 116553870237750) (lf 1187857) (lf 1187857)) (node (lf 44535120453701) (lf 774706000816341022) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 9371864833728054919240) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 936825693675814920) (lf 3408193) (lf 3408193))) (node (node (lf 1466531) (lf 1144037459110920259) (lf 1466531) (lf 1466531)) (node (lf 14027415695) (lf 1008900880973791272) (lf 14027415695) (lf 14027415695)) (node (lf 9298226494919463764140) (lf 1130511268005314572) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3285391) (lf 882795692824231972) (lf 3285391) (lf 3285391))) (node (node (lf 131403384938639) (lf 963849490866274320) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254355) (lf 918828887084367916) (lf 65426915254355) (lf 65426915254355)) (node (lf 13798700558169410289718) (lf 138005219033110) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 734173611149213724))) (node (node (node (lf 13624254603) (lf 94568939257900) (lf 13624254603) (lf 13624254603)) (node (lf 8523341879) (lf 8264925057125391384604) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018385) (lf 1135019264605519924) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 1062963871671484496) (lf 3162391) (lf 3162391))) (node (node (lf 1543675923) (lf 123151745310784) (lf 1543675923) (lf 1543675923)) (node (lf 57730333810761) (lf 7895990176750040891422) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 8265105231896812109908) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 107758045659144) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120682653817520134) (lf 711647908646338576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388905489) (lf 139646432886824) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718443) (lf 140747891376140) (lf 17114718443) (lf 17114718443)) (node (lf 3416479) (lf 140748629147686) (lf 3416479) (lf 3416479))) (node (node (lf 4362412049) (lf 1134986279256588304) (lf 4362412049) (lf 4362412049)) (node (lf 53332287348821) (lf 8265096202707324796972) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105577) (lf 1130537657895387172) (lf 2105577) (lf 2105577)) (lf 900805692213452828))))))
set_option maxRecDepth 524288 in
private def p30213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4487c43cd879a10b2154c28f05513bb6070806e8d4f13a483242c9800601ba03aceed1ec60b247a78f65060a066c1ed8f5700ea3d1435340759eca13ac0a9819b02fa3d8403a50fd806601c287dc0d50059060e0ad857d030543e61f182caa153054c8544f6189d642f237ac4bf09ca1442164c2c91ec10616283818485933bb40298f6505e213a414886f5059142167f99084a1ef139c28850818cda42042884f69a10219b231ac5830c691bd67b282f103361bd47a2c7770cca3d127b2cf691ec919ae03581b90cd6080439686bea1eb1a9c3bb90f38cca01aa1b4c369085943c6073806a8e7b159c254875b0ef21cf2877c44d07a901d60ea80748017002c06344a38ace128c2ef50eda11e053a818c45f20611d4e3bc875286ef0c94216437386e610741bb46758eee19d23aec7710eb943ae0dc84c506764362874d0510401439e2b386b10db61d8a368c78b0da208d2872c15301ce074c039905f02f542f60a9818f2179438e2358496a003126483243db82b640021ebc3d708260f6a160c2970581438606386770df1437e211841d07e5414682886a68cff1ddc33f50dd88460fca86ac297008e435286dc32506e94366291853aa1af03fc08d50b18522088484e817f21621bf286ac351057d3d167a28070a1a711c42164f4580663d12868d067216b42d437a4f4f809e3d3a867c4ef0acd43362779064a197014c83250c98bc212da863c053216d431624c904ea1871b6c3b950b98ef21cf42544f6782b606123b6c7770ed93cce02990b900d901d67b3836b1e6501ce039800100e94306147803705513da62ff8f68a0b31a1c34946eba0b21baa85fc037214d05fe0a984f702fd42f60e9817ca177014c03990b98cda1b6c37f9066a16f0a4427983e105951d3e3a786b087f70fec03850b58eee42ce3328070a1631cb435750aba156144a857c513215b4194855d0470e8d42a60ea817ca14f0a3c26483c105510fee33686db0dfe41921fcc3f908360fea852c3b107ed428e2d384db096d42861e182a8a13f00dc03850978442425a3a7c6db0e9e143a84ec4f307d20b2a84dd08500a61d3403890998e5a19aa84bc1530d59425635586778ee219da356c4eb00b605fa340c6ad0ebe1a02849c471059a0fca800c0652001424623a83f6a11f11441ea508d88ee15e4316500985124022845d08918e6099c5e2508984ba095c12c8bcca10f0c941b8508589d2144a0bac4df02e9420e03e80b0830f0a1c0c350818db61d3a83fc7770dea41920b3c151007606ec0b3507d80fa037283dc07d016941e60ad8507030d41de14b8445088e0b0a36cc793046a1b9c36c5075844e1e3c367c7750d9d41ce03e80b2a0e304a409180b2a0df0ecc2d847678ef21d9a836c15d035200b2835d065209a01ca827c053209d41a600f84b6a0cf13dc832c29105911da6148805f05951a86350875f0ed1418e11e824d038141860ad8503096d417e39d8664a0bb11ac1b8505b80de1a7634e90598ef2199a35ec7710d79415e288905582fa414e39d8746a0a31ddc35c504f85220b24037904d8dea1ddc332504b86060ba469347178eea1c5a3bec4b70c1616b4216465b8efa196c3988484a093096c14642a7851e0a9a823c7770de9411620c842b06a9410e0a881668b53182c2d45041851e12fc17a82a68b5316a4216503f897e0be428940bb88ea04fa05bc47b051618ca009c0b7002602ea81ec44d05560d52205c2670a72184a1a3c7350e6e1b8a1a0c34108160d1a81dc431080a120281cc607089e17243105037823e12141e2812c8c3f114c30f50358656183423b857f0c66090c296464f8c0e187430f85a709aa12da326c00f0c9e1932819c6090bc218c420d85b0a063121c314902f8f121cba31ac2890c6940b626882baa057139428a50298982059a1e7c3cd079e10b2813c47d029d4066004800120311c8622683588cab195439084068c6b182431a5025852e0564024802ca04711342165021a03a144a33dc7790cf51d663bb8758a03f36846cf842ca03b1a943a4501b89be012415f46f18e5a1bc2352c7790d39196632c86a4810304a40405019897e144c7f982a8a0271d7c390500d86c6404a348d00d0d21405e2b081e68cc71a4433190158e5e121a809c36103cd40460ad8186a01f036c0f3500d8f161cba805c44d07a5402630484770b0618ca803c15b0a12061a3aac6ed0ce71dc4339467d8ebe19f2364c7710ea9198633086c8a00b181c30f50038ef21baa800c50903091c6e3c5871a9fff1a1c398471d9f9a1cc232ec65d0e393fde7fb8b309ffb1bc439686a29ff7114c1ad4ff98d8e1dd43444ff782822aaa317c6090c5d3fd62898ff38dd61de43a44ff18d8e1dd43c04fef834e078a7f6c65f0f093fae041852f1fc93fa615b83da9fcf1e243bd4fe5834e071a7f1c60704da15743104fd38c063f4a7f0cfd505193f7e36f86878efe1a1a362c77f0d893f7614d829d08593f6e2d983d49fb3097412d8ab29faf047c221812c9fab3f3436f4fd3888618427e8c69b0e771ddc35346e58cc21b92325c64b0e7612a27e7c3b107a93f363bf877c9f971b747e4c78b0d213f1e3c886978e6e1a5a3c4c78b0f111a363c4878b0db9197e32f868c9f8b047c21b825b0259122e090846104ee04ea244c48b081212227e1c52d049a10b27e0c32b06dd) (ReplayFast.packedGroup 6 0x3cba7aac4e5215d3cbe2b58fbb1e36014c7de84e522bd15ae78d8f5501e63edc0768f2f22b63e7c01b856b06c63eac8958fbd09de014c8afcf7307f5457683f869aa2b7134418787409eab3c6c7aa8fab22b60bbc7dc515b9f7a3d547d58f7322b6444c7c2515b8ad6456603091268e83011c3a05157806e413a8aac70b0e053d5678d9155009e3d528aacfbd1ee63c6c7a6803300d6199439d90a91f0a15ac031912686d3132c89d436786ce0da2854c4f12151453e1c290f38e2619a22b5cf431e363ef4879873b0ad63e148238675009a039c0eb80c700ee3cbc8a783db1f5543ce8a98f1b01ce01347b990f2a2a73c6c8a8c0331e99453e89590cc8ad713c439b45698ad2127c2b5514d899a0a9a8a3c4f1006203848a3514b85ca41928a4c4ef006203bc8274327864e14b2894c3c3225144ae78d912b05ca011c7cf514783ba4506037905f02f93dce7b991411f76004478d818f224e3e128a2c3370709450e18582bea283066c78d513da27a41927b9cf1b228206547b9512b9e360b7417582e52255450678d819b1f7644fe2698172a27b4134036466f8cde024a7facff5054d44ee01d81b5208544e626e8172a26f10441fb5135814e0d5a899c4d302e1434e1d890d2a2631134850512f8de619640b4512d87860aa2886d10d0a2144ae7db8f9f09a21d02894c4cd20863ff4154512789fa3d9a37dc4df02e5195632a86faa24b11c41f9505389d6414a366c4eb032605f21aec6cd044d0d5e1ab841506b9444e27b805f03aa3f0a855c041222542162aa859c8df312fc8429056897313a417490650df2411c389874709713d860ef8f609e8b42ac82b45af877616bc080405d80ba3d12891c5c1096d447e24286d30e6140061c287110e1e400c82390008937126c88f50e180b243340eb90e0a237106c2118374830f061c88d5109a08e4422890c42108560dc288fc1d70acd447627484bf215d446e23c813ea2333fcc2864755898a01dc01e81b901261d54153511789d606447f45115866a410228bc5170709444e1e182a4a2230c941a9510f89761432829d053213944363a3904720cd442e80187490a2944263a3909aa20f149c39a5057807a415a264c4c9055112e61c28511065e12e2882c1d302f9194632880c6a207134415f4fe983a63fa225cc4b9057d44061ba832521ff01fc05950e582b600b286ac499054d194633b8650a17b0f4c21183548a2f1c4c37645158a2e126428a432986520202858cdeb1bda10b2800d001054d42ae7f9909aa0a7414c84d50a3a13612fc020874920060aa284ec05703a613ac0be509b897e144284ac50105b5415e19b9040a0ab01648144fc39f86419a81bc41b08460dc2814d06709ee074c7e14fe9818e42540be4fc38dfe1ac40be4f618a0640423bbc4110eed1e2e23590868cfb19f4007477f8a120b6a3bcc4fb05b51dde20a83708eeb10dc81b4771831e43923b2c2f121351d7e27590568e8b13ac82a47438c1a3f0a3a0c29721551cfe0268f608e6f014485e4735852e428a396c05f21611cae148909c8e530544814440b8c06102a393c44d1fd104b608f812c8273048409c413d824204f230ac6030c2905ae0a8816a82cb05440b2416982a205a2097c11f025d04c608f813085470a3c15142a5851e0a9209dc121027505ee0a9817a85970a44165417d82a605f2312c6050c4918ae302862a8c4f181431346118c061842309c6030c2518a630286288dcf0be486a46998dce1a62347c6e70d1d1b5639b86d48e1b1cdc39a46db8e6e1c3232bc6db0cad19e636d86788cdb1b6c33646c38e5a1b0a37ec72d0df91c2e3b2870a8e031d9438046c78eea1b1a369c77f0da51ade3bf86b68e131dfc38446d78f161b5a365c78b0d951ad63af86b486471dc419141a58ee20692389c7710e2508363bc820c8ca71de432946718ef219c2324c7770c9112a63a284a88e4b1d0c25447238e8212a2382c73f0951103e395840e8e071c9c20746d78e46103a36ac729081d1b4e392840e86471c0c19146c38e0a0c8a11ac6d704691b0636a82348d6f1b4c11a420d8d82083235ac6c30419069635b81a48ca71ad40d2400f8ca6003a328c651001d1926324800e8caf195c00750cd80b243320bfc05f02fd431e17790c6830f056c0c3417582b205d2837c60b20dd059e2638166a11b1824846506780be419a05dc1250175187e303861ea05b0a5c8164101824e04022d8c60b0b6118b6304862c8c63182431846338c1218ca09ac123026905ce0ac817282df05640b7417182b205c215ec29705790b0e14b82c28a5b1834296461d8c0e187230dc6070c351866303861885b70a6416d421182be08421dec29d077904fe092813e8c43181c3104fd384d23f4a15fc297057d0aee14b82baa1f311dc31a40b78c1202da86bc065200d406e14b901a9fc7114c7f150ab869a0afa163c4e9052242ac163468385f21a0a0e4c49b0acd07160e2823b03911ab620a83748d0315f42ce405b80b6054c86b86810d593d3e17c8f4ea1ab01047a750578322415a861c4d721a91ac636d86b0a0ab0644815c1532056075482a50a1864a0d6282bc15303aa415a7e0c5271f811a0e020903f1fe63d3a2efc5df21861a0a7b2d0530a2506060ad850703013d8e23c8f57864a0dba0c2c15b03091c563bf87149e9f0a3c25f90a09e8b)) (q (ReplayFast.packedGroup 6 0xa5c1ad920791160cec70481d31b1548166ac8d4b1aaa074c0db90caa40747ac0dc823d049a071c8f58855240347a42158419240612bc8fc858d06b24802257c127025212ba83fd1eb047a09340e391e9085610641b2835920fe4804901cd59031206446aa91331ad9480609381290372222c8fe8339204a38440c48074a0ff0dac1b28127025248040dc888b23fa0ce414b90251c223954016807509ee017c2588167057e1a6c16e907ea4030d940938129240235540db888b23fa0a5c42a802ca4030d94093812902b2409401691fd10cd12be0b88159095e00b28ffc2770519222e09381291112222c01651fda3fa0ce419a8d5ca3fb359419d8e34a3f747ec0c481951a3947ee6f1818f1a3147e68fc81970322378a8fccdf3031238628f5c23d049a071c8f48127025235c470e91eb005a05646fb81b5031221528f5c23d049a071c8f48e1d1ae210ac20c829705320d6c7218e63007a13dc02f91eb1bee06d426681891116410c19b869b1cfe1cec88283651b3547ae2578170a3d310ac09384190252056c0168297095e0d6c8f48d7123d605c46fb51f789d2413a8f5c2971c8600f409181b511161fac19b808d1cfe47ac8f8c58d1d5147b614b8e43099a00f414c8e631a6e0b948f651eb8532398c14b8e4305c6065c39486a3213234dc029806ea3d31064215829706b60a648f481b7098e222c8f58d5d1ac2010c8f88d6d09d20b8c8fac19723e7408439451f1883210ac14b835b036e222c8f58d5d066a47be2c68d64a3d70a5c19d833923d638d28f6c0531e3547ae14b858f1c9d47a6257829723d606e4445833b02e2379a443c23d049a071c6b8850b024e04a46ba859d23d2056c443802d032e12bc8f5c1711aa947a66ba8d71097608f412681c7024e09140948d5903c6075486581b71aaa0564812802d1aba0a646b0805f05c61d7a865c127025221ec43c802c910f139425d81270252056c0168297053235746b082e30a221d1c82390cb110e479e0db8d54a197432c0cd8d0aa19704a409390251aba13940ad91e7005a0a646b082e32196342a8f3c129024e40946ae802f1a160bf4288874d213242de0388f4d00a6352c1b18d60910f0a646b082e3072a221a32ac3e10caa42da2a6c091025d15062a0854d096d479614e829907e9478e26b84d507a1478621a91df9fc2184a8c4c64123114776320826f08ae46cc80285c123a51b8636786e0a3b71834295c52b0859476622f8605023e10dc36951d787620f4a8eac29705360d4a8e9c54b0a7e12da8e8c45d08be33428e7c55106b546de21b91b6879b09bc22b86070aa20e3c1928621079a0d4a8e6c437236e3ffc24251cb886e46dc8e4cfff090d146e28d82d30621471e26d82c1015604d28e2c423083a0fda8e1c13d23831a4424251bf8f123f24142919b027a158405e8378a1bb11c486e8378a37b0ec423891bb859a0fd28dcc38f21b546de132808b025d46d622f8461166146ce137861ca363115c8c451af88e20b641bc41e98bce11cc31841e583d2090c0f251ad88e20fda8d5c0d10afa079a8d4c63d0bce42328d3c5e721f1469603182daa34715441a951a18c7e46762bd919ca33f1b94207519d851218ca080c3b902011e061ed837287970f2c3c0519b850a119c31451998d8e086a040c32d0101465e26c8170a32b099409885b90d1e1e1c8c551938b5a0ef28c8c1af0431405e05e9016a31f137426c8620a31b0b141bc518b8a7210fc30a518984de4012205c43f08153eee2dc8fbaa30f0e742be80d106e91c5e2b0862887971c5c1e55185865a032404051838a9e150c25b518184f2189a8bfc2630b7218428bcc09f22f145f60d380d122f7160c14481e6a2f30254016517789ae0b028bac6d50f0945ce1ea842306b13eee1318fbb0c2145c63678694a2df136c15f516d8f1218a287ecfcd0c2143c61d883f4a1a305e411250818aa64012240c7850e1a120236cc6050bb2081c36c4af985060a1457c504d850a189c7f8cfc702793eee7f8821c9f6f1b543c846d98db218aa3c1c5d90c4d1a2e345833e8263097c21c8091021604c2345c70b0d151b6e36d878486871e0c38583429f57134c0b74f8580a20bbc27b8071209a0b2a7b9c4cd22753d3602690f09e3744ec076905a893700d4076905b22cd060e0c1849b1e363d341b58fab05e20bac7db8fba9e9b126c0c18f4d06d63eaa7a7c03321fa1bac7a74f4d9e363d34019849b03063d847c280511ee64342264c3c709913d860308f608e7f199439d873e9f7f42047764fbd80660bec89641839e9a3efc0c18fba9e87137c7de418383063e1478d819300663d0c02680e721ea42727dbc58d1f6d3efe7df849aa2d742640355169808e0af28abc0e722ad459e260913aa0d7137c02482c283073d0c24d81831f763efe2c58fbe83073c6c073849b0a06066c8358182a2cb42643a68514a0d73c6c02680651f560bc4274906aa2c713a4178803522c313042b5515f89821394810913a9ddb00c40268eeca2a703b40394fbd80920b027dcc03109ca03bc2b5d08100dd126e2b58fbb1e36126c1828fb89e5f0cbc153449ba2a63dcc78d8f2f1e8601340388f2f1e863ef42b58fbb09ca3dcc33290990eb21d3424d85109e5f3cbc7d5856b06c616728a8c1dd0d9944ae1848740a15f14447cfc74d213201ca797cf1b22a2) (ReplayFast.packedGroup 6 0x199c1b28f4d1b1d19ae25d842b024e108420c84270252400c352816721624094718833b05fa0a9a259c007040a12bc01784b30cd60ce48fe8e7b1caa01240cd807522ce1a8c84c836b1e9a3642335c4b3085610641ac800701da06e410284af047a09340e389b701fa19ac0dc875717d61d0c1b583148eaf0c0c1b58e5e8e8701241b58deb1cbe06548b386a32132454a259c42b08320d6400380ed037212bc11e824d038e0b14259874305d61d5618c8bea8e87014c1628127025239ec0cd916305e201d45f59025062912ce02980ed067247f473d80490336458c03a400781da0814257802f0966131c0ca913b0d4642643ab8755032a131c89d86a321321a7c33980ed037200bc0358007009a024c19c87428eaf1634102475580a601aa3a1cd910cd70dac72a44b3840a12cc11e824d038e3eaa259c58b1c050e1e19d8754840b08f412681c7070e19ac0ca819b049608146fd8fab1d59092e6aa8fab1ad9081620c842b095e10842138743049a091410281e3070e19ac0ca819b04960d6c0f3802f047a071c076875717ee0cec2594bf7837203444db475797ee38fc26290eb06760b94378c7570de20a9a5fbc1b9030a3eac21082c5084e0ff46f38dc71c020cec1f48bf68497005c00c824b084e01246d28df28cd70e1c1268245040a078c20c84210856109c3a184af002e0064125866b053e14f40cb8d331b4b13f42688185096e17f42d8466b9a1606e411e824d038e091410281e71a76148c0e5842b08320d6c69090eb06761d443ac80d11ba226da1c3c205039612bc01783870cd6369429e81b7098e410c34d87591a76072c2918dd18ace13bc12682451a163494078900d1a51369612681cb0cd6091469d85231a1603c48758d290ea240343ac90cf1a4919ae69d866b1a1519c635286ba8cd706e410086bb0ea61a9487581670a7b34840248d18870f0934122820503ce072c257802f0a7a479c1c384c720861a6c34f87590d7a08041268245039603cc0768d651aea4034291856709de358229ec24d048a08140f381cb095e049c09490250a7a03cc0768d651aea19c480685231ac213bc029856720ca1bf43b0453d8252049c81281cb005e14f46d2866b0ce3357417286709b4b04a409390251b4a01ba29ec129024e409429e80731b4b199c33490030d7a08040dc8b5b9aba353c2628fbd1ad114f602980070ce214f47238e6705ee1afe1b18e828ce335746b082f706c6359229ec1b904021aec3a9867121d6024c259ce3106c647f21c3c02f0856108420c842723ce355407682010d761afc338909900d6001c029809321620ce41b18074840b12cc6d28dd11f723464076823d049a071c2578b5b0a46479c21584190252049486586670cd21d4c35e87131eaa08141008d8504ea037407c835900ea0ce41c2838715ce14f4180843521cb11848e150cb81da00bc035804f1b8d374668c91fb0336404427e8df29b4b12cc6d291fb032a065c80884fd1a6536962638fb9047a09340e384af09662d6c29191e7025204940b3869f0d921af429d8f550672369469492011a1d36967dc823d049a071c25784b316b6148c8f384c702ce1a7c364853b06721af47aa86a301da12bc0178da5213201ac0278dd09b4b04a40929201024604941ce814f092a36927dcc23d049a071c25784b316b6479c6aa8d0b032a3ee283fcf4d1a953ee611e824d038e04a4092907f16a635640eb90111a9613f486580dc9eab075c071820096b7479c6fd8d3b1aea00bc07681951332059c34f86a30ce642646ba80ed16b603e47a68d9e96b735d474183390126001c03544b3847a09340e3842b024e1064094902506b612cc7238d751a760cec0dc8b5b031e066c7108ead09fa4042259c419085604a4093902506b612bc017823d049a071c2918fb91aba342c26284b31ab2404428484fd1ac235b4172805303363d52259c18f09653ee60dc8fb9067613148758bb916b61d5c0ea81f50de226dc15390e51a3a0bdc1ce8e10a1cb404427e90cb873a16727dcc1b91a4203b483f8e092022142427e8e311c7e014c17884bb03363ee45ac8999075238d283fc1d5031e2d4a828c1d509e20144100905102f940a61828e3889670754278805121ce05f2257c23d049a071c25784b29117014c443c06f1ed2426a259d029047a09340e38127048a04a483f91e7111612cc0f381e302b600b414b90cb23fa43944438d6d0b2e35fa872c1230fd6023407c87a4a19735c46fb91ed032a34da259d1e71116049c09490cb23d6439475d81d51c3a056c01684b320214396865888b0856049c2108129067248149018e8306de075414c90e51c2148162158127084204a48f4815b005a0a641bc520382520494900c39d01b947ae8658127025204946b88d7503aa075c6ac8d4b02b603740168297073a47f28f3d1eb23ce35c283fd029047a09340e3842b024e091420c812906b20d6c14b802d02b6078c83f91e9219647ac9028d70a3d706d40dc8df6a3d347a40eb81d31c4147a621584210832109c6c381d5203d41fe094812507220372814c23d049a071c2158127048a106409491e923d641fc0f0920124060564812802d06b60a649038d591a9635746b0805720520b9468552078372481c8655203848a08f412681c723d241fc0f091eb0856049c20c8129240a06e490190cb005a))) (q (q (ReplayFast.packedGroup 6 0x3ee474183011d3137066e08d949f7300c433b8e011c553d3670882f71c1138ae02890f5215137062c2800682cb19dc7008d95000e05942c280311b82014403786650cd21cec38990a91d0645147234dc19c22382419b914f00e5059633b8e011b2a001c1268127047a04a4812830b038216140b280511b8105960b28dc18b2238aa0b2c03100de19a438986650e76199c3528129024e40940918153215237ec0da8165110a298c6e081030c9a02241c28e829b2b19dc049824d024e08f40948d6d1a6639ec70c80ed031e3d347568d951c7e40940e08df3036a36944cc4d959e9a3ab4028818f01da00c419b82f700de199c33290030e760a9c24c87371b293d36028818f01da00c4093812903aa42a435586af0d7a4264100806f036a0bdc6f990251c7d37361b18d968cef024c7dc8d331f7e09346e6824506c6079c7e88d6d1b2e01dc75681d7009a03b401880c70cee19a47a64fd1831e401c70c4fbf81263ee46998d6d01da00c46e68ead024e04a472f84ef1f7e3ab472f84ef1a6603b40188e3f05ca014c89e4fbfa04a37cc0ca8e9105de413a7dcc593000d3d5601880371ab93b2e215842106f137be277904e9ba33f440be4dcd8b12001a6aac035006235526cac36b1b2d169e3e683ff0f8d024e00385a70b12024a5adcb5b05fa0c0c71a4b5b9a520bd469045a78b4e024e0498b5b1a520bfc6964b5b860a0c0c73a45a78126169c5ad830505e235a46be8e9906c6066c6f78d95036a459c3388f549afb066c21584210832109c8588e670982459c2728d798d4a1d242874b5b800e16546a245a7812609340938245025240942d38d0b1a7634841718d2506c6343c0f380e303ae2d6c0c890071a392d6e1ce899a8b4f04a409390250a2f0bf481444af809a3652049cdd10336001c28b8e010b4e00c4257809323ee066c21584210832109c858849b009e3732445ce311c4e379a049c0311c02066c0938129204a024c339d1f71c61024e01880931caa13a444544af9ba2001c25785170b4e066c09381291cea19cc6f790251c72024e04990568ce7066c24d915f009a3a641b58d948b4f38040cd8b5b03363b2c14c81270252056426c9025005a35740178d4f0ce6199c84c90030e9a132437a909b1af235d427384eb0a4e35f46ac85a720c13b2e09381291ac23b2c2748053204a357401b88869c0303cc0768d648a2f374425780070b12380428b4ecb9aaa3584713c05322c5145e0cd8127025235a474c8e59006203b4272915f00a637bc03790252132145c71c4e01800e16246e8819b095e049c0948d691d3213948af8def204a38e484d874d21323bb41b18d949ba312bc6964dc7885610841b74da586d603f23a1c19722cd12be0038127025212bc3a18d0b1a42409468c819722be1d5e69d85871a891d0e0cd87570e8635725fbc3611c611d5e0cd8127025240943ab8b5b9aaa00d428a874d213219ca3abc19b0e8745948a94673a16e19ae039915301e6359229ec53d0a0613fc713453d9d96141c71045178e9a426a257c4af03364594257819b2216066c37391531a9d12be25f84af0322347428b86e71a25145e0c28d4309ce4462257c38709ce13ac6a181851a390e1e3418d128497135c1a582be81271bcc3369152800f001c0498d3682d726d4531808d17d5059e1b18d9a8127001c11e824d038e12bc0498e431ae200bc076816b1d52066c17e824b070e398c1b58ebb09ca3d140b3438785fa066c8fb424b800e08f412681c7095e024c721802f1ae205ac75482fd033636f46cd804d1e9e3a52102c2fb1d2905ae721816b1f5637da0b5c1951ee61a8c84c91531e9a0b9417b816a812735c4017804923ce37dc69b819501263a548a98f4d05de0c040b5cd9b1cc6059e1b18e7e812735c40ca86670d4a410c8b384cb1d5217f475f4007895e08140038d0b005e34b428b83611a4a024c19d853d098e344c0b586a50e921634699819709d20bb42884093800e0814257823d049a071c685851702ce0d846928d2d037200bc1c3853d1a2605ac34f8673049601dc0718092870f10ac20c829f05c20d6c5f54167895e08140038d0b0a2e10ac20c8167053e0cec1ad838682cf0b7429e8d21098e0c3c1848d331a4a065c274902102cd0e1e16e84af040a001c11e824d038e342c28b81b906ca343c07183870cd5145e69681b9047a09340e3842b08320d64694833901e226dc07e85170cd60a7c259831a8cd7048c5328d211a260ac45fa810b1791145e5f5836b05ce3492259c58b1a89092e1b28d0e82d7131c0dc816702d6065c10b8d330bfa34fa003c205000e092c6b084af005e049c09483611aca03cc25990251aba47f426282f70a2e0a9a259c0070496358410284af005e355426381950cd61a8c84c836b20fd092e0038205095e00bc2598d4b01ce15ac6b6824b0e860bac8f74743805e039c029806f0cce400c35287431aaa131c3354743824e04a48128b5a849708f412681c7032a092a259c02f09660d946b282eb0eae063c3a14757a09e13dc3a1cf611ab119ae8f390431aa912ce07983651ac9001e10284af005e03b400384b30cd61d0c2b583651b2d15ae02984bb03360bc4274856a8e87014c076802f0e861d5c71f80491be606540b3916b0d451d5e07682e5070d1d0e25d819b05e213a47df466b805e0d8472f819b0cd6) (ReplayFast.packedGroup 6 0x199c8018dbd1f7a3a52810c2cb032a37da326c37b059604546b8824d047a070c3265007899a010c7f4d05b208537466e890428ee30b2c08a8d7106f6093411e81c301ea19362158123083204a400980b1008e0d4a165c1151ae20dec2158127083204a40ac8045059638743268771204a00b47218353053241c473180df1a6e00dc79947719a6e0b2c70e87711cc61934079818f21753f4605e83708ee337640318d9b1a6e012c32682cb1c3a0934122812503c2074c0c78acd16ce0b545b681190ee119367e58d3685970dec21584210596018480342cb822a35c4022815906f610ac0938421025200b414c8371022a35c4094804506f610642158127204a0d4c07a9070822b020c7e88d9b1fd2408469b818f1a6e03bc7e88d9b06f6020c003803100a201bc33290470e76199c0a9842b0832020c1ac8123024a018c7318dd9052213dc0bf82cb023204545698a2d01121932810ce1d00c200ea7f4cd3701063fa27e8cd37017a0dec215808308423f4401d900780ca0dc27e8ce1d031e020c7e88fe986f610ac20c835905d60c0c17b8e631d52390c26891430022001a7e8c07701ca013470e8dd900623bb433281d301893f2e1808e94818b054c33a873b02fa05ec06284a1022219227dfc46702793e1670e81931d512d6e25d81930a21221e5ad88871c693a662868ff320ad376e7338ddb1c42353c74c4f73888609a43094d539f960a32685cd0b024604940a74d3f885610841ba4d0b883210842c384968ce31d0c338820097db074c5a9472d85d64522259c03b0022093411e8d0b17da343c030872d1a7e071c69b81b90966347412682451a76078c0ea8f729a7f05943964d178b0a30f62c9836e8eab075487490a88e5b00ec5f68d0f00c634940308d1d09ee345c6858087003e34cc0c88c3d03aa34ec6a98d2905d21cb47a28d431a4213fc3aa85270e6a34fc25e910c8eab00ec5f68d0f00c634946998d531a520ba4685842b049a08f420c81c71a6e0d640dc83390ea9354e01d8bed1a1e018468e80871a1630f40ea8fbe987b34cc68780611a3a064402580631a4a13dc0be86ab0d7a354c69b8011187a08025f6cd0b010e00ec025807717da34940328d1d1f0a445c6994f8580762fb46928065048a02f412681e11a3a074c6858011047a3e1461e84cf1ee605cc0e0467d8cfa043a7b9d1331ee53e1601d8bed1a4a019468e81d3048a02f412681e11a16004411e81c71a6e44cc0dc8f73a3f62d4a6a9c1b9040130f60d68d5297db34b416280bd085610841b88d1707c6108421382c507ea342c043824d047a2fb40eb8d3b0b12071c69b81b9073a26ea5f6cd170842109c16283f5017a09341228c3d03ce16241f18d0b010e093411e81c71a6e06e44dd858d075234cc1768bec9aa706d48cb8d18987b108416280bd08560de468b83e30842109c16283f5010e273c2c68d3305da0e5c61e4d4b8bce0fca043c08701c6039c68540878076021c6858d4b00c601846b08d591aa6063c37e8d691a9f0f8c7c246fd8066353a043c0ed1a1e03b469680ed0076018c69280611a3a13dc0a982911a2e03c4694804b0022093411e81230842109c1f183f51a2603fc01c8f731fa21aa4357867b0c9a1bf404280870596043453482dd05c20efc0e391771a413f468548fbf86ca34ea7b9cd1d00760044126823d23f6064469991330b26071a7a6c043099a3d347b94fb980ae3fa27a6cffd054d3c6e14c836e9c0735b40da8df28cd719ac6ae4e019b2e074c70c4dc19bc6074c6c24d95885610842c283749a8b280c4b88091136919de2be81e28cd706d46f342a5849a0914094812501ba0dac0f141858afa0372049c06f0cce400c86282a6807719dc00380930076061421584210b0a0dba0c2cd6d1a6639ec72f8e010cd6014c17580310856049c0918419025206146f9902506aa0c5471f8aad1b7231dc085806d0dd60a920c2c05305d600c40c2466b80a60bac018812702520cdc71f90251be606160ca90c51e3500ee33b8093024e04a401d81851ada34cc73d8e011a8a40946f98195036a365433586690d7a08040e590d69b2b0c047484d45812619dc0c28e7b1a6638046b68129024e0a6401d815b005a00bc71f82f7066e35146ea418580761084213818507ee359629087789a8b013c1c290f300d91aee35d8e3905ee39d235dc2fb060238d235cc467209907262c88e0282cb16446a2403b8cee049c09481651a1634a468e80f11aca36546e08d3b03aa13c47a690251a3200ec0da82010d761ae435287590392410a7a6cd291a420bcc6964d959b2a001c2c28d6502ca347433b8d0b1b2a0934093823d048a04a40f18d3b03aa3d34812830b038234640da8bb69e9b34a4685842b08320d54690833716d135960b28d1d0cee34a46858d95000e10ac1268127048a1064213812923f640941aa8d211a260f4c6968337078616140f18d3b03aa31120b2c677024e04a47008165031e47ec6ac8e11204a00c47a68e091b56385419b90ab0de619b46e4804f00d9059633b8e011b2a001c0b28d5900a235947dc8f5500de199439d90a90b0a35d27dccd6502ca356402886771c02049c09490251b8235546ba8e2b80de417c8544d6582ca356433b8d651c02049c09482f71aba40946e08d551c5635d20b2c67702ca3ee470883011c293ee633b81651b82)) (q (ReplayFast.packedGroup 6 0xbc0018037006a00cc165808921c20724030802d052e36ba044c42b0246108420c8427025242c40448e308597048c0948e47011237ea0e4c1230252362c6c2808986a206f405c4087810e13ac03580f90112399c0e48203805e413a0e4c08900a203e400381230252371c1a780c5017203dc0de8d9f1bf600d40c1c73f00dd0226275805101f240aa043c06b01f2001c7068e27022a378a035c0f9000e00ec043804b00d6060c03082cb011207241018d591c1a372401884e900de1994823805d1c29080e07c803b03060184165800700d602240e4830d0076012c04380f900de199439d86cd03aa00ec07c80611bb5072601d804b010e35b470c8ead006238aa044c2030112072472f408985e20222165c2cb061b00c437e42cb810e00ec035818300c2001c2c38e6f059607247998e1881130c0c72a82dd05fa022471842cb89d20bc404380f9209d092e25f82a6840b441c75842038392397c6b083031caa16246be41c985e20bbc748418380d63b2c0359121023b1624003406b8076001c031806b01fa342c69f406b80760194035824500c609340f0804b002203e40038361035e047470c8de31ab2060c70441af8612092a08ec03b009604747568dfb1aea391c0c1c2fd093504766aa90630076012c04390a90d5e4264037811d03ba2d4c33582fd1c0505ee70c8e210dea38220b3c309011104766cb82fd1b1502261a5901a80d700ec0318065010e03e40358e0123d2022403182d106c203f44d04089a3d20c0c1b08e1103a63642035c2450076018c126806503c2012c0438123024a266c5668a4701fa0e5c1c8839b05b20dec80d8b6716d22dbc5b68f550882118420184830e621a1c230844100d6199433a8b6504b609dc09791c30112031a07cc007023a03e42598d33022a065c68c411d81f2066c0ca8df309b2045401d801102e503e607c8115007600442678172822b011407440f982ca06540e4400b8016046a074c4d9037a05c2062c34f20e1001e69b8e9501d2398c02980f91c86001c6fb8043018a0b7408a819500e1045606280e901f20c5c7318e4305ba199c3329003208e42fc8638ebf0be23b0a074cdbd000e37dc0748e7f018a0c3475481991d2a03e472182dd1e9e01340b34007822a00440228006822b031416e81151d5203a473f8e95061a398c69b8053023a36f407c8e43078617c432a8182823b03a473f80c5022a3aa469b830d1cc6014c07c8e43006e3a5416e812302523afc85f86f30cda01b406f83a10166021a08acd3701f2390c2858159018a0b740938129022a398c14c8ec5005a3a547c2804b1e9e36f208ac19b09d2014c07c8e43006e031416e90b300a603e408e8e4281f303a473f80f91ae203ec0f540f981d239fc0628d37061e3aa40cd80e91cfe031469b80310612398c029830f1d5213a416e83fa818b0454062817b1b36018c07c417b9a6e05ec72180e91cfe06bc06f80e103d635c20d7c0bd035e38740bd8e43022a00440748e7f049a08f412281e1031e074c4cd80fb038e05d48f38b52835f031408a806501f3398c69b82ef1d2903160bd8e43022a00440748e7f049a08f410180c501f6071c5ac817523cd031608a80c500c2366c69b820302f6390c0748e7f03d635c407089a0818b34dc0bd8e43022a03a473f80c51b3603e403181eb1ae200c40d740c59bb202f470e8d370406045402580e91cfe019c10280df01f635c40e980311dda01dc0628664840b34dc101817b1c86045402580e91cfe07ac6b8914706c23aea101cd3703363aa40bd8e43022a00440748e7f22b6093411e81c7032a44cc6fb417b822a004469b817b03360654754913f1bed05ee08a82031a6e00dc0308d9b01ce0194731817b009603a473f806f0cca411c8668ebb040a13a48f84205822a080c0328e6300c2366c0bd91571a6d080e69b8037040606be70e8d371cc606bc74a42039c3a34dc0c7803702f6045402580e91cfe093412280631b3607846ec81d301ce01bc4e4866501f6031403b8d70835f063c6a78dd882f7081469b4115800e03a473f80fb022a3aa40748e7f03d6390c25f817b1cc60d8475d8203005e011469b8df705fa066416582a7065e06ba165c0e91cfe07ac72190030e921bd2101c1151d5203a473f817b1cc60d8475d84e5053207ac72184bf024e048c09480b11d8a00b41b181ad1c3a05646cd8df700ae0774021818d1ba107ae023834d20e105ee08a8ea901d239fc0d7834d1c860b8c0748e7f035e0d34721832f022a3aa469b84bf09d200dc0bd82a6835f093411e8123025202cc0098045038505ee02986e9023b411c8a541159a6e03a473f800722b6390c0928037224e3874028818f022a398c17284f720ce2b4482786ff01be1ac40be81cb018241f46cd41159c3a063c0748e7f22b6390c126824506c60d846cd8ebb03d607741028b6681d334dc7e58129022a35c4326804702460934165823d038602e41978df7032a1dc46cd804d01d200d414b8d09023a091403786670cca19a4352873b0d7a1c4c2798e6307123b1470e81e1213a44140e98ea9093205ec1018201061605a4103825904e606bc53b86d1086e1a140974ec5824e04a40ad8065005913ce1658df7006a06543b88d9b01d2413c2798ec30bee3b12326c2cb1bee390c26680430ee2366c32680df1a6e0bdc026902100de) (ReplayFast.packedGroup 6 0x5940c1809282ef05940198d2d096603e40038123069e03141b181eb002600bc0228d251a4206b46898d1905c244a2049c0331a7634b425980f9000e10ac2108d2906de0a64762802f008e01146908d131a320bcc1e184cd0552400c3a486f50125059601980f5096503a60748e591caa0bcc71840e981d238e41738e3481d30b8416f8e74810f13340434073899a010c039409382ca34ca02fc05f0125021e02180e880e7132410b912e8097010c26690428067001c21584210066345c019800708561084025803b00c616140bb837480970a640258ec5010e018c0394087800e00cc2c2842b08420dd4003804b010d060e094812503be018406e417b804241a20bbc0070b2600ca074c2a71ffa410a025c0070066012c074842b084230f2074c0070b0a00ca049c4f71f85012e008803b0066001c2158421009605dc2c9858506ea01ce07a82a480970f6c0258033002200ec0228047005e03e40038e091b56378c26685931c2203cc0398667200644b470a406b81ea0dd2025c0110076011c01980070b261aea019c00700d600cc16e90c30a2e00cc035800705ba430c0258e3e810f03ec062404b85f63a42019c0f9049a091409481250066024c70c804b1cbe021c00880e901be03cc0738e7b1b2e0d940f180dc81d313dc10140878066024c70c805100d6001c0bd80e91be5012e01980931c320144035804b1c7e00dc07c8007024604a40c1801100c6021c0bd8d9700de37cc3338665037a400c39d80b9220a0cbc86a4183853200cc03581270252060c6f98159008a00b20c1c06b012600cc70c80f900a2012c71f8037039201bc3339003099a060c6dc4093806601ac0258e3f01f2024c14c8ec5008a36e46f984cd039201cc748866720063ef20e4c0f301ce373473d4093809638fc01b80f9000e048c0948e5f00a607246f981bd008a02e4043832f01250726029804b1c7e00dc07c8007024613346dc81c901be03cc0738e7b1b2e0d3c1b280131d5a06b4277915d208507262668053006e03e403786672006060e8968e9082f7012c71f84cd006e03e400381230252021c03790070cce06b48018f2f0171021e06f80f3018a39ea025c0f9000e049c0918129052e011c1a890c3017241c40d681bd01be37cc01a80871c32056c762802d1cbe012c030806f1b2e375433386650d4a411c82190cd0e56132c7568eb50a7a0812043c03501be014403786670cca1a9439d90432152126475687371b2e03dc1b58318806701ac00381230252021c187817b005e00dc01a8033059636bc05c81af061905ee187808700d607240bd842705320b14762804717ee38d20bdc06b010e0c3c0e4829901f205ec7628047008a38d41cd80e706c6362a0bdc06b010e0c3c0e4818301f2001c093812902f640940d780751d063844260841882f7382412580511b16039c0bd806e835f135c895417ba3d205ea0c1c007059603e4008804b00ca018c838818301be06bc0378e090e7e362a0e4c30f010e01ac07c8007024604a414f81c907f60044025806303060d3c1b080c50172037c0d681bd00de401c6e0817a8307060c70843fb83920c3c04383fb084f0d84708805101f20d841b581839b22039c0c143fb839212fc14f830f010e01ac07c824b23d20fec026817b01ce01ba0bdc66521321cec3a686cd02f50fee6c383fb083301443af424b817a0a941fd80df01ee13947088051110d0726187808700d60724073824b1b6a0d8c6c0424b884e037c14c8ec5008a03e4003812301ce0fec20c84e50e921d3485190030d4a42641e1824b00e2004c25781ad06c61ca403a442786d60d840738d9088331bd41fdc42b0842106421386bf203d0e6e6f384c11c8e1394857430f81e6072607c8f9f01f21452044c4eb0a21021e0358007010e02240178037006a00cc0e4837b061e0d446d7430f824604a405c81bd0936379a0e4c007024604a416580b9037a36a2044c0f9000e048c09481c907360c3c06f80b3018a02c412581ad037a1bcc0448074861f0e6c0e4830f07f5092e197824b05950fee07c8007024604a472a834f018a03dc05c8d8f035a06f40268deb00de1a74394439b839203e407983fb0cce01bc0258053009a0e6c07a8d8e87f703cc07c80070856048c2108419084e04a480186a5099e0fec820832f017206b40de8729061e42c2267c37b000e126e18c90c287f703e433941c9800e03e40088047008a126c0e4832f01420fec801824b1c620b2c6f380f31c4d126e022801101f210ac2108419084e06b404f83fb0d4a1ca4858830f01ce03cc6c2836500e90fee1cd86670dee01bc07380f30d4e363c1b28e54873704a4092805300a201347068d8f03be03720e4c045008e03e4091801301be07243338072839303e44459003061e36cc3738e5881131964394408780d6021c06f80f9000e048c079808900a613a40e48e83069e0314009802f008a06b46fd915d0e51072627480f9000e048c0e482cb20e2004c0178047008a06b46f384c123e50726274805301f242b437a408981f2001c0918e671caa0d3c06281eb002600bc0228e31035a37ac37a901d0e51021e03580f9010e056c0e4830f1cce139404483899f3e1bd2044c0f9000e049c0948e31052e011c016808900964582187c0f923ed0c360de807485970d3c1a88e348393056c00381270252)))) (q (q (q (ReplayFast.packedGroup 6 0x154c5234f3387720fd2797cfdf05193c6e83e801120e53c66364874a9ae311e47ee4d559aaa35c277cc26903bd3bc61348fd69ddb15541c7859e9b23460c6c884b69d973c640cb8ef09d530a14754465f8106197a14fc26908860a7a762c7870c293b0e3bd87890a2d3afe1668ebb88e20dba75ac6870619398e7318ef89b0f11c46c3424b88ee0a9412586329bc7119414285170232378a758c6cb0d09197e32f830c9d5b17443154ea9834e07847f780bd0ac23aa47df4229a2e208a2754cfc723353a561e286109d07069c723c2871c8d1d463ac87509cff10fc19c86129ccf40dc1fa4e639de2063478c428b8516397e31e8dbc8d4311348b945bf8d4216fa700ce011951395612e86109c8f15f48074dfb8ba214f2312c5611bf508ce11986249c8711c43354e3f8a420c62718c6410ce505f62aa81c4816f02dc2b6817c9c570b3c1894d879b0e0fd2713c141169938867ee864e9c3b018428381e29c33174487c4e158ba242326dec5791b79384631c90089c1b11dc8dc4e098aa2187a701c25b03bd38065d5817918b537ee05e91b89bef011c1e94df39a761e4a6f5c2cd06e5379e1bf82a10681378e7e3813a9bb711e42be80db237137660d382890af606bc03085071fdd37562bd80b69ba309e47f04dcda336405c7df4dc9827e053a6e3c471237135a62338d689b8315842ce4dbd88ee18ca6cac0d71b2936e62d98db58762423a6d9c4430c2508ce11981d9044936be140813c9b57036487d4d9f888609a46cf812c9b5303041408d209b3f3fb47e94d9b874215542cc4d97889a353a6cac0d300593646195852c987b11341558c3d07a1363e5f281f11865362e0fd8b889b0f108c1b7406183c601840f34d85808e0c6a6c0c1f71afb07f45df406180c23d9a6bac1ff03fa2d7a6b8cc3303ea2e226b6c5210c7a16826b5c29705320c426b4c0c1027904e608c81389ac30a6c78d4d59808e0b0a6aac1ff03ee2dba6a7c2ab06a5350e31e9008864f06ac1934d3f84e63f8269dc6e5051934de7e98d258b660f5a690c4650279347613b813c9a330e2c8504d1388aa344a68bc26b015e071a689c26b015e04d2687c26b015e3f92685c57d06e9342608c8465027530f6211835297ef0aac1eb456f8ade15d425b4b5b872a1682568c47106e9291e0d381c28aef0b341fc45718ae215dc25b488b8c0a40c2213c46b084d0476182811c910f13ac5ad478384ba478237cc2e90df11dfe17a8f448ee30bd4829476585c64472277c4db09dd1d5e272910e8e7f12f487b40c58996031239bc3b923591cae22991ce8dff065c8af46fd8332389a37bc05122a11bce020912c8dcf015c88246b582ae1ad2106c157041906960aa81a48ca70554329432385260c8a361c2930d851536132854c8a7b119c29e451784fe145a279c46b09e51b36235847a861b09a418642a588ee0a92165c44705951afe021914c8d77115c8c4416f89ba05ba358c43b22fd1aae17d90be89930104264469d84ce462a33ec191213904fe23c813e8ce7115c8d9466b80ca1dfa0bac04902e919a63c484670a7a19962e883f68a9b11042a6465988820a347ef854c8cab119c3bd8fc90f1204f4326c1d7233514f614286268a2f118c3c144f3864a0e341ba44ef857611548e341df8882077a09fc28701b604fa267c50507e20b6a259c45f090912be22e84370909126e2bd863d016d12666b58d69085911ee223838d092d10ae11b81c2884f0e641fdc375082a125a1e6c077007219f21cdc485070f40bc313434f88f60a2c318430f8af202da186c443025d0a962c085e50c5908162aa81c6837b08140de863f1969081615281bd196a11b410242cb864a0e341ac42a5837a32d4236828918560a2c59289f5018209c4209842f0896111c2248a9f195e32dc0468269025e1a147e4813d08ca32cc2f383f6853f04bc34787870c2508161cc8496839307241ba41bd93ea0a2c11b847d053e11dc10281bd070232bc22a8134853f0a2c813424d8aba187a102c47d0409092e2bf84b6840b11dc65a8245040a10cc2188435086e32bc6588cb7079a2a7a102c28b13ea32d4592846104e20a2461580c10407198c09e41eb871e42820efc08d025d06f65928271051230ac4fa80c1196a118409e8fc90e5e06f44fa828906f60e04657857923720c940e4d07d00c60dba0dec9f5051230ac0f88bdd015e32bc2198486835f0a242bd862e83071794864417d851611ec05b86310ae643220bbc037097e1d920b2c0510d99047625f9119217d03e6226832521a5031610b816881273d940be405f8716421a019c5c90c39001e019800700be024c6ca40338066024c694805f1a1e34b425980f9000e34cc17f80c51a4a0c6402c84e9218641948848d20818b00cc69680931a5234cc17f805f1a1e03ac25980f9000e048c0948299018a3b1468e81d320a6427469086ab06a21af405c81ad040103166968d291a660bfc2598011008e348468990530786347485184e709ca350c69d857d20f1024e00385930066017c69684b301f2001c699811d1a7613940498d25035e0e1c6904093885610848c6405f806612cc003805f0022024c07b80c4812700cc02f80631a4a34b40308d1d01f2001c69482e722261d5a02fc0331a5a12cc07c812502ca41f40e581771a52024c68e82a51a4a0b9c02f409382ee) (ReplayFast.packedGroup 6 0x9948e34b199632145c598520fa41e246c1ff891691bb246c46e89251bc620f2907c403080a2512797cf2f025d483622f846108ba2d2a905c41f06e144f6060913ca413117c23089969fdb3fb4205504984ee4122903c66b06e536be0608dae9dbf039c07180eb1dbd481623883f49db303cc0788ed89337106c4cd40b18036004405846918d22121a901c509096d480666483ff199d47f65e88de317c547ee23086850d0e3f2439891f7827a03ac243515d808e0afa6c8cad105b535661a88d58835712dc0d58d909ef73bfc8ae8f129deb3dec78981911de947ce25582daa3e3108c20a83d4a3df2d5c3c851ed870e121a8b6d16d0e5d47ae22f9180933304fc4cc4ef38312065477951ad82b246b28f4c4570c41479e13c888aa3c3107c214836ea3af406c1eb51cf886a10dc4bd51c784d22f9a37fc3030dfd470e21b843312e5470617e8f908cb3099432c47c18f820df43dd51b384b604ba8a1d1431f2e0b947d351ad82ba070a8aec2e31e0d450e17882fd1f152b2e8a18acb03fe4572565cacb12fd466626c855ea32f3d0c1ab51918a1215028c6c4330862283a8c5c1b700e9272e4e589f69ef7063c0cd8f7aa3131344160517f886a10c466451779556330c0468a00956f10dc2198431156d45ce2198431125545c642a81fd10c1452620891488737117c1cd516b88a60d4a8b3c45506a5458e593916195c6153451a515f814200b255dc435086e10cc55d515d930207e48a1515b886a10cc50a5157870232ba55fc435086e10c455f51539926342466751519f423eb41788f0ca28f135c15d4d5989ae356289cd139228d3dae12d825904ba29b2348c69102753d6623091c102753bbe22e8484831b3dac777818d03323bd2777ceef03263d627b5cf6b1e26062c7bd43f187e20d9a565c1fd1595272e4e581ef136d453e21a84331681453621a8e54a29734244f3513383e230c2864c1ff10e1337621a843319812d961c18cdc96af1c34243499993322d948648b569efb075c0e98f7c933344cc4cc5149882a0dba566d14b229207dc0ff8acca297260c4c481f312fd452657b81f5159d451e5678af703da2b8a61cc1f718712b768a38add03ee26028a3c1ef03fa260a8a2c46104ee080a8a1cacf15c607ec4c44ad395a60e044bf422584e6089289ec28121c92d5e89e8b5698730e0c1c08c3896cb271c5b281fb1769434613d90d0a27b07b40f8899e99e310d4219843119e144ee1c08cbca27344e456681ef159544e60f981f915b926b623082772385266e2118378933326644d681f9133544ce0fe81f703fe2d4a898c45d07d526660f781f3133143260fa81ed1365416683490591a11172e2e185caa1570c9405383910e4140d622790aa8c3f0a9423b861f0a8a40d2859c27904ee2d3a30fc61f216608dc3184657823e042c32b90689b6709a43438fcd061a36cc04190c8839f41a43428fc90da2073c7df512f876219a27f3cfe70c2544b610390cea25311448eb512788a20f4a108c173003a12b410851238046007406e511d86d60d9418851178ab244362e3861aa21308dc30e5107840e089e13e8226a20b047c0908a3ea1f7113c1e841078232041a87ac45104d602a409a462b84fe18aa6b4c2831ad10876103821ca1e711c433450e984ba184a873c5e3076e0fca870c5e30bd2460a0e6c1cd04451df6282877ca1ab15f42cd50cf833e097c35b4d178aaa345a126c26d04991b86103827320be1b8411250cd84da170430e507184da094a7ebd0711fad0876130821d20d1432e2f390a4a19314bc0e2421b840e086a356c4110d59407e13c901e9e530eec2d84f119e2203c40798ee29e233ca40768f109b9b3f243c48dcc8c57118c3154eed8ac23bb2862c5c91fc5426e84d8fd2a17f41a47f686b09be709a46f94f199e3214ea85dcfed1df100ce2278032843b042c10e42158ef61a141308fd7042a3f4a85bc27304f232aa0d9c1b30da142ce2ab81828d8346643605041852e0a6c820872a8aaf114c2ab85c70c31187e229861f0c3a15142ab9122a15f13ec25b50ad88a615440f550ab8b92186284ec639061d426e2d98fce9f8f020c7e346578d0a1a2436886c72321041e13f85d920ea145a081c103020e195a841c1c320ff011489f50798a5e168a838c2171fa541a6130843d021604b27ddc44302163eea831c6df20bf09cc1464feb84d2110c3438fcd1fd537361428dcc9a1309f46844feb861a3fac309505b8cd21a1237dc6870259012602486fa9ff31a243638218844f0464232822722e204ea10ecff90439172e2e584b69d8b110c1348ec50619415e0e381c320a7011489c504f804a005c059504d853a0a5c1e84fcb9f961b72820c027003202c2818c467050a04ea7dfc2851f7d40ae2be91b8a0530b34733c4711ccd40962b080bd03c91e063c081e4a0430aac805501f9be618a280ec15d02b6078a80bc32b21a5403e8b882229fe3466c14284671fe118ae2ec862a843f09fc233853d043e04ea281c1e703c2140c7b34d8f8af20dd249ac3b9085924c64988935005936066c08d8e846b1a5c11a4ffd83661ada7eac5210b313f2e3c4853c9f8f14bc7e1c38f226108ce13d87890d9608cc3684fbd808e420a7cfc1f117c93e167ea8fd29ecb11341a94f5588f246e2762c68f1d893d3e1ca8e3e9e8b109420b83d2948f)) (q (ReplayFast.packedGroup 6 0x5fe7b0837082a7411c39d829102a605fc27b85d50bb2192c5d78531173d05de0208093058a394c2c591e08083024c1ad81670c1a182c0ac83e90082134c433804109a61bbc049816702b205dc306860b082e10941ec8e871bae0f1c434851c80830fa426286ef0082024c0b3849909d2144485187490786400c88a8e7889330fa4049835b058a059c73e8335062a2e3a1f4c6ef0126059c1f48e811b7e39f427490a3078639e21f4c6ef01260b140b3860d0c1605647a2850b09ba126434183c3172221a41f446838c1a182c74985190a42218c25b44998852107c20b842509d21a0c37c8e97022a1262285c6ef1e8a024c16281671736142c1888b9107860f1c74f4b9b8dde3d14049835b058a059c5cd8e25078e2e4443483111b7618343058159022a136428e8d6e97370cdc5cd83c71d821d942c28eb29c4b3b0408a8d7a90cf0cd45c788670a39375e5c883c11cf1372e29083109b7f16447474dbb89a6059c306860b02b23b046dd84b709fa13e470f91131d7936ee43483c11d2d1aae037866720061aac74b4d1581260b141884765858a478228ec51d096d1bbe049835b058a059c6db86ef06262e3a377c335066e36fc08a8d5087d3487c25b43e38a4235aa049c093040b13740bbc60b0c0e3892049c20509d20f8c1f48167012605dc2898747208e01746e54177840a0f8c1f481770dde0f046a046ef840a0f8c0b384e920321d92102c2051c820f8c1f482c502ce3d146dd83c3062e2e421f1c60b0c0e38f41028d151c8234d41f481671d660f0435586ef20260f8c6eb4d159a2a066c6914d158c16181c68a8e3d89ba38967a285ce9a2b13a425f81670336350468a8dd3a23213223a0d0470c1a182c43184b70a0e419c70543e987d23a842fb8ea68b272e5c5c885b916e50fa610282c5062e174410282c502ce107c2128e9307e634c46e983e903362e4a102c52124921d04269858d02ce1834127860b048e05642cb859310c612dc27e81e3040a38b22c9c5970b2613f43aac18f1c59164e83f85928e8316342cb8ece8b27134c306824f0c1608fc0ac84b70b2600640e38170840b07545b3416785ba1d04102901b02ce1d542cb923e8eab1d5417582e51c6d1d5669582df1a45059e16e82052036059c3a08d27249a38ca1adc429082e0d5408a8352840b1d0483f8429082e08140ba83550b260d6a102c24f047e08123a0c74102ce44ac69a474182ce1bdc178c2f124511bde7128d2689bf412c69582f11cad0bf617e84df1cba0b7c73c44df85e60b8472b42fd9c6638dc1738e3c82cf1d0417e925302ce3904929815909be415470d8175031e1d520b3c2fd05ba0c0c182925103360b140ac8e3d02ea137c91c901b035a41542718501065e3c6474d923909c6143c028901b065e05d40d687490e8e1d4c39d86f721b20b146c98167248d3c669228e230a463c64920525185fa12ec0248e371c8a1654729474185fa348c16e92531a6a3da4695817509be093c11f81670e82071a17ec2fd24a6494292ac2f31d25494e0ac84d3215d494669a82fb1d250bf617e82f91a6148a61828e5ca407163c739509f809e427a6d1c3631b45442e01b9114a0ab1834305829924053ee621a92289c4b0bb46984dad9c2e0a6417e860d0852094420f841702b236b4714877d09ba389488586aa9b5b139c3418dac9ed30bfc6984d938cfa42a47428e5706d6364a357c4bf0c16181c26e85cf077e0aa47f9808889e314447b4876886cb140473042c980a20d94730836106c63abc6cc84f12152039c3578fb921320b221b2d11320aa0d94757512b9cc20bbc7494755835a48e426f80510a023abc9288d6f225639f40798754a4a348e42808eaf035a0144076875486cb0d946cc524f892a39e2926c2f71cae492e2cb8e72a493165c6a450af8c1a182c14c90aea48f0d8c6ce52459c26382c70781671c3d48ee28092392475490e1b08d3ca13f0bf484f52418976143a91fce5305ca352291ed23d1c7a0bd473c523d85f20bfc71b523b86c238da91cc60d0c16056414b84df096d0a8e26183c1066a0a8a91acebd0dea3912875c4e909d6383a0e9c5871ca5024e25f84bd1c95015e02b819103a6024a832c2df066a13148328001054d024e2758092a0471b7c37186871f9a1c343ba8fd29e170c948114f039e0648d47854f8fa1d63e947c782f31f5148d67c782fb1f513c0e7818f1705ca3e72781c2e105de3c0a875d0eb1f3a0b7c7d950eb858a0b9c91a44078aaa42aa1f1c3e3080d1da6028818f00dd13de27b87688de30cec01e86f121d548de17982e71f1d48d67ca82e11f4948ce1ff84aea3df117c8f79180a46311141e8522f884610541e851ed88be47b2916c2a1080a3e72915c4451f9d48a622f825d244f09e4912c4871a7734ec39c461f8c6e187a8e7c2890c5d25ae12b896aa38710dc2188975239e470c911c5512443190481a521f8a3a0c421e5c6b10b720f2a8e3c261025936466c88372a22f0a0c1cd477183221dc2794c25b238d04e61369116818b09f409c403f807e0312107c20f1e5146fe23391be8db309fc36c500185be400260fc27f183d3cbe12d8f2e8cab09d432a516d88be45b4242521d84f209d41398c28a3230a640ad9190a4373bfc17a8f12a433099c308521784ca04ba90ac45f08c22b6a909cdd1081548462058a60a38f) (ReplayFast.packedGroup 6 0x116c22e891721e2246a20cc2a3123a110c20c835b090e11840a2883c86b70a5c3988fcd1fa616cc1eb835b122d106620c849f86f609a414b86871f9a0c347b980831cfe14bc1ab891288330a8c48e8299053a1a4c3988419122e48cc902891a88330dec14b829d07a60aa614c91490eee15e405e80cf124a3efc41e42a3829a0a5c14e84191226111c18a84950546402c48b42a3888e0c5415382a91d463a9c15144198f7609a40958019052e009c197808d03be02cc34787871fa616cc20c89170c8e3c841548f2c88330a5c14e9230878715e41b7435ba17e23120c7c3bf086a063c90787310326121a18ac29b052e47541aa852f0593020c14f42a987820f0c6cf42a7852e393c72982a3891a3f72102c29b052e0a7422683d11eca0d542d9852f01063b120c9c45b23c9063e7e68687052e3f4c77885b3078a0f5c48b417f85320a5c18082ef1f11059e1d08d6a81ef1b9c24f853a8127014c01a8fe880b30cdc7a6405780860aa2020c5e907e500f61348fe11ee5000e024800307b60104001925301ee00f40b380590976024c705805700a236343af836b1c91024e01e804102ce03dc001925300b2442c8018749110e066c6d640599c82386c01b84c5066a03cc04982a68083000c92980f7007a059c0208e451d5600dc25f80591c3e054e0c984eb01e613c202cc04102b2182c30680030532016475e8501096e137476080f71c8a00dc01e81671ec205fc6ce80f3009a1aaa02cc0410006494c02c4041831e000c929829901ee00f41bd835b02ce182c0ac811509b201048c190550a02054c19b8d6f1aee356c25f841882a7056400184d920aa494c07b81671c82054c70580510e89063e0019253007a0dec18d803d06f60d6c0b38b8f02ff000c929829901ee00f41bd835b0c1605640cd818f1d56386c020816f8a12460a001c0f7007a0dec1ad800302ce38cc0b78e61062a05fc73281151ac60cdc0cd8b8e82ff000c719816f1cc200f41bd80f7062a0d6c0b38429083e0cd48858b8f2006064c3a48e0f02fe1d5c734416f81ee000c7198037007a059c0b78e65098a0cd415386ed0d923eac0d690d9040a39a207bc03d06f6000c07b925323c208162c58e7282df000c92985911ce503de0018d27007a056407b8d351a72348c08a84d9040a343482a84e502de347a102c299007a18343058159022a136482a84b709c614046bb8e2302df06443bf41538532183430581591c8a392426c8501096d047615190030e92443a07bc0f7007a059c69a8d3d1a460cd408e910f0e961c4c0a98d1f0ee20dac68841539ec234440758384823b34d4275816e81ef14bc02cc561007a0dec2ce403d800600f402c8d3524a6349a02cc03d00b2000c07b8e610006492a07bd253007a01640b3824f048e03dc0a982c91c3503de929818f02ee386a01ec003007a03dc719923b1c9103de01e805901ee000c921811c81ef00f402c80f7000604769018e6881ef00f402c820506c23b241ed8e2309d6047474d403d80b2134c272803d0976059c127824701ee348c0cd85110e8e1cec0b281531c1505960ea816481ef016426984e5007a12ec0b386f101ee34348298d412232059c69890a700021d7c0b7c3db1a3d03de0b384bb0de21584297803703361bd43a4874d200642640b7905301ee13dc0738da302ce13241b18d8282df059c127823f038e05bc6bd84c91aa113de1ca89a081ef093c12380df01ee1da403781e7009a435c6c444d38006059c71984d30dea1d3484c8d27213e373a269c0030336349a01ec003007a39942ca8e7281271bac3b4403d82ce183430581590532494c0498e411d56045426c8d6f20aa12dc01e8e1b09c6140475781d51a6a12660c780ed00a24502049c36101250fa68538ff3207d024e12782470126054c0e9c19109ed024e049816702b2391472484d920aa382c3a280511a45024e14c81670c1a10a4128841f082e056404992350dea045426c8d7720aa1df401e8e231d9a1abc39f8ec881271d1c39d815901263af426c90551c4619f41b18da081271d1c39d809302ef093c1238153a01a435a049c0930b2a387c0ea81651a71024e71681d502ca352202cc0031cae01641ed8e1280b3000c72b82051d0e38dc9298e7d09d612fc0b38dd31b6d010630686072331000e001809300b239f4020819b1a55016604982c523c2000c049858b1d1d000e0bb80410126059c0e980590b0a162c0a983350006369c7b087551a91054e0a98f611c3e063c69c405982ee016419a83370a163aac08a8d6e80b3074c04983e900b204546b7849909a6353202cc1d302ee01040b3850b1d56000c6cc8f611c36063c69a4003898a0164075838520021c4438780030ea6400c823867520ca031c24f81ed0a75142e0e98093058a10a420f837109a701047b084d309ef066c68f44d38322010224cc2c50852107c7e843e9893205dc049835b02ce020c127823f038e0b141f48eab03720c445f5449982ee074c0b385871d720fa627484bf1d3105de0bb81d3858a024c8f0417782ee3d847058041031e348a0bbc09302a70b14214920a8083024c02081531c8a074c3b24153812601041ad81670c1a182c303860902b214bc0bb8e4109d212ec288874707d2218c2ce84990e82418472681531c1512660b384170c0e109426e83d90b26392a1f4c1771a29))) (q (q (ReplayFast.packedGroup 6 0x1e347e684350c26099c41587a51ad215f443d476588be15848cd8629050615f44174763904620743f587e3086a099c7f3919a82cf0dec067837b054e14bc2aa876302ce225c3eb81fd120d059e21a81670c251d8e2aa80210ef61e243b1889d121a07bc6ed88bc8ec7158422f862904f20a0c2be88a682cf09741338882805716141bd82a708fa059c015837b05320a5c3b1831112411d8e1bd8383019e1f5a0b3c4370b0a161c1bd82a70042158414c82970ec62594426828522da48dc0b389208ec711f401546eb82561bac0c9919b01d21e3444b8687242d029614d8297014900ee07a803a8ebf020c07e47578006070a171c299052e3e547d282e31f691d5613281b9025d064e0c989648ea7241c8f389648e8b117c23088528e83000c127823f03851cfe14d829708aa02bc1aa40a588aa0292388c4370862202a010c63d0041163614d82970b1a16148b3402188ee008233ec48301bb1c2c3994027817a0dec8a24021a33a0a64010829b004e03721e1c67d049a410206ec57906f20f0c18780dc8dd71bac3f143c3873a0f0a37cc55123611bc621a843312751bbe07487988dd703a442643c385320a6c23b83c28dcf10dc21988048d5f154c35d46ab8aa21aea348c299053a11d2345c26d0aa6186a341c26d210119f61d282a788a60a9a18bc299052e01a418b891c8cf30a6c14b8455074a029605283548c970a5c14e912681f7115c07d863b84de04d223ac47507e917567ef812c8b2714842d1451184f20e6a246c5d107f10616034848d0309123e3fb88230a2e2042246c48d00d2231442d831303fe1eb2246c48d0b260974074851120be1fda246c01900d20a5c14e891d01d212344009127086a123c48b85978e623f34358459384ba14442c98435091a0a5c14e91270b2e21ac434845d0d621c7428e459784ba47fc0ff814106261e7a2c9c01920be238a288c019052e0a7436f8fcd0a22164c46991270d6225222c9c5110dc61c3436f8fcd091a0a7421a8e550b66423c28e845d128a1ac4467451d890a147424345118dc61c3424680e9003201a414c82971002205c408843508ba1444243451d8546483a288c37b1b95123e48d920f1ddd1236074848d0fee217c0ff81490f651236246825d01d20a5c14e8511091e208c893894f20be1b7c7e686b111a9144612e80e900320a5c14e8817224e252482f86df1f9a1ac4469448f88be097424744f78702121a247d05f0dba1e248c085d1091d13c62e891ea89b315f44458283114d134e0348185899223aa00cc0190a420612153c29b052e468a0c9c0e91045063e224846d0c76125a0c2c299052e00641c98310803301a40c28019054e181c490818f0296200200cc495004200640138123032620043dd838d122602cc0468d7e832703ec01d418585320a6c235837103260084013814d028e061224fc2071f7512463b18679018d0c56234849680d301a414b8299062a12442cb8f028923450c177830505f63e3218ac0690922165c18a849e89230a5c14c8f02862b0a6414b831505c20bb4780417f8b921242034c06902fd127e14c82971ef5124614b829d21f5123e14c829d2249123623b84d8862b3bec17c8f08854f0a6c14e82a682ff0a6414b817f1dfe3c1c16f8f0c82ff0a6414b817f05320a5c7c882e51f410bf6230827d0d21064e2358d6081d3063c015819305320a5c17e831501d20dec24a84f705c239ba17ec19305320a5c17e837b092a13c41708e72862b0a6414d8297053a0c547c782a789221234216419385320a6c14b829d054e0dec7c78493091e0bf4074842c805700ac0c9818f00d301a414c8297093d064e0c9818f09a60b7c17b82991e0d134e0c9802b031e0a647d082e51e19064e01582971f220a6414b8f8b031e0bac0c9449f893e3bec1738efc893f0bcc1708f0483270a5c77f417f85ee0bac7c5406985f605fa015c19310de127c1ce80190056009c0108931031e04ac14c82970fa202cc04680691dba3b8c76d82e30b2e3b8224fc19310de0e943e881ff12010d6e7f6854c83270e3c1ce835b06f6110c095860f00320a5c01380b30326116449587c71df2023434385931abe35743988fdd08b6121a0c9c0190256009c1ce80b306f614442c984d308860a5c24f81930e61134e0c782690886134c0ef87310912121c201845f0a39164e1bd818f08860a64343868f0e621e1c2448f7305f20b8424f833b1e46165c792451186f6063c22185110e6212242438403081a117c24f851d0a7712ec77c451d8f9a46a43ee4511852e064a285c15502ae1ada1adc39d06f6063c285840509121cc434390bf077e1eb477c838f06b5142e85f88d289ef39d424a8ea289e3493c75343178a420c5a26cc299053a352a189c299052e0c4a269c6871f9a0c3419d8f7289930e541f1449f890e116c264418f831e0e5424f44c985320a74243845d08be24bc6a5894089770234345449f87c6063a153c49f092a1244153449f852e3e5471b8e3506290c4e1cb8312819f0a6414d8479019e0dc220cc27905190d6e49590bf118d0c5624784931fb90a8e1bd83e2840b09a43438fcd1cfe0c320c9cfcd1a6d063e14c82a3123a10643dd818f06f60e0424f89130f1a1cc41028315122e452491985610af215f448d89251152064c1418628831f0a8c48e844305320d6c2448487031e) (ReplayFast.packedGroup 6 0x15c84c804b00de06b4027855f09aa3772035c2f5000610a420f817b1bca347c0cb80f31342161c035417b85ea12fc001824f048e06442c381e316ce07546fe8d3d0086054a01fc0031bd2130401f8e0b1a4605be181803502a500fe691815b000637a40cb80f30dfa38cc82a84d51c96000c6f483030a2a1d24352803f1b6104760ad816e81d3033c0748e41247a39040018de9032e39140db824f047e070c5ac40e9882e10a41a980cf00b6000c07484c5030a13840c98199023a01d42c48043032e35e4394411d8332000c17a817b1bfe04746f841998032000c127823f038618343058df51cfa06dc19a8beb11120b7c2ce8365096d064e00c841708520d4c001824f047e070c306860b09c612dc0c98df51cfa06dc19a88888327056c275923d1c260cd448741858bf6016a0bfc19b1a3505ee2628043036e47d2074c0031d0237e4755819705ea17ec00c8eab0006183430584e11d8203a427184eb096e056c70f40e9800637e402183e91d2d033e2ff805a80e306e46ab405b80b639cc0388eb91d4e37140018e07019e394c26682e10de61ba48238d49218e17e476b40cf8032016c73980711d72033c26885f91dae000c703860d0c16107c2128ea707e60f840748919096e13f40c48e2c819f033c074c05b1ce635241778ea6819f01c475c805b1ce6033c2fc8ed707c23a9a067c05b1726107c21283f480af010c80186a500ae16e40b4407180b639cc0018e0709823a9c17680711dae0f841638003032e381a038c0031c0e033c02d8e731d4e0bb427480031c0e13042f985131da61d24352803f1b89016e0018e0700b601c475c80cf83323522038cdc50006381c20b842509f617f4769821700e2394c1ec83c71192147c8574071803237140018e071da6085c306860b082e109426884b71d4e0f541e288c880b73a9c0388ed7083e109402d8e531bc20fdc1f2866b1c5a088464b82fb1a91016e03880cf0a1213ec76b8eb91c5a37841f2822100b63712067c0711dae000c703841f084a033c75c84c101d243dc3a3873b1bc20fdc84b866b1c5903a60678eb9060a3522067c0710c1a182c20f842509a205ec1fb82da80e301c42fc8eb880e335247538de10006381c01a83050332013c8b28070814b09dc12d843723f604ba04bc2d721b901a60cb81b50ce100ae00c809722bd009e013802b1e4e0cd478f402b86720cec7c840279f5e3cac19b8f9880430e5c18d40198042006418b80cf0e8a009c3978069005610dc074402b80d2006418b817f0862061405291730e221f1c015888f07161cfa0c2c185052e0a7489383e282ff01a4013872f00320c5c067874501d30a8c2434069804e1cbc0348019062e033c3a280e91002192c48b8431090e1da428e40e9804e1cbc0348019062e033c3a2843701d21214243892102fe1da4907402789920a642698019062e009c3c491eb0ba20fe4067806911b900ae0fe84d2804f009c0c28964804f163416e84d3019e214c00c831700560a640bf894f0862009c4ac83ff135a02f41538372804f006418b84d300560a6414d84711d7e009c1bc40cf819e05040c982a9030a0f8e0bf881c85530aa4074848f0d222552154c193004201a426980e90552117421b848f12421d8c1f186e306f62d5a247c193024a181c2278d70855305fc4b2419389a605140a383170d22064c2d381ff10d60ffc4344193828205140a380210d22064c18b871109661cbc3c4848f028205140a380210d22064c18b87110eee134a0c9c3170e2225644a783ff10460c5c0c98fff095d064e41184d304b604bc041812b05360a5c01081930e560aa23bec4370eef12cc1a3c3470ec512363c4848d23011dc64d681d722d902968b98711074602923b4c02b05320a6c1bd8eba8ecb095c8ff476384b610623abc0a303811d4e1d486ea8de3117c27b418b9cc6062c0cc8f82854f008415346ef81a20792375c5210b411b9e0018df11bd20f046ff46798cb6184a2c4c00323151366127875687873bcc03a4313832a06240cb8ef685532504411808d0fb900ae01580cf80320c5a015c5610056162406782a90dce1362154c297053a449c0678589005615848b9814123ce222c1428838819f0f0c33c80cf00560c4c154806912250aa6189857d0cf2162422f83c30ac20a64219837d107a2be48cd916d0f221a5c154813d017a399c907904d030a17244904313862619e6015867907860f8a33cc7c107020e0c489458980421624486458d80d224922c4c57d004222f40f98876878700841e1890d0afa0e7445e81f70fb90f0e015858f0b120f0c1bd856109b3479c26c43c38de246c437342e39ee206447ae42a7872a2492015c02b065e0a6414d8297054e163422a838f22ce0d542c38f951f4a3ed417184e902ce045403a42a78cf20a9c2c783c28cf300ac01085610cf210dc07487528cf300840c9802b0ac2207421a888b04f21ff20b3c4bf0086065c7fa402b85360a5c1bd82a700560d4c8b3835702ce44d433c802110460dec2b08299019e1ddc3f180bd1fe119e60b38083085e0dec0108561019e1baa0b3c37b02ce1bbc1c180e907c620020b3c37b0fae0e0c1f189208057059c01585850aaa14bc1bd82a70042158414c82970ec619e43b287dd07060c4449247658eca1e4434b8769109a1f5c6b4857d116d1da63b287910d2e)) (q (ReplayFast.packedGroup 6 0x108c8df42a388ba059a14ec5ed0bd6012a14dc43709650a662308dae852f0c9413784570aba3f8c0578d1909de3fea125c55d1a1d08fe22f84310cb61ac206ac5e70b82064c0da4081834e026406a8080840312442b341b784b617543b141b588e618b20d5c39321c506667e68fdb0c21064e2c0857f0095061613690cd027240142a3804a830713fc8028527009905fe0d3842b1fdd05ee2938501009505de2d483cf0b9d05be0199221047208dc819862f0ae601620b3c4310909059677883cd06190546233815082a71a143bd830d1ee6020c29782ca82a30a147e487891f7e18a408ec0bd0ac213ca07bc477065615fc1ba40e9808e356416184db0c41006600c81aa819f006430f40b78032172a049c01921c1022600c856e810f00641254073803236aa038c0191b2901be00c80b680d700640c140698032460a02ec0190ae1016e00c91dc80b300648e9405780321502029c01922f1014600c906c809b0064327404b803212da016c0190059010e23985e70c5900fe21a845f0cf100de1d7843b079500d66768ab518f642fc6724031966e28dc5858003a17e2cca000c031019e016c0008d35006e17dc75b80571cc23a4c02980031bea065401a90c705de42d201bce1b0bf617dc7598eb71d26169427a858f000637d42658e1b00a206540a8824f048e078c75781d521522d9c42c86a905f61a9485c8e4106d2148c6b790c31d5500c6021803103a6000402d85fb0bee00dc01f830505e23a8470b836109ce3a6c3a78164807f016c02181d30002181c3048b9700962e62018c0430002016c0188361049e091c0f181d3000608fc68f8d3d03aa16540e1804d16a500c637b804300b643ac0e985fb0bee00dc0188747208e00fc7508e6b00ba377a01fc425083e0fcc01f8d271a620f845c940578bee107c21283f70cd5010e304805b000200fc0bb804305e22e643038b9700970dec24a8b951f722e02021c03f0006093c11f8d270b2a34c40e1804d05da2d6201fc003032e05fa01bc003098212f46ff40318112144c2738e28805f065c0c48e1a800300dc067805b000600c401f8043000201d46fa8df91a3637b4079819b00a615ac01784b88003012c26f819700ae1d243a386a5208e1ca400080350d4e349a02bc1970a29012e73e8eab1a6a398407984c7032a0bac04940438b0e478201fc003007e430c2c3804300ea37d468d8ded1aae37f40cd872c808706d46b78d671a1a358c07986fc807f000c021804d01e600fc6fc8eab0dfa399201fc04d01e6015c0238003036e37d46f6819b00a612e2018c037019e016c0018031007e01340258df5036e3aaa026c0031a3606dc69c404b80b6033c01b8031007e010c0018303009637e4260803502a6016470f404b808603cc181819b0086181c28a874b0e260e1429c8b9680871624740403f8006012c02180751a56065c26080350e521a943a4850f09ce00fa021c03100860dac2ce40438096000c0218031009a346c0cb806900b31424032805880d33444127824703c22fb468f40598d024042026c30303362d62025c04b0062000c6fa8e7d1d5634d426380f3032a00d4821869b0d3e1a8c39d86c90d7a426410081cb009a0cbc86c8eaf06d6366407b90d71c3501360238043009a366407a907a809b000c6fa8035032a03cc026806f06023a4a025c031008610a420b835900ae012c73e8eab1a6a35bc19c80f3136e013e6d2859c809700c402b80430096013c02c8d0c809f0c0c079804e80b3015c078804f06063da202bc00300ae01c46fc4057836e06d46b9404f8b3a36944da404b858a000c03a8d2b1ace065c076874300d21a6c0e5873b0096435c709404b80a2364a018c04300061834305860709ae430c2af85872322012c01880751a56359c7428e1301da07540344031849e091c0f1804f032200c2027c0031a3e379471186ff1ab500c600184eb009e015c68d8dfd1aae0c0c0ea80310931015e26081b502de3432027cb5916a60c0c0ea8d3c8097000c6fa8e7d1a6a35bc7578e1b062603cc0da90508087000c127823f0382430c26c40378032033c001860b01d200dc6fa8e7d1c82133402181ad1a6a0bdc0798195200e024c0288e61023a386a021c0cf006e390473e9255019e00dc02180031bea065469a4043819e00dc72080031bea39f4074805b0c1a105c30384251d26010c2af832f010e1afc37687130bf63acc1e883c1196207f41c24043819e3a4c20b842509aa478c75983c1172100de074805b00061834303803700ea38dc02181970b0e3a14272804b247a059c197855f09aa3a1c1f48e788097000c03a81971c6e010c0d687290d4a1d2491e86f4807f17dc744403780b603a401f82f5097e000c02b8587009600dc079819b02a60164272877f1aae013c6ad4059800637f402c8d768097012c69e405780b603a401f82f500ae012c2c38d3c8097000c68d81970086183430384e50dea059c3a4832f0d4a012c0d6855f09aa35041f48d3080af016c074803f00d6056c17a84bf000610a420f8417084a00dc079819b00ae161c6fe86f51bde1d24858900320aa430426a86e680af016c03580f30dfa066c17a85870712056c734905509aa3b240398dc2809f1bf40cd8429083e181c4d08b97009e39a48c390d6809f066c01b84bf0c1a181c27286f502ce1d243a6832f0d4a) (q (ReplayFast.packedGroup 6 0x1904910854b0a7e187430082390a3241bc02544e387663c2a266c26f23d112d652086b1147511fe0e2841d80920d5a204c10b036d0cde1bd902882df18dc19b85c902dd0f0e12b86e083a711340e9439f8c8e0e7a18ac44506290e2622281aa866b18e419a4359889e0d62193c549064d0db6132865684671814119429d8c0e388212ac2611fad094e23186d88033022400c406f8c7a01ba0f1c39101f24484094812705b200ac01682b720890786192839115a10706239829d0c6106fe238902a82ff18dc019417d8b9238c20afc26f0c72382206dc5c904de40e45fb83d721860f8a057d1bd0839028e0d38d16805334ec242401f814e05f2003c0af09fa056400391ad038a09b4135801f114606fc014827b11b100a60ac81c5235a09ac3fc826d1206029c4778443074e23f46d987310f1a21840bf815b02b20ea4290859d0b460f0c77a85610c7a11fc3148908803f020c25a83a7003e07dc13a8029014e078a014c4b502b21f4c1e087ae803f12d40ac8028800f02bc27e80a3000e08dc138815d02b20704041852f0aa6155400f815f1166036c455415f83ee1f4c06d87bc803f05740ac8509003e0f6425a40258c0e41c2003c52f02ba05642a98555000e142425a8025005322cc1e088a0804b154c0ac815d0a1212d413a81450999007e1d38017003e00a40128937115624c413a8782800f001c45581f70f79001e003815d02be0784129826b096a09540fb8275007a1f4a12ac8b30f4e023414f41e18c12138c0f080db116507860fb87d301b7097421f91de814702bc27e80db0aa6020c451852f12060a7c3fc80a3037f1ed40fa886081b714bc27e815d02b20704136826b12061fe46d984430d261cc42aa88ef04aa1ed40a688fd01b605fe473837d090e11840a2883481b7218429083a9032e03f40a2863d017a20d47df8908815f13f405780db019a20d40ad815d02b206fc0bf81c0837f05640ae85090ff207842978083037e0a7c523890283c3033441a815b235a05fe11b8ea9082e242206dc15b002e05740ac87b509d2240c1c4817f235a071411b826b0106078483987f9061a1a142c180db064a0db41b58909237e20d21c4c7b509d2240c0ad815d0a5e105c2aa890911de10fc1c4877b1f921e242478e4710690e263098263118109562748903087e0954135861321761fe2057c4fd02b2140405780cd081213ac20b8389099b096c0ac828d0dbe36cc266842b109110260ac815d07d314243f241e3802e007c01480251e5e0f6421b8930815f02bc0f143c184b60f020f1c15b02b2078c2aa83538afa05fa0f1c15902ba413c0e0823707d102be2808159015e09742758870815f05740ac826b038202bc8d6852f09d6105c0f1815b23fe12f436f893d12c23f3428741e3882e14bc0ae835304f2078c14684090dbe3f348748e4710910d4e0a0884e83c7072c0ad815d04f20a3436e86df0f123f34314856103c60a1c1a9883f0a1f10fc874450182ba05640ff850f09d6105c3e987d904ba1404723879a8a1f05740ac85090a1e095412d91ad0aa612d2287c15902ba1424066850f0fbe13ac20b88490712144e6d984c68a1f05640ae850922fa14040ac881f23fe13ac36f8db312c1142613587568a03056c25e44fd82b621fc42a84e503e61e8c43c80cd082e209c44c84fd097b12f48ff44fd829213f227fc64d1f7d13f612c825b0fcd13d6103810687b31104797419782b60f640c481971f0513ae1368a4689d3139413685532359139e13081de89cb45c40ff81fb10fd138e13c82751171137e166899a89b3096c220812c89a70ffc7ac44cd874e256a264c403095d131e36f828c898b16cc91544c188d2429224cc46d093112fe23691a0897b1b7425ccfc90f12123a23dc64708f512d63f9881904ba12d41d388130fca09cc0ad81ff03e61e543f680cd0fbe1184189828d02321b744068fc90f120cec247881e896f097469f8610896b12c425a85cf1032201c25b87f102b605642dc8f871eea06243f244b79032201c0ad85ff0fca1fc42dc81910312065c7c044998c7e11ea24acf850519124612d842a891f3efc812919a8857118421b828d1e5e1b7437180831f921c3409e8487017a0dec07e4425886a1212066c15b02ba0a1c066441f88be18a220ec00101f1105e14483e982b6057433b43e388ae18ea1f0cfcb0ec507463c486d103a218a20e9c3a11a9d00be0ad815903a600bc6fa40cd819a07820c8c15b02b206421ecc15b02b20b8a0c8cf6f03223d6a1e8c469225d0e9e1b2814d07a21ea43e983a702961e543da87af040e3eec3e183d90dba3f2468487c908d20f821ecc26323fd0f461e883d904ba05640a581fd03fe21543f283c110b90f8622283b11f9e17cc1fb43d987a20d9486443d186ca240c460814b0ff223641038fbb11ea0f3622283cb8c8e0d821e0cdb320c50e9e0a3879a873f0e9c375438984ee09e44274379873e125a1b4c6430d990d96321844906c30e6487143598b923f3a1a9c849050e22ca19dc47321950cde2f285e100b2488219ac53f066a18cc208841d200a08ec2964335846e090c80284150a590c5e2f681b481db3b7c76c8ee701da3c7200dc01b002202ca02fc471059a017a189cd5302750bd6220808d1e5d0bc6301843b0da50b1e1c890a08587100c1c1848885530a8418342a78cd2) (ReplayFast.packedGroup 6 0x208222dc7d50976206a0dcc14703710eae7df80e3067d0a7e2c0883a83730a7c0dc88430756052c40443ab88ce048407789150c0a0a54149844109761b5c36987c50d0a1a4c1d591b31f7e020c28e41b9853e06e421c82950c0a0a4c22d812108ce1b5c36986930d0a191c2e7814d0b7d173e7df80bd08ce380c6d787ef0afa109a2dfc439052a181414986d70d0a1e5c83487aa88b703bc3f0883b0976116a2c0c4bb0f390a7e07789230296208414f84bb86fe12ea15ec4670dad004615e82bb002247ca25fc121052a0a4c21f919f03bd12c630282950526118c7db851688b705343ce429f829a1f6a077c14d07260a7c07781470b02212a14fc5cf0c0616fc07784b1023e110c25f81fd0a42191c22d829f08df051c420429f811a41e414f445b8c8e14842df827901de0a54149847b08b611bc36988290f1a1c5c6cd44bf8b9e03bc2f285bf01de051c25f85eb83ee20b22f2c14710a112c60a380ef0bc90b2615584b10b6630f4917852f059240f22f2c14b0fc10ace16692051b0e399c1db83b90b16447404482b300e1175636e828c88eb0b3423a45cf81de051c3ce45cb8b66184c2978c3c8b7f03bc0a3883689770a3c1498e03088212ea2d3c14d0f6d16362e881928b13052c0a6879681df03bc2c0c4490c8a06aa2bfd155067d140609082950526103c34c813a86f3437c75f41df84ba47fa077c0ef03be14041bc86470ae210bc0d5457184ba180c09082950526124e36984928a03116c23384650a02255c32382cd0356104c1fa450188ca05341bc863f0356402420985010f9615be0fb88ae8a03179c84943798a0210ec3018121052a0a4c0a6856b0f6e15c4485846d0ade15fc36b86851df223c422383788aff119447d8393059a06ac2bc91488adf15ac2b785718876180c09082950526119c36b86850ef63bc41e28fd28a0323dc28083890adf18fc485450188ce1402249c6df23fd077e0a6814b0faa206c482825b0926258c2b7846b03561b348048413127222d40ef86851f9236a48dd89528adf124c31f8962892709dc0908295052618142338493027a36bc05e88b50ae215bc207457188d6110481589388927119c3028121052a0a4c34986d3085e191c0d540e582420a54149840f0d321a3c09e80e5025d03be077829109260b347d485f70aed124e1c983cb029a124c3e58fb301e63c5a280c60302420a54149814d0ad61edc221840f0dae1a3c0a98ef911e103be2328121052a0a4c0a6814b0ae21a1c077850105e2110c21f880910060aac14786471f3914063ea881b120a380c21e89391296140423d40ef8d0e0a3c14a829105261b4c301822d1cb638ec3ea881b025e0c2473b80ef1a5d15c60a5814d08ca048414a82930d26342447287b10fea236c301844304ee103c09e856f8d1e038c8d943ed852a0a4408c83ed0e3e1a64684456b82961fea2aec14b100515065b28cf8896b12d4519452d9f921e2427f4527853a3ffc2734515834e415a27ec5530c7246c2274c43f0de1001e020845102460b34003432b8082114409183b12126001e00090d30656001a272c293052a1b4a25ec38d0f1512e6155912708420ecc7158056896311347e987850cbe42f220bc52107420c6a1f4c0630ef10d2e1a59146874f117c2308b46853b10cc37841e38aa6167a0e0c46b071a3d5a0b4c2170b7e05a20cbc4d500c314a40254007800e01820c9c00709f905be003816e8323001c0e04185800e078a0bdc00702f5060e003819282bb001c0c1415b800e061206ac00701a900ae003802a8033001c00c40cf800e033a05bc007016d024e00380928113001c0444087800e021a039c00700e501c6003807080df001c0374159800e0a72035c00700d501a6003806880bb001c02e405b800e016a02cc00700b1015e003805680a7001c029404d800e0132025c007009500b6003802c819b14bc6e0402f8a420b02003c19702ba056c0ac8007074e06b40fd81ed11820fa44518161082e03344848835096200bc8fc85fb0c82064446c89030b72081c47a810711f236d43fc835b01f223ba258c5ff032d10860e9842320410fa60ae87b503f21e8a0cbc3a711b205740cb80070bf2056c0ac88c102c23ddc7ae82211ea10e9e0ae81f9000d06e622583ca82bb0574258842082bb21840dc84e90f4220940ad815d074e21cc00381ef097a215a1d3c00703de105c42b415d82ba056412c825b07d221520dcc1b9096213940a487a083732094430887102b61f941d3844310da053c25888550a2a149c0f781b910ae43a420b877b097221ca293c277088612c442a835b10ca0e94230825d025e1a147e4813d0a3b02f407e451590c209dc22180831e5d12c60d680068843215443084e503de1e84066885685c7091421086328317062c171448188d211ea1afc5791c19093e21a84810d61091e2b08ebe80c302dc6da40178afa0104238806101a2005a030c1e507b643c2020c3b108e20b5c0204017802e04fc2be806106be0f340a74061848e093c030435f876211c409184511b6a434c1b383d306560fcc0208734802f04fc2be815b203a0794122824701a203e41af84b1074e005a258c2cd1c7d005e2588017057e44a40a7435f876211c41cc835f085a11440a7450f99fa077c564450981fe0154324407780aa01dc32845018836408227ec44f0b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x484414424788be10d430182950526048414286d30f1a1994313421788be10d4301829505261dec3c286d70e1a04843ce84e91081050e22f84350c060a5414986d70ef61ac4461811510610476873831101f30ab404440e9823a03e40a180e9048e085a1a6c7b7070223c2123c43508be08ac123434982921f2a10bc217028603a407c811d048f1814091814111f620dc26a8433086223c405788f6842f03a40a1860501f204740a08149042e091c1a4429783fa0a5c4464349908a1f2c26a8433125a344c0fe8890848f181409182470692212c26a8433015e24e21a4c359048f181442184d50f8a10e468981fd1119085e22f8431045503a60a180f9023a03844a8860501c20504423846711fe03a44ae81df04ba12fc36e901f12663f242b08fbf017a371a074c17d01c2050442388ff128e0454074895c822b119c09082950526077c17886de81d3038446888ff0282211c23381210c0a0a3c14a829307c6020c0748f470d7614bc08a8f5f042e3e6c30b86f9126610e428040e981c2234412b826f08ae119c6ac80e9099a0d241a684ef048e407a224c46108dd0cf60a487b6828703e408e833d0892050c8d488fa8287050c19fd1a912a5050e070851b028605243e74143867e46a442281430f95146e07091a912a20cfc31e88451baa15ba1a7c1f70bce11cc31a863d069e20b2224c11d01f20cf4224896289ab0a54149812108c2447a224c0e112be0cfc0a08850867b190419e91b10892154449f4449867a112437c892c889319cc22491b088b718dc485444989aa035219ec32f01c20a3c14a82930d7605f4718805b0c8214bc1b484390b66116c1e487190e160cf42248951045e257a22dc943045e2532224c37b06fa11241528956889308bc28d8922845f15cc02140f9823a203c0708815045e10cc21884351006202440d860701f108be3fd80e1102a116c22f822f0fc211243cb81fd03ee1fa474187ee8893038440a845b08be08bc224445b904204748d4880e867f118422d411d823a0cfc3fd44bb8c6e3a92117c605045d12660a28796867f047419f80e10aba2052224c1450fc10cfe08e80e1102a063e21888090866200c21a92231035047607084490292063c08e87cf067e05f421c433f81c224cc19f8fc901c20504423812108ca36a424c88b0867f115c14782930e0e0cfc1a2852f0d751266070829505221c6c07783eb1c32257a08ec4490292063c08e81411082048424c817d0989126622e829505221214397871b01de44c449f85d10c72423208ec4490292126422e818f070210cc1478293023a0f8a24cc45d02821e741f687b0831f063c28e853b08ba15ac24c84ba8ad7117428e86030aba23c41c082950526050424188370e5e048436b455d88ba08aa29dc0e10282211c23283ed11c10cfe0708083011e04d41358892831f1f5449c80e112ba10cc22e8381051e0a5414882930a76120c39787310e361c24898833f0ba2023c44a826b026a11440a0894b031e212a29dc0e112ba10cc22e8381051e0a4c08e451d81c210d421f89328a031b5c3838344887303842628947087224ca262c431086624a224cc603045d11260a486ab0892117424c845b0faa344c44a81fd1209126668984bb0282126441b44bb82821e7224cc1fd105111be0a0884a831f10c4090845d031e18144b184850e5e3f2414c90f91169063e218818e88b7048414982950c0610d436987310849112607083d38f9e038468988ff03fa224a1d5c141108d063e22e818e845f0a541498121223d08ae14a8293090a08bc397822d04561b5a1bfc37f1e1508be14a8293005208bc118911e86ff0ed4038436984de115c07483e2831f0a54149911e823b020c33e833e81df0a54149860508c61b5a070c0e101de04741d5890a823b0474070856a823b038422480e1023a0da4482411d81de038447d8463023e181414a829308b503be0a680e106fe23c4077811d12161edc2b5844107a624141cc818e86ff038408e8499121503be070811d121603bc24c88f081df038407788e906fe169a08ec0e1023a1126478860501c203bc474856b029a051c3db883706fe119c2208448823b038407784470c0a11a414a8293000204a447b856b028e047c21e883708ce1b5420787910d32466c08e8fbe88930a3c14a8293023e02342bf43d3851e0a4c29d41859f9a13147e940f9830a03e2094c32521a60ec4094812707a60b6487843d3805a0adc1e94185824e04a414782911cb238e416c82b7005905460a8815281c30534070403b81f20614065803a860f167c2e0805c81c312ec32386cd01c106e628080e587ca14f2070c1b901de24443df892d079610bc224844b088a24e44018929080211bc08f825d0c060a3c14a8291052609dc23280e50e061b5c36987010d0a1a4c183830d01c204f225dc1b908d214742ae84bb08f60d9449c455d88d206e423d91a9127d1476234847b0ab912ee0dc814708d211ec221811f04ba180c14a82931082119c249445b82a6110c36b41b9837246a40dc83ab81de0a7e31f846d0af242341cc83fb092e452428291a483730e6414f81b9088a1914871429f828e03bc14782950526052c0a6845b0c0610fc25d829f0fc216243ff812108ce0dfc36987030d261c2c1d5429f8c060a7c23384be897712ec491445b88b6247a25dc7db0976) (ReplayFast.packedGroup 6 0xa54149844101f71b5c36e8762816b0384055895f08ce211c0a2813f01f61f3a055c0e111c203840ac89510156211c05a89470046416446840ab81c202ac84e895c816b0384055895d089e02d40c1418f84b604642328312830718e48848dbc816b0384055895d0b9a23442e2818308ee03840ac89510156257431c909d0c5a211c2e880b482b30384055895d0c72179c23980e10c6206d41208237051223fc458815901c202ac4ae861d082616c430d80e1015625740f788930ab2060a0acc0e102b2251c01188e10b660874468415981c2179c2398631048a08dc0da80ab12ba18241d8844f0c3a401421685cd0b8a05ec86f410d8c1218cc171823702b210b4294900481f315b419a40ab81c203e43e780ab027e03ee45881f711fd03e60a280ab81c2211c055846523522542055c02301c223fc2218293052a180c08f86d70dba09a48ff406f889a04a201dc2cd064a0e2c75d402381c200ec03789470156254407c884702420a4c14a802312ba10ec30184650dae03ea055c0e1007602ac070803b00de251c011895d087603e4423810d01f71dec35888d0804700ec07088150d56190403784390076038449980f9108e205407d810d0046257a086c121052a0a4c30282bc81f746c4297828f05261c1c1a2808307c503e6070803b02822052037c0e10076205403783aa81d3118c80f406f807603a401d80e111fe01bc4ae80f90a3a15c207cc0e1007620540a483d281d3038423284670156254205ad10711c102ae8d4895e80df00ec070817d102900ee01d80ab031d00ee05580e900de1ffc0008403080a203c404847123520ec4410845f016a1e5c0a287e10cd200ec397880306fa121a05ac0ab01d201bc3ff8403101e101440480170fde07dc3fd406f81560e5407d880f016a043405581210fc203a41ff88090a4203e418d8803055e0e040378e8b1042190440d8fb90ff50436055812109321f8205ac0ab01f6203c05a863d104212c43fa40b5815602d43cb852101d203ec40783ff08ba0b740048005052a0a4c086806d1a8e1b4c0a286930fc234243fa410d801a0014250849d0cce426433d874d021a14347a540b5815603ec40780e907fe03e4401845d101202d427b40fb81560e5414882cd235220843fa860508be09fc123833d0f1a1f8427282b31cd903e605580e907fe2024077c2ab082d02d6398872f052a0a4c36980ef0c0620840b7881a815703a407c832b016a03ec0cb845f0c0a0a5c188843107fe0d3c0a080ab02850d3e1c086ab12590c464a1845f0c0a1aac26281b90282050a14bc0e901f20cac05a80fb032e0c442188439052e23da188c0e901f20cac05a80fb032e117c302831102820d3c1b480ab824202aa1b4c843080a20ea1a7c38107061aac4884349a38a2b4219ec45f0c0a0484272878d1bf60fe2188c2cd01d20cac05a80f901ea065e4a58431080a0ffc48f8953072a117c30282950526239413f82470f1a065c3694247859a18a431385610ba20de20cbc12108dd03ee19e832b01d203ec0cb81490f8a101416687b881f702d419580e901f6065e0a4824681f7117c302814902821f143ce8431024213943c684f107f102d619580f901d20d2405a894d080a0ffc4918957059a03d63558521072a0da418840b581d203e41958023069102ae24384e50e61026e04d80ab0059008e23b84570c0e048c31b80cf0ce646c4152815b06d217042e3819703060354216862d077a17c40118015003a0f8c05a80fb01ea00846c8434992c60cfe4a583ff067d0cae07c832b02fa258c22491a90c7a254c4728141052a0a444258d0902321a5432e8e1507dd0cae07c80e902fa0d22030c26f2072181c228812307620cac02090d323c6178c030434988de117c302800712a6100c48f81b90866085c49c40078762001c90240f981f210d430180e9052a0a4c0a4834f0972048423086d70e5e146c24387b707060d241a6451b88c2180c21a812109ca1a4c14982950dae1dec39784a51caa16cc6da87cb1a121ec225cc34f0282052421a80e110a220dc3ce84b9108a1174201883b0a3639542d990ed083618f48ce85ea8a3710d43c2870d0a03121c1bd84bf8af235b225ccdb50b6612dc419434f8282052425c8851106e1e741a78142897312e43ed91a9048d12e62308603086a0484272869305260a5436b872f094a04542308603086a0484272869305260a5436b872f0532129448591a7114912962308435074309dc8fb434991d2085e1d084b883730a5414981211f6e06e207cc14101f203a425f834908061294090883b02921e7441b82170b662fdc42084ef87023ee2252c45f086a180c14a82930da61e340dc8149106e12943ce41b9850a06e21a4c0f9108a23ec09084a5069112fe0a181210292091c2528114848f1f2c1ff87c4828721141ff8842822b23ec1ff88f681f303a40a48141048e045407c88f7106e04840a140f9851e0a4425281211086101441d8fb906f60e044208471059a0c9475f8e2f21ce03e2252c25d04f2117c21a8603052a128424e84a505261b5c369872f0ef61e340fb84e90c2618a40fe85670ea2436208ac7c50f3a04543db424788be10d43018295052636d42d982470f3a1edc09091751ca9091e6da85b30762085c41b8471048d085e22f84350c060a541498e550ef6085c0fe86d71a26)) (q (ReplayFast.packedGroup 6 0x454341844f1432470c4bb84870e621a1c83489de8457043c4c8822b043d08b613a897704d2470c912422b92ee470c4fd822b068e121a115c9fb12ee08ac5088205057908ae4fd8279022a25dc13481530f123bb4314421f861e28920ddc10f132225dc1ad8a111bb6273c0f789fa837342342bc85e1054a01a400c851f0b31043e0dc863d021d06e608781b913f607cc4d241b9a012273a0dac5b321dd065e10a90ce83230a1430281211f921e2410f86d082a71a14397877b02a60c347b98fd31442020c29787751f862862087c9fb021e273c512852d0dba277c142818384ae0a32087ca2503060454357810e8307060c08ac1151375060e5118a2513be098c087826b034e028c508843f13f6374435886110c2628640a1c5b30a5e070c024c04907ad043e4fd8143021e26ea0a1c143144619040a18a2313be27ec4bb824d142211042048a1902f7113c341415d850a19620a1c97713f6096c08a89bb034e050c7f582370ec6373436e4143850a131a08ac9fb021f07e44d240e188861a143bd87551ee502ae14283d8810f01a42ce4009876211d2002c1b900120014485813f028a22ec0fb87da80471a14397877b061a39fc24340098516001600281b9004602ac21b811f052a0a4c4288009010e21140a1845d0806038436e86d70c06043c42540e1800a008c41b825b20be20ca043c005010d00260028009108a021e0dc91a910a100260118005106e02ac21b855c800b001401180ab086e002426a8603120a008c0558437001211841154009815611840118437023e0a5414980e10012180c134840f0daa139434787850e623f4c3ba808711ed00260708009000a0cfc05540e181c2180c08a800512a646a4004411581c2180c00480050156118401184370806247c08a8fc90e5e140208ac0e10c0600140ae40e1800a02ac2308023086e047c14a8293081e1b5434c878501c216cc7e9811502bb342447241158046047c1498295015610dc23086d50f0a03842d98fd30012001419d895281c3008c00280e104b609a448240e187ae008c08f8293052a02ac21b84610daa1e1400280e10a5e3dcc08a8939055643bc48f83b10806254a08ac023023e0a4c14a80ab086e118436a87850a5e3dcc2728731090e0dec004800506fa12fc48f40e1804602ac21b846105260a5408f840f0d1e04bc04183d723e21394398848706f61b543c28009000a1c840708f7312720df448f84770af21674185836e81c3008c055843708c20a4c14a811f081e1a3c09784e50e62121c19c88f1010f008c08f8293052a02ac21b84610925003637291fe8013001405584610372008c21b811f052a0a4c4b1860304d2103c36a84e50d1e1e14398812f1fa6184c24380831cfe16cc3ba852f06f624fc350894c800b003400283b1089e19040048473010e478c070861d0b8a04540da8317021904560ae817b07e503862398237047a18cc8ed8190810f11cc1d8844f0c0e186480285cd046e08f40c8852b0c65002632081b9000a0efc006860f03050016011800501c2021c12d800881c3001413b8008810f02ac01180e1025604dc00282dd001306e422d40058156008c21b80051d4a1352002c0ab08c2008c21b811f000a0a4c14a840f0dca00348248288800b02ac2308023086e0a3c148822d1ca239c400284871d1a1cc4184868706963d0c0978ec71c0a06ec004826d049a186c036c4db05750026055888d080a2212002c00d022a037c1488e71037202ac04383dd0372129c00480050942179c76a85db0ee619b46a3830100d9045609b8023025603840a74087929a10141668922801b02ac0068087022a02ac14b8231032e04dc011812b01c20b76215814e852f065c0558461004610dc08f82950526103c37291ff015600340438114832f0034043802304c2065a043c0ab08c206e40118437023e0a541498087081e1b940b790491215021e00680ab010e100c09b810f0c8206e4485803304da21d40fc889a821f17241df860f004604ac07084a70012001424e86371da2053c2dd80df0ed619b40368d46810f17240dc828f12ae18dc0bf90351ca208e411b84d72066021a006c0ab0372008c21b84d5052e00341df8023015610dc26a8461090a1cbc38d860f0372129c14a84a1093a0a441f691310bba1dbc3b385bb0b923a72006c023015610dc26a822d08c212143988687025a1c54397871b0c1e06e4253829509420a4416e83ed226217743b7867b0ece003483488de801b008c0558437094e0a3c0068005052a127408785bd07910b760dc82978976255a0dcc29705ba02ac22f8023086e0a5414991d90e62121c1bd8605023e447c349878d106e466c0dc8fbf0a7a158447d80bd0ba20d2214bc1450156117c0118437052a0a4c8ec8731090e0dec302811f223e0a5c347878d05ba1edc1a68383236e23a4440813f064a155445281d30506091c08a42dd8156008c14a829323b20af636f8762852f008c0558437023e0a54149860508be103a144c023015610dc1498295023e1b5c342835911ee41a44614197919602ac1ff88cc830725344b190350326152c29f81598bd2178c02540fb8722436a055c02301c2056449980ab087a110c4a3922312b902d61d890f28157038447f80b50156257c011811f05260a5430280fa82b302d4070802311fe02ac4af8605023e) (ReplayFast.packedGroup 6 0x8fa0c1c0f5028206940c18b0d07023ee43578b1483070a9c0c1834c854f117c0ff8368834b05041a04135a252344c87a8db509b646f415f4099826a02641a540f5800e069407a833f034a0a141cd85d107f2117c242872f0f123f2487280c107920a9c1a38c2e87930fe4607834787b6123a153c1a5050a0e6c2e891c522da158487280c1017a117c242872f04d608fc23880970e6e46bc33486af076e30d4034808181020d2c7f241a5886a10c43578cc881eb344c19f80f518da31ac20286f108e231a4153872e81eb0cfc1a3828504d611c41e4808101ea32ec1c086f111161cbc2b08fc90f1219a47df853d08460edc1dc80bd0ba246bc04b802d00d202a47f240f5867e06b420280f50e5e1cc47e48fcd1f7e1ac405e86af079d03d614e8caf059a03d40d28cc0879311c46168c2f0de2101439782a718550d1e22f8daf0d5e0f2219fc14116120cfc6898db5164e0d642d984330de22cbc398826321f90cfe0a08d13067e0d1a1c5c43107150aa620282a8851f03ac7df86b90d261a5c7e68791229a43a4358919b0b4a16dc29190d9124e13b414743d988c20f4e24387390dca077a1e7ccf1050a330466483810de21014238888b0e5e32dc2b084df0cd106961e48fbf017e0a6467881a5197631ac23884050d6232bc3bd82a7859a0a9a0d2c28507021bc4445872f0e621e247e6853d0ba213b41fc81a518da10141668c68834b098c35886110c2623cc64685b70b6a14c40d2433d99e230d46078c2f067a30b21e4c6931f923f34397829d0757330465d86b118d50e2e2198cf283071bc439c86e50306045458a418384f2060a1b4c43515a62b542cb848686830d041a381f706d10de63578b5086d31abc581434d8d5e2d021a3c6af165d0d061a08b0903ee2bca1a0c341166207dc5824341867e07dc2778afa867f10d45948b27067b1ac438e86f0866b0df481d430f872a091a159c9c303e62672156c395056509b67de9110814b0a441b280a4803b007416d40a5855a02940a741158c8209b42a985150d1502960528025199a07dc62a8e8302290ab60528ccd004a0a44357811583fa300a02cc5791b7a42341528335046e178403580592219037621984050542120c06e8340814b0ab40a780a5061e00946ed8114862307bc60342ad85221aac18740a585220c3c1568025067a344c2a8845303d6054c04181f70622029457f433d9fc613ac136855120a63f92187c2ad061e0cfc012430f855a0cf41a38025061e07dc1888c471c063ffc14e43478d5e0a4219ec2ad067a0a4401281151c2207f4603433d852200942a9826d0c8204e434585c100321454152833c855b0a440128347154a0d3465e84530aa2033c8e8824d17c6472c1bd8383222232cc29082ad0c8218642cc834f8b820222126c64104990d361a38aa5004a0d34668852718dd0d361488347213a053a1a3c2910d560a440128cbd07021abc5f1808f068e334414e87310e1205f402d86bb198a14bc1a082a119660b3c07a43478c7207c41a3434b815200b21a3d00918610c5e2ac854700950a461488025199e07fc5d3430f9d06053a08ac115062d0a46148830f0c8e11ac1cc857d07960e7c1fd85a1068b0fa48a4430f861e009219eccd103ee3162188caa503ee29f2148c33d029e00941488311067f07f40ff8b5c86232f8c0fd8b868523009419f81ff174a009419f8311067a350c05181ff052209745d48b9d1a7613a219fc31101460cf40128ccd165632f421a84610702121c39787311a863f243c48fcd19a23efc8cd848f017a15841ed899b18de098c3588611198a16cc8474311804a045418b802506220cf40128ccd18622cac14c8fc90e5e33345958461004a10d4689913b090d0cf6012813f061d0cae26182dc862f2ef40fb8be2861f0c3c188c1f703fe2db2187cc3103ea2e1a185cef91ffe13a2184c261025d0b8e14c8fc90e5e118421984f685bb0a3c86c42878d860a1a14bc435090e1c7420541a583220694144429588c2198c14c42938ace1d74144429184f209dc5a5428f8d920a2200ac01505810016002850880ef001403b4165800a0592081c0050205003e002800e851300143824287800a1c9211ec005095108c6002872281e303c475a422d8b5a448c1de422ba2360ed4039421f840e43420f3ceb121a107362e58610837700141338285086a121c445872f0e621e247e6853d2432184c2d284ed098614cc39e41b98c7a06e2071c0a501c603c48a2411583fa44ca087c6930d2a1adc36781cc802b00541de4025804a043c1458990804b00940878991144a117c0a38a20804b0094510810f028e2642066c435007e03348b64025804a043c0a08990804b0454320802482a7154c23c8607024a3f8c22990ad064a0e3c8b585a909b60f3c056808900320b041678f62822b045431e8024822b289408a89bb12ee288c134810f13223a0c4e7828302a628444fd822d040a131a0a9ca25021e264408a89bb1d06273c141847912ee288c1348153071e1e24314856121b63d8c06b8d65210904560dd8a22804b043c4c8821f022a08ac511824d04da043c4c881250aa61a2c11889cf034e0a1c2758fe5004a137402290730b5601740f342318456288c08a8683089e28642a9824d142225dc141823106f60df450389df20d21a143c486290ac23f52118c22b1446))) (q (q (ReplayFast.packedGroup 6 0x46a40038abb204e002484885d103ce047450089f513ee27fc4ec896f138e279c22f837d04d2047c1038233202900d6003847d029e021c8d48007019a02ec01d803500e20884028856101a6117c55f82790c5245b420289751be6287201ac087019a02ec01d838f000e2afc74191a900a2158401a8137054e0e0c4458fb3050610146174035800e2afc01a845f04f2222c314916d07061e343c4824f1f9a116c1e281f71caa3102028c38f0aaa11c486d83270b32035c28f815900a100d62118035070610147d940cd8aa604e434585c10032022428c859a8177001c55b8e83010e46a4066827f026e02ec19e834b04960a0c1a083fb111610141cd8fb30ba20fe416c83631e82061c0ee8f7e819b092c003834b2352033428f85f9091909fe741800704fe092c249427fa3520cfc21d825704fe1cc41258035069a0ca213fc6871f9a1ac42874087800e021c813424387020a52043c087076217dc848411da43a047422f91810f261b94146876312d504764f289d513e604744d541e79576090c1a081e708be0ae20f3ccc318ea2aac64a8c37171a139c10381e684872aec121845f23021e443868c39090d090e90e8243067e0bd46268ca3023a2e7a121ca831522296c54e811d82f20f0a043c00708fa021c0a740d393b227e44b790bf13fd00ee1c78471059a148408e803a817732ec664830b1545021e3208007157e46a4156808701760b6402885d101a601c4110845f04fe10144fc8975143a09e46f9918081a7021c05d82d900a217441568e830c82001c55f80d308be090c15383830573121c1b4838680a3155439b83ed00a202b40f542a799622a7c63490bf196d090e003808701a6117c1c7848f0c822afc153838304850a9e05d838f055a19047ec82d9069617dc80f90910e6e15841db911b05720142127c38303ee30ea121d1e7034b158484240d38c8246a40698137999631d41b38aaa81a746a474182a681770e3c2aa8471210e481406b80d3077211d40164087891e0ab4000834b1d0604dc32091a9000e11f422c80cd010e16542c781a505b20d8c05d81870bf608dc12183d9071611fc8b482bf067a0fec0fa8405049e3df479883c71e7107d60fa8b8487f732bc54f830b196d0f6621d82a71fee31d41b3d0bf19ad06961a582ad024a11c487383f9240a00642f7899b06ce05b40e2916909c103360388221019a27644fc81a513fd033622f8071157e0f6424287310d0e033422743d987f610141be8fb9143908861ec8a1e810f001c320848f055a0d2c7418abf0442117c2498341067a121c141872f11161e242b086270ba242441db8086892711fc15f448f869617d428f848da1220edc00c447f88be2afc23e86e30e1a121c378854107062ab4134902319b108860038641055a3a0c8d48035069a10ec202822107f217d48a842219ea63a0c8d485f7054e435c64a8fb104423de223ac0ad08fd11be7e4878908c73efc312919a88b71a143bd8fc515662a1c3588aae889f25ec50e906913c50f664be89e5217e28aa038c971140a276c85f8a0a80a301c402842b987b202b41b1836b06ae0c9c15c804a8893049c49a443b9996108e0fb8c5280a3014404e802c813309ac04c4007a352001a1eec5e70aed0c5e2bc83952291080e2308202849f3c540738f3e800f1abc003415b83e6275207ac4570bd20c5c0ad40079a2603d41258007142e28341be83dd13ca28ac50f8405028248241274007849603d4689800707ba09e422f915b084628744f18a0b04ae1014014442388460fec12e845f1ba210e4243837d140a1ac44ed443984f234ea211c25d081f09e422f8028800f03d422f8d1322b627dc12589f506fa121c3988fcd000e0fca1fdca0f080a280a066c27904ba3ee41bd80cc87e727e44ff86b113b109fe1cd851104fe279a1f6c413226d0f7689490f522de36d21ecc55b0a92012a028c05100590f3e32a86b0879310d42188a1c871716540e3437984f20da61418c1e86cf01c41dc836724090d361c1838119bd0d2e16b85e907f10c5e2f185ef062d0d1e1db83f686531014244405180a20ca21a0c38322ad0c5e18b84cc857f09e40ff828d04ae09745bb42a783ee07fc5b8428f8f220c3a125c2cd1e9d04d616c83f881eb03d41478135086210d41c58d03199607dc1258c52851f04d407a8141051e46d45988c7519960afc61b8daf054e1a4a15fc0a3199605048da8cc30702121c39882a79f9a1ac43578cd6851f03d414782a7057e0cfe0fb8c1c857f07dc62986af057e317a153c0a3054d0afe15486b0854f0a3c23080f5054e32041c084870e721b9435781df190d0a9e35782a705521ac40ff8ba285531dec3c28fc90e1a1292153c25708c233f41c08487001b003439c428f81ea050458b8141168e0a3c2dc84b716450a3e0a083788307095c82f40f5800e03d468986af19e103d607a81831a260a9c14782bf0d5e0aa463f42bf87b20dec1c1838118ee15dc290857d01261672147c1ad04ae0a3c357847d0afa0aa415f837b0a820b346c342bf84f2117c91242a98afa117c1c086f1228a1cbc05e848d07b60792153c2a7055207dc3578c1a855307dc1ec838118250a9e0d681f7051e1abc628827908be07dc62583810de24514397873301ce1e242468701061e0b141548c40851f0f641c0828e8307344c0c141a5880a) (ReplayFast.packedGroup 6 0x7c41598c0e83e3051415989d9051607c400382b318ea31bc1858c7305061abc0048c6d010e0ffc1cd85d918c10c2e0a08a8506160cac63583ff06f231b20f8c2b313b20acc0f88bc487471cc4151432b850610dc1cd916d0ba6175c2b1832a870f0e0c241432b88be10dc24287310d0e473477c845f086e12143988fcd22da181408f8269007e1844285832a86f315541c78479024a0db41648071237200041bf42b3828a0aca0f1c64103c5007e0538555232e007a1b6c575064a0e1c0448057056a3d921aec3a305910bb639884c885670acc4e181ff16c50ace0fb82b2858f0ffc01442538592283211bc3ff19e5089e1d280a70aaa107400f41b1824209f43018d090d261a1c35b81b106190896103827b219e0d720f2c63d0af616820d9c4430c06038401e81b31e5d04c61d48318818b046480780c481ef061c098406b8c7a03dc035908c830f07940c384a083cb0bcc17f83011e010576787915105da3c12098d21b1e1900ce019810d8aa60572002c0050cdd03e605382c6809b013428381e4814315e408640918f1a1a4c27f40598afa1bba019c03317ca016411c822680b300cc5f2809117f100ce0198059005f154432084530c3217049118557074a42b48888089014200bc2cc405998e2024463e4033828a01640c985d1244605bc1e38641006608ec11b83590292441407c8b2d199a32441038131186608942b08e1c8263097c0cf839704a61a4c0eb80c481f3024459f8cf5220e327a02cc14504be190402c860501f2114c35585510472441430c85b306f208a46488c331712081c0cf81610d8103e612f80f9198e32fc648820702922a9c0988b8881f301643028091089e327c677820702920db455c40598c82016422986ab0aa218642d980cf01f22b1a02cc059078f33540488cfa817337dc05c413182c204c21aac43d08110c1e6ac80fc856f07bc62442398c82114c2a883a50aae0c1c30c422983f207bc5b74227899a2efa112c2850232176483a862a843304641148d08839f0adc1aa404b8c6e155c0bf85c9206a08e411b90330a8a01ac025862f09f218020c4c0ff021201da07dc47701a2160c07d417184de115c8c7817082bb190409c868b0b820f1a07cccab043a3402048c1cf01222f2c26a80f91c22057464240f982922a3a048c1cf01f202442628bd7040e384460582570c8213d4601835917fe042c10e90690b661a143448fc90d961b1c7df8219017a2d7c0c482250ba20fe41f6860107b618642c281e48123024411341318262042c7fc4227828a137207cc14914d6132c048c1cf01f2181411384410122485c3428fc91c2242dc0fc8b7d040e34241b68ba506b22e82113c149044d03e670884bf1815013607c81af233a104402644dd83f22b5a26dc22714d512fe0fc8bac844f07e452b41cf80b2073c60c8c25177e052453f8259040e089c1ac8c4f0262042c34486c7043205845b74227984a081c62e8c550bb2089c25f41cf839e07bc5e541cf80b207bc6058bd7029229ac08f82070c0a095c13a814515da13d46018359039e2ffa26ac145162513360f98b5e8997051451f44c5828a2bb2086c639073a11dc846911b0d5a0dcc282810c897f051458044bb819600b20d4c637054a016a06ac1a92309010e0f485e70086035411b86010b0a186a0abc15502ae1b42007c6b5001d0cc673f833122e912e6761840a838f146403481c688cf0fa41ba43ad88ce048430283ad0cd1125624a8d08833309a40cc44b18a5a1a12254c2790cb1129e12c921283b7076c0c844a5873a06e2250cf931f5a0bec787416581fe05920b4c4cb02d1127621a90e8893329e40f78a64892b1a5c3c8862a892718f46ec448f9a122f42246caf103de2c12118c6b5046111fe4d9854d12dd11d639787310f123f3428b89b1081627c222dc37d196511664f581fd17a5113e1398277163510ee12c825b14c90eb61d686d6816f096412b89ae8083010405b442987020a5a1fec0d107f9108e3bd840a864f0c9c555440d81a20be21fec39d0f010fee06883d98afa1e02011c2690866008a1e3c39d0112167a1a7c37d070226d20f1c68b02720d3c0f143c386fa0e0450543978506181489642bf88660afa1c5c397205107560eb81d51e69063e13e818e85470ffc15143878c16138a02cc63900b10da600380a4845f18f4117436781be001a0bbc4db02ed0d8e12d8494862709dc18940d58c6e03521abc27504f209dc5824343886a0d0a1a6c52d0e5d0d0e12e8028867f10dc12d8028867b1e34349853d23363efc2e88561017a0d22194c285059a11c47e48789027a02f46f590370ac23ab41fe43278a9a2fa206ac5c701a9078e32081e285f30e5c6f5409f813e475c0e242bf852e102c29c840d06850ae69088aa8855b0ea42c9417182e201141f141dd9ed6077484542a79e5204ba108c2110a05066e3069016832b066c0ca8f7080df11c403741c7a106071a13fc2d307f1093e2fc85a2846710a475f800083cf10d42198c4a83bb098c1308aa8830f0c1417c8efc826f198439c412988fa372208ec44900e5038e21b80e281af2ca458490691469034e21a8437155102ee208909a810f10dc2188aa280e30adc056835680a3332c63a9069155500d6192838f06dd001e23880350012001c226803b000204a2004c5532441001e01a80170762)) (q (ReplayFast.packedGroup 6 0x1e40cf80c706be0552063c1210c0a06443688209023501e602a832f01be0e1438787590cea096400580c7019e01e40c88568819f1e248cd823b150629f453b8609019e18f42f384730a42105c0f48601238a0fb41228176847707e452d81e114b216e425b84c4836f07e452440ff84b20032005c055070a1c3c33a867f001501362a3824d0812013407f823b036e0a6c11f8ae8853703fc28a823f87fe0a6a0dbc547036e2ba459d84a9168d06de11d854720d21a1c36f818315c241a434386df030610141ff810b03de2bd42be81b716960be459c423b8a8e2c3c56f8b0d080a0d6c5858b150a420ea43208021060e0ab207fc24d047608fc07f84af0aba0a6e85f8475096a07bc8d48aea847f08fc83486870e620a6c2b98af0809b151c51d84eb0812151c51c8a3b146609342ab804d09120a8c1be8a3d146e15e417c44098a8e09342a9835f0aea15dc246840915d215640f78afc8ab30e9481580590afa11c41b9866b0a4200842ce835101f911d623a81e108e62d222a9c54706be15642a9457594760ffc20285748aef2c3c1ff84051622017c5854575946e017c51e4573a0d21a1c39881f9242a12122b8c1ef027115be2b58be10adb41a45e2456b8a9a032465d810b18d51576574851596760d6c0508b44896b0284581404d945e1cc428a8fcd146245ec02684b4847f0e9c59d84850e721a3c2a68ae884772b7c5868a330aa607bc1ad8139162a07868bd804d84760132084c0cf153503fe39887390d0e1b948348183163901de551823f005e2aa2007c7891f92021c06f8b0918da2a145e288bf23363efc81880c9242e09942b080ff021201dc0f0819f18de0644007455b84ee118412b80288ab3151c12685570efa12365a390bf16a208e4246455784ae151c2078a428aa728cc1268777162d15463af91b288331064578454b815e02922a4c9dd13c612e44eb4547828a266219cc41d05d909ce4ff852913e1094e24384c906f6094a0d9cbdf219e30b201ec20704e6097421a8533023e060c0d98f2f007a1b8c5fe833916ad15160c98cce8a831b7c0c1453f83de29a229dc9cd177631142148c508a6f31cc1d5840b178914ce53781ef150514ae5558517152514a628b868d030500de1ff80368a3b07bc0f98a448a37049c1da83768a2b1cc434381ef22c5143e66b8de3192501ee01f853700f5003e1408f59022643940618605001e445a269c4d3191913760f784dc801f174c007450d872203f2284c1fd1329141e23f8cbc8a0b333c08c8c9288eb18f48ce443d88c212140fe845908ea27ca133c4d31926323446b89e7192a099c21e44d384fa378c08c84d31995140e5008cd70852330a1a0c461068223b40dd4501886a10c460044ff84ee124227cd1fd17d113de0fc8a5289e31b748ff404d8af618e402691ce82ab25f4562838b1569044621b80e304ee04440aa8190891f123c5f1412d84d21a1c7e68e950259003e23084850e621cbc0908f5921ca142c3688055001d13ae1ff8405147a092c51b44e9954a092c54f437188e20cf41b882cd1971139665e83ff1975138e534824b14c5138601d8cb889bf2c9401d8b2689bb10d421b8a6c89ab07fc0fe8a44899b046418944cb89962de46848ace89972b2c8ff8d0904b22d5223fccc30a2e322a191c32719850a2623f89f680f70484242872f1f921cc4142916d07363efc818850b0a4613b42e983e70512447c03d832287fb15f41fe44c5953a469c54b423189da3f347e985a51f9a180c1348f731fa6142c36884c30a4608c225fc11907060bf208ec471064a0472127c6fb0e61073e2fb824e832b0bac7d340cb832a3b2a064c265086e04b2015c44d064a032c064802b039e00b21bbc60908ee0dda241cfcd06790eb6192838f08e200d40e482d700af015c0f5429588e210cc14a833d0d0e3f3415c8f290a9a04bc5f38f7300460ccc1d6429599ae2aac1ad8be8851f0a044fb8daf052a1a5c147834088a70a043b881ef17f905961348164889f097469d43678c7a0e94192835f0af211dc84682a501960dbc2f08d6506cd10763438fcd061a3f1c7b9436780ae166215dcae9080a2b92128c38f2221093621b8431147506260a480a482cb11847ac90e5090a0594398406f815e09440374139981e07c45798461027206240a48a71049a306c15d8c1300463f246848c0c85770624113844e849b06240a48a7101be04e4227889f03e22bcc004841d182906260f88af3089e11844e180e314e21abc60d84351a26304c1c083d2827307c4579844f08c2305c1b4814914e204e460d82271826008c22981f115e6118413b81391836113c1b4814914e2305c1138c1300463f2409e80bd06ce227c1c58c1103120cd20b2c68702c904e622783690c8200242a9824d027230541568c1318220aec916444f889e303a229cc15067602d460e444f976207e45b14387880a0e1a220c3e509150d0e13b846107fe0d0a21ec43508c210a414281210c060ffc1d7803f0736439488f85370a66174c2eb80bf050d10761518189886e09dc230872f0e623f24343848b027a06247e244118a4204c20c4c189236503761be80dc878f2a0c6f18a7286f309dc19fc461067d059602a816502590cae36e9048822311847e4848b027a3cbc0db8111007201da185c11905f90ace09180ae851710d42188c5083e3) (q (ReplayFast.packedGroup 6 0xd6c34286871f921e2405a8731206214f424285d107ca1512069c121073a31ac61680d3197a0cf41cb8c8a81a7378c64540cf8a8e46d41918cc30d0a1a1c7e48731090e0df465c91bd19a2342464a40c780f60e745508aab0a8e46d40488aa501430d6414a40919bc62a4a03dc547236a28d45718b3115ee2c9c141916106b61a1459787890b1a189a002c07b0a8e002c00780a100f20cbc8da80df244603bc0ee806f0172031c048800508062f8a063c285086e32dc659841d0f1a1a4c398853d02760f942424091a44603bc03780b9086e0cbc063841d00d6024461840c78a1e333a05cccd719720ce4668407b8a8e002c0078079236a2a145308aab04be01bc552832f244603bc55480d300d62a7a03cca35244603bc5978b2500de10741768b2a80d71814201807a807b15e4356911b0c7a01ac28f91e30b31003e00780c700160e742bc847722361ab405c8374801f03fc063800b007a46f403c80cf022210cc1ce8521004238fc0ba82cf05a2404400781ef0212301c0c78bda801f151c906811b16a62f045de800f031904468de851d01f70f1c53e40cf80f2151c1ab843b0856126203cd1bd0a8e01e40f78adf15e22bac2948ae080f304e45828aff0a522bd201ec39d01fe031c00580fb007a033c03c811108660422088c1ef022210cc2308bf306fa121c39c86e503062f6a088c433178e04445e740798272046c5e080791765046e2a383570cb1033e06781ef086629bc531811186fa04168a281d723cd033e219846102722a0c53b825706fa489a01ec39d093210dc067845308c2041401e81098962154201eccdf080633dc1ac8cfd007a328a082c1ef1791033e09c8bb9189a033c61040fb81f603fe07f83a907f503fe063800b073a01642be837322361ab43358ad101730cb405c80fc818f0d7c00580a101fe0414077806f04b610dc2a38357089a031c08484b10ee246cc04190ad03d614bc08881ef180a1954309411188c2003a084c06f02120c44201833e821307bc5f940c780de151c1ab8109027201bc12d846101be488c0888bbd18ae107407086930916031c09e41099886042462c411182122edc62083791be603848f58fc9088104262018378820b0e94005810505561084010858522364082082c00b014203fc037854706ae0cbc91181dd0a66041429f810903de298a084c40309ba1dc2082c60508c2297453b8a7d1502100c21a807a81ff028407dc547227103260f78a308143002c01cc3a5205601642be81bf08360dcc810866a800b118421b84850e621a1c43e8bc5176a0c248e38281007243947ac80c3000901de287835d00bf100c65c8de3191101462e490ee801f096c18983e507c1002e005808701ae1184007805115462f8402f8cbb0ad60d6c342868719923f243c48731090e0dec1be8cb10142332c81490310a7a0f94662405f97c231b402f8c2f00ee331414083a502420d7c017847119963324302846f032e0cf203bc40319621484010813102ea2e1486b818b0c7a134a02fc05f037e331202fc3a5080632c429081e509a50146007800b01ae1184043840507fe014402f80ff0d0a1a1c34787310f0e121c1bd8077019214dc1d590bf199e46a414a40c988c21cc4243837b0142032419e824b19710326618852d19a101de2be8077217e0324667840d196d03262be84610e62121c1bd81e10192103419e8cb8819332cc320875280ef31a42068c6e80bf0e9402f9069217e1a1c1af832506e200bc667405f80be31a2028c00f07fe101400584e8801f002c06b8461010e12143988687001e31b45518be1061215ac041850c801f002c06b8461010e12143988fcd0d0e1cbc00780ff15420ae40288a75014214b419340518016003c06b8461010e1214398868701fe2a847e682b90e5e1e240f08327050a466c1cd85610ba20e741a4852b1549003e00580d708c2021c24287310d0e1cbc3c4812100ee41a45e280c904ca485c0828083001e04e40cf828106be42b40288c732336445c0c88230801f002c06b8461010e121439886870e5e151c00780fb18e901de542835f00ee2aaa06bc0870a8e28d45848b2901ae42fc3438b2f0e6219041518b2b0086121c0b3837b080a2c942908e3f00420b4c16a8175159e3d9c0c54043808646d202fc05f18dd03fe2b5856c81cb3f243c4804d81ca40c2005c04d09fe002a067c1ef00f3096c0c181110db9002e0058ab700f2299c067840507fe138a067c55b14bd01e627b81ef04b201e47e484f080f301e40058ab708c2033c36e872f03f2060c24282a3080a29541c58a94819f122c2308277027a01e412c800b01be033c53c80ff05460cd453e80c723520552067c48b08c209dc09e807904b2002c55b80df01fe12141518405018e350c0aa40c78f12015409086050c52189c27680cf0da2031c0c8820b0bbd033e0d081a3040101e60058a8b1512118407f833505462a1c1c58a8c8017002c52f825709e2299c2188a5f1f921e241af855b14de0ffc231847114d1002e0058431157e07bc11c8a7a801713dc23080ff090e12140db832f04ee037c1518405070a1c3c3ac876d00f21b743bd81ef03f2060c358810914b6002c34b87910c52189c27684a2801709dc230848b001604f203cc46101fe1214202832f01be121c1c2870f0cfe0a8c0db825904ee3f24245813d00aa) (ReplayFast.packedGroup 6 0x6f472f406f88ba27fc4fa84350806121202ec455024611dc1bb835f0af218f46a1822d0c59012e01d802b000a11540918547009601361bb8579076e350c1d6404b8e5e3f2401d802b014a1174025835f017a04f41388e5e8097001401d815f0e623f34014854716122cbc12f80a1086a184459485b30b6a085c31e83d7164a05d42018f6d1e9205840b18168807700a40158005024600ec5e2804b0ef60134052805117ce1ac40578be0809b012c397802b005200ec4d9800505460b0c5f0821717b9012e014854700762b8c5f48285005626cc8da8fc91b5e04f45da80bd037e13e201dc005024601bc057806f0a8e00140158029236a0134028804b00ba45fc243837b0706138401d80b7996232dc63484830d6101be2a38005005600a48da804d00a2012c02e80a5058601bc10b8cb7086a02da037c02b00de029205bc21700be1212037c0050052151c015804d00a2012c8da805d22fe099a02ec32f16122cbc21a848707062c9410b8b290142137c052404b809a46d4197872f0e623f243c4805d0c0a01bc0908daf1f7e40c429e919b017a02fc2b084ed00f2012c15987891f9240c429e81210c0a02941f386d3086a1412025d17f0da60f9c02540798a4a159c361876080df1cc47e6872f0f122c2459784350d62486459485b31b6a01ae58c8b2a80bb1cc47e6872f1f9201348da8455166231d466b8daf086a1ac490c8c37199616cc1ea83d70e4e0ecc15a805d071e08aa026d1b51312280435589ff086a01ac3bd87851f9a3f243c4870d090e12141bd804d067a0292035c9ff086a276412f832f07e6486410b85b313ea36d403580a48097371c052402981a602dc0028079005200ac22a804b01b607dc0aa821700de03845e680ff17b105560b780db80f2034c0258029000a048c2a38aef01b602bc575845d084a100c0b340db8052151c0bb40c78e721b9406340d382aa02dc00280790052115406d9089031a09dc0fb821700de034c2ea406f88c210d4154914d090e16cc1bd838307aa1c9c0378bb681a700140148079016e055406d818d0056048c069854a831b151c5788aef08be10d4243838302cf085c572415580f200a4002854701b6059c84487390dca106205bc0290056001403c80b701b626fa05bc02b0052151c4c0815508c201e40028123084a085c4da84030a9501e601580050a8e02dc22a812300f105de39c86e515be031e0c18ae0816f151c0158029016e031c0bb846100a214040fb848706f60e0c0c686931f923f3436e81ff16c21274297819103061ac45ea419182722f1c2908680831b118428083a082ef2ba45788431054612cc052803b0575031e01480050a8e031c0b7c05102cf1ce4372908923fd031e3988fcd15be2ba435886ab15dd02de014802b000a151c4c089b908c202dc4e080c70546059c052840507ba26d2063c9af0e623f3435886ab137d02de4dc89af016e1aac06389be82ab02dc006412d84b247fa014c1fd005103860fb80e1067602946848d43184d038623081f701c202948d383dd18a20a2c1c38c4081c334241518ca681a73f246848789000a034c2448383042e326a069cd09009a32b2014c029235201dc002802b00a200a40698455024602941a180e10c7a085c192847706ee0e3c1af8579211a0dbc03184ce81ff3f2436e818281c307e44d140d381a6035e8d480a481a7118412c80cf899a27c2064c27708c209641e482c7143900a603b846104b200ac1978005024600a406780af014a378c064843500d6085c4f440c98056001409180cf015e029401480510191033e014807704b200ac06780a508e211bc27840cf8056014401480771bc603241a189ec819309cc4f1402980a201dc13b846104b200ac0028123145610d40648a1f015e085c0528a0d080600a2064c051005628ac21a89e50b7212dc4f940c79ba21ac2050c597054501e61bb91a91a860d7c31e91232326423203bc02b0a8e2b2a037c57d045501463558004805f0db411581c880570524002c0ff005e01bc00280bd0142032401580c708c210dc31e8dbd04e204f410186931f920144343854d01c23302017c06f000a02f405080c900560344063816f005d01be00280bd0142032401580d1018e00bc21b80cf02223efc35c82030d261744069819300a32f7c1028be6805f11842b786851f9204f41388e5f022100ae2a39027019210dc0508005017a034403c8461005e1134037802b00a2146c088813d21ca1a4c03b841d199d00be06b807b005e04c206bc0bd005e077409640798142151c03c80d6825b10dc08f8605050a3efc87286931f921a1c7e682a7025a41a45f08cc9042a3ff4309412d98da04b4639413199ae332c85f8c7480570e440154051872200ac1da80508237118421b8203090e0a043988687021104461428281186d042609c9069185d032606480ff8a8e409a064c0a114c200140688a7503da2932050c54708fa053c0508005017a031c2308277027a3f2419540c78a8e44e406880048143151c23e814f000a02f4050846104ee04f47e486dd01a21d942b88a5e814300142a38a2f01a2032203dd1a906cd002e3c686930e62013424240058a8e11f40a7800b000a0e7401e400f840e08d468440058016003c002854707fa01ec0638437019e0e748da80d317be028427c40d3886e151c8da80d30a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x83c2e88df302e646041e08b2281f70d5c12d80e1098d03e60028145073a078c58181f315b1038600280dd9f9a36cc7e9901b1a49034e6578403197903461ab825b086e4892065c2611a7503265a591bd168d024613b849100b10196227848680b3052402c84a5000901660a2839d00ca2aac51a80591c7e0b340488aa480b301945558145146a0a148da800501960e7454f80db15420df4243820311161cbc05e856106e6446c064805903aa29d2064ce430cd219aa032c3fd00ca0322065c42f01ba034a032c065073a032c71f82cd01f607cc52a8de31495032e0a280e11461019600280db01f211840698065156a2af4063837d07a62b22032c00501b6034c1ce80cb034e15f402c80d123560dcc12080650cd603f4080805281a72aec0048ab6819703e400280db018e032c0a280d306fa29dc0f98a4e81a7118408280d281f30e740a280f907f628c207cc14501c307cc51640dd8aaa03e206dc5552156007a04bc179012d0356141860503a1025e103809681a72a041e98a30819729e40f98a5081932a0c0f98a5a818f043400240c580ba12ea04bc27d018902561c7836c807311e401c401f874a007a041c277022101de09c8c1880c306b4002405d812a0352026c2750ee1012e1248210808709ec0874039824a0dfa015c38123923be2014c0d10071005e1c091c8801b0984218810b08c2093c2424003946e000c59b4005801a00a40028547002e2f7c5718bc50866118401589b30702121c39787311f923f340218be704c61ac43088be10b6636d42474043801a151c00b8ae308c200a45ef8433005626cc1c084870e5e3f241218bb5000a38445f48285111647b47df85610ba202f402e848e802f00342a380170056010c205877b0f12012c030837d070226244fa84610099018614b82bf08c2023c4c4404b88161dec7e480a5009610a402dd14b1311010e0158043001a27fc0fd8b8a809b46a45008285061d00862908020809711742308b2a8087005c219800d000a151c015804d014a018432086bb00b638c4021852f045e16cc1f1808300ee025c1be80dd090e31b45c28c8d0e621b14025409793ea322465c8c691702012c09b829c80ef17a413f404d8056005c219800d000a151c0be86410d7614bc026807713f2090c6178e1109a501de002805b0a3219040b8854705461cbc39c8fc90dca032c265404d88ba2624594808f07020ffc06e8b25072a3eca00bc00d0052151c593802b009a322c23089f71982180c66e88ed18d601dc05291a90a060a3c61681bb0682005c1bd83290ef60eaa03bc20704fa04846848de30d26330c6a181b2809b00340148c8b00560014014800d0a8e2c9c026805581a60292026cd091bc63f24661872f01920a8c65d404b84be058410d400d80560134230804b0052015403b8433012e031c052800d086609dc23081830dba1b8c7e4870d027a121c05e837b20520d3a063c04b009a00ac02a9089005201dc2198461099a00360068487070226c2006c0552112003402640978866422423089af0702090c24381391a8610e45e74077a11211844db8bc917f607dc1548bb90d622fd400b80a5099a116202ac02b009a1184025800500aa095c03b8433012e029402d85e923fe1b8c1fc870d05a60d3c2434097800a05f402a8257009a1184266804b17aa015412b804d08c201dc2198277058d01de0158077014a034c0024077809600a4026846100aa095c2668bd280ab00ac026827708c2012c0148005179226bc2198381048645142438139017a1cbc7088789179e107c8f585610ba20154052805d812e016a02ac04d08c200a40258bc9086600ac4d78381090e1cbc7e4848b02322f0a026c04b0a8e00ac026845f08ba035c578404d809600a42a38ae7005626041c08adf0866031c243404b809a01dc13b8461005610cc025800501a6015436e86df0dc63f247e6870d027a102c24380bd066e0f0a02ac12d00ed0136002804b009a36d42d9802b0052036c02a8435096e07f44f5404d81b600a4678802b01c200a4015804d0056151c002802901b6017402a86b10b720aa425b89ea80bb052402e40e183fa283a06dc0050096034e1a5805a80bb07f44c6405583fa2852026c1fd13b9012e002818901b601540fe827708c20014025804d019209640a4805d019d0156002802901a6015206dc54701a600ac56e40d39a86012a064c26f02fd01560a480d2809b0134025800503121184014800500aa350c064814903de14ea064c34303fa052406440d383fa272a026c0290a8e012c002804d0312151c002845d00aa05240698381130a263c050899481a70a5c284405583520012026cb0d167a2cec15187390dca060c58d404b83fa00ac052804b009a00a402a80d301b6378c8ad843d0a9209cc072842281b700a402840d384ee00a450b8a2b00bb14e43c1405582fa0012025c02b014a151c906804d0052463402a805d1bc6012c4f6405d83f226aa02aca1700a3378c4f5404d8a8e265c4c28529130d012e302827702420a8c1d783ff0e5e1b5c3b889ad22da14447ac831f0642015427682008077039436e4029805600ec06b804b005201445f38435005626cc5e2854715c600140508be1042e2f7425f8bd0809700ec015800508aa048c2a3804d000a00ec0af804b005200ac2a380a500ba085c03782c3015f) (ReplayFast.packedGroup 6 0x54c66b4021803e00340f88003000a0da4010805103ee0064001800914550146001803f83ee006450f897d006301948344021803e0064001800506d2117400681f1002f280400c8003155645dc6618437002e0c2200fc141001b000c566801f00420034230800506d200fc0188139016e0a146f18051086a098c00580dd1f9a0a74161848706f630840e6841d14ed01466f18c26806300fc0028369003e0084006846102420a0414c82e301821a4c7e486970e5e1e4416180310c0a378c35c86290bae174c2b18051086a44f41ef86d3063a020c042855503a62a52042c12105020b8c14c86930c0a00141b480c10d72175c2e986970f2211843148563086a44f41ef86d3010607dc55040839f9a1a1c134830d1fa63dcc285808480a332840778c9a80630a647e4872f05861a4c1718005003201440648555083a00c2028c01919fa33b42aa8420807f00141b48019019e007c8e1800506d20084006808301a600fc028841d001711840054051800a0da46f1896c807f003400f80210106034c00283691bc6470c1df805112da09a4302828108c204840118157007d01460288368807f09a4302828108c204840118fc90f1203948188fbf0c52189c257803f02ca045c06185650ac6174c3988535016a08f2069c00506d2378c4f84083800a0da400c8a2b12fa020c50b855500321074210873109922832041c019000a0da44be846100463f2468489f2803f008400f81390032001402e836903ce020c06980d51bc6309c06e829d18410376131860508c2048439787310f1203940ab8fcd0c52189c01f86110bae174c29185b70525035600c813908c2317c61b8263099a30a2069c00506d20064067c9d51bc6271200fc04f000a0084689801f05c603246f181f71915007e8ad80cf01a2378c00f89f081a3378c4f340cf803228ac50089e50c06006401d89f281930b8c00c81f7198502de00c8a8301c630da010c0050012003606480cf016e03440068a7b18a2038c010400d809e04e400680a681a302dc06480cf157e44f406880d3000a03541b44085810a130c14340d583ee378c64640d380322b040718cca81a30ffc02740cf819202dc02e80590522033c068813919e2033c14280d3188a22b46178c5107020aa424e914d111647b429a85310b6a13b414940d3827201e41ff80a1013e30d2068c0590522378c67882e3227a0ffc64e40cf99e20064067813918be028462940cf80320b8c11b913c816f032402c8291019e02dc09c89cd0142274a05bc0590522378c4f68059016e0a42067c0590522006450f8a2b01422792064d027018f1abc00240b7869a0a8a03cc2850c0a1184090843107fe0ebc1cd90e522da447c2eb80bf00f102d63438261238e142c08140a782722a040508a7a813f10cc12b840e810309ac040400d87fe003200cc0050c7a42342f082a50af201a400c851f0b350246067899480eb27fc05089f880d7016405282a3090e27e41c08cba80cb1a1c1d1405f9526139c645405d9a26001202cc0070009013e1b48004809b15f45ad404383b2010a007c121001d010e103827d043100ee68481190242095c10380428063108455a400387fa000a010c139217e30ba001c005044e00c402c8005009a031c02780c7009a00ec018800308c2016421b80050042104483582cd00ba121490084e504d236cc011878d0d2603948cd8fbf191e076c618405d8e5e1cc47e48db322a5013601d800500ba008420882b1055e0b3c1688019005a170c2d7820e807700c402c8005009a00ec063804f894a04c201dc04d0062016400180c70076013c1bd833d016e3f341be83aa809f11c41428461086e121c08d888b0e5e02f42b08669073a446a01dc0c70c460134018800308c20164027803b1f921e2481885050a0e0df41028cb3074632c201dc4370e5e00ec2728484809f000c142804d0062118402c8437090e046c4458731017a1a1c0848561073a481c0ea404d806e0134018800308c2016421b8005094a335c65c8cc306fa121c06e8730809b01640018031006e118421b839d009a02d434286b30e5e1dec2438485007632bc6168b8319163304635830105fe05e412a819c807710dc397803b090d01363118461086e0134243848500be116c069404d850a1cbc3988fc90f1204f409d919b017a14142b086ad2236066201dc02306fa32da01bc009000900c60488002803f013401d81de80070ff4001800500620e44053801f0aaa14840278410806300142038003800a05140018af7164e031c5978059073a129459891b5050600c45948b0902161ac401b877b0f0a2cac3c4870d048e0cd45924031800a05140018af7094a46d459380c7165e0164011878900ca00c45844065894a46f40354031800a051425291b516620e7459380c7165e016421b8b2506fa121c1418269023e1cbc39887891f9a18a47e98f730ac216cc297809f0b3a44fc03a821301a9000e07c80c900b200140a284a50006117c1d390bf162d000e0028145094a0d5c02c825b00060084835851280070d5c307812b00060194018837d1619019621b80648007183c09590bf000603441be8b3a8193032407c40e186623cba064c3bf000a051402c84a501f6117422f80c9162e03842a08b2281f701640028145094a0d5c02e80fb0042104415782b1059e0b4400c802d0b86)) (q (ReplayFast.packedGroup 6 0x17dc86a4031800a029416c80210302019a010c005014a00c423880208063001409a80a48057001406b40239a26001e001814b000a02944f089fd144e28a450982571ba210fc0038db91ca9001e00189e1000e289a010c3f707da0ee404c4019800a029422b80f507f20b6439b8098800b052c002400b88d610b2002c003001600140a08b1318c6378c6a18c84802f000c5eb84f51815002e00180170016001400c80230282028c0108003000a002c00b80190046028c0154023804600c46a1814100062c7c5768b3f09722d3a018c0030057098c232802a8047000c0a0849300462d3c2948b1e8047000c1318465099a07fc5be4019802e002c00189ef04c6050400c8992804307f4576401988ca133200bc003000a050459680031922081c6a1810719a9002e001800b002e32a427a8e26802f005c005802102820064565800309ea008a015c4cd004707f45eb4021822a001200cc003132613d44f740178282000c6488b2d1bc6002e00180050016005c713800304ae11942668ca8802f050400180051c22095c5a78465099a32aa005c00319a6384466a40058296001403b8005000631c400181f713c100160a08004800f1ac450d40058296000c0028007001500160a58003000a2744006c0031aa900160058005029607dc0018603007627ba003c0071601002e0a58003165a000c4fe8003186603046488003012e2e22002c14b00060034005800518b61abc6be400d8006002c0a589d08017052c0018005001600140fb8003000a264c090800d1452181435789bd13de04642ec8224801b13f400181ef1379002e0fb8a26800f07dc4c940058006052c66989fd1866115c32086831f3d000e00180050252001a004c1230afa0022002c00d000e00140058017014600640a08021018e453c011802b07022c32015c27923da17645834023803200840a080c70a522c842778b1a803301740a0802100322c9c58c902f0539005e00c800b0282003459881ff15b5002e003800501460084006800b086610c421a80171bc632740be8ca0802f002c21980210032330c6518d091f921b740c18c8080170484010845d000e01840e580170c0a0a146f18023018e002c8f391ef228a121c01584ed0ba602fc3978fc92062044c1f386d70a4a159c3ad820d0ca61b4412e8c648017031c0118021002e002c7e68de3000a001c0e5837b070201e4650857d193a395422890f504563f6a015c0211bc60a1422e80070396121c39780dd01ca027c6504023800a001c0108017050a378c0e580190d5e322c287829d01ba318200bc0210032005c011811905fa0e0464040238032319a00bc0170042117400c8257099a07fc5bf4017804200646618c9507020c2a006c003001a0504010801913ca26146f189d6801b005c0a08021004614a44c38007000a0504010802304ae11740068017005601748ad809104d6069c0058fcd0c26050c308402b804214a402880210792095c50e83ff081d008e00b81410042007e0688988802f0034010845d02820064515899704c6280426689f2801b001c08a8004801311c46e380d90011001e010845d002e003423c8125004600c4015854700ca001c00681f1003e149c61685291841007e00f800714ea29e42778a808057005c00f800d08f2001c092801918be2a0c0028435005601946264031806e005a011c00d0006001c0f88019138e275429489c4802f008400f8023000a003400381f1002e029c0188c2f0a52308a011c007001a07c400c8c5300622a0a010c003009d002601a838f08aa0c94119844905ae10b404d83b700ad001e01081f7003e0084002800d08f204940118065003e0084011832f000e002421a800d03e2037c002836901420184141845f154623cc01c82c3090e32c4290803f01e21e3201fc38f034a18a2011c007001a07c406f800506d20064011852708fe322c3c785d90d9e087c5c1403984c60a0c39787310f123f3431486270c22184c2b285630ba616dc16e402381be00141b48009000e10d41418aa1070247b42ec8a92801307dc004832501be00141b4800d08f207c4092838f02a615545548031199202546cb8038801307dc0028007001a07c4011803f0a4e0024660403f80122aa2011c00d03e2001c06f800506d2117c043806b0e5e1cc43c486870a2e017a010c01f001a11e40f88125000a008c010803f00b201961c78555012a108401cc0711eaa000401c4059800600141b48007001a07c42948051814227b201fc60f000600141b4896f00ea0e3c20e82c90e6201ba011c003238600141b480070506117c302800d03e2008413180230a5200fc259848712da047c6f9862707be03844f5403f819607cc4b340238042001c001800506d2117c4b789f700461e2428b89e68043001c001800506d200340f88021001209ca010c003000a0da400b897b0062287200bc6410199001e00b800d03e2008400f800704ea07dc001800506d2117421a860f003208844be80cb04a5001e00681f10042000c00283690142001c00b860f003e00645558ccb0aaa006421080b8802f00340f880210c1e007c00180590522117400b81f7001a07c400f80190006008430780590522117400b81f31355005e00c8003002d008600f8021001a07c4002800300a200fc0fb8019218a28aa01fc03f06d10146002800d0032) (ReplayFast.packedGroup 6 0x3394225804b003200c46768049093e31ea00cc023003200cc0fe802915c9008e019803b0032008c004802b009605440fe8beb009e02aa019c03b0032008c00489b5007a262c2538a0302a200ca01ec023003226d409f8050807700c40118a0b003207f45f84019803200ec0ff8b7280770064004814b009600ec0248279217e008c004852903060bd405286df08d2061423d8cd8807700c401d8029166d00ee004814b0096012401880230012063c0c18355014a1b741e88ce2803300ec01180311416002400c804b217e0f34502403b8046276a01cc38d0112428404384f28067012c015c14b001100a60a3800880470534004c009000e002401d81fd004600c40204023804609e413a8277007e00ac24d806e8047012c0148049001200cc05280390926008a01cc0390a5200fa019c0090072127c039844300760ec417a84b7036a00f2004c145007201bc0a4800904ee00cc020825d051a1b7436f8fcd0d6201cc8d48149076200fc02580bb0cd1018601f81471972339c01f814d000a28340258b3900c209dc01f864700ca1b3466f4065806233b4232803f1df21a147e4846b079634846d78415017a342c6214061873200fa02bc14d13e901561b08345084d01460f789c88063183c1b28030809f01540b5404b953e012c4b881ff149d012e0a680508093322402489e903fe2dea024c14d00e900de04d814e806300dc06f804900620454040403181be00c2024c03700ae07fc0354037806e0124035805707fa07cc03c40378066020c0198077000e013c320803300ca00dc345817b0b6608740384037806601840fc804a806300dc0184093800e053a045c093012e025404c8f068017111c192800a80ab06b402a8d4501162ab2047c647084d015602a8d44811b11148694055811a023c02a409b827e05140a38081801a01dc04081f30095026604b82e91e25025e049809505fe0b9c784409586060c040ca409382ba454418282ef1f450246023910280ab0154530814d09aa25a2044c38d088e09b416540878162425425e4085888e4442029c4d109ae168a007c3fd0292003c238839d010a021c04482d901220dac07e80530772073c1fb40918b3a17fc2cf4089873a11c473383f51b0e0ee41db80c502da0222043c54f0a86021c0ac83f8810f11c416b8068810b0e74238834b00d2073c0e2873707f20b64029406981260d1c0344003800608a2019c0030065020e00189ee8103000c4e8407b80062efa03cc00318b501de00189fc80eb000c64c407380063382038c003143501be0018b3480d7000c6694067800632d2032c00313c1018600189bc80bf000c5f2405d80062d7a02cc0031711015e0018baa80ab000c535405180062ac2027c00312f1012e00189a68093000c5134043800630ca020c00319d100fe0018cea807b000c66d403b8006282201cc00318f100ae0018c3e8053000c5f74021830a1e3429e85d10981005e001814d19a5003e0018009028a2cb40198cd30c0631c45538261199a30cc1408017094a2f940cf800f1921005e0018009154e31c40198ccd028a2cb46198cd519a6180c1308c910bb20a04007804309290026001814d0066002400b8d05028a2d3400182770c7a00cc6418ca9220e081c08c8d090ba21a540d786cf1c02088a00bc003029a002431e8017094a40240204017800600240a68145220a180c00b8ac3147e000c31e84a5201242345358a9914fe174401040178006002431e8145029a00cc00b84a508ee15e41ce807b1ada16842cf803d0a3e157c1f48fc0802f000c0a68017005233fc5a18ca5000609743018207007606c4627849317fd00a60019195094a300c576905917ad005e001863d029a1294804807b056e2fe2004c003029a00cc00b8d070012000c019803f1a09005e00b8003029a00e401490bf17420ff40f98c4e8053000c52b81f307fa29fa00bc003029a00cc00b802919f2000c0198bab044e07e460440298006005c0a68029175a33ec07780db03f2302a014c14d0052012407780db0056107415e4049800633d42948c9e8053000c63e80ef01b600a4020c229179500ae00184da802f000c0a680330056005c5d583fd03e6316a01fc003190613d4654401780060514859825b06b600e414683630dbe16cc0248db315da005c601403980062dd40f983fd00ed00ae001814d151e2b0c56385291531008608c8224801305145a640078296001c00280a5003200240104007800a0294091800708a236d40cd8040800f05040a58005014a00e401f8007235200aa01fc003009600e40a58019007e2f946388cc7196a334c65f85b9011e14e434e86db1bcd00fe00180390282052c00280a5003246a4859804f0dbe3f3400181fd007d013e844828c8097001412580a4800f001405291a7000d00fe5e58c090d622ffa01cc00500a900de0018d74806b03dc0c3803509420bdc7cb403586064702018c00317ca362c4fe40218006360400180208047000c65a8031141100864fe89bd03de274200cc005014a09ac0918023003200840498fe50e8204cc054847100e60fc4799403183ee30fa015c00313c227444fe8a271452264c1e78a1a804709ac00280a50042024c0188019034e3f9404081c301520404120804a8033000c015814b003235540114031800a029401080930bc609ac01881a7038e))) (q (q (ReplayFast.packedGroup 5 0xa037c3cd000501ae1cf800280d30e2400140618796000a02cc1ab00050156213800280a71b3400140518596000a025c469000501262358002808b11140014043829a000a01fc63f000500f623680028077191c0014019892e000a007c44700070064007800307fa006201bc3950b2500d602c804b006e3bea012c97f00c2259a00ac015004a39ec01f8d28804b016401d8d32802b0054696402193ba00840188a14804300d44c68019004a285c14289f7029625cc85f8df3141e14f401080a50bb227aa012c035131a00648d4814b13d600944b9818f13ed00d60a3801880670e741cc80188047056c500400980123e4477e80511f110026011800900923e82011cf0500863c3200ace75007a3a42001c00300690036038800d07260e7c71f836b01da01c400686470a423614015805320ee06aa009c35100650036006801300e2191c7884013873201c2006c0710732008c06f80710296003400a8f1b002641cc0238045005645641a9807101be0034011814b002a11ac0098f1b20e60114023802b22b201ac24b85852292015427d806880d700ac2c88352802b01c42238015008e09441c686cd00671644015401581be008c038800d002a018c1c686cd0382162c0144015888e01f483e802d071a000408e803307760ed403583e905b600ac255801480d715f40e0402380e2052c006807301d6039c06f83991a5234ac03a806f1dfa0f6456680c1079a01ac0118c2d03fe2da2037c01b008e45a4059806f00fe023203ac46b08f501ce038807501e60e6479d8009007e3cdc0398f3c80eb01c477483991dce00dc01d8ee51dd601ce02383cd2311001600280a480e3037c006809280df11ac0379095220101be235908721fe4172035c0df00be07dc0ff8b6a801b051c09f800c80cf0f6c0c540658bf20fb2030c99f07c226aa02fcc2f03ea27e2004c2fb0011017617b800880b30c04004405788020022028c2ef0011013e175800880970b9c004404985ca0022021c2e10011010616f8008807f0c14004403d8606002201dc2ff0011005e00b89fe800f0524003403785e6002201ac059008607b402f4003800601ec0f9805c8067049c005402b806a0c6c00440298632022c00440238542002200cc007006d002600480290012037c00c80af197100660048067079a00240338019028e2c9200cc009005632cc00c8031196d006600c80090796019a00cc019009600240338469004627d42098447195e416c77c402b801232c402480190096002482c8c688053015c03340238012053403340198296019c004c019001246a414f401980120e6400c800900c211a43238315092e) (ReplayFast.packedGroup 4 0x164004897d143e41a44f2400988ca1a5432e86930d0e350c01a83170ba20b1400683af07de04644b6800909b1003600889a280131a5432e8693075e00241e283ea8017000c003800500020e540058a010136016c349868703720a22005c09b003d0026134811f087e1a1c7e682f1025e0ccc30a4003801e0182000c0330002001c006800b001201bc001902c801700ec02180a507d201bc029800b00ea16142be80ed0042009c02b89a300be00460f989cc801b00ec00380290056002e0298073008a0042001c00f03d601c42c380528003001c00080030052002c2c5801c801700040298003801202440144001800e010c00280010006003c02180390026014a000c0070086001400080038086006c16d87790956457401540018136010c003800f0aaa0274056804900e600040018127005a018c00a858b21b5000e00183250092002c0178f0a800f01bc1258043001a01dc01f806d203640b401d8601000e46a4019809b004900fe019803b00960064032802a806b00fc846401d864a01242338070801701440058047058212b4255801d0779002600480350012013c77f80411e0d013e004804f00ba3e2a012c5d10bf217dc01280670051000e0428002807300e400140778902000a005c00b000501d6047800280e70d8400140718382)) (q (ReplayFast.packedGroup 2 0x347e68008801b148401d825d072a184c29785990ac203a2004c27904ba131a002c03b000a002c00484651a3a02f400689ab00aa15f4011400d88ca347405e8001072a00f400c84151b1d002604d8008800b026c00580050013265c4bf8d4303e6260a002c03b0d261a1c00580030042001c002800100d2) (q (ReplayFast.packedGroup 1 0xc01b8d5901d9001e0358000800b001c02180a48007010c0018031002e26a400281f313a50016000852100760132001c00b000a000c010843f0002) (ReplayFast.packedGroup 0 0x1072a38fc003836b0a4200ac037803b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30213 : (runProg 6 (evenMask 217) (s30213,get4 s30213 0) p30213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h24 h60 h64 h76 h80 h92 h103 h108 h120 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u76 Z1449 76) 92) 124)
  have u90 := (R u124 (R u92 (R u76 Z1455 76) 92) 124)
  have u96 := (R u124 (R u92 (R u76 Z1458 76) 92) 124)
  have u84 := (R u124 (R u92 (R u76 Z1459 76) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4152,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z4858 u96 96),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2244,Z5492,Z2244,Z2244⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6394,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z244,(R Z4327 u96 96),Z244,Z244⟩,⟨(R u29 Z1567 29),Z5113,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u64 64),(R Z5624 u90 90),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3427,Z6612,Z3427,Z3427⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4536 u96 96),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1836,Z5230,Z1836,Z1836⟩,⟨(R u113 Z2613 113),Z5846,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3656,(R Z6842 u68 68),Z3656,Z3656⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4769,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2045,(R (R Z5363 u84 84) u96 96),Z2045,Z2045⟩,⟨(R u103 Z2830 103),(R Z6102 u74 74),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3876,Z7620,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4187,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1380,Z4889,Z1380,Z1380⟩,⟨(R u109 Z2321 109),(R Z5523 u91 91),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z6434,Z3209,Z3209⟩⟩,⟨⟨Z286,(R Z4374 u91 91),Z286,Z286⟩,⟨Z1723,(R Z5139 u96 96),Z1723,Z1723⟩,⟨(R u49 Z2497 49),(R Z5678 u91 91),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3493,(R Z6648 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4584,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u45 Z1880 45),(R Z5256 u91 91),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z5990 u68 68),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,⟨Z3729,(R Z7000 u64 64),Z3729,Z3729⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4789 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u120 Z2068 120),(R Z5398 u84 84),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6156,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,⟨(R Z3986 u84 84),(R Z7769 u108 108),(R Z3986 u84 84),(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4219,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1489 93),Z5071,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),Z5549,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6548,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z308,(R (R Z4426 u90 90) u96 96),Z308,Z308⟩,⟨Z1762,Z5177,Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R Z5723 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3555,Z6680,Z3555,Z3555⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4620,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1947,Z5283,Z1947,Z1947⟩,⟨(R u120 Z2763 120),(R Z6020 u68 68),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3771,(R (R Z7157 u64 64) u108 108),Z3771,Z3771⟩⟩,⟨⟨(R Z1142 u88 88),Z4812,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2150,Z5430,Z2150,Z2150⟩,⟨(R u124 Z2973 124),(R Z6218 u74 74),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4270 u84 84) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1506 29),(R Z5091 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z5587 u90 90) u91 91) u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,Z6580,Z3339,Z3339⟩⟩,⟨⟨Z354,(R Z4495 u91 91),Z354,Z354⟩,⟨Z1820,(R Z5210 u91 91),Z1820,Z1820⟩,⟨Z2574,Z5769,Z2574,Z2574⟩,⟨Z3616,(R Z6725 u68 68),Z3616,Z3616⟩⟩,⟨⟨Z894,Z4730,Z894,Z894⟩,⟨(R u103 Z2009 103),(R Z5325 u84 84),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2787,Z6066,Z2787,Z2787⟩,⟨Z3824,Z7531,Z3824,Z3824⟩⟩,⟨⟨(R Z1195 u88 88),(R Z4833 u90 90),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2197,(R Z5457 u96 96),Z2197,Z2197⟩,⟨(R u124 Z3026 124),(R (R Z6292 u64 64) u75 75),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4163,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1260 29),Z4863,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2297 45),Z5501,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6410,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z256,Z4334,Z256,Z256⟩,⟨(R u93 Z1594 93),(R Z5118 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5653 u91 91) u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3454,Z6624,Z3454,Z3454⟩⟩,⟨⟨Z477,(R Z4550 u96 96),Z477,Z477⟩,⟨Z1845,(R (R Z5236 u90 90) u96 96),Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z5935,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,(R Z6850 u68 68),Z3672,Z3672⟩⟩,⟨⟨(R u24 Z990 24),(R Z4773 u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z2056 u56 56),(R (R Z5368 u84 84) u96 96),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2869 120),Z6120,(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3880,Z7733,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4195,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1386,Z4897,Z1386,Z1386⟩,⟨(R u109 Z2325 109),(R Z5531 u91 91),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3235 u64 64),Z6444,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z290,Z4384,Z290,Z290⟩,⟨Z1736,(R Z5146 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2505 49),(R Z5700 u91 91),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,Z6654,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4595,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1906 109),(R Z5261 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z5998 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3739,(R Z7015 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4797 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u120 Z2075 120),(R Z5407 u84 84),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u113 Z2927 113),(R Z6178 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z3998 u90 90),(R (R Z7781 u64 64) u108 108),(R Z3998 u90 90),(R Z3998 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4246,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1493 93),(R (R Z5075 u84 84) u90 90),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z5554,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,Z6556,Z3317,Z3317⟩⟩,⟨⟨(R u103 Z330 103),(R Z4442 u90 90),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1788 u39 39),Z5192,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),(R Z5736 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3570,Z6692,Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4656,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1957,Z5301,Z1957,Z1957⟩,⟨Z2770,(R (R Z6028 u64 64) u68 68),Z2770,Z2770⟩,⟨Z3794,(R (R (R Z7277 u64 64) u74 74) u108 108),Z3794,Z3794⟩⟩,⟨⟨(R Z1147 u88 88),Z4816,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2157,(R Z5434 u90 90),Z2157,Z2157⟩,⟨(R u124 Z2984 124),(R Z6242 u75 75),(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4026⟩⟩,⟨⟨⟨Z160,(R Z4288 u84 84),Z160,Z160⟩,⟨(R u29 Z1510 29),Z5096,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),(R (R Z5598 u90 90) u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3353,Z6588,Z3353,Z3353⟩⟩,⟨⟨Z360,(R Z4515 u96 96),Z360,Z360⟩,⟨Z1824,Z5215,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z5781,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R (R Z6741 u68 68) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z907,Z4753,Z907,Z907⟩,⟨(R u103 Z2021 103),(R Z5331 u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6074 u108 108),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩,⟨Z3847,(R Z7545 u64 64),Z3847,Z3847⟩⟩,⟨⟨(R Z1199 u88 88),(R Z4839 u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2209,(R Z5463 u96 96),Z2209,Z2209⟩,⟨(R u124 Z3033 124),Z6364,(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4168,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1304 u90 90) u91 91),Z4870,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 Z2313 109),(R Z5511 u90 90),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),Z6418,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z267,Z4347,Z267,Z267⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5126 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2476 80),(R (R Z5658 u91 91) u96 96),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3460,(R Z6630 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z524,Z4555,Z524,Z524⟩,⟨(R Z1865 u108 108),(R Z5241 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2651 u56 56),(R Z5960 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3690,(R (R Z6862 u64 64) u68 68),Z3690,Z3690⟩⟩,⟨⟨(R u24 Z996 24),Z4778,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 Z2060 103),(R Z5375 u84 84),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u120 Z2877 120),Z6138,(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨Z3885,(R Z7741 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4203 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1476 29),Z5059,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),(R Z5536 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3260,Z6534,Z3260,Z3260⟩⟩,⟨⟨Z294,Z4403,Z294,Z294⟩,⟨Z1753,Z5152,Z1753,Z1753⟩,⟨(R u113 Z2510 113),(R Z5710 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z6662,Z3506,Z3506⟩⟩,⟨⟨Z696,Z4602,Z696,Z696⟩,⟨Z1928,(R Z5267 u96 96),Z1928,Z1928⟩,⟨Z2742,(R (R Z6004 u68 68) u108 108),Z2742,Z2742⟩,⟨Z3759,(R (R Z7046 u74 74) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u24 Z1098 24),(R Z4801 u91 91),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z2110 109),(R Z5418 u90 90),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R Z6196 u74 74),Z2942,Z2942⟩,⟨(R Z4003 u91 91),(R Z7801 u108 108),(R Z4003 u91 91),(R Z4003 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4251,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1498 93),(R Z5079 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z5570,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3321,(R Z6567 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u103 Z336 103),(R Z4451 u90 90),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u103 Z1798 103),(R Z5198 u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2551 113),(R Z5742 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,(R Z6707 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4675,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1969,Z5312,Z1969,Z1969⟩,⟨(R u120 Z2774 120),(R Z6036 u74 74),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3810,(R (R Z7319 u64 64) u75 75),Z3810,Z3810⟩⟩,⟨⟨(R u24 Z1152 24),Z4821,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2183 u108 108),(R (R Z5443 u91 91) u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,(R Z6262 u75 75),Z2999,Z2999⟩,Z4032⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4306 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1553,(R Z5102 u90 90),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5603 u90 90) u96 96),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3373,(R Z6599 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u24 Z369 24),(R Z4519 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1828,Z5221,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z5800,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,(R (R Z6805 u64 64) u68 68),Z3639,Z3639⟩⟩,⟨⟨(R Z932 u84 84),Z4758,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z2025 103),(R Z5339 u84 84),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2817 120),Z6082,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3854,(R Z7556 u64 64),Z3854,Z3854⟩⟩,⟨⟨(R u24 Z1204 24),(R Z4847 u91 91),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2229,Z5471,Z2229,Z2229⟩,⟨(R u124 Z3080 124),(R Z6376 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩,(R Z4138 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4182,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1328 u28 28),Z4883,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2317 109),(R Z5516 u90 90),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,Z6426,Z3205,Z3205⟩⟩,⟨⟨Z281,Z4366,Z281,Z281⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5133 u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5667 u91 91),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3467,(R Z6638 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z531,Z4566,Z531,Z531⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5247 u91 91) u96 96),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z5974 u68 68),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3712,(R (R Z6873 u64 64) u68 68),Z3712,Z3712⟩⟩,⟨⟨Z1005,(R Z4784 u84 84),Z1005,Z1005⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z5381 u84 84),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2887 120),Z6148,(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3980,(R Z7749 u108 108),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4212 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1485 93),Z5064,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),Z5542,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u120 Z3292 120),(R Z6542 u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z298,Z4418,Z298,Z298⟩,⟨Z1757,Z5160,Z1757,Z1757⟩,⟨Z2522,(R Z5716 u96 96),Z2522,Z2522⟩,⟨Z3545,(R Z6672 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R Z745 u16 16),Z4615,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1940,Z5276,Z1940,Z1940⟩,⟨Z2754,(R Z6012 u68 68),Z2754,Z2754⟩,⟨Z3764,(R Z7130 u108 108),Z3764,Z3764⟩⟩,⟨⟨(R u24 Z1111 24),Z4806,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2122 109),Z5422,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R Z6210 u74 74),Z2965,Z2965⟩,⟨Z4011,(R Z7825 u108 108),Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4259 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1502 29),(R Z5086 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2381,Z5576,Z2381,Z2381⟩,⟨Z3328,(R Z6574 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4470 u91 91) u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u103 Z1809 103),(R Z5206 u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),Z5754,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3596,(R Z6713 u68 68),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4692,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1974,(R Z5317 u84 84),Z1974,Z1974⟩,⟨Z2778,Z6050,Z2778,Z2778⟩,⟨Z3818,(R Z7494 u108 108),Z3818,Z3818⟩⟩,⟨⟨Z1161,(R (R Z4827 u90 90) u96 96),Z1161,Z1161⟩,⟨(R Z2187 u74 74),(R Z5452 u91 91),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3018,(R Z6274 u75 75),Z3018,Z3018⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4314,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1557 29),Z5106,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5612 u90 90),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3390,(R Z6604 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z388 80),(R Z4530 u96 96),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1832,Z5225,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z5809,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3645,(R (R Z6817 u64 64) u68 68),Z3645,Z3645⟩⟩,⟨⟨Z941,Z4763,Z941,Z941⟩,⟨(R u103 Z2029 103),(R (R (R Z5352 u84 84) u91 91) u96 96),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6090,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,⟨Z3868,(R Z7605 u108 108),Z3868,Z3868⟩⟩,⟨⟨(R u24 Z1212 24),(R Z4852 u96 96),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5476,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6384,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩,(R Z4146 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4155,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u24 Z1226 24) u56 56),Z4859,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2247,Z5494,Z2247,Z2247⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6398 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z247,(R Z4328 u96 96),Z247,Z247⟩,⟨(R u29 Z1568 29),Z5114,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2457 u16 16),(R Z5645 u90 90),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3430,Z6614,Z3430,Z3430⟩⟩,⟨⟨Z465,(R Z4546 u96 96),Z465,Z465⟩,⟨Z1837,Z5233,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z5852,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3665,(R (R Z6847 u64 64) u68 68),Z3665,Z3665⟩⟩,⟨⟨(R Z985 u84 84),Z4770,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2048,(R (R Z5364 u84 84) u96 96),Z2048,Z2048⟩,⟨(R u103 Z2833 103),(R Z6104 u74 74),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3877,(R Z7622 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4188,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1381 u28 28),Z4892,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2322 109),(R Z5525 u91 91),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z6436,Z3211,Z3211⟩⟩,⟨⟨Z287,(R Z4378 u96 96),Z287,Z287⟩,⟨Z1733,(R Z5141 u96 96),Z1733,Z1733⟩,⟨(R u49 Z2499 49),(R Z5679 u91 91),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3495,(R (R Z6650 u64 64) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4587,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1894 u39 39),(R Z5257 u91 91),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2682 49),(R Z5992 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3733,Z7003,Z3733,Z3733⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4792 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2069,(R Z5402 u84 84),Z2069,Z2069⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6160,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,⟨Z3990,Z7770,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4227,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1490 93),Z5072,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z5550,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3302 124),Z6550,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z314,(R (R Z4427 u90 90) u96 96),Z314,Z314⟩,⟨Z1763,Z5178,Z1763,Z1763⟩,⟨(R u49 Z2527 49),(R Z5724 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3559,Z6682,Z3559,Z3559⟩⟩,⟨⟨(R u80 Z805 80),Z4651,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1948,Z5293,Z1948,Z1948⟩,⟨(R u120 Z2764 120),(R Z6022 u68 68),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3773,Z7165,Z3773,Z3773⟩⟩,⟨⟨(R Z1143 u88 88),(R Z4813 u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2151,(R (R Z5431 u90 90) u91 91),Z2151,Z2151⟩,⟨(R u124 Z2975 124),(R Z6220 u74 74),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4276 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1507 29),Z5092,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),(R (R Z5593 u90 90) u91 91),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3341,Z6582,Z3341,Z3341⟩⟩,⟨⟨(R u24 Z356 24),(R Z4496 u91 91),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1821,(R Z5211 u96 96),Z1821,Z1821⟩,⟨Z2575,Z5772,Z2575,Z2575⟩,⟨Z3618,(R (R Z6730 u64 64) u68 68),Z3618,Z3618⟩⟩,⟨⟨Z900,Z4731,Z900,Z900⟩,⟨(R u103 Z2010 103),(R (R Z5327 u84 84) u90 90),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2802,Z6068,Z2802,Z2802⟩,⟨Z3825,(R Z7539 u108 108),Z3825,Z3825⟩⟩,⟨⟨(R Z1196 u88 88),(R Z4836 u90 90),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2198,(R Z5458 u96 96),Z2198,Z2198⟩,⟨(R u124 Z3028 124),Z6350,(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4164,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u29 Z1261 29),Z4866,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2299 45),Z5502,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6412,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z261,Z4336,Z261,Z261⟩,⟨(R u93 Z1595 93),(R Z5120 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5654 u91 91) u96 96),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3455,(R Z6625 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z478,(R Z4551 u96 96),Z478,Z478⟩,⟨Z1847,(R Z5237 u90 90),Z1847,Z1847⟩,⟨Z2628,(R Z5954 u68 68),Z2628,Z2628⟩,⟨Z3675,(R (R Z6855 u64 64) u68 68),Z3675,Z3675⟩⟩,⟨⟨Z992,Z4774,Z992,Z992⟩,⟨(R u103 Z2057 103),(R (R Z5371 u84 84) u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 Z2871 120),Z6130,(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z3881,(R Z7734 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1471 29),Z4903,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R Z5532 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,(R Z6446 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z291,Z4386,Z291,Z291⟩,⟨Z1749,(R Z5147 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2506 113),(R Z5701 u91 91),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,Z6656,Z3501,Z3501⟩⟩,⟨⟨Z671,Z4596,Z671,Z671⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5262 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),(R Z6000 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3741,(R Z7017 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4798 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u120 Z2076 120),(R Z5410 u84 84),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2928 113),(R Z6182 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R Z3999 u90 90),Z7789,(R Z3999 u90 90),(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z4247,Z88,Z88⟩,⟨(R u93 Z1494 93),(R (R Z5076 u84 84) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z5557,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,Z6560,Z3318,Z3318⟩⟩,⟨⟨(R u103 Z333 103),(R Z4443 u90 90),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1789,(R Z5193 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R Z5737 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3572,Z6694,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4667,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1962,Z5302,Z1962,Z1962⟩,⟨(R u120 Z2771 120),Z6030,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3795,(R (R Z7282 u64 64) u74 74),Z3795,Z3795⟩⟩,⟨⟨Z1148,Z4817,Z1148,Z1148⟩,⟨Z2159,(R Z5438 u90 90),Z2159,Z2159⟩,⟨(R u124 Z2986 124),(R Z6256 u75 75),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4027⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4292 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1534 93),Z5097,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5599 u90 90) u96 96),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3357,Z6596,Z3357,Z3357⟩⟩,⟨⟨(R u24 Z363 24),(R Z4516 u96 96),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1825,Z5216,Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z5782,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R Z6742 u68 68),Z3633,Z3633⟩⟩,⟨⟨Z908,(R Z4755 u90 90),Z908,Z908⟩,⟨(R u103 Z2022 103),(R Z5333 u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6076 u108 108),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩,⟨Z3849,(R Z7546 u108 108),Z3849,Z3849⟩⟩,⟨⟨Z1200,(R Z4840 u91 91),Z1200,Z1200⟩,⟨Z2210,Z5464,Z2210,Z2210⟩,⟨Z3037,Z6366,Z3037,Z3037⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4170,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1316,Z4871,Z1316,Z1316⟩,⟨(R u109 Z2314 109),(R Z5512 u90 90),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),Z6420,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z270,Z4351,Z270,Z270⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5127 u91 91) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2477 80),(R (R Z5661 u91 91) u96 96),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3462,(R Z6632 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z525,Z4556,Z525,Z525⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5242 u90 90),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2652 u60 60),(R (R Z5962 u68 68) u74 74),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3691,(R (R Z6863 u68 68) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z999,Z4779,Z999,Z999⟩,⟨(R u103 Z2061 103),(R Z5376 u84 84),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2878 120),Z6140,(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3886,Z7742,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4207 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1477 29),(R Z5060 u90 90),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z5537 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3261,Z6536,Z3261,Z3261⟩⟩,⟨⟨Z295,Z4414,Z295,Z295⟩,⟨Z1754,Z5155,Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z5711 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3508,Z6664,Z3508,Z3508⟩⟩,⟨⟨(R u80 Z712 80),Z4603,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1934,Z5270,Z1934,Z1934⟩,⟨Z2743,(R Z6006 u68 68),Z2743,Z2743⟩,⟨Z3761,Z7087,Z3761,Z3761⟩⟩,⟨⟨Z1105,(R Z4802 u96 96),Z1105,Z1105⟩,⟨(R u109 Z2115 109),(R Z5419 u91 91),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z6198 u74 74),Z2946,Z2946⟩,⟨(R Z4004 u91 91),(R (R Z7802 u64 64) u108 108),(R Z4004 u91 91),(R Z4004 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4252,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1499 93),(R Z5081 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z5571,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3323,(R Z6568 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u103 Z341 103),(R Z4452 u90 90),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1799,(R Z5199 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z5745 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R Z6708 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4687,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1971,(R Z5313 u84 84),Z1971,Z1971⟩,⟨(R u120 Z2775 120),(R Z6038 u75 75),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3811,(R (R Z7370 u75 75) u108 108),Z3811,Z3811⟩⟩,⟨⟨(R u24 Z1154 24),Z4824,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5445 u91 91),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3011,(R (R Z6268 u75 75) u108 108),Z3011,Z3011⟩,Z4042⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4310 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1554 29),(R Z5103 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),(R (R Z5606 u90 90) u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,(R Z6600 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z372 24),(R Z4525 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1829,(R Z5222 u90 90),Z1829,Z1829⟩,⟨(R u49 Z2589 49),Z5801,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3641,(R Z6810 u68 68),Z3641,Z3641⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4759,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u103 Z2026 103),(R (R Z5342 u84 84) u90 90),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2818 120),Z6084,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3857,Z7559,Z3857,Z3857⟩⟩,⟨⟨(R u24 Z1206 24),(R Z4848 u91 91),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2236 u108 108),Z5472,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6378,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩,(R Z4142 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4183,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1329 u28 28),Z4884,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2318 109),(R Z5519 u90 90),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,Z6428,Z3206,Z3206⟩⟩,⟨⟨Z282,Z4367,Z282,Z282⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5136 u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),(R Z5670 u91 91),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3488,(R Z6640 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R Z536 u12 12),Z4568,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5249 u91 91),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u120 Z2660 120),(R Z5976 u68 68),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3716,(R Z6876 u68 68),Z3716,Z3716⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4785 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z2065 103),(R Z5383 u84 84),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6150,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,⟨Z3982,(R Z7751 u108 108),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4215,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1486 93),Z5066,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),Z5544,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3293,(R Z6543 u108 108),Z3293,Z3293⟩⟩,⟨⟨Z299,Z4419,Z299,Z299⟩,⟨Z1759,Z5163,Z1759,Z1759⟩,⟨(R u49 Z2523 49),(R Z5718 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3546,Z6674,Z3546,Z3546⟩⟩,⟨⟨(R Z747 u16 16),Z4616,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1943,Z5278,Z1943,Z1943⟩,⟨(R Z2757 u56 56),(R Z6014 u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3765,(R Z7145 u108 108),Z3765,Z3765⟩⟩,⟨⟨Z1114,Z4807,Z1114,Z1114⟩,⟨(R u109 Z2128 109),Z5424,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2967 u60 60),(R Z6212 u74 74),(R Z2967 u60 60),(R Z2967 u60 60)⟩,⟨Z4012,Z7835,Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4264 u84 84) u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1503 29),(R Z5087 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z5579,Z2382,Z2382⟩,⟨Z3331,(R Z6575 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4471 u91 91) u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1815,(R Z5207 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z5756,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R Z6721 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4702,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1975,(R Z5318 u84 84),Z1975,Z1975⟩,⟨Z2779,Z6052,Z2779,Z2779⟩,⟨Z3820,Z7498,Z3820,Z3820⟩⟩,⟨⟨Z1164,(R Z4828 u90 90),Z1164,Z1164⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5453 u91 91),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R Z3020 u60 60),(R Z6278 u75 75),(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4047⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4316,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1564 29),Z5108,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),(R Z5616 u90 90),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3413,Z6606,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z394 80),(R Z4531 u96 96),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1833,Z5226,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z5810,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3647,(R Z6839 u68 68),Z3647,Z3647⟩⟩,⟨⟨Z957,Z4766,Z957,Z957⟩,⟨Z2030,(R (R Z5353 u84 84) u91 91),Z2030,Z2030⟩,⟨(R u120 Z2822 120),Z6092,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3873,(R Z7612 u108 108),Z3873,Z3873⟩⟩,⟨⟨(R u24 Z1213 24),(R Z4853 u96 96),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5479,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z6386,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩,(R Z4147 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4156,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u24 Z1227 24) u56 56),Z4861,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2253,Z5497,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6399 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z249,Z4331,Z249,Z249⟩,⟨(R u29 Z1569 29),(R (R Z5116 u90 90) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5646 u90 90),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3451,Z6616,Z3451,Z3451⟩⟩,⟨⟨Z466,(R Z4547 u96 96),Z466,Z466⟩,⟨Z1838,Z5234,Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z5855,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3668,(R Z6848 u68 68),Z3668,Z3668⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z4771 u90 90),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5366 u84 84) u96 96),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2867 120),Z6114,(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3878,Z7625,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4190 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1382 u28 28),Z4893,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2323 109),(R Z5527 u91 91),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3233 u64 64),Z6440,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z288,(R Z4379 u96 96),Z288,Z288⟩,⟨Z1734,(R Z5142 u96 96),Z1734,Z1734⟩,⟨(R u49 Z2500 49),(R Z5688 u91 91),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3496,(R (R Z6651 u64 64) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4588,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5258 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2693 49),(R Z5994 u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3735,(R Z7008 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z1065,(R Z4793 u84 84),Z1065,Z1065⟩,⟨(R u120 Z2072 120),(R Z5403 u84 84),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u49 Z2895 49),(R Z6166 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3992,(R Z7775 u64 64),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4231,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1491 93),(R Z5073 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z5552,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3304 120),Z6552,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z321,(R Z4432 u90 90),Z321,Z321⟩,⟨Z1765,Z5182,Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R Z5732 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,(R Z6686 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4652,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1949,Z5296,Z1949,Z1949⟩,⟨Z2768,(R (R Z6026 u64 64) u68 68),Z2768,Z2768⟩,⟨Z3774,(R Z7207 u74 74),Z3774,Z3774⟩⟩,⟨⟨(R Z1144 u88 88),(R Z4814 u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2152,(R (R Z5432 u90 90) u96 96),Z2152,Z2152⟩,⟨Z2978,(R (R Z6232 u64 64) u74 74),Z2978,Z2978⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4278 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1508 29),Z5093,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R (R Z5596 u90 90) u91 91),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3351,Z6584,Z3351,Z3351⟩⟩,⟨⟨Z357,(R Z4507 u91 91),Z357,Z357⟩,⟨Z1822,Z5212,Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z5773,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,(R Z6738 u68 68),Z3619,Z3619⟩⟩,⟨⟨Z904,Z4732,Z904,Z904⟩,⟨(R u103 Z2013 103),(R (R Z5329 u84 84) u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2805,Z6070,Z2805,Z2805⟩,⟨Z3830,Z7540,Z3830,Z3830⟩⟩,⟨⟨(R Z1197 u88 88),(R Z4837 u90 90),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2199,(R Z5459 u96 96),Z2199,Z2199⟩,⟨(R u124 Z3030 124),Z6352,(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4166,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1278,Z4867,Z1278,Z1278⟩,⟨(R u45 Z2303 45),(R (R Z5509 u90 90) u91 91),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6414,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z262,Z4343,Z262,Z262⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5121 u90 90),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2470 80),(R (R Z5656 u91 91) u96 96),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3456,(R Z6627 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z481 u12 12),(R Z4552 u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1850,(R Z5238 u90 90),Z1850,Z1850⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5956 u68 68),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3677,(R (R Z6856 u68 68) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z993,Z4775,Z993,Z993⟩,⟨(R u103 Z2058 103),(R (R Z5372 u84 84) u96 96),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u120 Z2872 120),Z6132,(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3882,Z7735,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4199,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1472 29),(R Z5057 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),(R Z5533 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3258,(R Z6448 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z292,Z4393,Z292,Z292⟩,⟨Z1750,Z5148,Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z5707 u91 91),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,Z6658,Z3503,Z3503⟩⟩,⟨⟨(R Z694 u16 16),Z4599,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5263 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,(R (R Z6002 u68 68) u108 108),Z2731,Z2731⟩,⟨Z3756,(R (R Z7021 u64 64) u108 108),Z3756,Z3756⟩⟩,⟨⟨Z1095,Z4799,Z1095,Z1095⟩,⟨Z2083,(R Z5411 u84 84),Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z6184 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4000 u90 90),(R Z7797 u108 108),(R Z4000 u90 90),(R Z4000 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4248,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1496 93),(R (R Z5077 u84 84) u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z5558,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,Z6564,Z3319,Z3319⟩⟩,⟨⟨Z334,(R Z4447 u90 90),Z334,Z334⟩,⟨(R u103 Z1796 103),(R Z5194 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),(R Z5738 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3574,Z6696,Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4671,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1963,Z5305,Z1963,Z1963⟩,⟨(R u120 Z2772 120),Z6032,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3799,(R Z7285 u74 74),Z3799,Z3799⟩⟩,⟨⟨(R u24 Z1149 24),Z4819,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2170,(R Z5441 u90 90),Z2170,Z2170⟩,⟨Z2989,(R Z6258 u75 75),Z2989,Z2989⟩,Z4028⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4294 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1535 93),Z5100,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),(R (R Z5601 u90 90) u96 96),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3359,(R Z6597 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u24 Z365 24),(R Z4517 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1826,Z5217,Z1826,Z1826⟩,⟨(R u49 Z2586 49),Z5788,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3635,(R Z6798 u68 68),Z3635,Z3635⟩⟩,⟨⟨Z928,(R Z4756 u91 91),Z928,Z928⟩,⟨(R u103 Z2023 103),(R Z5334 u84 84),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 Z2815 120),Z6078,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3850,(R (R Z7551 u64 64) u108 108),Z3850,Z3850⟩⟩,⟨⟨(R u24 Z1202 24),(R Z4842 u91 91),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2211,Z5467,Z2211,Z2211⟩,⟨Z3042,Z6368,Z3042,Z3042⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4171,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1317,Z4874,Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R Z5514 u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,(R Z6422 u108 108),Z3183,Z3183⟩⟩,⟨⟨Z276,Z4363,Z276,Z276⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5128 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2481 80),(R (R Z5662 u91 91) u96 96),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3463,(R Z6634 u108 108),Z3463,Z3463⟩⟩,⟨⟨Z528,Z4563,Z528,Z528⟩,⟨(R Z1867 u68 68),(R Z5245 u90 90),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z5964 u68 68) u74 74),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3708,(R (R Z6866 u68 68) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u24 Z1001 24),Z4782,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z5377 u84 84),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2880 120),(R Z6142 u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩,⟨Z3978,(R Z7747 u64 64),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4210 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1483 29),(R Z5062 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),(R Z5540 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3263,Z6538,Z3263,Z3263⟩⟩,⟨⟨Z296,Z4415,Z296,Z296⟩,⟨Z1755,Z5156,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z5712 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3519,Z6666,Z3519,Z3519⟩⟩,⟨⟨(R Z722 u74 74),Z4604,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1936,Z5272,Z1936,Z1936⟩,⟨Z2751,(R Z6008 u68 68),Z2751,Z2751⟩,⟨Z3762,Z7099,Z3762,Z3762⟩⟩,⟨⟨(R u24 Z1107 24),Z4803,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2116 109),(R Z5420 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2953,(R Z6202 u74 74),Z2953,Z2953⟩,⟨(R Z4006 u96 96),(R Z7807 u64 64),(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4254 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1500,(R Z5082 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z5572,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3324,Z6570,Z3324,Z3324⟩⟩,⟨⟨(R u103 Z342 103),(R Z4468 u90 90),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1800,(R Z5201 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R Z5746 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3593,(R Z6711 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4688,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1972,(R (R Z5315 u84 84) u91 91),Z1972,Z1972⟩,⟨(R u120 Z2776 120),Z6046,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3813,(R Z7390 u75 75),Z3813,Z3813⟩⟩,⟨⟨(R u24 Z1155 24),Z4825,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5447 u91 91),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3015,(R Z6270 u75 75),Z3015,Z3015⟩,Z4043⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4311 u84 84),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1555 29),(R Z5104 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R (R Z5607 u90 90) u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3382,(R Z6602 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z381 80),(R Z4526 u96 96),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1830,(R Z5223 u91 91),Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z5802,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3642,(R (R Z6811 u68 68) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R Z934 u90 90),Z4761,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u103 Z2027 103),(R (R Z5347 u84 84) u90 90),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6086,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,⟨Z3861,(R Z7565 u64 64),Z3861,Z3861⟩⟩,⟨⟨(R u24 Z1207 24),(R Z4849 u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5474,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u124 Z3083 124),Z6380,(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R Z4143 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4184,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1330 u28 28),Z4887,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2319 109),(R Z5520 u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,Z6430,Z3207,Z3207⟩⟩,⟨⟨Z283,Z4368,Z283,Z283⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5137 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),(R Z5673 u91 91),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3489,(R Z6643 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z618,Z4572,Z618,Z618⟩,⟨Z1871,(R Z5251 u91 91),Z1871,Z1871⟩,⟨(R u124 Z2662 124),(R Z5978 u68 68),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3719,Z6893,Z3719,Z3719⟩⟩,⟨⟨(R Z1013 u28 28),(R (R Z4786 u84 84) u90 90),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z5384 u84 84),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6152,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,⟨Z3983,(R (R Z7753 u64 64) u108 108),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4216,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1487 93),Z5067,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z5545,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6544 u108 108),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z300,Z4420,Z300,Z300⟩,⟨Z1760,Z5164,Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R Z5719 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3547,Z6676,Z3547,Z3547⟩⟩,⟨⟨(R Z748 u16 16),Z4618,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1945,Z5279,Z1945,Z1945⟩,⟨(R Z2758 u56 56),(R Z6016 u68 68),(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3767,Z7146,Z3767,Z3767⟩⟩,⟨⟨Z1140,Z4808,Z1140,Z1140⟩,⟨Z2133,Z5425,Z2133,Z2133⟩,⟨(R Z2968 u60 60),(R Z6214 u74 74),(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨Z4014,Z7844,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4266 u84 84) u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1504 29),Z5088,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z5580,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R Z6576 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z347,(R Z4476 u91 91),Z347,Z347⟩,⟨Z1818,Z5208,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z5759,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,(R Z6722 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4703,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1976,(R Z5321 u84 84),Z1976,Z1976⟩,⟨Z2780,Z6062,Z2780,Z2780⟩,⟨Z3821,(R Z7500 u64 64),Z3821,Z3821⟩⟩,⟨⟨Z1167,(R Z4829 u90 90),Z1167,Z1167⟩,⟨Z2189,(R Z5454 u96 96),Z2189,Z2189⟩,⟨(R Z3021 u60 60),(R Z6284 u75 75),(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4325 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1565 29),Z5109,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R Z5620 u90 90),Z2435,Z2435⟩,⟨Z3417,Z6608,Z3417,Z3417⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4534 u96 96),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1834,Z5228,Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z5816,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3649,(R Z6840 u68 68),Z3649,Z3649⟩⟩,⟨⟨Z959,Z4767,Z959,Z959⟩,⟨Z2041,(R (R Z5358 u84 84) u91 91),Z2041,Z2041⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6094,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,⟨Z3874,(R Z7614 u108 108),Z3874,Z3874⟩⟩,⟨⟨(R u24 Z1215 24),(R Z4854 u96 96),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2241 u75 75),Z5480,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6388,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩,(R Z4148 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4162,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1255 29),Z4862,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5498,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6400 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z250,Z4332,Z250,Z250⟩,⟨(R u93 Z1593 93),(R Z5117 u90 90),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5652 u90 90),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3452,Z6620,Z3452,Z3452⟩⟩,⟨⟨Z476,(R Z4548 u96 96),Z476,Z476⟩,⟨Z1840,(R (R Z5235 u90 90) u91 91),Z1840,Z1840⟩,⟨(R u113 Z2616 113),Z5868,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3671,(R (R Z6849 u68 68) u108 108),Z3671,Z3671⟩⟩,⟨⟨(R Z988 u91 91),(R Z4772 u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5367 u84 84) u96 96),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u120 Z2868 120),Z6118,(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3879,(R Z7631 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4194,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1383 u28 28),Z4896,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2324 109),(R Z5530 u91 91),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),Z6442,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z289,(R Z4380 u96 96),Z289,Z289⟩,⟨Z1735,(R Z5143 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2502 49),(R Z5691 u91 91),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3498,(R (R Z6652 u64 64) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4593,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1905 109),(R Z5259 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R Z5996 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3738,(R Z7009 u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4794 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u120 Z2073 120),(R Z5406 u84 84),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2921 113),(R Z6168 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3994,(R Z7776 u108 108),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4235,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1492 93),(R Z5074 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z5553,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6554,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4436 u90 90),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1786 u39 39),Z5186,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),(R Z5733 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,(R Z6687 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4655,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1950,Z5297,Z1950,Z1950⟩,⟨Z2769,(R (R Z6027 u64 64) u68 68),Z2769,Z2769⟩,⟨Z3793,(R (R Z7250 u74 74) u108 108),Z3793,Z3793⟩⟩,⟨⟨(R Z1145 u88 88),(R Z4815 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2156,(R Z5433 u90 90),Z2156,Z2156⟩,⟨(R u124 Z2983 124),(R Z6238 u75 75),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4024⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4280 u84 84),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u29 Z1509 29),Z5095,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2398 45),(R (R Z5597 u90 90) u91 91),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3352,Z6586,Z3352,Z3352⟩⟩,⟨⟨(R u24 Z359 24),(R Z4514 u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1823,Z5213,Z1823,Z1823⟩,⟨(R u49 Z2577 49),Z5778,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,(R Z6740 u68 68),Z3620,Z3620⟩⟩,⟨⟨Z906,(R Z4752 u84 84),Z906,Z906⟩,⟨(R u103 Z2016 103),(R Z5330 u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6072,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3843,Z7542,Z3843,Z3843⟩⟩,⟨⟨(R Z1198 u88 88),(R (R Z4838 u91 91) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2205,(R Z5462 u96 96),Z2205,Z2205⟩,⟨(R u124 Z3031 124),Z6362,(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4167,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1299 93),Z4869,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2312 45),(R (R Z5510 u90 90) u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,Z6416,Z3158,Z3158⟩⟩,⟨⟨Z263,Z4344,Z263,Z263⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5122 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2471 80),(R (R Z5657 u91 91) u96 96),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3458,(R Z6628 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R Z483 u12 12),Z4554,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1856,(R Z5240 u90 90),Z1856,Z1856⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z5958 u68 68),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3689,(R Z6857 u68 68),Z3689,Z3689⟩⟩,⟨⟨(R u24 Z995 24),Z4777,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z5373 u84 84),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u120 Z2874 120),Z6134,(R u120 Z2874 120),(R u120 Z2874 120)⟩,⟨Z3883,(R Z7740 u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z35,Z4200,Z35,Z35⟩,⟨(R u29 Z1475 29),Z5058,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,(R Z5535 u96 96),Z2329,Z2329⟩,⟨Z3259,Z6533,Z3259,Z3259⟩⟩,⟨⟨Z293,Z4399,Z293,Z293⟩,⟨Z1752,Z5150,Z1752,Z1752⟩,⟨(R u113 Z2509 113),(R Z5708 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z6660,Z3505,Z3505⟩⟩,⟨⟨(R Z695 u16 16),Z4600,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1924,(R Z5266 u96 96),Z1924,Z1924⟩,⟨Z2734,(R (R Z6003 u68 68) u108 108),Z2734,Z2734⟩,⟨Z3758,Z7029,Z3758,Z3758⟩⟩,⟨⟨(R u24 Z1096 24),(R Z4800 u90 90),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z2084 45),(R Z5417 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R Z6194 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4002 u91 91),(R Z7798 u108 108),(R Z4002 u91 91),(R Z4002 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4250,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1497 93),(R Z5078 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z5567,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3320,(R Z6566 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u103 Z335 103),(R Z4448 u90 90),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u103 Z1797 103),(R (R Z5197 u84 84) u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2549 113),(R Z5741 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3575,(R Z6700 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R (R u80 Z827 80) u96 96),Z4672,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨Z1966,Z5306,Z1966,Z1966⟩,⟨(R u120 Z2773 120),(R Z6034 u74 74),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3800,(R Z7312 u75 75),Z3800,Z3800⟩⟩,⟨⟨(R u24 Z1151 24),Z4820,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2179,(R Z5442 u90 90),Z2179,Z2179⟩,⟨(R Z2997 u90 90),(R Z6260 u75 75),(R Z2997 u90 90),(R Z2997 u90 90)⟩,Z4031⟩⟩,⟨⟨⟨Z164,(R Z4296 u84 84),Z164,Z164⟩,⟨(R u93 Z1536 93),Z5101,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),(R (R Z5602 u90 90) u96 96),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3372,(R Z6598 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z366,(R Z4518 u96 96),Z366,Z366⟩,⟨Z1827,Z5220,Z1827,Z1827⟩,⟨(R u49 Z2587 49),Z5797,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3637,(R (R Z6799 u68 68) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z4757 u96 96),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u103 Z2024 103),(R Z5335 u84 84),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6080,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,⟨Z3852,Z7554,Z3852,Z3852⟩⟩,⟨⟨(R u24 Z1203 24),(R Z4844 u91 91),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2215,Z5468,Z2215,Z2215⟩,⟨(R u124 Z3079 124),(R Z6374 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1327,Z4875,Z1327,Z1327⟩,⟨(R u109 Z2316 109),(R Z5515 u90 90),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R Z6424 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z277,Z4364,Z277,Z277⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5132 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2482 u108 108),(R Z5666 u91 91),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3465,(R Z6636 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z530,Z4564,Z530,Z530⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5246 u90 90),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z5966 u68 68) u75 75),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3710,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u24 Z1002 24),Z4783,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z2063 103),(R Z5380 u84 84),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 Z2883 120),Z6146,(R u120 Z2883 120),(R u120 Z2883 120)⟩,⟨Z3979,(R Z7748 u108 108),Z3979,Z3979⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4211 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1484 93),Z5063,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),(R Z5541 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3291 124),Z6540,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z297,Z4416,Z297,Z297⟩,⟨Z1756,Z5158,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z5715 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3521,Z6668,Z3521,Z3521⟩⟩,⟨⟨Z724,Z4614,Z724,Z724⟩,⟨Z1937,Z5275,Z1937,Z1937⟩,⟨Z2752,(R Z6010 u68 68),Z2752,Z2752⟩,⟨Z3763,Z7129,Z3763,Z3763⟩⟩,⟨⟨(R u24 Z1108 24),Z4804,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2121 109),Z5421,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2964,(R Z6204 u74 74),Z2964,Z2964⟩,⟨(R Z4007 u96 96),Z7810,(R Z4007 u96 96),(R Z4007 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4258 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1501 29),(R Z5083 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z5575,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3327,Z6572,Z3327,Z3327⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4469 u91 91) u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u103 Z1808 103),(R Z5203 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),(R Z5752 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3595,(R Z6712 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4691,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1973,(R (R Z5316 u84 84) u96 96),Z1973,Z1973⟩,⟨Z2777,Z6048,Z2777,Z2777⟩,⟨Z3816,Z7493,Z3816,Z3816⟩⟩,⟨⟨(R u24 Z1158 24),(R (R Z4826 u90 90) u91 91),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5449 u91 91),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3016,(R Z6272 u75 75),Z3016,Z3016⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4312 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1556 29),Z5105,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5608 u90 90),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3385,(R Z6603 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z383,(R Z4527 u96 96),Z383,Z383⟩,⟨Z1831,(R Z5224 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2591 49),Z5806,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3644,(R Z6812 u68 68),Z3644,Z3644⟩⟩,⟨⟨Z936,Z4762,Z936,Z936⟩,⟨(R u103 Z2028 103),(R (R Z5350 u84 84) u90 90),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2820 120),Z6088,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3866,(R Z7566 u64 64),Z3866,Z3866⟩⟩,⟨⟨(R u24 Z1209 24),(R Z4850 u96 96),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5475,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z6382,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩,(R Z4144 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4186,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1376,Z4888,Z1376,Z1376⟩,⟨(R u109 Z2320 109),(R (R Z5521 u91 91) u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,Z6432,Z3208,Z3208⟩⟩,⟨⟨Z285,(R Z4369 u90 90),Z285,Z285⟩,⟨Z1712,(R Z5138 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2495 49),(R Z5675 u91 91),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3491,(R Z6644 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4583,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u45 Z1879 45),(R Z5253 u91 91),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z5980 u68 68),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3724,(R Z6994 u108 108),Z3724,Z3724⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4788 u84 84) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2067,(R Z5389 u84 84),Z2067,Z2067⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6154,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,⟨Z3984,Z7761,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4218,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1488 93),Z5068,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z5546,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3298 120),Z6546,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z302,(R (R Z4425 u90 90) u96 96),Z302,Z302⟩,⟨Z1761,Z5176,Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R Z5720 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3550,Z6678,Z3550,Z3550⟩⟩,⟨⟨(R Z776 u75 75),Z4619,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1946,Z5280,Z1946,Z1946⟩,⟨(R u120 Z2762 120),(R Z6018 u68 68),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3769,(R Z7155 u108 108),Z3769,Z3769⟩⟩,⟨⟨Z1141,Z4811,Z1141,Z1141⟩,⟨Z2136,Z5426,Z2136,Z2136⟩,⟨(R Z2970 u60 60),(R Z6216 u74 74),(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4015,(R Z7848 u64 64),Z4015,Z4015⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4268 u84 84) u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1505 29),(R Z5089 u90 90),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z5586,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3337,Z6578,Z3337,Z3337⟩⟩,⟨⟨Z353,(R Z4487 u91 91),Z353,Z353⟩,⟨Z1819,(R Z5209 u90 90),Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z5760,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R Z6723 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4707,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2007 103),(R Z5322 u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2785,Z6064,Z2785,Z2785⟩,⟨Z3823,(R Z7524 u108 108),Z3823,Z3823⟩⟩,⟨⟨Z1193,(R Z4832 u90 90),Z1193,Z1193⟩,⟨Z2192,(R Z5455 u96 96),Z2192,Z2192⟩,⟨(R Z3023 u60 60),(R Z6288 u75 75),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4326 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1566 29),Z5110,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2440,(R Z5623 u90 90),Z2440,Z2440⟩,⟨Z3422,Z6610,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z408 1),(R Z4535 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1835,Z5229,Z1835,Z1835⟩,⟨(R u113 Z2612 113),Z5838,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3651,(R (R Z6841 u68 68) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z960,(R Z4768 u84 84),Z960,Z960⟩,⟨Z2043,(R (R Z5362 u84 84) u91 91),Z2043,Z2043⟩,⟨(R u103 Z2827 103),(R Z6098 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3875,(R (R Z7617 u64 64) u108 108),Z3875,Z3875⟩⟩,⟨⟨(R u24 Z1218 24),(R Z4857 u96 96),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2243,Z5489,Z2243,Z2243⟩,⟨(R u124 (R u92 Z3096 92) 124),Z6392,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩,Z4151⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30213 ok30213)
