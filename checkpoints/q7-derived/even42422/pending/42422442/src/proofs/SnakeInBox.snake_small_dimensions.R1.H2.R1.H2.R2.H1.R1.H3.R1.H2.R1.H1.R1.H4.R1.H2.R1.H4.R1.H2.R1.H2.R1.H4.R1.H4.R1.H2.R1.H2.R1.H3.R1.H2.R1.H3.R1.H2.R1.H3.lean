import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s33864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 1130534362313244752) (lf 57349)) (node (lf 95119232770189) (lf 1144037461594194016) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806791) (lf 8265042157312772997160) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590573) (lf 1135012667535769664) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1946263563) (lf 734173611149213724) (lf 140750776483848) (lf 1946263563)) (node (lf 1098981675319574692) (lf 7896017197248293535772) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040023) (lf 7822284272944942678060) (lf 2040023) (lf 2040023)) (node (lf 69827109511255) (lf 1135043453861691470) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777031044682629126) (lf 878301994438541356) (lf 8560172045895129923620) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 8264898036627138740254) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 109962840309806) (lf 6375989279) (lf 6375989279)) (node (lf 9445872513900345131196) (lf 747682759690207244) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811084653856798556166) (lf 1144021519950659638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 10603839518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 117659824472116) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 1130531060825522212) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1099008061853302892) (lf 1597587)) (node (lf 61026049777679) (lf 6346391615862070296604) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223439) (lf 1134999473396236328) (lf 6510223439) (lf 6510223439)) (node (lf 13503516619794991923246) (lf 112163608428616) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918820095354028164) (lf 963877533110681628) (lf 936825693675880460) (lf 918820095354028164)) (node (lf 135252682399910) (lf 7379562406379015110684) (lf 135252682399910) (lf 135252682399910)) (node (lf 680011) (lf 9298077842039919706156) (lf 680011) (lf 680011)) (node (lf 136905775308983) (lf 136354475212896) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302559) (lf 1144008874291871788) (lf 1153049059096592422) (lf 1302559)) (node (lf 4228243487) (lf 9297933719155262193694) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 9298113871936450363438) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099733975230) (lf 738675560569667598) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322021408760414342) (lf 1144024269602144328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 139648580960286) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 8265006136212335362102) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 1130534359494672422) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 78069083783176) (lf 13221798021)) (node (lf 532527) (lf 7084306414808068325404) (lf 532527) (lf 532527)) (node (lf 16309182611) (lf 6715398563727063498796) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 139651399532616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86871016292486) (lf 810737553727979550) (lf 936826793187803150) (lf 86871016292486)) (node (lf 516147) (lf 9371864809538799108124) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 123156845821996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393785) (lf 16844488712) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 303139) (lf 1135002771930857507) (lf 7674737355146901635140) (lf 303139)) (node (lf 17248559293) (lf 7896017198347805163550) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 8264961099116549947444) (lf 1876163) (lf 1876163)) (node (lf 1157564758855778496) (lf 140754333843470) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 57728185999397) (lf 116561319460942) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181295691) (lf 7527055300772736909352) (lf 7181295691) (lf 7181295691)) (node (lf 13282196222757367775272) (lf 12214452278) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3178809) (lf 891820488761327684) (lf 3178809) (lf 3178809)))) (node (node (node (lf 108862792384647) (lf 3187075) (lf 936839987327189000) (lf 108862792384647)) (node (lf 31339638579221) (lf 94568469331996) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003799) (lf 98967589650476) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028053) (lf 9150593979034708475980) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 1144021518340046878) (lf 114354578456598) (lf 14161436819)) (node (lf 1400987) (lf 123155772080156) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 7822239238048180518958) (lf 14832804045) (lf 14832804045)) (node (lf 1153058410315284712) (lf 129752774836232) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 99517413531813) (lf 1135014320561684532) (lf 1153049061915164752) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 9298023791147809767454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 9298059832039456702516) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 138001863180310) (lf 3383707) (lf 3383707))) (node (node (lf 11745468587) (lf 1144030864524427348) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 7896026211044618059816) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 7527172407557188288576) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 1044943975603830854) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 140751448268880) (lf 1106053)) (node (lf 130304812884109) (lf 16644595832) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556239) (lf 9371846801737359360040) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598572) (lf 9298113881832055013440) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3020136461) (lf 878296495806578716) (lf 1107999865461932040) (lf 3020136461)) (node (lf 65424767508519) (lf 9297969746852769595420) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711852233) (lf 9150449846254446313516) (lf 16711852233) (lf 16711852233)) (node (lf 69826975260759) (lf 136353669906516) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 253979) (lf 954857689941966892) (lf 8707800041680603316260) (lf 253979)) (node (lf 12685058205) (lf 6420241643651337650206) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 112161863598126) (lf 14967038111) (lf 14967038111)) (node (lf 2089087) (lf 1130511268005314572) (lf 2089087) (lf 2089087))) (node (node (lf 96218610196615) (lf 1008913531800387648) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 116558836432926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 9150593965840568942644) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 140748494503963) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1108015258960576620) (lf 1409359877)) (node (lf 105015105872015) (lf 7084261378811794538524) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223433) (lf 8265105207707556298792) (lf 6510223433) (lf 6510223433)) (node (lf 131407344877742) (lf 963880277192065096) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828892453707908) (lf 10469531676) (lf 1153029266142167052) (lf 918828892453707908)) (node (lf 66524279136309) (lf 9150449837458353291292) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810635) (lf 1008900880974069804) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 138555109113976) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960982613777399822) (lf 819750800632234030) (lf 1044942872669356088) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 7527055295275178770462) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 9371909855430677545006) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002337) (lf 882790748645785614) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 31338833174565) (lf 954875284275494988) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512069) (lf 6641602578033813061672) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 9371810780636921724982) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 140754334040102) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3342703) (lf 108856348934152) (lf 1543577607)) (node (lf 1369129474180087848) (lf 7895963154052764991516) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 64327135158293) (lf 783720898397323308) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 13690847308) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 783713206178758790) (lf 918823944785068062) (lf 1153035863346249742) (lf 783713206178758790)) (node (lf 1564861) (lf 1116978477548552220) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 9298276000423524368428) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988264583224) (lf 91269867290632) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1351843) (lf 918841538447507508) (lf 9002947964452679057476) (lf 1351843)) (node (lf 614467) (lf 9297969747952281223198) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 7379562419573154644020) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 16844783636) (lf 3219847) (lf 3219847))) (node (node (lf 7046766601) (lf 1335374) (lf 7046766601) (lf 7046766601)) (node (lf 1053954476615417994) (lf 9150368779262130241576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108608430249) (lf 9298113876334496874550) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359035) (lf 1044942876092203076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 107756703383560) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 6715398554930970476572) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134471) (lf 7379517379178834346028) (lf 14430134471) (lf 14430134471)) (node (lf 139104664461525) (lf 9298276018015710412876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139004465157) (lf 819747502097350696) (lf 140753058463766) (lf 29139004465157)) (node (lf 1548349) (lf 136349911810076) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 9297978763947629002798) (lf 14832738461) (lf 14832738461)) (node (lf 2072827) (lf 134150821412872) (lf 2072827) (lf 2072827))) (node (node (lf 125906229469349) (lf 100060793167926) (lf 1153055658985029712) (lf 125906229469349)) (node (lf 117111747322053) (lf 9298059819944828796958) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 9298077846437966217268) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 138004547862550) (lf 3293449) (lf 3293449))) (node (node (lf 15772016811) (lf 14362001475) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 9297978760649094119464) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 9150485886046581620800) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 1071965573368102982) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1130533264412213352) (lf 1597573)) (node (lf 1062952877763674252) (lf 17046986878) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 9150503887250951602216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413527748780) (lf 123158187999296) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95118293049483) (lf 878300893853155356) (lf 140753058463752) (lf 95118293049483)) (node (lf 93696104730989123407855654) (lf 7527091322972686172188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2040033) (lf 109962706092076) (lf 2040033) (lf 2040033)) (node (lf 69826975031351) (lf 9372062998708729348180) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 11543085091) (lf 1153035864822644772) (lf 1269899)) (node (lf 16980091037) (lf 7379472335485979164702) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457348688) (lf 963865983540903982) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 1130531059214909452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127004935774343) (lf 1135012667535654947) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259987013) (lf 117658348077086) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 139650057355316) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 891803996086911014) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 1130538762373087342) (lf 2483134469)) (node (lf 1071952929991475342) (lf 8264852999531353325596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15034097864) (lf 9150593959243499175976) (lf 15034097864) (lf 15034097864)) (node (lf 1990771) (lf 1144024264971239496) (lf 1990771) (lf 1990771))) (node (node (lf 3154370575) (lf 1144003926019784732) (lf 9002947933666353479692) (lf 3154370575)) (node (lf 35737953542185) (lf 109961632350236) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 1144008871808450604) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 85221681618958) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1302685) (lf 107214061289518) (lf 1044949469739221048) (lf 1302685)) (node (lf 12819292319) (lf 8264925058224903012382) (lf 12819292319) (lf 12819292319)) (node (lf 17248821457) (lf 136351119769646) (lf 17248821457) (lf 17248821457)) (node (lf 141304358772929) (lf 936833944174329870) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7046766631) (lf 13691543628) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 7822194198753371848744) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 9150485880549023481910) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 127553751547960) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 3758276616) (lf 2617368583)) (node (lf 12282405043) (lf 9297915703657241051164) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879316) (lf 9150368781461153497132) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329169461) (lf 116561923440716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 663567) (lf 963877533244899358) (lf 936838887815544852) (lf 663567)) (node (lf 2056381) (lf 116558702215196) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 7896017207143898185774) (lf 6241820701) (lf 6241820701)) (node (lf 16712130805) (lf 107762541953032) (lf 16712130805) (lf 16712130805))) (node (node (lf 1351717) (lf 12080021539) (lf 9076861041537218084932) (lf 1351717)) (node (lf 1663171) (lf 100066161770526) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 8265006135112823734324) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 138002668584980) (lf 3326211) (lf 3326211))) (node (node (lf 127554691580068) (lf 138546787237955) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162629) (lf 7527082322370501181480) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425608) (lf 9150593966940080570422) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 1130534361507938372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033287691) (lf 3539325) (lf 134148203675656) (lf 5033287691)) (node (lf 93091568025198314593337380) (lf 7822203199355556839452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101255893) (lf 7896026213243641315372) (lf 15101255893) (lf 15101255893)) (node (lf 9298276040563618513108) (lf 14362001486) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046450943836164) (lf 1008913530189774888) (lf 8560036937906308562980) (lf 10182981046450943836164)) (node (lf 8389140541) (lf 9372062967922403770396) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 7822284274044454305838) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 17181138952) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 1008906383028650038) (lf 1153056760107286632) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 7896125284738862252062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1116991671688085556) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 17181925398) (lf 3277077) (lf 3277077))) (node (node (lf 3020251149) (lf 1144031966183538774) (lf 3020251149) (lf 3020251149)) (node (lf 130306960629957) (lf 8265006128515753967656) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 7822338327135587500096) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 1130538759688732742) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1130538761970434152) (lf 1597575)) (node (lf 7449468971) (lf 1144050657881211000) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412365) (lf 963862685006020648) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 139650862661696) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112710479093893) (lf 900827138327379996) (lf 639588116658765836) (lf 112710479093893)) (node (lf 104465887019174) (lf 100066027552796) (lf 104465887019174) (lf 104465887019174)) (node (lf 761939) (lf 918828887218683948) (lf 761939) (lf 761939)) (node (lf 140204444672231) (lf 9371954913417183887446) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10478164998020038606860) (lf 1116987276527599660) (lf 936839987327336486) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 7895981169550786134046) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818512) (lf 1135002771931119662) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358887615) (lf 1130537656284774412) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127005875298439) (lf 963880284506996808) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259986953) (lf 9150593953745941037086) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 7379562420672666271798) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1044926383417786406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 639588113840177160) (lf 4630814725)) (node (lf 3154485289) (lf 9371657643955939688476) (lf 3154485289) (lf 3154485289)) (node (lf 16309199059) (lf 139649252048936) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 117661166649416) (lf 16443662515) (lf 16443662515))) (node (node (lf 43433863667727) (lf 878296495940796446) (lf 1153051256375050252) (lf 43433863667727)) (node (lf 11511056563710617616424) (lf 7822338307344378200092) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056403) (lf 9371900847131911159852) (lf 2056403) (lf 2056403)) (node (lf 9372063017957162926262) (lf 137998104625160) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1581213) (lf 11678277678) (lf 140753058463800) (lf 1581213)) (node (lf 17114325151) (lf 9371729702649489375262) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 9372062977818008420398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956119745) (lf 1062934733740933134) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 3825541157) (lf 1135019269370642508) (lf 3825541157) (lf 3825541157)) (node (lf 1044949476249747652) (lf 9297933724652820332584) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282196222757368004680) (lf 8265060179407863906358) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424565) (lf 135247849521179) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3342711) (lf 1044925280483049480) (lf 4765048839)) (node (lf 16308953267) (lf 7084324429206577840156) (lf 16308953267) (lf 16308953267)) (node (lf 16443416773) (lf 7379508371979579588652) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576213) (lf 8265105227498765598796) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 663561) (lf 10603749406) (lf 936857579513495572) (lf 663561)) (node (lf 2056383) (lf 8265105201110486532124) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 9297969756748374245422) (lf 15101305045) (lf 15101305045)) (node (lf 141303956283625) (lf 114359611817992) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88255274414894044227608610) (lf 1116991671687872547) (lf 1153035867104346182) (lf 88255274414894044227608610)) (node (lf 55531042086981) (lf 7822284265248361283614) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 900818886755680308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 138005219033108) (lf 3449251) (lf 3449251))) (node (node (lf 15570641060) (lf 1008922877850550356) (lf 15570641060) (lf 15570641060)) (node (lf 100344237589254090412032012) (lf 7379517376979811090472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129196200) (lf 138550679928886) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3506497) (lf 140750642962500) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476787339) (lf 3441023) (lf 1044942872669356040) (lf 11476787339)) (node (lf 103366241173668) (lf 9150368772665060474908) (lf 103366241173668) (lf 103366241173668)) (node (lf 16711950551) (lf 9371765739143089799212) (lf 16711950551) (lf 16711950551)) (node (lf 9298262528114529304756) (lf 1144037459110920270) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30238650327047) (lf 783720904101576748) (lf 1107975676205924388) (lf 30238650327047)) (node (lf 4094009373) (lf 6715371534432717832222) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 9150449847353957941294) (lf 6376054863) (lf 6376054863)) (node (lf 141304224719085) (lf 76974068498444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526037914533249156) (lf 1135007172595253302) (lf 1153056760375722092) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 9371864810638310735902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 9150539922645040398388) (lf 16443613413) (lf 16443613413)) (node (lf 3211543) (lf 891802896575283236) (lf 3211543) (lf 3211543))) (node (node (lf 7315234853) (lf 15033983072) (lf 7315234853) (lf 7315234853)) (node (lf 8707800064226900869260) (lf 7527172394363048755240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 9371864829330008408128) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457357) (lf 1130531063778312272) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 1130537660848177232) (lf 155655)) (node (lf 130303739125901) (lf 1144037463741677664) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523106831) (lf 109962437656616) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307497500845) (lf 1144019866924728384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3020005387) (lf 878288799225069596) (lf 1044949469739221000) (lf 3020005387)) (node (lf 134153036538020) (lf 8264952078723155656732) (lf 134153036538020) (lf 134153036538020)) (node (lf 15101239497) (lf 7896071249239915102252) (lf 15101239497) (lf 15101239497)) (node (lf 69827109511223) (lf 1144052852273938510) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256777044238822162438) (lf 864785697394393132) (lf 7674737337554715590692) (lf 10256777044238822162438)) (node (lf 12953559197) (lf 92369580261406) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 9150485876150976970798) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345000124) (lf 85221546852364) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811120682653817520134) (lf 918841539252813888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 1116979577060179998) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 9298122882434240004148) (lf 15369543845) (lf 15369543845)) (node (lf 3391773) (lf 1062939682415673380) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 1130537662727225452) (lf 7158066364012550996100)) (node (lf 91277957943849737030778894) (lf 6420178592157042720796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395977) (lf 1144006672785195048) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 9298077857433082495048) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828891447050372) (lf 1008895937198424092) (lf 7674584201973245181964) (lf 918828891447050372)) (node (lf 1107989974220161190) (lf 864776895597117468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608356753915930) (lf 9371864818334892130348) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421719) (lf 138553498501216) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551816850382935736334) (lf 1144021519279570988) (lf 9076861025044543668262) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 9371720695450234617886) (lf 8523341871) (lf 8523341871)) (node (lf 17248821469) (lf 9371900848231422787630) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099197104318) (lf 747682759824424974) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322024707295297670) (lf 112155421147203) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101424440460528091144) (lf 9298275992726942973982) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577847527) (lf 105565330604086) (lf 16577847527) (lf 16577847527)) (node (lf 3211559) (lf 1130537658029604902) (lf 3211559) (lf 3211559)))) (node (node (node (lf 107763146522757) (lf 3244399) (lf 936826793187459080) (lf 107763146522757)) (node (lf 368681) (lf 7379454319987958022172) (lf 368681) (lf 368681)) (node (lf 8929188018558074372242) (lf 7084333445201925619756) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 9298276015816687157320) (lf 2007157) (lf 2007157))) (node (node (lf 95667109314694) (lf 819744752982736926) (lf 140747018272782) (lf 95667109314694)) (node (lf 516123) (lf 954848888547295260) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 136350985551916) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 10402054152) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 319523) (lf 1135002774548742190) (lf 8560181070686570725444) (lf 319523)) (node (lf 140750441922748) (lf 8264952079822667284510) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 100067638165556) (lf 1876131) (lf 1876131)) (node (lf 1157563659344150720) (lf 16844505108) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 57727112224777) (lf 117653516173379) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 783718699374067752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757233557544) (lf 1116992771199713334) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3211577) (lf 1130512371275055172) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4899020807) (lf 3219847) (lf 1044926379994693640) (lf 4899020807)) (node (lf 64324987412517) (lf 9150359765465805717532) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 9297969755648862617644) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028021) (lf 136353133035596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 115460667555987) (lf 774711505823563816) (lf 127550328602646) (lf 115460667555987)) (node (lf 2056363) (lf 9150593952646429409308) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 7896026214343152943150) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 138004547862536) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 1144013272338382900) (lf 9076861048134287851600) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 9371810767442782191646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 918833285265195060) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 138001997414422) (lf 3178761) (lf 3178761))) (node (node (lf 11611234443) (lf 1144030866671910996) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 8264961092519480180776) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960523) (lf 7822320312737077985344) (lf 7449960523) (lf 7449960523)) (node (lf 3260741) (lf 1130531063107223622) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 140751448006736) (lf 1138821)) (node (lf 846771849111306380) (lf 16912769148) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61029271330887) (lf 7822338313941447966760) (lf 61029271330887) (lf 61029271330887)) (node (lf 1067481769849749676) (lf 9371900858127027437632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5167620109) (lf 783712100156727324) (lf 140751447654408) (lf 5167620109)) (node (lf 65424767508503) (lf 9371756723147742019612) (lf 65424767508503) (lf 65424767508503)) (node (lf 1745097) (lf 9298023798844391161900) (lf 1745097) (lf 1745097)) (node (lf 69826975260727) (lf 138552693194836) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1286299) (lf 954870334929666092) (lf 8781587017975575740452) (lf 1286299)) (node (lf 16980091061) (lf 6641602572536254922782) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 9150503890549486485550) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902529118) (lf 891797947766325260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338443943) (lf 12886237248) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 9150539910550412492830) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 9298167918430513791028) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 140754334023716) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 1130538762238869612) (lf 2483101701)) (node (lf 131403384938639) (lf 711654508266242076) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329734856) (lf 117659019165736) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663150) (lf 13422411848) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1171471) (lf 13087506460) (lf 7674737324360576057356) (lf 1171471)) (node (lf 35737953558569) (lf 9298023790048298139676) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 11543363628) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 139654620758136) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12819095695) (lf 864786790262095907) (lf 936857579513495608) (lf 12819095695)) (node (lf 12953575583) (lf 783713201815928862) (lf 12953575583) (lf 12953575583)) (node (lf 17248821457) (lf 123156980039726) (lf 17248821457) (lf 17248821457)) (node (lf 141304359002305) (lf 1130511268139532302) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 22542605918217) (lf 963882483530252364) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 6715389554328785485864) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 900819986267308086) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 138001863180344) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 114354578161672) (lf 2617319431)) (node (lf 1466419) (lf 8264898035527627112476) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 7822203208151649861676) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 1117004865827618892) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1006739465) (lf 89620801503262) (lf 1153049057485979662) (lf 1006739465)) (node (lf 1548467) (lf 1134992876326469660) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 9372062976718496792620) (lf 6510321693) (lf 6510321693)) (node (lf 1693419988264484920) (lf 137999849668616) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1368227) (lf 963877534721294388) (lf 9076734940747651481668) (lf 1368227)) (node (lf 680003) (lf 7084369466302363254814) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 7527136372163099492404) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 107762541953044) (lf 3260675) (lf 3260675))) (node (node (lf 57728185999369) (lf 639043) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 9297942731852075089960) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 8265105215404137693238) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 1130531062973005892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3441021) (lf 108856349229064) (lf 1138699)) (node (lf 64325255864341) (lf 7084333436405832597532) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650899) (lf 7527091331768779194412) (lf 16577650899) (lf 16577650899)) (node (lf 139104664461493) (lf 9372062994310682837068) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801187861) (lf 900827139132686376) (lf 1108015258624950294) (lf 46732801187861)) (node (lf 4362575925) (lf 138548935098396) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 9371765740242601426990) (lf 16980353181) (lf 16980353181)) (node (lf 2089211) (lf 138005084798984) (lf 2089211) (lf 2089211))) (node (node (lf 125905424130181) (lf 954863187500105782) (lf 1153056758496673872) (lf 125905424130181)) (node (lf 112713432342661) (lf 9371846796239801221150) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 9371864822732938641460) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 138004682096662) (lf 3326217) (lf 3326217))) (node (node (lf 8633859947400709554314) (lf 14362894422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960662733) (lf 9371765736944066543656) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 9298059838636526469184) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 1130534361642156102) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1130534363923857512) (lf 1138823)) (node (lf 8707709974640019669132) (lf 17046683715) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929432590) (lf 9298077839840896450600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 9150593972437638709312) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 819744752848519196) (lf 1108015258624950280) (lf 112710479093899)) (node (lf 93696104730989123407855638) (lf 7822239228152575868956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040009) (lf 9150485875051465343020) (lf 2040009) (lf 2040009)) (node (lf 113038991888536552793096246) (lf 9372081013107238862932) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1286173) (lf 11544059948) (lf 1153049058962374692) (lf 1286173)) (node (lf 1564735) (lf 7527046288075924013086) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 1008901980485697582) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953199) (lf 1062934733606715404) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100617059360903) (lf 1135012667535679552) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 9298122870339612098590) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 9298276004821570879540) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 1130512369261789222) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3260777) (lf 1130538762775740532) (lf 4630618117)) (node (lf 1071961176664260750) (lf 86871887822876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123159329734856) (lf 9371954888128416448552) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913395) (lf 116561655005256) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301854223) (lf 1144021518205829148) (lf 9076734909961325903884) (lf 5301854223)) (node (lf 66524816023605) (lf 9150485866255372320796) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056415) (lf 116559775957036) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 16844546070) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12953313437) (lf 954858789453594670) (lf 1098992666072973368) (lf 12953313437)) (node (lf 17114325175) (lf 95668115193886) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 138550143057966) (lf 843877) (lf 843877)) (node (lf 141304224751841) (lf 1130517865209397262) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 31338833174537) (lf 13690830915) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 8264916056523206393896) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 9371846809433940754486) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195187) (lf 138004279394360) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764852231) (lf 3211639) (lf 127550328324104) (lf 4764852231)) (node (lf 12148170899) (lf 9371702679952213475356) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 9297942734051098345516) (lf 14295916741) (lf 14295916741)) (node (lf 112434528969722038816768052) (lf 9150539935839179931724) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 106505) (lf 1008895937332641822) (lf 114354578456596) (lf 106505)) (node (lf 1564851) (lf 9150539909450900865052) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 8264952088618760306734) (lf 8389369933) (lf 8389369933)) (node (lf 141303956300009) (lf 138001863180296) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 29140078370853) (lf 12080930868) (lf 1153051260133146692) (lf 29140078370853)) (node (lf 1728707) (lf 9150404802561591132190) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 105565196386356) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 138004279394324) (lf 3350935) (lf 3350935))) (node (node (lf 127554691580068) (lf 138551552344142) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535388872717) (lf 7822230227550390878248) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425576) (lf 9298167919530025418806) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375425) (lf 1098986071620747332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597722763) (lf 3359103) (lf 17180327944) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 7895990175650529263644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150857) (lf 100067101294636) (lf 14430150857) (lf 14430150857)) (node (lf 9298276040563618513076) (lf 1144031961552699470) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182981059645083369476) (lf 11275624488) (lf 1153012775078117412) (lf 10182981059645083369476)) (node (lf 4094074925) (lf 9372080982320913285148) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 7896071250339426730030) (lf 6510338127) (lf 6510338127)) (node (lf 14020088513050675347516) (lf 17181925384) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6641602578041397330052) (lf 1008913531129298998) (lf 9076870070726705397868) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 8265060166213724373022) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 1135006070466002996) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 90170355810340) (lf 3293461) (lf 3293461))) (node (node (lf 7315234859) (lf 15033172003) (lf 7315234859) (lf 7315234859)) (node (lf 130305886822541) (lf 105564391079976) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 112163071557696) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244363) (lf 140750777180230) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 140753058881640) (lf 1204363)) (node (lf 3154436111) (lf 1144052854756982908) (lf 3154436111) (lf 3154436111)) (node (lf 5436465229) (lf 1008898681950814248) (lf 5436465229) (lf 5436465229)) (node (lf 69826438291503) (lf 9298276011418640646208) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552835717) (lf 918841536836894748) (lf 7674485122781442850828) (lf 112711552835717)) (node (lf 1107989974220161190) (lf 9150404801462079504412) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 7822338316140471222316) (lf 761931) (lf 761931)) (node (lf 140204444672215) (lf 136353804124246) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127663780156267462668) (lf 1116999921515298860) (lf 1044926379994841126) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 8264916051025648255006) (lf 8523358271) (lf 8523358271)) (node (lf 193520556802128) (lf 1144009971320078382) (lf 193520556802128) (lf 193520556802128)) (node (lf 140204310388959) (lf 1130538755796418572) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6715398561535624495238) (lf 13422362691) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874309) (lf 9371954882630858309662) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 7527136373262611120182) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 1130531060959739942) (lf 3260709) (lf 3260709)))) (node (node (node (lf 78582687194285503361908741) (lf 3195245) (lf 936825693675814920) (lf 78582687194285503361908741)) (node (lf 4362461229) (lf 6346436651858344083484) (lf 4362461229) (lf 4362461229)) (node (lf 14295916691) (lf 9298275998224501112872) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 123158724870216) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911371) (lf 783713199668355102) (lf 1153056753933271052) (lf 96217938911371)) (node (lf 11511308765289750364200) (lf 112160655638556) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1728667) (lf 117659287601196) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 85221680726024) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1843357) (lf 13087653934) (lf 1108015258624950328) (lf 1843357)) (node (lf 1581121) (lf 6715425577628246376478) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 9372080992216517935150) (lf 1892581) (lf 1892581)) (node (lf 1157564759124410592) (lf 1071941932995690510) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 2751766537) (lf 1144026466477916236) (lf 2751766537) (lf 2751766537)) (node (lf 1663051) (lf 9371720700947792756776) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 112162400469046) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506485) (lf 135250333057080) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 1098968476816801800) (lf 11208351879)) (node (lf 16308920467) (lf 7527046286976412385308) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 7527082324569524437036) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576181) (lf 117661435084876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1225023080049508360) (lf 13087522846) (lf 140751447654420) (lf 1225023080049508360)) (node (lf 1466539) (lf 117658213859356) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 7084369475098456277038) (lf 15101305037) (lf 15101305037)) (node (lf 17249018101) (lf 138002668584968) (lf 17249018101) (lf 17249018101))) (node (node (lf 88255274378863047984037892) (lf 1116999922052169780) (lf 1153049061244076102) (lf 88255274378863047984037892)) (node (lf 46734412128261) (lf 7896071241543333707806) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 7822320306140008218676) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 17181925396) (lf 3482023) (lf 3482023))) (node (node (lf 1400875) (lf 14227767363) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 7527091329569755938856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020815994978472) (lf 139650191573046) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3522881) (lf 140754334285892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624270987) (lf 3473791) (lf 140750642249736) (lf 13624270987)) (node (lf 1098981675319574692) (lf 9297942725255005323292) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843415) (lf 7379562415175108132908) (lf 1843415) (lf 1843415)) (node (lf 9298276040562678857908) (lf 16643981390) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47830836371463) (lf 810742501865848876) (lf 140748494667812) (lf 47830836371463)) (node (lf 8389107757) (lf 7084306415907579953182) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 9298023799943902789678) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653533) (lf 137998104690700) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412526040113556504708) (lf 1135007169977540662) (lf 1153056760912593012) (lf 8412526040113556504708)) (node (lf 1630279) (lf 954849988058923038) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 9298113875234985246772) (lf 15906676933) (lf 15906676933)) (node (lf 3277079) (lf 936838892849070116) (lf 3277079) (lf 3277079))) (node (node (lf 4094009357) (lf 1117015865977405536) (lf 4094009357) (lf 4094009357)) (node (lf 8707854109071898132620) (lf 900812289685913640) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 954868679756595264) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490125) (lf 1062963871671484496) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286739) (lf 3539285) (lf 1130538760359821392) (lf 286739)) (node (lf 103915460010125) (lf 16644333688) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806735) (lf 9150485872852442087464) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 116561118134336) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 24740957888523) (lf 878294296783290396) (lf 1062963868517138440) (lf 24740957888523)) (node (lf 1499191) (lf 98966515908636) (lf 1499191) (lf 1499191)) (node (lf 16711950549) (lf 8265006130714777223212) (lf 16711950549) (lf 16711950549)) (node (lf 66528440279127) (lf 123159530176596) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1269787) (lf 878307491996762156) (lf 8560181053094384680996) (lf 1269787)) (node (lf 16980123837) (lf 9150341752166807830558) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 9298059828740921819182) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513899808129212) (lf 137998104985612) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120685952352403462) (lf 105558351306816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 1134993975838097438) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 9371909858729212428340) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 1071946881670430756) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3195235) (lf 1108015258624950299) (lf 1089541)) (node (lf 96218744414351) (lf 6641539521041959993372) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448841) (lf 116559507521576) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 9371864833728054919240) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828892453707914) (lf 1008913529384468508) (lf 7674593209172499939340) (lf 918828892453707914)) (node (lf 35737953558581) (lf 7822284264148849655836) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 954857684640317484) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 139653010145376) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551960965571011592206) (lf 810743601377476654) (lf 891820483057057848) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 6641611579735509680158) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 117659421818926) (lf 1843421) (lf 1843421)) (node (lf 9408965512754617893054) (lf 85221681070094) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1384489) (lf 112163272900684) (lf 1384489) (lf 1384489)) (node (lf 12101532530700077023240) (lf 9372062969021915398174) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911047) (lf 9150449851752004452406) (lf 16040911047) (lf 16040911047)) (node (lf 3260711) (lf 1130538757541249062) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3285391) (lf 140747017928712) (lf 1105927)) (node (lf 532525) (lf 7527028272577902870556) (lf 532525) (lf 532525)) (node (lf 1744981) (lf 7379481350381815316524) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 9372081006510169096264) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95668115988618) (lf 878307491057238046) (lf 8560226076996030562318) (lf 95668115988618)) (node (lf 1007679) (lf 1008892084881047580) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 138550008840236) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 16844505096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 352291) (lf 1144009973803499566) (lf 1153030369411907652) (lf 352291)) (node (lf 565315) (lf 98966650126366) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 9150404814656219037748) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 90170355646484) (lf 3187075) (lf 3187075))) (node (node (lf 3825541129) (lf 117660831105102) (lf 3825541129) (lf 3825541129)) (node (lf 15772262603) (lf 7822203205952626606120) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 1135007169977630774) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277113) (lf 936856485035114564) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4899020805) (lf 3375485) (lf 1107976775717404680) (lf 4899020805)) (node (lf 64324987412501) (lf 9297933718055750565916) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672326) (lf 9371756731943835041836) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641205941) (lf 138552156323916) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29139004465171) (lf 783718705078321192) (lf 17180327958) (lf 29139004465171)) (node (lf 2056347) (lf 9298167905236374257692) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 100067235512366) (lf 14832803997) (lf 14832803997)) (node (lf 1024123) (lf 130852286480392) (lf 1024123) (lf 1024123))) (node (node (lf 125905692598437) (lf 900827140072210486) (lf 1153051260938453072) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 900806792127774750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 7822338320538517733428) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 138002668584982) (lf 3211529) (lf 3211529))) (node (node (lf 15772000427) (lf 1008923977362178134) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 100066832859176) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 8265042170506912530496) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 1062958374113345606) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 140754334384208) (lf 1204357)) (node (lf 1062952877763674276) (lf 16912449603) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 7896125290236420390952) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930401964) (lf 117660629778496) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5167751181) (lf 783715955829489692) (lf 1099005860212703240) (lf 5167751181)) (node (lf 65424633258007) (lf 7084369465202851627036) (lf 65424633258007) (lf 65424633258007)) (node (lf 2040021) (lf 9371810775139363586092) (lf 2040021) (lf 2040021)) (node (lf 69826975162455) (lf 139652204838996) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1302683) (lf 963864884028997667) (lf 9002947946860493013028) (lf 1302683)) (node (lf 12684992669) (lf 6715389548831227346974) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621446814) (lf 9298077843139431333934) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 14093884496544902529086) (lf 1130512367516958732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100616656707719) (lf 12885450816) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 9298113863140357341214) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 136351522422836) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 137999849816102) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 140754334613612) (lf 4630585349)) (node (lf 855780147877691534) (lf 7822131141761518780444) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027423944) (lf 9371909852132142661672) (lf 14027423944) (lf 14027423944)) (node (lf 139654017630382) (lf 1117002666804363336) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 2080497675) (lf 1116999920441557020) (lf 8560226075896518934540) (lf 2080497675)) (node (lf 66524816023607) (lf 9371810766343270563868) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 1116987273641574444) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 139654889193596) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14966579343) (lf 900815593925050414) (lf 1044943972181000248) (lf 14966579343)) (node (lf 17114341567) (lf 7822203200455068467230) (lf 17114341567) (lf 17114341567)) (node (lf 1843409) (lf 9150593962542034059310) (lf 1843409) (lf 1843409)) (node (lf 141304358969569) (lf 891797947900542990) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 3825541159) (lf 1008918477656555596) (lf 3825541159) (lf 3825541159)) (node (lf 128107132035271) (lf 7084324435803647606824) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 7896107283534492270646) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 138001997414456) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 127550328307720) (lf 4764803079)) (node (lf 3691421747) (lf 92369446043676) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879364) (lf 7895990184446622285868) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528305913909) (lf 1135019264605536332) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 122893) (lf 107212987547678) (lf 9076861011850404134926) (lf 122893)) (node (lf 1548459) (lf 1144000075715428380) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 9372080991117006307372) (lf 6241820749) (lf 6241820749)) (node (lf 141303956300021) (lf 10402332680) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1400995) (lf 1008905283517022260) (lf 1153035866970128452) (lf 1400995)) (node (lf 1614019) (lf 7527091324072197799966) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 864790089736650804) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 138001863180308) (lf 3293443) (lf 3293443))) (node (node (lf 128104447402149) (lf 1597518) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 9371729708147047514152) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 117659958689846) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506491) (lf 1062957274601717828) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006739467) (lf 3473789) (lf 114354578456584) (lf 1006739467)) (node (lf 64325524299797) (lf 7527055294175667142684) (lf 64325524299797) (lf 64325524299797)) (node (lf 16577650887) (lf 819749695416352812) (lf 16577650887) (lf 16577650887)) (node (lf 139104664330421) (lf 9372081008709192351820) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801122309) (lf 918841537642201128) (lf 747687701855387684) (lf 46732801122309)) (node (lf 4362575917) (lf 139648446742556) (lf 4362575917) (lf 4362575917)) (node (lf 9298167940976408625308) (lf 7527136368864564609070) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056435) (lf 135250333057032) (lf 2056435) (lf 2056435))) (node (node (lf 99517413499013) (lf 954870335600754742) (lf 9076861061328427384936) (lf 99517413499013)) (node (lf 125908377247941) (lf 918821190637289502) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1008905279020580916) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 135250333057046) (lf 3457297) (lf 3457297))) (node (node (lf 1417261) (lf 1117010368419266646) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 7379562412976084877352) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 9371846814931498893376) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 1130537660177088582) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1130537662458789992) (lf 1204359)) (node (lf 1062952877763625100) (lf 17047249022) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644899552838074382) (lf 9371864816135868874792) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 136352327729216) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835723) (lf 878301993364799516) (lf 140753863868424) (lf 112711552835723)) (node (lf 135801968418983) (lf 7896026204447548293148) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117015867253227720) (lf 9298059827641410191404) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140204444672243) (lf 123159664394326) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10478164980977407000588) (lf 11543273516) (lf 9076861023945032040484) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 774706002561171486) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 11677581358) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304358953151) (lf 1130533258238197772) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 127005875364007) (lf 109962102161480) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 9371909846634584522782) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 9372062981116543303732) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 936839992360697894) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 140754334679156) (lf 2483200005)) (node (lf 1071961176664227982) (lf 9150296715071022415900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 136350717116456) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 9298113886230101524552) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 756694358199435294) (lf 1153035863212032012) (lf 5301985295)) (node (lf 66524279119913) (lf 9298059818845317169180) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826971) (lf 9150539918246993887276) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968232630) (lf 138005084799003) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1581215) (lf 954870335063883822) (lf 1107999865461932088) (lf 1581215)) (node (lf 12819226783) (lf 9150368773764572102686) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 139649654702126) (lf 876645) (lf 876645)) (node (lf 141304224751809) (lf 1044920335231418382) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 57728185999399) (lf 13691805772) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012101) (lf 94569274638376) (lf 15638012101) (lf 15638012101)) (node (lf 57731139051561) (lf 918834384776822838) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375413) (lf 138004682096696) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 90163711868936) (lf 2617434119)) (node (lf 16308936883) (lf 6420241642551826022428) (lf 16308936883) (lf 16308936883)) (node (lf 16443416787) (lf 9371729710346070769708) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028083) (lf 9298113888429124780108) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435924489) (lf 1008913529518686238) (lf 891820483057057812) (lf 5435924489)) (node (lf 1564843) (lf 9298113862040845713436) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 98967723868206) (lf 6241755165) (lf 6241755165)) (node (lf 17249018103) (lf 108862053597192) (lf 17249018103) (lf 17249018103))) (node (node (lf 55528894275589) (lf 12080144436) (lf 1153055658179723332) (lf 55528894275589)) (node (lf 1613893) (lf 9297978755151535980574) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 9150449850652492824628) (lf 1990819) (lf 1990819)) (node (lf 3391749) (lf 138004547862548) (lf 3391749) (lf 3391749))) (node (node (lf 127554691580068) (lf 139651063988302) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162573) (lf 8264952085320225423400) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 9371954895824997842998) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408193) (lf 1130537660042870852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476770955) (lf 3383707) (lf 891820483057057800) (lf 11476770955)) (node (lf 134702322573477) (lf 8264925057125391384604) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711868629) (lf 9150404810258172526636) (lf 16711868629) (lf 16711868629)) (node (lf 9298276040563618382004) (lf 15033172046) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 30238650327059) (lf 13087604776) (lf 936838887815708708) (lf 30238650327059)) (node (lf 4094074909) (lf 6346436652957855711262) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 8265006131814288850990) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675216444) (lf 698136016963354636) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526040113757855906) (lf 12215148598) (lf 9076897092324469669996) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 112160789856286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 8265096207105371308084) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 137999715598372) (lf 3326229) (lf 3326229))) (node (node (lf 59926403964965) (lf 15033720928) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 9150449844055423057960) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590572) (lf 9150503900445091135552) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293515) (lf 140754334302278) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 140754334580840) (lf 1335435)) (node (lf 7449468967) (lf 1144052856904466556) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 11274928168) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438094895) (lf 9372062987713613070400) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552966797) (lf 954852741669879836) (lf 1152999579327774732) (lf 112711552966797)) (node (lf 135252682399922) (lf 9297978754052024352796) (lf 135252682399922) (lf 135252682399922)) (node (lf 778323) (lf 112161729380396) (lf 778323) (lf 778323)) (node (lf 140204444672183) (lf 138552827412566) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14832345229) (lf 1135001675037114412) (lf 140748628885542) (lf 14832345229)) (node (lf 4228309023) (lf 94568603549726) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 116559910174766) (lf 1843423) (lf 1843423)) (node (lf 9445881521099734106334) (lf 140754333827084) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707362447522) (lf 13423370312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120437257) (lf 136350046027806) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 864791189248278582) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 1062940781927301158) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 1098955282677071880) (lf 11074117765)) (node (lf 385069) (lf 6420223628153316507676) (lf 385069) (lf 385069)) (node (lf 16309215443) (lf 9372062974519473537064) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 136352864600136) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911367) (lf 783715955963707422) (lf 7674584203072756809742) (lf 96217938911367)) (node (lf 516157) (lf 9150503880653881835548) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 9150548925446248644652) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 137998238859272) (lf 2039929) (lf 2039929))) (node (node (lf 1843393) (lf 1116988376039227438) (lf 140753863868472) (lf 1843393)) (node (lf 1441187619047702584) (lf 7527082316872943042590) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 7379517383576880857140) (lf 1925349) (lf 1925349)) (node (lf 9482770506747171569856) (lf 1130534357884059662) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 7046766629) (lf 1144026468625399884) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 6715398561528040243240) (lf 5302231115) (lf 5302231115)) (node (lf 13282128667113555558440) (lf 9371864823832450269238) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359031) (lf 138005219033144) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 140748494503944) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 774704903049543708) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 810742496161595436) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 9371909871923351961676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1204243) (lf 1134996726899245086) (lf 1108015258624950292) (lf 1204243)) (node (lf 1466523) (lf 9150548916650155622428) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 7527091332868290822190) (lf 16980386013) (lf 16980386013)) (node (lf 16712114409) (lf 127553751547912) (lf 16712114409) (lf 16712114409))) (node (node (lf 88255274414891845003001860) (lf 1135006073083625524) (lf 9076861042636729712710) (lf 88255274414891845003001860)) (node (lf 55530505150469) (lf 105563719991326) (lf 55530505150469) (lf 55530505150469)) (node (lf 7315726437) (lf 109963242962996) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 137999849668630) (lf 3514795) (lf 3514795))) (node (node (lf 3154485291) (lf 14228676692) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323595) (lf 819747496393097256) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 9372062982216054931510) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 936857584546742342) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7453250302387237781643) (lf 3506559) (lf 936857579513495560) (lf 7453250302387237781643)) (node (lf 134153036538034) (lf 9371729701549977747484) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711868617) (lf 7527136367765052981292) (lf 16711868617) (lf 16711868617)) (node (lf 2023543) (lf 16912449614) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 878300894926897196) (lf 7305793448880598712356) (lf 47832447049751)) (node (lf 8389107741) (lf 7379454321087469649950) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 9371810776238875213870) (lf 6376054815) (lf 6376054815)) (node (lf 141304224653501) (lf 85221546573836) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368103) (lf 1135014320695902262) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 963857187447881758) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 9371900851529957670964) (lf 15906676901) (lf 15906676901)) (node (lf 3293463) (lf 1130517866685792292) (lf 3293463) (lf 3293463))) (node (node (lf 7315234829) (lf 1135030262339436640) (lf 7315234829) (lf 7315234829)) (node (lf 8707854107422429315212) (lf 7822320299542938452008) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 12885540928) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359055) (lf 1130533262801600592) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 140751447654427) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 16643981379) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 9298059825442386935848) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598604) (lf 9150539929242110165056) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1946263557) (lf 774708756574732316) (lf 1098992666072973320) (lf 1946263557)) (node (lf 31339772698647) (lf 9150395794262824747036) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843413) (lf 105564659515436) (lf 1843413) (lf 1843413)) (node (lf 66528440148023) (lf 9150593983432754987092) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 237595) (lf 918841537910636588) (lf 8560226089090658467876) (lf 237595)) (node (lf 12685058221) (lf 9371702681051725103134) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 7822338317239982850094) (lf 17114587351) (lf 17114587351)) (node (lf 9335178535360133824700) (lf 882790748511567884) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059377319) (lf 963875879145463872) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035937878814244998) (lf 1144001175227056158) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 123157382692916) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 1130537657895387172) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3228003) (lf 1108015261108060268) (lf 872488965)) (node (lf 131403384971407) (lf 6715326497336932417564) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223437) (lf 9298113868637915480104) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663206) (lf 954873077803106376) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7527046286980775231620) (lf 10940022812) (lf 936825693676175372) (lf 7527046286980775231620)) (node (lf 31339772813353) (lf 105563585773596) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 963864884029276204) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 9298276029010826690656) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960982613777399830) (lf 819750793317302307) (lf 936856480001851448) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 7084333437505344225310) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 9150548926545760272430) (lf 15101305041) (lf 15101305041)) (node (lf 141304359002361) (lf 137998239203342) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2751782949) (lf 954875282128011340) (lf 2751782949) (lf 2751782949)) (node (lf 114912455614661) (lf 9372080983420424912926) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 9298023804341949300790) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 140748628738075) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3309935) (lf 107756703088648) (lf 1006706695)) (node (lf 532521) (lf 7822176177757792567324) (lf 532521) (lf 532521)) (node (lf 46734814781461) (lf 7527055302971760164908) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415221) (lf 954875276826361932) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 95668115988614) (lf 900827138461597726) (lf 9076734911060837531662) (lf 95668115988614)) (node (lf 94905178124558540946620442) (lf 10469621788) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 139649520484396) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264583272) (lf 90170355646472) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 417827) (lf 1144021519413788718) (lf 8560226106682844512324) (lf 417827)) (node (lf 581699) (lf 9150395795362336374814) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 9297978767246163886132) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 137999715434516) (lf 3195139) (lf 3195139))) (node (node (lf 7046897705) (lf 123158389325902) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 95668786282536) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 116560447045686) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309881) (lf 1130517868833275972) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4899282953) (lf 3391869) (lf 140748628738056) (lf 4899282953)) (node (lf 31339638464533) (lf 9371720694350722990108) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 7084369473998944649260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641074869) (lf 139651667968076) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190509587) (lf 810740302842593320) (lf 140751447654422) (lf 46731190509587)) (node (lf 9224227824150015983770) (lf 9371954881531346681884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 9150404811357684154414) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 138004682096648) (lf 1040507) (lf 1040507))) (node (node (lf 99517145063557) (lf 918834390481076278) (lf 1153052360450097232) (lf 99517145063557)) (node (lf 97926681115943859833552900) (lf 109961766567966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 112162266251316) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 138004279394326) (lf 3260681) (lf 3260681))) (node (node (lf 11745452171) (lf 14362001443) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 9150404808059149271080) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 109964048269376) (lf 15906726091) (lf 15906726091)) (node (lf 3342661) (lf 1130533262130511942) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1062977065811017832) (lf 1335429)) (node (lf 1062944631225090188) (lf 16913031292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100948774286038799349235726) (lf 112161460944936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 9150548936441364922432) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217805837) (lf 878297595318222876) (lf 1108013059601661960) (lf 42334217805837)) (node (lf 65424633159703) (lf 7379517370382741323804) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843401) (lf 900814488709169196) (lf 1843401) (lf 1843401)) (node (lf 69826975162423) (lf 9298276022413756923988) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1269907) (lf 1008900885470511148) (lf 9076734923155465437220) (lf 1269907)) (node (lf 16980091053) (lf 7084324430306089467934) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 9371864819434403758126) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902398014) (lf 936833944040112140) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005875314855) (lf 13087801408) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 8265105202209998159902) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 138550545711156) (lf 7986864231) (lf 7986864231)) (node (lf 3408159) (lf 1130511269750145062) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1130537662861443182) (lf 1409392645)) (node (lf 1071961176664260774) (lf 7895918118056491204636) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034097868) (lf 123156577386536) (lf 15034097868) (lf 15034097868)) (node (lf 1144045712696983726) (lf 1135017065582280776) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080497671) (lf 1135014318951071772) (lf 8707800028486463782924) (lf 2080497671)) (node (lf 66524279136297) (lf 900805692616146972) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827027) (lf 1135001672419491884) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 9372081032898448162936) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 999903581552459918) (lf 918829992434565166) (lf 140750776483896) (lf 999903581552459918)) (node (lf 12819292335) (lf 7895990176750040891422) (lf 12819292335) (lf 12819292335)) (node (lf 2105569) (lf 9371954891426951331886) (lf 2105569) (lf 2105569)) (node (lf 141304358969537) (lf 1130512367651176462) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 2751782921) (lf 1008918479804039244) (lf 2751782921) (lf 2751782921)) (node (lf 15638012103) (lf 7379472340983537303592) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 109963377180726) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 138002668585016) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3195253) (lf 17180033032) (lf 1543626759)) (node (lf 92487031301390908245950482) (lf 9150341751067296202780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544200348022960848916) (lf 95669054717996) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329300533) (lf 1144026463994495052) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 122889) (lf 954852741804097566) (lf 1153056754067488782) (lf 122889)) (node (lf 1548443) (lf 8265096193911231774748) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 810743595673223214) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 16844783624) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1466531) (lf 1008913530995081268) (lf 1153049061109858372) (lf 1466531)) (node (lf 1630403) (lf 8264961087021922041886) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 7822284277342989189172) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 138001997414420) (lf 3318163) (lf 3318163))) (node (node (lf 11342758052) (lf 136352529055822) (lf 11342758052) (lf 11342758052)) (node (lf 59928551710733) (lf 7379508369780556333096) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835670185) (lf 123157516910646) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522875) (lf 1130533261996294212) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033271307) (lf 3506557) (lf 127550328602632) (lf 5033271307)) (node (lf 64324987297813) (lf 783712102304301084) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 7822239236948668891180) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 134705544077493) (lf 14227767374) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182836931262867980292) (lf 954870334661230632) (lf 7674593222366639472676) (lf 10182836931262867980292)) (node (lf 4362575901) (lf 9298275991627431346204) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 864786791201767470) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 138005219033096) (lf 2056427) (lf 2056427))) (node (node (lf 125906229502117) (lf 963877534855512118) (lf 1153055660595642472) (lf 125906229502117)) (node (lf 117111747289221) (lf 7822338308443889827870) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 12080234548) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 138005219033110) (lf 3195157) (lf 3195157))) (node (node (lf 3020251173) (lf 1135024762163740739) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323533) (lf 7822284270745919422504) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 918839882334961728) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342663) (lf 1107994370387132486) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1108013062084804712) (lf 1335431)) (node (lf 1433647) (lf 1135043458626453624) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 954855485617061928) (lf 1712209) (lf 1712209)) (node (lf 69826438324271) (lf 138551351017536) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049477) (lf 878307490923020316) (lf 140753998102536) (lf 95118293049477)) (node (lf 135802505322663) (lf 8264961085922410414108) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 9371846803936382615596) (lf 778333) (lf 778333)) (node (lf 136905775538359) (lf 9150593984532266614870) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10478164998020038606868) (lf 13087637548) (lf 1153056755543883812) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 7822194193255813709854) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 1116988373153202222) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358887647) (lf 1098963530625744908) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127005338427527) (lf 109964249645128) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 123155906297886) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 9372080995515052818484) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 1130517866820010022) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 140754334695542) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 9297870667660967264284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 138549740404776) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 9371900862525073948744) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789794823) (lf 774708756708950046) (lf 9076861010750892507148) (lf 43432789794823)) (node (lf 66524816023593) (lf 9371846795140289593372) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 9298113870836938735660) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 85221546491912) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1843359) (lf 1008901984982138926) (lf 140751447654456) (lf 1843359)) (node (lf 17114325167) (lf 9297942726354516951070) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 9298276001523035996206) (lf 827459) (lf 827459)) (node (lf 141304224555201) (lf 1130531059349127182) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 57727112241161) (lf 1117004870861127756) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638077641) (lf 9150359772062875484200) (lf 15638077641) (lf 15638077641)) (node (lf 66527500509225) (lf 7822338321638029361206) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391797) (lf 138005084799032) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3277175) (lf 936838887815544840) (lf 4764917767)) (node (lf 12282388627) (lf 6715389547731715719196) (lf 12282388627) (lf 12282388627)) (node (lf 16443482325) (lf 7084360466799689891884) (lf 16443482325) (lf 16443482325)) (node (lf 136905641320629) (lf 9371900864724097204300) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 663565) (lf 10940039198) (lf 936856480001851412) (lf 663565)) (node (lf 1564827) (lf 9371900838335818137628) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 9150395804158429397038) (lf 8389369885) (lf 8389369885)) (node (lf 16712130793) (lf 138001997414408) (lf 16712130793) (lf 16712130793))) (node (node (lf 88253503491431971867082756) (lf 13087703092) (lf 8560226107782356140102) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 864777995108745246) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 9298023803242437673012) (lf 1597603) (lf 1597603)) (node (lf 3416479) (lf 138005084798996) (lf 3416479) (lf 3416479))) (node (node (lf 15570641062) (lf 963886881576763476) (lf 15570641062) (lf 15570641062)) (node (lf 59928551661581) (lf 98967321215016) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 136351656640566) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 1130538759554515012) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624254603) (lf 3408255) (lf 936856480001851400) (lf 13624254603)) (node (lf 134702859460773) (lf 95667980976156) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761493) (lf 9297978762848117375020) (lf 1761493) (lf 1761493)) (node (lf 9150688575524852891828) (lf 1117015860944044110) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47830836371475) (lf 1144006675268616232) (lf 1044925280483213348) (lf 47830836371475)) (node (lf 8389107765) (lf 6420223629252828135454) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 105564793733166) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050138345532) (lf 85221546557452) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412490009117514285188) (lf 1116999922186387510) (lf 1153055660864077932) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 9298077834343338311710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 116560312827956) (lf 15638241445) (lf 15638241445)) (node (lf 3162391) (lf 882795697320525860) (lf 3162391) (lf 3162391))) (node (node (lf 3020201997) (lf 15033172035) (lf 3020201997) (lf 3020201997)) (node (lf 8117504253868195217548) (lf 9298023796645367906344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429720636300764741676) (lf 9298077853035035983936) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3391821) (lf 1044949473161969744) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1130534364192292972) (lf 1597579)) (node (lf 7449468943) (lf 6198817663272125448220) (lf 7449468943) (lf 7449468943)) (node (lf 5436465225) (lf 1116985074618318888) (lf 5436465225) (lf 5436465225)) (node (lf 13503584176538450182190) (lf 9372081002112122585152) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 774704907278172292) (lf 954870333855924252) (lf 738667307118788620) (lf 774704907278172292)) (node (lf 135252212596902) (lf 9371765730346996776988) (lf 135252212596902) (lf 135252212596902)) (node (lf 778315) (lf 9150503889449974857772) (lf 778315) (lf 778315)) (node (lf 136905775440055) (lf 139652339056726) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 990895282651873420) (lf 1135014320024813612) (lf 1153035864956862502) (lf 990895282651873420)) (node (lf 8523341879) (lf 9150359766565317345310) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 9150539919346505515054) (lf 15101321425) (lf 15101321425)) (node (lf 9445881521099734106302) (lf 85221680775182) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8486285992611741450374) (lf 1117002671837872200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259970569) (lf 138549069316126) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 7822284278442500816950) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 1130533259983028262) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 140746883694600) (lf 13221601413)) (node (lf 385065) (lf 6715371533333206204444) (lf 385065) (lf 385065)) (node (lf 14430134419) (lf 9372080988917983051816) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 138551887888456) (lf 16309182643) (lf 16309182643))) (node (node (lf 783713206178758790) (lf 878297595452440606) (lf 1153012773601722382) (lf 783713206178758790)) (node (lf 1007677) (lf 9298077833243826683932) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 9371909854331165917228) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 10402037768) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 123158188507292) (lf 1116999921649516590) (lf 140753998102584) (lf 123158188507292)) (node (lf 17248559295) (lf 810734799580200990) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 819754093462863924) (lf 1990885) (lf 1990885)) (node (lf 1157564759124213952) (lf 1130537656418992142) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 31338833158153) (lf 116553870327875) (lf 31338833158153) (lf 31338833158153)) (node (lf 7181279307) (lf 7379481348182792060968) (lf 7181279307) (lf 7181279307)) (node (lf 108807751456828358694338600) (lf 963870381587415094) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 17181925432) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 91263223513096) (lf 13356032135)) (node (lf 1482805) (lf 7822194192156302082076) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 7896017206044386557996) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028069) (lf 123158993305676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675923) (lf 1144003926154002462) (lf 936838887815544854) (lf 1543675923)) (node (lf 2056371) (lf 9371909845535072895004) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 819750794927980590) (lf 15101304989) (lf 15101304989)) (node (lf 17249018089) (lf 138004279394312) (lf 17249018089) (lf 17249018089))) (node (node (lf 88255274414894044026257412) (lf 1135006070465912884) (lf 9076870049835984470086) (lf 88255274414894044026257412)) (node (lf 97926681115943860034904130) (lf 9150449838557864919070) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 9150485879449511854132) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 16844783638) (lf 3547567) (lf 3547567))) (node (node (lf 90068884478223274941366282) (lf 1135023667417153620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 7822239234749645635624) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 9372080996614564446262) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 1130517868967493702) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155085) (lf 3539327) (lf 1044943972181000200) (lf 1155085)) (node (lf 134152566751396) (lf 7379508363183486566428) (lf 134152566751396) (lf 134152566751396)) (node (lf 1761481) (lf 864785691690139692) (lf 1761481) (lf 1761481)) (node (lf 69827109511283) (lf 17046683726) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10256632915856606773254) (lf 819749701120606252) (lf 7674728330355460833316) (lf 10256632915856606773254)) (node (lf 12953559221) (lf 7527028273677414498334) (lf 12953559221) (lf 12953559221)) (node (lf 8523604047) (lf 900815588220796974) (lf 8523604047) (lf 8523604047)) (node (lf 9445872513900345131228) (lf 137998104707084) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30239724216359) (lf 1144014371850010678) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 1008893184392675358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 8265105214304626065460) (lf 16443547845) (lf 16443547845)) (node (lf 3326231) (lf 1044925281758674980) (lf 3326231) (lf 3326231))) (node (node (lf 59926403915789) (lf 1135030264486920288) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 7896107275837910876200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 1116998268757852224) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457359) (lf 1071971070926241872) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p33864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0e3c1878ea60307a417352ff8b3e0d3c1d78386a5fb09ac86852f78cee111422c92f6a5f7050c2cc8182a5f31b7c88852f786ca43fa978c34725e14bd61a3838108ba1ad438487132216177c30f52f3a21e4bc696790dea5df00a486852ed84360602975c3470d6e4a6422e910b0b220e02974c6d322214b4696887a8a57f0a1c362826b0f424afa973c009003215fc22c8376a5cb1fa443092e38ec601a2970c8130f4d4b7e25883f4a5bb49bc41652db843a060296cc54d0ce14b5e13580f2a5ab1acc3118558a407017c901462d869a18b2969c28f257d4b463e888370b754b3e2ca846307014b36956804d259720d4964c0690543204c3b4429f853e0b4c15052c78ae61b742eb47c182821f02962c67104aa184295fc143257d4b0e0a181b303024b069418068a57f163402a818287070d3c1c152bd8286037c14381832577040c3d292b9908a1dea95bc05d070d0a0e0b3827f85060b2c13f51e180be478295ac46d07054ace1d985750ba14ac617882eb05da318a33dc69d0ee519d60a4803d02e5184633d853f0ce91836308853d0c194abe325864d1c114ab62c585bea557160c0bd52a980e6027a953c6350ce54a961988335034507fe197829882b7050401881ff02b54a8e31a9298a54301cc05146b98dd61ba439e46b58d6a151c35c529f865247f294ec87f0f9f0b1c3ee87cea53721e43dfc85f0f7d4a662d187130d65078e106821503c6028294bc07301414a56088810b014110e621c8640909f218c427529380e60302948c14d03c6008a947c28903054a3600b8558a51716641bfc34706fd4a261a3805907014a1e12882e6a50b052c2d38558a50718ac3b147998f32218c3b247b1906221543d852818b7a060493fc62b105949f64308762a45f0054917527b87420e5476b527983c208b293bcfb704ce3d5a401c44d10d6217c401463b8ab21bb431d84c0a4eb0ed42e848678b36174a3abc8670eae205c28a527385de0cf242ec86b0d921d663ac885ca4e30d141b1526f90c21fa2936c4ad097e0fda935c14102b51bce37286f2a4d31b9417b86f2a4cf166c2e852618dda4982932c3450ac20e6c1b152638c52078417352618c6e13023e0c2670ac600d40ae47a185761e8443087c0a4bf19b438143d9877a131c1ec525d8a1204ba054c50b06721c8a052c0a5001602a292dc4e106d20fda92cc6eb0a0e1ab4390525782120c8405c8128a4ab19a432c85588e171b9c340870aa4a70bec2f986f6a4a3207440f87d8a49f1314288524d865a1c8a925c46723af475c3c8470589ce1c123a4c6e90e061c1431a85790ab11d1e00387490e8d49262f583c8a48f1bac34a8721095e1902922c5170e22490e4398814a4830cdc392523f8aea0dc291ec577039a175291dc5870b8148e62b1815a8ee70ccc38f474f8e9e1dca91bc46d071148d608992338a1e04fa918c079044a02fa917c01b018148b612c82e6a45713841fd522984a20a6a913c527085e13a409f5225a42e1f0a392c6eb0e491f1642287c4a4470d340a4804100451dbe431876ea443218441f521f85fe04fa428c74f10a13cf679e8f3b0981487690b882ea437160c0208374a433204c3f2521790c61e623cfc59f24251d4e3a9879e80fb044403e5215869e0e12909c34f070d48462d2920f8b5a08ba901c34f2405483613a85810c7219e28ffc16300451e368ff878ca417184c1195209881e1d6c3c947618ec21e3243dc57d0c151ffe43d87fea40f179431352058dd6068c2d385ab0e49480e2d68386a403052c0d147fd8ffa47fe43a8814a3fb078411951fb89e6132c20787610ff947e61a7838aa3ef476428b51f5869e16b41c551f3829616b40d151f19cbe1ca473251ef90ea1ff28f6c0f323d71f8c3b8c8450ee120f642a883ca3d318d433851e79d46181466051e58dd21c128f1c8630fc147862d681a0a3bf2054403c875100d47763c188168eb71d6c3ff47618ec2476e40a8516a3b3464440b51d78eb220228e7d1cf16c604e451c51cf826a473a8eac7e510261e728e9c13516f1474618091b08f0b1ee442f8784a39f04c4556471f8dd61c7a8e6c7e110c620ba8e5c10d022203028e4c64b05ee1bd28e3c7b910be21aa8e2c1e1045d470e0f0860302ca08322edc53b0d6517662ec853b0bb547062a3854d0c4d46fe29d853d0c4d46f610582e702a2092c13851bb8eba21ba8dcc07f0be246c28dbc5a30d6546a617a91a8a36b0b6c11b51b3829a053c17351b183c208428d7c7a110c21f7a8d6c245192146ae374830f0c0a1c1a3edc6e50fb546a637284d70c961bd28ccc6e509ae192c18a9198a34f208c19e51a58faa1e0e4348782a3470c1c0f0816123420fbc10651a182c20c1c10547b790d21eda8cfc35106a613028cec09b02da084a8cdc251232d466619e88230de9465e0f0830705cd465608384d7022d208e8c887d48fb7135c37a462d8afe0dda315c8610f41031e31585450c5903160628013018d1d7e3af87da8e8b1d14411853890f7212c43d47af90961eba8c9c16703a946464348866a31f1f4c8c6c8750f19462e43e8795903e1e52439c87510e5462603f8210a30f0b2c14d5185860e08328c1c87310ea1f4a3aec75d0f11327e044808b193d46062798516a2ff041c26582ef022d45f608484f70632049a28dc3c507e9146628d84970a31) (ReplayFast.packedGroup 6 0x198439f41838b1a050c85e8182841f083c1668214870b0d3c22e8384a1bf06c486f50ff8b4a484a87ac5e50c0d08a62bd82288f9b0cbc8cd47898f120b1c40f87cc8f531f443d450ef838e16f23b4c5a30ed1437e0a1821d25012026251880908cd43460da86c3251e42f693f85bea0af4b742de48618b524ad241bc44d102e20064348800901f00b40344365868a0d923f4c14303051da638986b08a6f15e4982438b805201a21c3c14325b506861c5848107160e1c3f4905721a2124c01490f50d7a0d3c0d081c921be01243b4839f21fe14dc1c485a90b5a443c14f828b17c91da61a781a1039201a43b587690fa2204c41b87a72476203c88585a50711203e0d0805f00ba43bc93a90bc8717415c0d0838b071a0e1c3f481c921ea203c236910f21be1b0c1458be724060a7a407d05703420e2c1cf90ff071a0e1c3f481c921a243d41a781a121be14dc1c485a90b5a443c14f86c305162f9a29bc1a100be4b9c87792bf22190e2e82b87e9070e434487a81a10392491486f80290342072402480690ed61f4441b838b221e1b0c4308c04871700a40d081c9009201a41a785a90a6e43bc02f838a9013202442f880e90c306840e488608a6f06842c6876910261e9c8888536a4eb1634960524588fe11b460286c3221d444602e91f8a20715842c385bc8a6f4b0485e4387a0ae440c29b90df009a06841cc8347070e4b3c88786d5222114de8819057009a06841cc87e903920e1c922876b0fa220dc87a81a10b160d1c601848b0a6e4bca922c04d03420e640e4927ca3eb179438986268a6f06842e085bd0d8a156c2ae910d0a6e44428f0c05f23e9441e8e692ac90c306841d490ff0ac20e342c485bc8fd306842d881d8870f06841cc81c910c21fa21bbc0552579068688392f9070e43bc87a90570096441c8f08573221a0684887885321a106860d0910706ee167c1a7838d256947861bb8387220e167c0d0838d039e175a7bec1b30096165c3608f7c870f441c1bb859f069e06841c6805f070d216627a9244800b163c002485384d61b043d0483b90c620ea1bbc37725f2441a421c56b0896194a3d0c1b305121e84947482590aa210a3e4c04d01be1dfe147846325764bea1bbd1030efe415c87a81a1071a441c1c981cf21fe15d42eb859d221e0ddc86f477fa0ae441c2d0927503411dd643a87c9058d00162ef869310a6216443187d1104a1dfc29c800502050dde231859503420e34883839325de43fc1a685750eea0ddc01f931e8ef71dec42287668eeb0a2c22c91e1221a1dd431986c10fa221643495275872643fc2ba9274a3c3111422c90d1221a037c96b41a18342478402e90bd019e415a8f0d1e103414b060a181af25d94a9631a86b0a53309ac22580f2a5071644206837e90c321843b1927ca3c3437c82b910321ea011497791e121de06cc03492832211478602d931aa2130a1c97d41a18342415a851c14b23c13df694786330d264c443d44f7b8602082a3bbc34d06ed1bf629e86288a6f4c14884420990c21dda0d0d10725fe08240d0855b0dba44342b2856b221243fc1da931f04530d3401f822884134c3488181a1019e034c85e90a300e6013429992ef00d21dac3b192990fa2218487787ef10921ddc0a585a125e2443c06080c302424a9410b822b044a437c1048285262603fa104c5370a660e0422e855b1efa3dec35a86b70152153431e92f505ce442437e82090c11068698681a0a51f050c94741a1a632068497492c0a63f034c851531d8bbe17da0d0d30d03414c6e06790bc8343068498cd2ff22054bde2a4854b00454a660a1876910261e9c94c52eb868e0a3c96792fb25c34b843f641a183424b06887804d25e21fa4430876325de20fe02680688343068441f47e18fc2218c1b1c76500d108a61f983748347012403441a1a5de4b0487a80d32146033c85e81a1009a01a40a5804d068e16747be8f7b0ed61f443f78363034608a4112822b221616441c0845d25261adc35a812d0c7a1c8c173852f06821bf43a143638ed2204c3e3876510c61f841a3828506c64bda0d0c83f03424b0687792ef009643d496092fb050e437a94cc181246f085c06141a1834220fe8818631869e16741d792368343052c884859d009a20fc0cf81a1050a437c318927da5de01a2318c217009a0d1c2ce87650ed61d8c43187d110c220943f788490eee033c06990bd214608ac88585df0b22187c1c0870908ba4a4c35881210c6203fc0028538907f033c06990bd21464bbc884859d253218f4888804d02963df47bd852f2632068c10b8225045608a4173910b0682177c2c887410e12187c034927d107d4a660a58f7d25324c640d186b30d6e0cdc11585070e454a66026814b2632068c97586b32532085c3f687092216204c2ef8591108e187a98cc073030e030a98bc5a10ba54c5634a8558852f18e41734295852a0a5c173531381be4342988c7d110b14c3e43188250a7121460a581a08fcb21443f2530d838a43d2985c14300964a3e2cb928ea61308743105307868a00b41b252fd8bca18a297bd2ef0ae20aec12f92f725fa443297bc63525ed0d8e2d092ef0d7a0d1c2b8927521fe0d941b1844507964c1c88786c1221a444437c92d9a5b2181a983c5a125de0d1c2b886bd24ea43fc1b2844522224c14886844b21a14c1631a86f90ce1)) (q (ReplayFast.packedGroup 6 0x45b4995909300e6017401180dd2526048497c80690ec618ac104902908ba040487552f9a682424a814c05d2126030c8fc82170b5a40a2972c0d921254b2e1d38828a0af1584815d2cb0b7940a61ff9122894715842515027a67e424a3f0d093267e1f848a89029204e458a814d093009a45cc1d6916d0b0e4cac20092e506fd409e1d8852d07d210aa812c5870802415a3f0d093009a4cac3f083ad22da1584849804d00fe45cc2c3932b204a40a4034876324de0dfc1c084070816100425143ada12603648b183b7212603648b180d3216e4d0c8a8802d26760eb48ae92f92656409c01e91150ade40ac93883cb220314b4215502ba12600b497c804d0fc1409e84980d922c6034c85b934322a200b499d83ad22ba4be4026932b00d2424c06c916301a642dc9a19151005a4cec1d6915d25f20134039932b22e640ac81387650ec6478c90b862b070e448c02d92f3222a15bc88053438aea0ecc414c03f1051128e1b29271099a10d41ed87f709454d0602490eaa5e7073497943878b260e1a99dd33b21994cfe01490dc8adb09a42b6533d8ae61b642e8533b819e424a99cc56f24e14cde315932321d50eb62cf83ac8adb15b40ae5335878a17ba999c2510539489691282baa46f48dc07952f9a1264be41c9803f22a14cc62968430a65f05f489d90eb053e0a1c5ec532d8aea45421d6c3ad24ad067e2d6819ea5f3424c1c6839707264be2995d13b038a424a994c3950b794c9e1048796a0af415c1bf4031806207dc9355325806e099c0ae532380aa0a1c3f453218b0205e298fc6df22f14c6e128832f05394c6629d9212a62714ec0bb5311860e46c2986c57702ed4c1690b882f0b794bee3f3875302b94be68b191510aea20a297ac56f24d647541b252f38b4215dc978c851033e05e43e68176a5df160c0bc52ed85aa0842941c58302ed48de3b8879aa20349ac93881ed250512a62c6910087ff16340db818087f30fe425483fea1e31c4c87850df8b32016410e840121bd441e2cc80590c5648dc0c040338ac2441c01952eb8456169c9004f7d84563df2882d10500654ba6198829ca5c3110431e80e2a5bb037c07f52db8caa156296bc8150a2920ce28a87ab102d1fce12882788d271a4c3f98832a5ab096421c52cf83d21562966c0e300454b0e10f8620a58306b440852bfa37e219a95ec59b0ae2174a95dc3d124c94ade2b9859d0d9e174a95ac33305cd4aae2d291f8a517044c09f5101a20201423b4c6350d9a1da2941c3cb0145442e2af86c50b7d00ce019910aa50315ac1b25205a39a0d7a876c287240943462ce86cf2549170e86890f7036243b22e0c4b707ed14ce2e185330b8149fe2cd85d4a4fb142c09743c7878e01f293ac6dd08b544168e69248a20349fc92450fda20244141cd90fca4bf49242b08037105e478c1b252538b160dfa028c051043616340c052498ac216f291cc5a50711481692491c9a5c249628c3d1870685442e1e99264a2030e541c79100a1bf437c92451098b961b5c36e86410ab143c68e08768a1df166c90350df8fde1ea40c050d1838e06b48784f7d8b4e067a43ac771000d21a62d6838890c7132c28a485f8b464b5242bc04b258521561cc92cc90a7163486f484b8aba43ba422c58d21a11e8602587a08eff01643bf482b82964812414c34d2215209e1448f7c903f012c429481d80b24baa409c347259d204602c9108901b050491c480b8dca494a3fdc6e924bd1c2e27d870a87b310641ec4117820e045a091c109024504a6084812882b305040ac415f8282057a0abc14102ad05760a0815c8233041c08c411b820e046a08ac10702290d7e1a2835e86c30d141b04367868a0d9a093c109024d04960848124830b050c0c24381868e0e020c0c14303011c36373870c8e1f1b9c38747dd8dca472237ac6e50de91bde37286f68e231b9c38845378d9a14da3c5c7dd0f151fe640f881c8fa3207c3fd47518fa21d423b5c7d10ed51d5640987548e9b204c3a647ed90261fb23bec8130ef91fde42587f88fe3212c3f8476d90961db23dcc85f0f711eae43487aa858f21a4163403b90d200ea3fac8690fed1eb643a87ac8f7b21d43de47f3908a215a1e1c8550785093e431824e8e97218c3a54539905614e23e5c8290a711ece41385388947204425147ad9016128a3d5c80d09450f0e3f983c28eab1fd41e142c78f960b1a127c7b3049d077e3d681de8e971eac0ef403b8eaa00ea003c74b000d1d363a680068ea31d44003525d80a64a0a92cc05925f5495e1a792b6a49b052495544398dda10e20adc56902b5492602c928aa48b043492e523f86a24922382c6e90e0948f628092568f8307043e0523b8dd64932918c34d247d486e2d0923ca3e7016c91840e3821e038a320c6ed0c8107ae0a681ea8e3b1bac38e47218dd61c82391c6eb0e45067e0a5819e833b052c0ce43c986a20f2208fc10b023d05ee0a4817a82f305240bc4175829205d20bbc14902ed066e0a5819a86e70d341b94379869a0de22f7c6ef0bdd1c0e37487028e031ba438046ff8dd21bfa1c4c34f071109760a7825c88870d4c2214173829205ca097c10d025d1c1e37487068fb70bf43ed4375869a0dd21b8c34d06e146ae199925881531bac054519b80be47ca887c34d2435443627391aaa2170fa41ba50bd85b60b5414d42158e82) (ReplayFast.packedGroup 6 0x15cc99653cd81a64f329eec5a521994f6e088810d27b308ac06453d783723b329eac4f727454f4e236829ca7a3044408680c8a79f0c6419e5305a60a20329e6c111021a033c0608ef48ff7138c18587faa797023c08c53c9830e075a9e3c4c9234e1bda3ebc7bf0fad4f160a6814b04594f0e27a86e7020e132c3d553c1869a0d441fa53bf898e0f6a9dec65b0cd615629ddc4f521ba490c28a53b98a8e14ec33b53b789964e7a86ec31f21b94ed6265939f2767477428a53b1884213cc9d7c4cb273e4eb68ee8516a75702cc210812927531e3428c53a78afe1ddc9d2c099023d4e8e09493a18f1a14529cfc2f9011204629cec4f509ee2d8a9cdc32b06721d029ccc43107f14e5e8a390830726455a9cac39d073642429c9d14d20f60e848a7539186221c0a9c7d17309814db6275936ca71b06240e7538b831a073a34dc337046b1a6c2838720846308d416a82309017131c8fb880aa71310d43d64db1830e0a7a6afc6ad053934f66d88d5f055a34f26d8c2b3054a36c29c3c187270b42f41175383866e1c8a9c0c64b0c9a38d29bfc4c90fb94df618291e48337016c0cd537b864a140c38853798afa05da94ec6e70d06093494e870ea41702ac90553778afa05d28e3d1c704e14dd60c3822ea6e70b3416482cb030e08bc389829aa6e309341548270a6df16042be8706a1bb13d486e536d862247929b5c4d3101545b6328916c87b70ef41ed53698e664d9e3318702a6cb064c0ff534189f64d029b1c31b0e1d4d8617b86510de94d4626e830f0a0a1ca419991e50e421c8c2fd9350a6bf078419b8232a6bb3df414f535b82c209e29acc5a10ba14d5e0b081cea6ab140c875535382fa0a428b6c2f722da1bd23c8c7bf0f214d462d18748a69f21cc388443b8876038a9a6c78b10094d06340870ea67f082c99dc57d02f14cde17e84d70be21bda995c6f904194c7e0b0827aa5f31a0c126817f0e1e4a6e94d829094ff1f7453f52eb8c8609f2972c05b0045080e10182e704ba14fc8154d5b8c92192c6ad52dd864a1c3c959d18b0251496627f83bd0ffd489603f91798be208428bac61d0e2145b68e382728fff1c443ff8410a2c70b6c106515d8c263394055929ea2a301fc107513b899e192437a51238c921f6a88ac6c90eb221e222ac4550981441e27f837d0d2210d423250ed8d221c3a875c31f21bb1a0c387426384c61dd208dc2f3099a023c075811a8fa31f4443750b78b0205d2849c3c9098121b643687f707b540ae2a68606a04f19f414e47af830e08b21d6c56d04d24892035c573269900c689d902b0f5e409c1d6803125f201ac2cd932b212601a43b292170ada45e48ba502b875a4cec018932f22ba424c1cb933122c51ebe1d6933b00624cbc8ae806b0b36424c3d78393072e45448b1931f25651ebe035902b222a44ec1d6933b00624cbc8ae81cd2246409c97c932b0f5e4b92018c06b076a00c2408c599030100c68499151005a4cec876915d0062016c89190eb220e1d8c31592c1227500c68a890ed22ba424c016838d25f24cac99d8811222a15bc01890b700e6441c3b1932b267643741d65107871a4be497250dda20e030c115912290234544876915d212600b4035902b071a4be499581cd25ca448c89d87af8ec6166499b406ba1264d04035915d075a169499d805d23f211fc997406ba1264cfc849916d07324cec1d692e50ec618ac10490eb00d60ffc891822b04460a1499d90dd25ba0484062406ba12645b41cc92e50ec643ac315932b26760eb403582850446448c408913a8447016c975406ba12645b41cc92e50ec649bc2c590eb0c560e041bf82090eca0d1c995933b075a184c92c912300b601ac96e90dc80d7085c0558121247a03dc19080c90f2601ac3d78747028a088a972d32b00d2424a815c3ad267640ac99790eda5ca0eac8b1502ba056424c876911500560eb499d8f7d2246012c99592e322ba0eb499d8f7d22461664995933722754d362cd86d90ba54d2e2828720a0574cec1d69093071a4cbc8ae8399205645b2997c05d21fd40ae1d6859b205543b61d69093265e43b41c690ff22ba0e648b6859b0aee1752876d32f075a43b48ae85a521fe11fc8fc528188964a02997d33b00ba4574849934b22da0e6487648298b060ec441450ed875a4cec7be912321d6424c025932b22760a7c9978811050e43b43d382a1091e01a45f1802d084245441d89162a6970eb499d8f7d224601748ae90eb00124cac2bb817904be44ec40882870f4a1f1415d86bd10cd3df602d8f7ca6930a1c15c5347807a05da9a2c26702ad1f862c187e0a68707340bc532d8dba174291fc63904b945e699e9178a46f00fc1b952218b0601041bc517380ee48fa866c3ab242517b63ea833c83d717b40f5502ba1260e341c9932d0ba940a62a6853d0ced0eb61d690b701a6424a3f0c0410eed00c601880688a6b473493840318eca485c01843ad875a45b499590930a6a0e341d08399073e458c8ae9151007e0fa4965910f06e6156c2bf9115088a45d401590dd21d609bc06f923702b914d68499341075a45b429a91150ac6409c8b98587265640ac8494535a04e4cac8499029219a011c0349029219a1f848ae9173075a45b42c3932b0ec60a849108835249216f48a885350ab64b0c965840522c540a601e8149204e1f848ae834f075a))) (q (q (ReplayFast.packedGroup 6 0x3e12792c0cf1e493cb63cf92c90f393ca60678f2c9e4700249e6803f071a3ac4790c3ef220120360238f210b4200249e680111dc215c42f2880d25093c867908009279a003c0088ee1008e15c479a8009280e033c7914f2182fa032400493cd001e004477080470ae23c047908f1f1e523cd62f2859b0ab2203640685e5001e004416784ad0c4e3ade75b8fe09e5305f40049407019e3cb479890df1e753c7e00493cd007a0fbc1db8f1e9e4300249e6803d007e0e3475883ef1e3f073ca024eb19d620e4c1ce8fdc9d633f041cb8fc490a715c416782dd0c6a1b3c13c8676901b181c04d86088f3f15bc992436380121e7a064c04700124bfa023cee10106011c1c6822906c60e641cf920f1f8212fc00493f7019214da25fcf9d1dc1128e0a4803d0045011e023836386c6020a205c207007a027a1b1c10d06c6002406792931e690d8e77080d91f3a3fda0cfc03f07e64a52023c0d9008e020c0cf83630816128c1b1834f25824f6c01f85368817020c02380d9033e0d8c1a7840b258200fc406440b8106011c06c819f06c63b840878111101a488c25f81a11ffe3e542b1840a901b472c29bc0cf1e5112fe2bd92ca86c73b847fd80092529067e06c804701063b840cf800900ba3e749fc419f833e011c1b184a39dc20b8416b8537239608b21b1c19f0ac2472c0678f2306c6102e0258852833f0364023834f01064b0401e840b00be0b8416b91cb033d102e02f93db27ba4fe21f4c0cf1e3d067e11981d9033d0d8e25f84b5095a12ec8e58f3c820b0434949404781063b840828047004a00b4015802906c60fcc7a543638216044405382071e89011e7808ee10216044402380d901423e7404f836303da081c3f383e903410d8e1e58fc91ff5011e7708f0100120d8c20583cb008e478c7e480d91ff50d8e01e80091e0207b40239217101a033c8e58f20808f0d8c088810d009a012c0238f9127b23cb2205c10b01490fa63a9880c820b020c77084bf096a12b425d80cf01b20fa40828f3d1ffe3e74203c009239504162c58f011dc2042c0828ffb252a0294012803f007a07b47bb8563260904162c5804d00fe3c04082810d005a440c2b0882f105a478c937927106fe0e041e5840b080e4a54251800925263ac21f4cf011dc2042c7f48fdd07de3e741f480a5004a00f47e081ed1ef2440c90e880c9ff70fbc1f98fc49fcb081c0534fe1896a0b5c16e84bb0c821be43904fc98ac249c27c2cf2124ba3e121f3c6ad08dd0e9e1d383e7221d3c067808ee09f6307247d84f01834a3c040418f73807a3f22780cf7327ae3b1a421cf011dba3b240da8ecc8fcb1f944214fcd892610c27c1cf831fed3f262be820702ed3e761f792949f073f247f04f39821e04442a7855100453c4e2d186289dc33b8479c8fe5009a505c7e68f131f0600e4998838d23ea3fec1db900f038601a47898f83266247d47fd83b7201e070c79c8fe5282e3f342b78039071a0b3c25687650542478c90b883506ca49c40ae92ad088a0f2c12f864d0d7a408421786110a56479279cd1f51ff60eac9984f139e26002401e93cc9e274cc48fa8ffb1e260edc8074f139dc24cc48fa8ffb1e260eac7f24f138392162ca0b8fcd0ac23c4c065858b1e720134a0b8fcd005a4cc41c692e3009a043431591cb018a016c10b81811f393c4e02694171f9a00b4998838d021604440868f13019e3ce405091cb0796016c93880c51f3a1f7c10b93f4a82f47d47fd83e901054fd6315818087d300fc1f49294a7c30b84167810b02220284052803d04194cc68fa93311ff54f461c9837ea583043c088814b00be008a8fac0d91dc1463e24592209f33140c0944f6d80ba4f4278bc4d705fa1bda787c0fd0d223db2785d18f0679067e02f819e9e0f135c37b4f038216043409f4f01835e07247cc4efd8f1621c437b4ef5867604fa75bd1f50e9121d62b8801700320b7425d859b27c11e9643a80f28a6f169497e4083810603340678eb681074f340418eb71dea3c3c02e805b1e163c0477e81af1e064b043d287a70f8a0a84781804502160434296813f06763bdc9a4802904d601a478b838d07264b9c783408381a63aec06993cd00b63b240a1805d1daa0d1c76180d71db2011417082cf02160b5c16e810d0a5a4fd409f8ebf1d9a0a6419d80df005e06b414392c10efe1e8c3d28eed0ede1d1c3e2808101060ae40788a5704d6111410885371dd12cbe59780b516f950561ca839b1f81504e39387029f930e3c7e4540785c20b5ca035411839e1752a07c5710bca166c9ef8608a81b052c0e7540b87ee182aa04c6df0ba1501e11793d0a80b15c416784ad0baa17642a286dd0dbe1c0c3035403804e00b47834f73837607147b953df8ba20b3c25693de9f6307147d854018b36189a9ffc5d127fb1b7c77853f7871a43fc9fd839f07324fda9fdced507223b429fcc0cf1e61483e907839f07423f12907ced907363b42064c2e105ae044408680c9241e495a9fbd3dd1f813c3e06c80d31e1d4fd6167810b05ae04342968343027d4fce0e38ecca7e3168c8fa53ef9de21be430453ed809a0e029f5c5e525094f962bd93e4a7d305b410553e78af60ec49f2c3e706e94f8e0df8068a7bf4cb49ef52f7821e044497b45dd8bba1d129f0c5e50ba244242ea53df8dbe1c0a9e6d3cd1d6e472c0668ebaa65b) (ReplayFast.packedGroup 6 0x49363af833ca49713f40945239863204a290ec7d5241f1e0c3cf51f58c464cd28eac30d013a46c28d7c33105cd458e07e84fd024d44160b481d8a203135c9cf50ed8ab21a5c0ca829aa1bf0b6c10946978d2e1a7c2ac502584a24ba2810c16103b1403e0f0820c9fff13a408f48598dce216210dc6db04353fee17893c69fef13cc9d54fe983664d227f2c395204900ce1ca80329fc3162c9944f8387364412774c57f1dd1101e2038f829fbb01349e84d5f8666357a7e0c419277d060e0c193fa9f3b140c96e4f95861209f27c8c307263d00d601a9344849f051c12741df828a077a3a5c1450e950f0e1a483c28eab0d243aa4f2385f23ce277bc5031e453ade18f8ef690eb0c2c75b481185fa21d202cc05910213e1626793609ef300dc9404f778aee4d0a028c1b100a121861a788609027015c409440d881a164410f85df0c4116262be85889edb01049414f4b89d64e42434c05f10d13d16020924c9e7b0cdc312818b23893ce626a93ca9e6b135419e91a527953cc6887822904153ca629884329e4b094413e4f23864a1c3a790d19125d61f6a78fc30b0cda09f2780c18703fd3bde27d90ec9de3141419987209dd30dc427493a69dcb13449cf4ed98a064634439812705161c3a3cfc4d50f3d3b5627a85149da3094c67f4ecd89e2218a764d24b024d1e9628583390e4a4d742de406d80da00bc3d24ec78a2a3b0e921870e8f5f0cbc3d74ebf8a160ce43904ebb86620a6275bc6630e013ac616d82cb02c2083267fc22f046601cc9724995860e458c13d495b860e05848b1931e925b0bc489d487589ae046242ac32d066e1752429c6050e091e7e04581188d731a6498a45dd8d7240322eacd010482379a2dec33924f9162601e820702f50fc61f083f1098112fe2bc93ea825704ac19b80c4895300ac2b1885487ff012c1ff44a38b562142205c59d0dae175a1f4cbc904822fd21dac10f0222128a1d9c5e506c7169431342d78af24b6210dc6f9033f14ac39d418387320e7c7e04181850e060a082c6610e0503262b783b2808f03241a780471e023b840858083020a0e341d583af07523b6476e8ed10ac206049608025007a3afc76383b51dd215e40cf882f220616f477285890bca4a1431a8eec833f478c90b92650baa0f2c0f680a483030ea476883af1dba0e34764858d0952492475d882d0c563db410b818100aa3b0a082c105008e020c77082290192067c76e8f21241d067e041834f0ae2167c1b192c11e4a5042082c0470106032477081051dba12fc1b18ebb01063c8476c834f05c2043c16b811125823b24116821b125a008c43a8ee5080a33fa082c0471dc2020c1148ed101923c042d881050ac200242ee882f220616f47728589247211b4776410581060d3c7808ee12582102a064cee1033e020c7908047033e0fa4770808304524fec76885611daa162c0648f011db24ca4417882d24de04142eed217007a3afc76387c11d99041602380831e023b84082804506fe100c75d805b08173c940e98c02820b102c20181051d75102e0878111132a265c0114407a82a3f741c88fc487d303240238edc876700e4203419f8192011c77080831daa3b741d9819f07710ece2c5804701060e341d883b31da10ed6940826f25f50ece2b08ee107de3c040858f9d014a009401e81ed1d7e3b1c2ea92f50f3a485c2259219105e3ba42df85790d7a3bc437c85dc8193011c06483b5076e3c041f483b30b363b842f28047076a3b44041838d1e02042c088885308161e7a429c0830ae21b742e981cf040e4fba1f4c04701920ed47688ed501060e347708f011e6a0fa43cf848b10a51e7e7668ec700723ba42b6879d24324a0475f43e9868e011c7768595008e0ed47688ee101063cd476380390ade16840a5838d0ae23c0476693fd07d23bc437c85dd0fce1d4c3cf8ebe8bbb00e42b7933906ca0f2c22292d887d33b347768ec702820b3c16e84bb04f63ba432086c10c6609a42b6895b0f2e17742ac40c99dc215c402380c90b424ffa064cee10ae203241f48009008a011c7808ee1021604440418ee51d9208a41c38ed107661e8c1f79217014e07b41038ec70bab00e42b7926a87d33c040238ee1279a08a41f48f1f07650fa677093cd045215c40238f011e724bdc9ef860707de0ece76a8ed91dca3b44764838f21bd03262cd8875281e17541f493cc808f3b840238eb7071a032475882290105032677080c907653ade04180c91dc203640678f9d1e6201748e544bf80ba04121d9cf9d0105011e0648047097e020a023c047076603647ee43b381060ecc0828f288767017479440479d6e009c0148ef71dc2011c0648eb7076600ac7918ee101923c960858111040e027a1d9c02b005a042c08883b328063ddc1f78fe49d6f032477080831f3a3adc0418f251e52043479dc05b25253cd60e68f729e4b0b8416b810d045e03147944eb781063b8402385710bca3adc303860907de081c7918ee107de166c2f28629042e3c941158f2981b24fe2792cee107de0f2c0268f0101b23e547fd8811235e4ce2791c0d903413ade77080830192042c08880a10c0a027a406c019251914de2f282cf095a3ada203d27123aa49aa1d9c3b327c90fa610381ce819300249e6803d007e00947808ee10192203479184071e52013479283e90a6e01a4796876324de)) (q (ReplayFast.packedGroup 6 0x4a4c8cb91fd04aa12fc13f48d5a9022f8c525819311aa0c1c1a1814b0e761bac567c9f928c9292e09c8ea3290204d41838343149623545f181e10e761bac567885126620064580945310ce37567d893f31db92b3ea40830706861cec09a8be31d4618942d5929f248202ac2778b97159e04a418e8dce959f1e3ca438ae091ab0c1ca4083430e5e04d45f1814b1d4604e4567819311aa1bbc2a7946491ab094414e8251060e19f4a3488d5114a519c5014acfa90204e418383430e5e04d40f08ea31baa08cc30984811d4a373c18f91cb10fa21cc3ca8acf27e9472e9bd94189bab04e418383430e5e04d475191cb1ba950868c68acea39702ac2408b971d2a3e743488dce9cf341dc60dc39120f92f8e9ab830729020d0c09a8ea31cf252048e281e1045a472c00c8ea3060e1cec37586230c4a2f8c085945302de08342bc827e97c70784a428019238a292c580886710864d12580c00900260c1c0b7820d0416180c0504a4b96022f8c5258c1b063a0bf497494210f1d472e39d81e1060e1bac06091cb2526007c105816f28a5518619294609cf30c1c1a194850e5e04e4a448dd597363754573831d1cf22b3aa44d1c50c265224567887326f62e5aa44ca9714620c74a30548785fa5082a42c2510531433e86780cf212d508e17e84d7284552063c38e11060e5204a3d81610fe605840ec85a1240204e40b0830704f2002400982db04aa3ac48d08571014217f440654839d9e071c76f54758ba60c1ca3a5481a6ae51eaa12c161060e09e426b82fd05b63ac48d085f128492b3e26b82fd060e1e044328811159e1bdc03f827d0be20b6c108547f90ce174ca3ec59d0e4951ee6959479847e30baa3bc135018951d60b7857304f551a61289468a1973efc80e81cb1de5430e68990452196072c8615467864a140ca3354738ba6219c2ce871e82ff05fc69554718b3a1aca0bfc17f223a0abc750546f888613020bfc17f1b9d50c627e83251d6e03f4a18546d86464d02a35c61d1ce943ce88e9067037e43caa34d41b0d2d519e3878f2110ed489617e9224a8cb1f349ff8111008e020c01185f101364f82a30c1e1045a4714055861328c23e62a31c16103b21b6413f5461a3164deaa2fd41d0ab21a5c0c7829aa8a70cdca29545d8d3a3afaa2dc335232d516604b820aa8ab1a8414e53e589ca047a1eac4d307aa1bda9ebc25128361f343769458a6734ce43ed52dd8a160ce49eb4ed185e21bd23fbc6ad0e491e1e3c393e525ca4f440f0830b09d6047c04b92dd0cb619ac946816104f208340a785fb13f215643fb8ed09cef4ba473b52dd861651523fbc59b03b11e1e97293e527a24a3496e8ae103c217c430282ef2342397c03f879f09aa1e1c3fb83db1ce950dea1b8118a8b309443e6832f0dde43b2a2bcf6d04fd437e18390df04f15156275827f023e081c38354538c4a188c9a254518cca513e0b4827ea89b106c73a544b865e043475d82e7044a16f2a24d3030f3d511e0b38278a88b0cdc312822f288716ac96453e5a7ca3a8aa20c5fb0c021562a1fc6f904fd50f60c38ebaa8774634974543985de1e7a8bac4ff22e93986571879f1cc14f969f292e4a86f125c387543586324ba2a19d24d10fd39e68c692e91cf13b4616982db1da150c68c58126a04f409c77b542f894e12dc1fe542d866a4912a14c2530875509e0a7935ca7cb0c1c1789429284e4a340b093e5026209e45cb82511b9e505e18d9416a8574dec9058f98a8533a949e881e1060e1bc4375833727fe509c08591b31ffe4a3496e89f902c2468413f80970af233fc3118606a84f4f440f082f1251a4b7457091a10be2135ca12c07f28471bdc8dd8810a84346443c184d710221bdc03f85f12621507e3ae879ea44b46443c1830709ae3c8440886f705b64892a0ec6ef03ca0b9aa0dc30702de199413d54199d6e2e3a982c5032609505e4328871282b3b6492654118c8609fa9f2c30702c24f92a07ccc122022b827ffc09d1ffd501e20f837d081d4f9613c827f1d62190c9f2540584961dd2a01c32102514ffe0878253232d4f1e05e93c6a7bf05b413f5343a23e439c14391368fa34dac3e893de990b4d0c642524b81620c8492553fd80b6030a9fdd1bb0fb54fe611f8cf49b732a5c3cf8db8a71f05b494b411d823a02749c753f78ce209f29faca31158b4ba456253ef85b608ba9f2c5f10de54f7e26985f325014f6e2f2820ca7b313848cf53d79056016c2de53d1848234aa9e5c2db059a0b8496753c78176008a9dfc2db059a09f29d5c0bd031208da9d3c2550c811f963f28f78a72327d44fc8558a6c3095432b924687f70ff41d883fa959f190c33386f50fb6133c567535d84a6008a9a4c6650dc14d161839197236609542ac4efd85f6135c77e9100a687090c5f853398c860a02941c6ab25054cc6117932504654b3e8d992cf05cd4ca601e92a8a64b016c4284bb3848e09145d9531f847e2fc298ac25505cd4c160588128824703f409152ff8a7e14ec35b52fba1be0a02689d2fb1a2602cc59852fb816202d45bf52f7807e0de297ac3ef085d4bae72f809d15c14ba6059850102514b961228cc0a5c73afc78980a8a5bb0c1c120928d1a56058480752d98c264b2628583390e494b063128558a51b091c61752838d4a1562940c08d07b7106c1ed527d83ca4cd2932c315234d) (q (ReplayFast.packedGroup 6 0x89e617822729ea519c09a87350e562e5c7529405297153d6a33822729e70c143c254f18bfe197c37f47f786661fda96dc4e70e0a1c0c2fc85ff25b553be1938342a9db167c2ac54eb8cc21bfaa2ec72728b953a600480c2a9cf0cc49224f398c6a4ee43594789849a1e2479c541989c619da113cea3044e2b82a02c32f030e50143ca887d1dee4dec33e8613270950167cc80ab1767461c3d74227844e33023a8cdb11e021c4c9f74227844e1d445cb94051b9d07d60fa82708ea32ecc3a89418a30f0b6c7804751990a44043c588710ea20ccc34e872f047a34ac0c39186a833089c880878128322e5c695832f29be3a923c8c2fd0f21539612b8f00844f04d46424079844e01e2a71c1ef0ee91d46a7194da81d303940748750a9c746a475047a58d3a1e925d9cbb3068204fa5d9c13517650d0661781350681535e0c9822c86830d0475154d183c246c4106947b807a15dc0bc4341a916535c1a0947b29a20c9c0f094e30dd61cbc0bf8d8715c23a8417b82b52352192c435886f0f721d74408807f010646f2a71d47b29ae0d04a68832729c32b845cb94dd1d49535ea68832729ae0d0aa6fd18d10e6409c16d942aa9bb07848dc88770f1e50aaa6dc17f1b0d53663c588712351534641894d129af0c04a454d6da92a35b2a6ac2f509a203ac08b516d89ae03ac8b654d1a9a220c2a69c315067946e617e84d70f0646448dc54d19d4653446e7542b864a50aaa68d47b026a2b84a4594cf231a3bf677e8b96a2c70c748b154cf85fa135c3c08865237320448dc86f6a5df1e0c08b519580824bba3c8c7832322465413587da852703f427e82930f22049aa66c5730ce51e16194834284e71e1413954cb8422083401e9320a98f007400780a08b87170ca6394c9837a06ec83754c78372170aa62c6632975530e01e8278a9831a0c3488e96a89b19b4a2694aea8cb51943e954bf845a1794a5ec18b0c4d4b0631192c0a22b169c3134edd8d0644520bfc17f1db952ee185827ca9732e5c88d8ea4a96b08b41198acf250951a6096919f278d51367b9827e83e7513472f417fa8d20ca40f9830b1a5e51a40bf94b5296f094478054b59d4a51a40f9830b065204d41a18735172e446e7508e750166446aa59c01f0022027a0bfc17f291552c62818325024d52be185866d09c61c1a76cc3251db13e661928f98a95b13841fe84b708b55286a508e74a95706d483354a98be6397aa39d473294f15dc2b9827e990b4b947084bb397663212a52c613015608c2a51c54d0a8a1adaa50c41f1c75527e2bc860883e707cc76e549d8b561ada0f9c13903e5526e0a6814b045d52662838724a92f0c249a393e4a5674dec192850325653cee1198f3b045d4f1606093c4a92709e4a3a8176a91b0944332865721d94c063779300a81f08940ff5405a2021e048c68efda92a39d253ac87314ea1b9c18e8109231a21cc7cc828d01561dd40ed823283e73b74a34817f03e60944780948a83e705fca49948d1d46373c570940f0c861b9417d81071dfa1e040f982ff026a2e5c13e831d2809525618e92e8a92705fc660428d863e140c77b828d024d524609a8b96a62b1bb498a548f807a09fa573cae3152e1a0c573548d9d464fec570548b985e52261218cc0a82708cc11685a710a107ae1858663282501e603c81eaa90f198c3938f4aa74b13a418493a48bb718d42ed8670a88f0c24a2354818cda3e52a3ec27d28ea49843385455866251524d6c9ad135e008a9a3d475268e09e2a3cd1912275409e4399026a8eb09e42c0827ca35f09448d7546982fe519ea0c8d2aa8cb21cc77b54638d3a0a72411c8230fb5516627083f4a87f1ab499944678d0e10d407e8466a84b16ac359542184a2357aa0cc23d19814fee9fd910097370c841918b9aa7f3041c3c453f58f020c8c8c69304a7e7058413f532ba2ea39d298fc50b233d472e2cd947ca34b469419e50c38d0e10d4764c4fd1d9120c69468e108fff13fc3ff4787907a20c20bfc78702fe38427d8c2db04ea0832421d43f041905fe0bf8843060e3ec41a18161287e05841838eb104f13ec60b0830705a609e267ac379244200fc1054b01860e05b4a2c4acf8a92153c3134843985e05fca3d81e1060e0ca41a187350dd22c043e680470be208340a4816f1086064c5674b0182fe51ec0f0830706520d0c8618139026a1cac39a86e919ea3ec412a91cb0b4e2144009801916024fac988820d014209d488651cb972e4a7c0558ea11d4a446e7ce86831b9d430e183816d26564f7a7d8cb9728c23a9267ac1e1060e0b9c02385f1041a05bc4218cf51ba9210e8e28867108534be39583429a270c1c33586010e0133d62d0947497e3022c08a48d585fa1e7a0bfc78711aa05fc1948e10966307140e481af223529d6309937a82ff2354169830726b61e1c46a817f065a2fc43c388d502fe0cb49fc419d8d0644fa0cdc2fd232905fe3c3817f19ea2354169830704f2058498f417f91aa0b4c183935b11aa0c9c0bf832b185e06740cd85a1067e430a0bfd35711aa0cac689817f28f234ba0bfcea311aa0cac1938c2f1b9e0c4c19f813902fe51e45988a7528423e6276ec7871c212f8e1838ffe91ab1e1c46a8e10949742440de905c91ab2f8ca408ea3026a23540f0830702c208342f8804703120d0ca1291a102722294a31873b0dd6) (ReplayFast.packedGroup 6 0x19cc42f817f248a530489f911722f653f41348d5087bf073c5cd818b0e1a089c06e82cb061e1cfc1018f011b9e0b440bf81d9033a0f7c04d842f03e6436c0d0913704ce53f46a843df87be4a5a0cec553131227ec35994fd03390f7e11585ed066a078467f818b0bda043409683df07da446c2e6c44101c50fb629f85cd0d6652848b591370516439a1efc43107da0f7c2e684c10882446a101cb9b044e1c3406e8203061e1cfc2498431294250da101c30f05960814a1e82028bdb0cd42a585510c4e526a101c73f1b9e05fc0ec85cf0862528489b8d87054a384206ec22717360784101820b02c605248d886d9066a0434386874101ba17b437486050bf60b9c5a7817f1cc20784105816302920cd408693c71b9e10bc0f989c70b124d0a2f6c2271736078410191b1066a52fc0bf822717361c3436c874103c2080c1058163029203742f68165066a04349e389c70b12471442f87c88b1305940a4911b2a21080e0868b9b066a089c0f082030dd20b9c36c870d02fe1d0442994190bf618042c488a5169e043419a86e905ce4a5c21781f3296a00fc0d090db229a1c0c8b4844b09c635d2452c335030e471467a86268eff4914a6042038e1a1b6439e8b9b066a089c0f089f50efe229480794bf201e05fc2f6810d066a1cf44fa81e10406470c04d85fd278e271c88d8559238a33d62cd81d0914b05fc1138b9b0e1a1b6439e833513ea1dfc2f68165114a47f48e0885f025e14246e794c1219d2296113816302fe2e6c38686d90e7a043419a89f50efe17b40f094e1278e47144e391b70f932e6c19a8227238a0594386873d1b9e1eee0eb859b0ba211fc1db94c122d6036484b477f866a061c8e291bf01ba058c04d90f5201d037619a8187238a2b3c0f087af017a02ec3e4802301ba1dfa36ccb9b066a043411381e10f761ba417391b30db246c410585fb02c61f244528b4fa3fa52f411648a582fe043419a81e10dd20b9c73086010bf618148d980bb278e0f2421781f3138e03842ac818b0b8e47141d985a328be04148b5911f21ce45848ac8cf5103a0e448a647c9866a07840c387af04ae1f248e246d982fe0cd40f088a50db247f4116818b169e17ec3134b4f83c20cd408686e905ce2d3c36d8707094a04ba36cc8a5021a0cd40f086e905ce05fca8c91c523820974006929710a6443436c81d6aa3302ec0bf810d066a078437482e71cc246cc0c594e1201e18142fd8601085e07cc94b8559079252d40d0803f0c7e5464a2fc6fb28bd54660829169229a436c2258d7584de35d2452c10d066a1ba48d981e105ce061c3d78257238a4a6c3e4cacf278d1eee1138b9b0e1a05fc3dd85ed0f92089c5cd81e123620cd445294bfa97e47f2452c73f044e2e6c0f0820b236205fc4529511885e07cca1bd0b501a6422a452c1e1021a0cd40a48163278e271c39f8165223617f48e294370ab11f261138b9b0e1a1eec3e445ed914a253c4c489ff12e60bd418d91b9054a17b2a70c0bd01760cd408681e102ca058c0508023138e446a3e4c9f513f21cfc5cd822702fe1f24101842f03e650ae86480cf2115080e19a810d252e10bc0f9800d02c64034101900e8f931cfc5cd8335044e07840bf91c30f9247f411691c127d6062c80781cd025e142435d942a8f932e6c11381e10136470c19a810d278e271c88d87c8a8bf04b426047c997360cd411391c5017a1cfc0bf94370e7e12048fc86bb2856173c21894a12116436c88f916b22b21f2487354378b8e168ca15c6e1091a19e23bfc335021a4c0417386271f52168c2d290371fea1dfc7b8511b83c2062c11585590bfa4cd24e3c6ed04b60b9a3ddc33503c205fc0c391c50c26271c88d91b1041617940a481650f75271e4e3894f131227fc27f831b0e225444452511b83c21ebc05e80bb066a061c8e2810d25364a5c8e18acf238248fc88d529b82c6073a91fc54b0aa2189a88dc02304ae517a730c553004209726dcc01b001a02825a7c853201e1c040b1923f003602823ddc6971b611c365cd822702fe0ca409a94e10e1a2a0c5188ae3280a0c94a308a9715ce05f412682a925363bda386d4e106021e14194817f2a321cec6c381e105ea1eec38687bd0f0239849a98db88f7b4634439942a8e1b0bd45a78b9916e60c7c12682a90d061e7c3c088730f7a1c34148861302fa47123ddc605221a46c4807864300fe054488d82f5169e2e6418f824d05521a0c13887b50f7621cc3ae9436a9c30ca4180950929c23a8aa8cd405172d545e2f88151201d543e18f84ff0e1e1a0c75054b58c7248fca5a800d252d5066807870123ca059431c941897372e6c752532b85d6540a5cdcd2b2a1e545c5cd93050f2a21f49955517aa1e2e5aa8ac661221946eea6a91bb1f09544617e9510aa27058c0ec47878f0e17daa88c87710fe49363c8924caa1f04d4a86d3d11c210416271810488230ef420d8410aa1751ac75255098e6a0d0a139c0eb04e5541e0b1809b041d51aea358d2aaa0b095c14e550386365406159833ca9ff1f4c4399340a6a71a0c9a954fd854a0ab46c454fb85663742a7ccea51d6e3a52a7bc7131b6108de8c688731f324dec0558236a9eb52e435c54f1871a10c2a5cc4e729e1519e1528dce844f089c64242378c2608da9a9c31f0552093408485031dee3e7494e88790156076c3df93530459))))) (q (q (q (ReplayFast.packedGroup 6 0x39526e8c31d2745321627b831927452fd613e863517df51d49fb48318ff214623e4c4f108c91efe5fb82fb17591eee2a985490d6d1ed65fa8bef22762fda3c9d4d52606458a3adc4e329d50c0e17e878323222044783807f0f7509ce326827285231efc14840dd81ba425c41841f3849a214a070c193053d03760bf81f3212e543419b80dd190a1f245cb830301c21c8438f84ef0c26374473a879301661d6c5a784111cbd0386375950d066e042c642830d03c20b9c73080170c7a362c070922f26be1c6c3da430383e61bac19980dd02160c0c642830d2a1a0784173825903a2188c3d78f3d0f92445c0b29390a22f4e2c949820a86070c0c1a150ef865a0d0a867c6250d6d42ee2c086729e5b00b4796479980d21e649355097827203723dad2c1023a1ed23e4c13101bb03740d287c9106135d600594e88f9335d43e481f29dfb002c00480c09c270ac415a8e129d4f09741734e878c02197c3804e77a78e3c4a6e9c5072705374677e8dce9b43059c0e74d8b8c7a0972149c31d052535d6a4480dc8683199c13e41f39d4a05fc6c381f3068220c26b6c4e5061a025c08f4b9b85ea4d4a1a0c34102722b821a0cb9b0682089c72f82f50f3e1e048c68d6d03c20ca43de94909adb34ac1918d6c868307cc09c83409adb4c14a484d5186464c125cdc1f3291527fe19794de93eb30bc0a98cc08e1b065414f46f3860a0c9ca844497860a04120f9cea5034a1c344fa817f092e2e6c4ff81f31b0e3a846e782eb2a061f4c43986f283e70784113831b03a21ebc05586131cbe39d40f992588de7543c73a44978e1a27d406e8b9b061a0c6c089817f1b0e3a8c75082eb2a06192c3e987d510e646443ee86f3092e134c2f8871125d646c4a354b9ba5ca1c324facea501ba27d44ff870d1e96195432f936d067632142fd93911507171c0c581d693eb27d4386817f15061c344fa817f1b0e373c17594d30fa61f54439919129f205fc6c38ea31f0a11d47424b4f861a3ffa4fac9ff0e1a0374197818706763214a3089f49507519c6c349ffa7a21c324fac131172d229617886f68c7716a431d485383ba0bcc163470d9c2204e406e45cb9d4652a46604227861e214a06ec0dd0e1a20c206ec70d027e172c5cd822701ba1c346a8817f169e384454186eb03c20cdc08689f51ada0fb44ff8743061e0b9c4528d7515c2373c8f8921d29a5229608681e10dd60cdc18782e71e7a4b249af91c50c7a02ec452825d001a0284a2091b09aeb0c3c88691c30c724b026b6c7271d4535462e5870d0de235443a147d7849a0c54a6987d705213546a6d8ae1237612347424d4182c61b622e5c70d0b9604fa541c2eb05de2a0a67ad44925d12b9e18786550e05005e00e801727891ed60b2820a8b97089c06e8b9b0b961bac19b810d13fe02a43118ebf0f6a27e457347b582fe089c06e8b9b0b961bac19b810d13fe1ed41878ea28f6b043419b81e10dd61ed2573c187250605940e749ffa3660c3c4fe49f593fe39843bfc30f05cd172ea6d8ae1044e03745cd8ae72376142c08686eb0b9635043bf89f519e935061788ea1235221bca0f8e5e99eb089c06e870d17362b9c178817f01523afc2e5810d19ea0b2ca1e83ed1b9e466475045cb8152188c75f8f3d0d2a172c9c84cf5866e078437582e7238618f496045cb82ca172c0ec4b9ba7a22b9a5ccc20b0bca2d0e2be860695cf1c34708427385ea09cca6a40bf803a005c05f4ae58d0e1b2203dc07b07912b8e9938100958b006c00a80c2952f1a74392470d81ba089c3868a318e561f2619689888f6b2b9c173470d844e03743868135185e0c040bf864117361f245418ae315ca2a5c518864b049a0aa418e87b5231a2b12452d1c322351ed617b87b510ca09c4a8b92688f932e6c180817f114a362c5a18d410f92533a452cb9b065a0c0432088a517323a9c1548dd29733533c8c68b990552373a452cea303c21bac67a864b235221bc3ae881100fe020c4524cf5a99e46345cccb991ba20c7473b4b9b865a26245a7d4f703a12b9e73081e1288a02a475f86230c7a156412e91c302ca006c00680a104151c3606e832d044e1c34395898986020d0a452c2f7237a08443dc85f110d649a21f1c4e109820f8c22d47c9a31a35b23ddc5f1041d1c36570870d29b51dfe9ec89d88e1b037411381351d460c0432091bb1a562e5c7508e85235221948c6924b08ee3a5236cc09b04151906196863f8e5e0d0a06ec0dd1d4917b631f843f04b917361878605299644322c4c3290602537206ec0dd185d1106341946481bb1c3406e813e87db0fb46a894fd1a810fb61f694fd29f50fb670982a91b41081612c829a8407061c197946083a3061c19791c4833b110432040dd844e037418782cb17361c3410181d1040a1cfc19a81e1033a47f43d7822d1b9e062c8e086b30efe22920cec1650bda1cfc19a8f011b9e06748e28acf2382217c3dd419d9e02373c0b185ed0e7e05fc0c5819d0b1217349e343df8db250da0e8c22717361c3406e830f04060fb41ef820f066a1f248e290ef03a11f260bf8b9b044e1c3406e830f04060fb41658f011b9e0f7c107873f031607643e488a515ce530434184771d4e36248dd8e86914b425c06990ba8f9315c42e8847f0d691b6606b80d9207d0fb62f6873f066a07840bf91fd0f5e46fc56791c11b9e) (ReplayFast.packedGroup 6 0x3e9641a82a1101d3e4ea8f87e0870b00247a9838506ed3dbe7cb8f8f1f260e9c7cf4845809621127aec6ef0dd60d8a407c39f101d0606025834f0dde1bb437581492ab215642ad85811eba3e946718f6f20661b140c04fa58dda1bac7d24f5d8dda1bac7ae8fa599c640627aec6ed0dd60e7c7eb8ce388da1aea4c0c399073e3f0a4b7c6bb1fad173e2ae85ba8b8f0b7c16c8299096612e40eb95610b9e171c2cd859f08de25bcab2903692df0b6416f829912de260417182d9045e1bac7c98feb0512338a4c0c2e305b208bc7d28f5d051626027d2c6eb05123e947b58ce3843a339c671868119d53e96144898188c637324b7c2e305b208bc16f82991f1a3d7c7d68fb5051e118caaf48279fea20767ed83931de5173e0a482df05b20a640eb85772ac21bbc37684b3097255642ac834f08de207436e86df0b9e3e944c08ff11fea25bc1c98f611f563f54231882692df3b3c762828908c625ba40ec4b309720d3c23782df05b20a6440e8fa51302559c7f8ceef1fe20e4c7eb55678dd625dc144828f1ebd26067658f9307263e3a40ec34f05be0b6414c81a5071a2074ab28fa9096612e41a7846f0dd640dc1448977930225bc3408976aacb1ba4ab1c6eb0a5e1cea40ecf8d1ebe3eb440e8fbc9f4b12cc25c834f08de0b7c16c82990dd625944cc89a10d223ef47d282871edd558637686eb0b3a1b5c359555f843a338aaaecfbf0d8640daaadc6d52039556637786ed02920d342c18558aaaf085c31755559fc63f2c1c98edeaaa715842af8fd4aa7b0c14a9e55518ac20e44956554f871e0f442b3837f000249c23f2c26b0fc9170627085c108b554ee18d84c92a75514e3759452aa9b13dc2649198aa970c048dc5305865e4c12aa4c0b3084246da9b4c30b09ba4da2aa3c2ad29a51e660fc81bb0f31415e01681cb0b16415a879c307232e507431441a9a1e606cc0d4905ca5130694034415f8b324a2201cc03902bd551627083fca86750cc9b149f593ea361aaa1c431226d490e27b851724863bdaaa0c429084e3882761c4f51d8554fe0d0916904d244daa9ec7370e054bee183816125f5144626b851123b21f6aa9dc2f11daa3b1c40b882123221d7ca9cced10d820cf242ec85d1da153d633194fa8eb71c9c3ad8ebf0bf253d224bc735092d1c7e19b871eaa6f14649289502a66b17e499a55358bfe19a43835533864a4d02a98c2eb2a01526e2788514a7570bd408b446789fa119a5f8c4d517e14a8e19a93aa8953070c2544e87861e3a1a091c31d024547d636692a2a2eb07a48fa425b864645d20cec25b03390b8617080470be20b3c1084cffa93633fa94ec31f25394be615392f8a213171c88445378a8e14da8d2c2ef2349271e08789c6aa5f0c741928ceaa69f13d49a78514aa5b0c6c18b831519d554ae54e93bb15e554a617d86f4aa4f0be408c552589ea13dc583552384a209f4164829caa4332349dd8c66a34b469408c4b9589ea13dc2788b94aa3f116413e51178162445aa8ec783102201fc183821105b63c82a8dcf2110220b6c8c45273863249ca679ccdb19fa50c467954038162500aa8cc0cf019a034481d503981b2035c81c55178026002404f535da6ba145aa88c5ad0ab1543e63394311905543606b80d101b240e2a84c4f70f021e0c8c68817223704a4068851687e70fcc88d506b898e13146055069a0d20e4483554fd83920714896d129072644b2981d30306e536de86e8db6a9f70c2c3834ec39d86145a9a7d34f102953e627a9362a9ef006c00680a2a9d7095421c54bd829252f29c7c307041a4e3c10854e989d61c1aa70c31b10b1537e26484c71825537616d82512661536e18493e488af095422b51af821a46ba79ac2f91e69533e103827ea907520c0e281c91f6553063b08f98a97f0bbc08c54bd829a0832a5ac4c7098a37c2a54c5f1008d528692491cd1f914e8621f93a08ef71dec0804a55a94229641208a54a943091411e8a6aa92307e40d0548b83f207dc8574f0788523c1aa44d10f06e215fc13f547d95f24374582546f8ae615dc13d546b899213147044e0f8d061a447075467955a022c6fc4ab98996131c2628ab8a6070104981545f8d062a52a24d163153d3ec61838fb0a0c70c2c9de87069d8f13d4763505fa86e51f2598cb3120c606c40e3905ea0c72cc483181ad20dd510627383f4a86f094c16f825528dd50360a4940ca83f13dc3b08124a833059c02153f784a20ccc14c53a184a6038a56ac4f72742049255fc4c90996131c55f465d99da1e7c53544578cba10e222ac45708a91efe26484cb098a2b523dac7bf0f694f663c18118a5ef15e4338457b8af60dc288dc57b25ed2d2e5a5911b160a0ab457c46a586661a9410253c589ee47da9d1c2ef05da0bc4532535f81fa4c9a9aec78d024d4c9e27b93a1024d4c169418724a56b1bac12892b4a6070c1c01f92faa3fb46f48fe499582de15cc4ca52eb8afa09fa962c05b290949a626484c716ed496626484c71bed48768d9935d05cd0e962db83a4a3fb2c3c11e8b26a3e3151c29d867095f74b1413f4af795f609041238af695f72c9c11f8afaa34f24b417891a6a37b09141208b08a36f13dc18c91998a2e1e34094511b856e0aac5a9511786424f525a5cafb16be0abc5a54dd189ee374284bcb0d055a2c7a783c42717f1398626484c7098a)) (q (ReplayFast.packedGroup 6 0x3daa028d5590b0a16ec025910f079600047b681ed105e20b441d862b263a0dec02884b3069e052425586ef097a0b942c1863b074e00c49698f6886bf3dbc7d085df0f0e173a147c00106be3f541478f8f2146017c434828521fe11742368fd11fae161c2dd86330d250a3e2c6804b0b7620b431587e9050a009c7b0828f1fad0d7e1a7837b00021bbc25e82e509660b6425582df02921604317863b2ad60a6c7d58f8f05122f9c36d8fda854706141bd838d0dd615741518fc70437554c7e7821b1fb50a8e3f0845927cd08860c283b1071a000476f8ed3232a1f8411085b50abe16cc7758667186908860a481851da6160c3178ecb09660d3c25586ef097a0b9431d8eef07623b7c1c687e1088a55642c28001232a097c22c8eeb0d7e18cc329884f105e06c42dd418586be0e7c0a481850c5e3b2c37686ef069e15642d284b3095612f4172863b1dde000416c82df1d8a0a8c1478ee71d960b8c16c822f03620e120c2c35f073e0e342c0857d0a7615841a282d905be495c98c804500be3b147658ee31dd63af42c692cb1dce177c11081851dde0a640134185828618cc14785390f5206121afc3b106be3b7a1d8c1490aee53b21c2c21d17790d7e1c68fb300021bb416c86e90dd60b7c7b380031f360a640d9828717d6009c80c8597070a0d7c35e86c10d0240545f0858108ee19c21afc1b30dd200045f48be70f42123412f8bdf2642194480a40278dda1bac2d48ce28007428c9e988688003171c001838d2406000c00085c7039a3b5c7f183a1073e3f7c1d88fc280070d7c00085c7004e07347f18fad1052069429a800320423ae4299883505423bfe7828f629d731bb437486bd0d8a42ec7f6400386be000401385c701a63c3401e80cf1e5e20a40e68fe30ac200b40d2817b25524a8412f811307963d3c93887e30fce1dc43b580ef0006203a29ac35f0002009c2e380d31e1a00f40678f2f105207347f185611f5a00b40d2858102ca3fb495086c5079614d4299435f90520d7c01385c7039a069416f84b902920d3c02f862f0b0205940b58eff01a6033c7888eb91e6d3bfe1a780d3019e3c6c7848eff1f5d3c6e16f84b91e323ae479f4f098d8a14cc417883523c60a847bc8f431e0b01244074eff9e4e440c9ee8fb4905320a401380010b8e05247e1805f0c5e05ac1a782df0972034c0678f091e563ae603992cc90530d7c00085c70292160c31783b11fbd1fbe80a8fcb20323d4c3f2c6330fc918be37786ed069e54421afc0d9004f00042e381cd034a1bbc37681491dbe3b3c76b834f0b5a017caac85590ab615f42c081691dd61b14299882f23c63b8c76984bd09561ba48668edb07ea0f446b38e650ca20d7a000ceff0b8e07340138edf0b163b3c0d286eb0fde3b4c0008edb0c5e1fb441a884b22163b8c775821b1de518be0138ec51dfe171c0e680271dbe162c02b881307023bbc22e95710daa3bca000c5c7039a009c76f85611dfe162c0d28fe11f0620bc4168eb923c649bc7828ee70c5e553c000857d1dc518be2d386ef0dd6100c317822b1d7900062c586ef0dd2494caa780011dc620a47e44f058b8e07340138edf0ac206947f0882d24de20bc8f1858b1f063ae477f86ef0dd210047f2954f00023b8c7998fc89053081c41447ef9dfe171c0e680271dbe3b3c0d295590b563bbc3618533105a49bc4098ec487630b4416f83b10fdd3bfe2e381cd004e3b7c1bd82d105be0e341c8927b1da63b6c3f7ceff0fc1009e1bd85c7039a0b4416f80270fde0e341cb95550fc23fe477fc45904fa40023f7c5c7039a009c0268eff0fde1dac94480291ea53bfe01385c7039a3bfcaac85ab2032204c7b34eff8b8e0734013804d1f9600b494487631dfe49bc7b388132ab6406277fd565203925be37786eb222920a61e5860e804f171c0d2858b073225bcaac85ab1e0a009c88585330d8655a481940278b8e25bcaac85ab034a0e64416926f106a0a8406c804d00d2009c4148f1b10263bfa414cf65102620a48024f6590523d92782c5c712de55642d586ef0dda160c1a692850732162c02681a51f6a3ef4aaf8533105a49bc1bf84011f5e20a40698f0492df0e640d2896f1f4a3eac7db92ad02ce05847938ff12aa13c9e016882f23c63f241e580d3019e3c149508f269f4b3e941cc804d20ad4ab62c086ed0dd242ec33c86bd088a55448e691c89f4b0e642c5804d034a4ab47d293eca55b1fbc3b5806900523d327d2c96f1faa171c1cc8f6108ba1bb437588131fae1b44ab7496f8732162c2e381a50dda1bac7d28fab221620b493793ed08ba034c78480cf1e56016c03980c31ec2061c0c5881312dd3e960d28399009a3e9495655718dda1bacab752ad8abe162c956910b1fe31af47f8556f8b561ac2ab6c5a908da1ac28e4c561073e4c1a799c3cb0afa081c307405180a20e1c799500180823d12799d0011fbe4cbc799404180820b8c16891c8a7cf15742af902320060e9c7f652cb8dde0b8c16c86eb0b4a4cbc116862ea39320a49f382109b33160c0698f11259603647fc4d3d9a7a36646a482a91bd1057e8e4815ea9db1bbc376834f29d955ae37784bd05ca12cc2558fd71f860d3c31d55698b061bb437484590ce21b6c81b52d18d864b4498555678b3e075aaafc6e90d7a1afc7db845923e13fc6ab28fbe9fd71ba437586bd033d) (q (ReplayFast.packedGroup 6 0x181c06a82e305b208bc02940d587a23922029cf9f043a3452019c05705461bbc37480331f9615dc06a80571f8e014c7e8840100a63f442c88041030a211c3f6837f009a3b4a029c05300023df47c78031035a3eaa0c2c0331f9615dc0a481850b0a166c2d08fd11f1e177c98441858dde1bb40afc9cd0ab1014e0198fcb00ae3f1c0208f2b0806014c0af87ea80a7014c37786eb06fe49742c286271fa1057e37786eb104a1034a008fd0806700c40e38faa806300c40008057008200ca06ac6071f9d00ce601837b077100c601880570082000437786ed029215dc06a80331fae167447a855881ab3f1c37786ed11d615642cd8fd108022fea019c57700021bbc37681490066000402080310aee1bac35e8c39262e1a0c340815f1f1d00ce47a8185186900c602b82a3000200c410d80330aee00c42b380d5006e015c0208001051e0e1422283650fce1dac41f8eda870b1bb437486dd0ce10a3e25584b908b6400c2258c24806700c406a803700ae0a8c0208001095612e4019858108b60a3c2c58385099a400a1c2d2bb239a0e2a147cff9202a0f442258c0a806700c402b82a3000200cc10d8ff8806700c402b82a3000200cc10dc3d1181d00ce2c580d500ae010437686e924be111422580328063015c15186ef0dd200c45a18ffc8067400c33886db201900c606a8057054600c4019838504360e041479010843700041e98c0b0896086c80a43858b163e0c06a80310066162c0208385099b112c92f40338dda1ba42c086710d7a1b6c36e901d006640b40008f731e3900c606a80570546010400084ab0972116c2668535006214e45fc8489182114e600080410a6a00c42af84190a71157e2af8c05090a30022afc489090630c229ccc1f09122fea29ac47308e22fe4600841917f500c602080010dd600c429a853917fe120c6148419183114e637586811812120c6198419184514d660a8681181900c62c086ef0dd2181c375901121a200c2266c4450b16497a1c5c58b24910e1600090231ee63c62147c001051e3dcc06c8ee287031bbc3748b42851f15dc37786e90c0e3c5210dcfb7000223b437786ed05b20b7c0a485770ab216842ce829b1f4640cc1448bda81ab035402b8f5107020a8c0208001095612e4222845b051e3d4c10d8f48870300041e883d31eaa3dcc77d428f8dba1bac5fc8c11182a11cc60690d10d023d6210dc58b04363e0c77d421b8ac201040008f731eaa0f44902884a81ab015c1518f5104361bb437480d50ce21b6c7ad40d580ae3d4400082d105be09f40bc803d1d82035477d421b80020b4425586e905be12e42be858128ea3d547ab845b07a2302c609865117a1067e0e48ee280af015c0cf8385008214d41478ef31f7e157c2c5910b105e20b441a91e324de086a147c535051e432a10dcfdb05421b8c7828eb3099901a637486eb0e75015e1c2828f2032556c1c2828f20323f2c37682d90dd60b7c10d853b0d621acc22e8f6705323b7c02b8041005a520c034876324de0e042c8896f2025086e1c2828f2032067c7d98fcb0c86000437786ed05a212ac16f84b9029209f422d8f5302f209ac225801117a6156476f85ab03663e6a0cfc19f051e14e480a419f8dd6067c2b0855d0435067e1c280410dc6067c417882d106a478c93782a107163edc75a8fd5038e3bac266c58b005a4c1c78293ed1fba49c421a84f9077a1334404438b870a01042c685871e9a3b4c026838a8b0f160402086ed0dd2161c338844506ca472401b8ec08b0f1b6c3689036833f162c02086ed0dd2161c2c0858d0b7e1af40cf8671088a3f6c7ad803706ca1f9c3b58ef3009a203a2c6c5810b160e1402086ed0dd216347de8fab1e921b4401b8671088a0d943ef926f0b2a55c47af845d00ae0e022cacf8d036e3b3a2c6c1cb036a3b2c2c086ed0dd23bbc368867108ee55c22c3c0411f6e071c2df86bd033e40d22c1c493033d14ae7cd867d05b20b7c7d9829b03660a245f24385851e0e1429a80010b0614ac8658c348b071af41c285350b2a01047ed85610b7220b493788131ee114d6147819f00820004a41849318050e1633e828f008240740cf85350d7a0e1229cd01d0a6b1b6c0cf452b8cfa3facaae43a785be09f20cfc6e90dd6067a1c2c7ef1f650a3e1db828e86bf06cc985428f800215dc93f804105c60b6490d822f180608fc68042219c56187472041858b8a1562020c38d030a0884887804106be0a3c40e435f86be0e5c1c98fc686bf3b6c1c78ed280830e34110910f0082061476b8fc3073a3f7c1a0cff5051f14ac1474221830a01041c682210fc20a8c2968827051f1ba4375828e8547000425e84ab07ee3dcc1fa428f8dbe1cea110c185071a00042ec8185000212ac25c8221232a49d2110c2d105be0d020c2c18500820e3400082d105be55547c99194830b01041c6800100a246543f0805105a20b7ca8f405193023b5c1c88ed2808308840c283b100823f2c1d88d98808306141c683a1054601040e4805080830a3caac80410d86557a020c4b3069e052425586ef097a0b942c1863b00023db40209004851f1af437686eb051e55b47eb428f8d863eaa028c34f06f6000437784bd05ca12cc2558149051e3db42c191952ab2443c3f081ed0c5e18ec12f85850b4a0f2c222835f00a240c422c902f0c66194c426862b25a6) (ReplayFast.packedGroup 6 0xd3428f9077211641f41c885208a3f0e342a48541069e149c1c7839b2102147c83f4527871a15242a0834f069a41ec83a83950a3e41e21bdc4ab051e0e342a48541069e0d34293837b102e14641ce83970742451428f914286f70a3c1a6878323220dec4088f1700fe17c41fc806711d9149e147806711e10dee147838d0a9215041a7834d06f613348a69141073214869cb851f8dbe175a255d4f1051d0e9e24689b686cb05140a382c6851f0a3c1b283a6888f111c3d6436586ca106e296852f0a3a1494804900d233d0e060598f98851f0d944ce84d7083612ac1c0828f069a205c3c1919106c620443ed8f1700fe190c2f894ad13b912ae14784ab102e13363c1919110220f5c78b44ab86ca267426b841a87030d9428c828f133a205c1b1851e851f0a3c249899c851f0d9414783a7070220443c183b1902e14621c0c07f07020d9414783a7133a1bc42a083510aa60d3425584cd0a42269492d867107622702290c365051e0e9c1c0807f095613341a6899d05fa135c2798517102e464478b913b0a41133626b834d136e273c1fc84f30be2145c8ec8f16895728241b2828f074e146404784d7102e46443ee91911e2e17c448b951d12ad0e061c08365051e0e9c4ce84d710221e0c40b841b8a2e13c4279847f13890fae3248510870301fc1b2828f074e0e041f5808b08350fae1b284d70de2153c2a085f11e2e181c39d886f07d61bac3fc851709de13dc279919f021a233220dc365051e0e9c20d84ab09c2282428c82fd102e464489d89dc897b13cc28844ab86ca0a3c1d3841b133a044c378848b09d9106e1a8834d07fa26dc20d847d906221ba20dc2fd069a0d4c3ed913b0c86116c4d44381869a0d9414783a70a3241ec40b878301a62042147c3810a62149c1474381869a45347e38fc507010ec6324914886ff14bc8a64365933a0d9424782fd06fe124c20d841705ca27eca3c83b088370dec1bf83b10916123c4ec43b186fe11fc37885410aa6111433883b1091e27ea1d8c85b102e0d3432491551faa3f4c29784bc86ff135c1d8837b102e11fc1bf43b189ae0ec440b885b099a0dfc23e841a8763105c1a687832322204478b807f0be20fe428f82fd2276124c4db4365933a0d9420b84ab07620b9426b84cd102e464478b834d0f06204403f85218be20fe428fc48b1351133628a837f09e611cc4e043b1882e120c1d889a885cb27644d784e105c912ae1b2899d06c6205c42d84930837123c22284d70de215042a98671083627ec28a84f3139d106e247841705fa0d3489d886f0eba204403f841b05ca49b4255847f097b19248dd841709ae0d3c00c8011069a0dfc4a789e5077216c4363867d0d021a1c13f8a0312e64bcc199922886ff0dfc28a441b80420064008801f135a3b3423f89aa881b0c6c19e43b189b60b921c5c38b13690e9e2a785490a82154c9c8438b883627321c2c17f129d0e062908529233d0dfe27984f113890dee17e878323220f544084369939a10644da4367884223321b2c3d307a2508a1b1c7832322066c22587da86831bac282919e85cb0d441a693c107ee0a8e2f8807f28450a3e1a68fd91fb6147c8cf421b88960d9a0dac5690f3106c62f285e90465067e29d85450c150616024802b27c506062258f7904d647b20afc66d1e49015e02b8b0281ab1b141d640578b6e2e72029c1b922610106282843080673a8461785b71c7500c626e953c800738a47188dab28622d92000c0330926000c01980310002465425e82e505a212cc25586e900820da482f40418006463c019c2d100061f8422c8001074e4652018c00308fe11dc3f04003806203640014031806201040018417054600cc1c08ee28067000c76983d1082e0a8c0009483181d000e018800300663b7c020c3b11dad00ce0018033006201047f18031068101061d880031eba3f2c01680330082057c7d990131f36164c10e88568007035400180311dae1bbc37583631dcd000e019800300623eb40e58ff5008200042c18c028007035401980530aba0eac02b83ab0b62010400082d905be3ed40e5818500060a647b58fa117b20a2c0c041858b5a16a47d088452061057e2d6805f219903562d8948300021bac61c8001008200cc06a83ab05c60b645fd86130c3a480c1178bbe81ab00c40208fc301aa440c41a82a11dfe3b5a06ac031038e3eb2029c03100a63f9c0008f731e1a034c76b405380020ec402990111ee63c440698ede80af480c96540538292014c02b862f0afa067a02bc1b10309014e02080010756300a019c0311fbe0ec47fc8faf038e014c80180331f8e0104299882f23c63de47a8405380623f7c1d88ff9069e3f1c37784bd0dda0b9425984ab02921604317863b0ab216148028f970ac23ebc0da92d11db500ce3628fae806300cc02b80311f5e071476d40338dde1bac029940100a600cc06a83d100ae0a8c1c0815f2021035602b82a306f6010406a415f82be1bbc17182d90dd6189c06385a70459057e01880011efa057c0c2c1c91d95057e0d8803080a7014c02b803300620a8c37786ed02920e0480f83d102be404c2bb89b50ab216847d081af1dcd057e019805300ae0a8c1c0901f07a20dec02085b101ab0ee4710405380ae0a8c019837b00a6100402083b91c55014e20086ef0dda05242bb815f0aee100437786e90b42)))) (q (q (ReplayFast.packedGroup 6 0x13cc4ea428fa0f60e448404041851e27e42938040851f010420b8acf059e136c14794a906810b3e1c5804187620fbc1e98acf0022007c02084cd059e027c24142cf89ba1fbc16791e480830fbc1e989f90082245c28f801106a20d3400f856909ce1002020c9f9159e0d9c1d883ef07a61bac2a083510aa60d349b684d909d20fd42da871b00820edc24586711412148e291853922e21b0489c45398d7e1b1489f4523a27a45ec361916e89b34db4216842f22c90ec61f783b107a62b3c38c87130e2e136429189f90ea60d9c3a184e309ce27e41b38519102e20843c1875f0a7215a4444891b12160bbc8bf954701d6240499985b88ad3146440b878311563c8c4da4539912e2414791898289b31bac00c8011003e467c08584d9014e4f3226cc10b00220d441a6801f0803027c1fe43ef87a62b3c37585f108020fbc38b8047233d0fbe56783d30802153c2a086090c161bac1a784d90b6a0c44283871b023e0fbc8ac90e722d6118c4f544d987a6153c2a086090be22b3c26c89f9008e1fba26ccacf07a610042ca83b124650e461c890908803153c2a0863b0c150ec6567813907a60ec42008485865a1b8a200d4b3090627e41b385e90a7214640de88170f064644200815b0c9254a444444838dd61414292854f0a8218241a8834d233e0ff42168ee0880f1cac28f4401923e3b9445743b182722b3c1d8873107a627e445589cd2762245a1d8c401159e1bac1d8856909c652a49be43b182720f4c567854f0a9215041a7834d0c1252cc34983b113f213642428483133a0d042e8852d080d1a4e1a8834d2a89100609c83d3159e153c2a084a5096a1c5c28289f9091610043048351069a52cc1fe86928803153c2a08351069a4df4a59840128151a4e2a785410c164df41d843d38fda04e43f683d3159e13345a7842e87a72b3c3f684cd0ea60f4c283871b22d60d3c8ac89eb08c6439a1e9c54f0a922b3c3f686290d260c3408586eb0a820d4c1e98607023a46c23f7c4dd06811fb6567854f0a9222ac20d89f90996056c507830f0c5227342798513102e1fd43f684e7044e165439588db2a92263a3f6c1e11156004400f80a1136a022c8bc83da8fd74f6440b47e992ee1a0c34389f087a3000410643b187620f423f3d14d22b20e448b047a9a72a4e4a3d0c30b26cd15a61a8834d06a611542b4405180a2555228fc51f141d07f617c81fd02311e6609f842f09ce16523c3ca1d02b622ca3b5c4f509ee23823b1c00105c60b44106475393f20d9c38b83d30e851b8e1828d2e8d270d441a684e9013a0fda329c54f0a820d441a694b307ee0fe431dc4e70c11183e9d694d48bd3132c262889e8abb02a436a92c886cf124c287843106ce16542e381310bd20da445584e702b615722f4c99d0b8b0d3c1a685c5272e0e442e7c39920ed171e36f86d71d7d16fe393822686cf12044f585c7003e006406084930a1e10c41b389cd131e1cbc059842121910d9e2e384930a1e10c41a788c506ce2334463872f0b7d171e249850f08621234240834f0b8e173c1b388cd0bd2231a2e7c5cf139917a61be91590dbe17122e7c3191fed171e4e288d113ae02cc2628c848b8b0d3c1a69141074e455a2dfc37d22b116ee928833c87cf141c1a7835307cd16560868594837b22b40ad8a1680a706f402945b9929223f479188908b6b042c274919e8b67000497845978cc61cd47a545958dd64c7a228d4d5269a11422c3c587225a41ba2b3c31b0acd164e188811e8b230bfc792458d84a20ccca314587a0d20e641cf91248b070d341a9866d0ad3138c22d456785d653fca8145618e8203722afc24d05520a4e343829287a71ba408584eb233d0f4644d88af0a9e1504008834d003e029c307888926d617cc437915321721fe41e985188763056c4dc854f0a8200441a6801f014e183c48f808f1e4642a485c878307a20ec22aec42113a514e64ef815b113d14d618d8ec68a6722544598eb7114114a617f90ee8a4f10844e64521902e46447c2451f82b622aa26fc4270a2d133608584df068110b62168a0e8957236c058893a885b26d42f9891688070ca493c4401885a10c426d834087af141c260438589ee0c749ae437b9342265c463840308024aca147c4db2781056e147815b05cb0b941a7835106a6106c297851d0a4a0e3c7f98ff509810b961a6852f0a3a14947ed8fd9233d056e147838d0a9215041a7851f02b60e741c7839b2102502483f415b8a3e0dec255815b09560a3c26b834f069a0b9403f88110f1621c41d3939707ae0e4c84586df13f61f741c243d780fe20443c588711e2e17c43ed864306f612ac17e84d702260d3c0088351069a007c8ac86df13f644ec3ee89d9129e51644ad80a6874f0e7c60d42e585ca46ec1c242e589560a3c1a782e5074e1e2c4388f1707ae42ac1c9903a874f12ac46a82e486c7058418391a105b609e20adc1a5069a146440b878323220d8c266819b10221f6c78b802f00fe15ac2f883f9043626a43f3875302b606841d3894902c207f448343a78c960e9a28fc34d0956147c8a6834f22820a3c1c685490a8241dc1cc9409228d147e147834f069a148428f914307430e8483a451f869e0d34290851f22891486147834d072e41ec1478395072e0d3483c851f851e0e342a4854128110dee255828f06f60e342a48541069e) (ReplayFast.packedGroup 6 0xa8416c82df0c620a720aec01107ce052c7df80011f161bbc17186ed05a20b7c0ae901d0b4215642b985750ae251bc81a881d205a083413481f918b105767df80011f163bcc0df802b0732158c7b881850eca485c1a9815c87cf0b6416f829885430b6416f82a105320a847df80011f163bcc0df86ef0dda12cc16c805b031a017c0cc81931e8204bc7fa880d07ce40741cc8bbf01622bf21f3cfbf00023e2c77981bf05a20b7c2b9857528de40d440e8269179d0a867df80011f163bcc0df86ef0dda12cc25c82a100be3fd47b883e7206e11bc145846317c236b40c8881d073220342ba901c87cf017c7fa8ef300023e2c37686eb0b561acc36b86bd09524072150c2a1206e0f9c013c0271fe90f9e7d48fbf00023e2c77981bf0b320f9c3d3840487cf3ea42cc82a1206e3efc0008f8b1de606fc015921907ce40d42b687970c5610169918f7087cf1ba437586d10bb64b9c1b484451fb6472480e42a19f7e00047c58ef3037e00ac7d48045251e1e8c90b856d206a1e9c1508f71030a0f9c7fa805d019e3d021f3d2e710390dee00086ed05a21ba416f837a874300047c586ed0dd2097c13490350dba53321bdc27929990da637686eb28e10d9e13c92a686a700047c582671eb50d469c08d5b1ac10d3e2109180869b0c6417784cb2a1204621a0c0110422083403991fe85cb004419781e104a21f349ff811105c2530c01192c529ad0b3e196949885770b6c1668278849f43f40d041bd802215f49f5415b80220ed49e640c380221a94960406f853e1c4c36a87408033428481d90b1214e42cc40f90a48023004446d8569063200644fc8ff71399010612d918b2479008617595368033010400c80208083124429785268043123c17289a0803312442a4855308f61ac400c848f002201041a782e50836231c4cc86811f3a265c1bd840522bd0066248848f05ca267a008c0190022121c4fc40118032143c32980c30022123450c401182b61ba4086801909c6467c28480c30ad201bc265850f0ca601042ab8549004200442a9831b1daa198476388150d62273c1a8887304b60cc414e893f05b651a4119415b81860064098848d0379030e2b4806f02b60bbc26580190a1e194c1678815104221cc3af80c3143a14e4a7c9503066219f49998960818715a403780190a1e194c1778583091611dc0618999129627c44e2841d2a6d030e374810d0032138c8cf84ef0ad201bc265850f0ca60b3c40a88730d7a04c438b80c280df00642878653026204342b488b300de22b4a9d88af0dd2138c8cf85091142159c2c1889080df123400cc569026204dc00c8341142a0c6c4fc85e91daa3b1c40a88210cfa21cc3af806f0a660cc4999889105d60cf41588241110a36c4447406f826204dc00c8341142a27e42f48ed5102a21cc127806f13d5093e26c85690082136c9da8241048e242c49a81d111dd01be098813700320d0450a89f90bd215a418d8ec70d123b5440a88731d6e136438b88210ebe103440b878305de04648bf934f0dce10d4a6a80e72786178c037856905de041c9da8241048e0aec3e1874b049e1dd2061c8b313f2030c8ee8ecc86830064098813713f217a42b4834f06a61204284846f0cfa0b3c40a881710e61e0ca7c80c3916627e42b482ef02324edc1a04019826e27e40988569074201042a48541015216541b3874309ce0da400c847f07ce174479485190b8a208444c8965133e1d7c00fc2ef2a8d006609b89f902620d9c02092c90f7616f41d080a90e860ce42a485410032007c3cc80c3069a174ca1e818727dd0d361a7834d0772125238bc68126c5149e23d80410a4d1b8e12890268a4f141429342cf859e145235fc7410ff50d061d087870682248c3a082268d27132c76a9251081919861a6835309c6198422d465393f20e8402080a90b2a0d9c27187428c771b7c39e45b98a0a1c72206c2ef081915a61d0898e8a4f1c8c38e83330f7512ae26391b689070af408c44078e6a089a1d0c13907410f46193933287430f442a48019095604d41d09201064e2624203813d13f21dac24185270ad112ae09a804107a216d449d813d13f222ac46d84ab099613dc1908129231a205409e89f911b613dc29385168b6b0ca48e243a187a2010400c801f07424a7a2b4c517102a463443983d10082006400f80c1253e15a44ea8947247a23822b4c569119a354449845698702096c45f454f89ea137a29cca1d21ba25f228fc72b247513a6264952887a304f44fc813909060f4409e89f9027204d445c8883276223321e8c13907a2105c09e89f909ee145c40b8783122e4e7c45541c18396070482e44db93c6275c75b896c89b313d427889f0899b47dc3ee4483899622aa216c7bd23b5100627b93b487a30f4409c8652859f13d416743d3872645621e8c3d10032004400f80a308020f4c1828785018642d484580cb21910f4e2a785410c160f4a200c011003e028c2a785410c160f44200842d215e034c84244018022007c05183d1027a27e43958519102a205c8c6878307a204f44fc8917276e100404689b4880340ec4558a15019e04cc7cc88da87df13d49da43d3885a45921e8c13d06d227e21d8c3230c3a02d43ff43a1826a03021cac7570ded0e4617183d087170e541d041838306406a1a8c7e912ee286434889ec868326f404588b2859f)) (q (ReplayFast.packedGroup 6 0x2bb21bcc859057a0c7c08c8a9886cf04d42108e7f158e2e042c48e7c80af078416f87cd00060ca48cb82931d62461401e813900ad0a4e19482ff0686000c103827f03c24c542bc80190a1e06f41498749026a4a4a149c20704fe15e437c83e70db61cea0dec23306ce08b202bd2970026504a00cc13d02fd000e16f87cd03c2468419481bd28260064992854526220bfc105857d262a0d9c1a191b30a5e465c0b6871b27fe1014055824b0eae000c395872f059e1c94277817f00ae28cc5c08b9f09960d3caa5881680af0a4c28c8815231a04a418e856c80070bfc0f0820b02da0ca416f9197037a46843e69413068646cc98a93110afa154c1da852f27fe101413a853100060de402b817e86f31d4c1bc43758c0a1cea02bc519102a1d6c3b2873b221a0dd43778b6700ae4e5a3b2c807090212343778b6717222d445d0910717111bbe8c686ef292a376a3adcb810dde39fa001c52f0eb6181439d8481092605fc214842100051d6e1bc954102fd1d5e5a7811f09d6181a00cc32905fe07848d0820b037a05b416f91970f9a504c8d99315262215f42a983b506861c6c9ff840504ea16d42f283e700310ed60b6857d06524bcc2da85e50b360ed22a9c553214616d238dc32927e216d42d594dc8ca710845c0456d953237342b685191b76205c30286531bb10a4e2108e7b183a39c46e082af052506f617f81e1041605b419482df232e09d4988857d262a46cc9ff834300be1d242c185e5037a0f9c20283b527e2166c00cc32905fe0d0c988853116620784105816d0afa4684297817f0e36181c37d811f00320de61dc848b06f100665818f0728c2006460a808b14a51c6e598852f0a6218145a7873b091a124c3bb871b085200649cb80d31cf114c6298842f08621d4e30284930e751d2694f805b0b69017e02e805f04591c6e38d8afc8e3b1c743a481c7038a41623a4c71d21ee072482a471d8372532238dcc09180e162452142df85fe0b7c00082788027004c00480a0824f3c2c09344d589aa022c8d2441389f2107c1be84128e330bbc43b887d0f061e5408c80cd1f311bbe16982db0f791ae60f493348b2713ac2c946a5885214622f4c6a50276373c09c8da30992131c6ec85e91b751a9609c8da302622d4409d8dcf2a92370234bc57323d119e61c0878d069d19ce0df87208cc313c42a446538f064edcaa58c728c631aa435180588c5f13dca0145e9848209146728c730b8b18148ea459589ea13143ab8f848b07078411691b1037a082a2b6c42709fa131c28b881723221e0c40a8873231a160c6ed83250ada4d046398dd726d61cd46ec45838e56376446a8139153115d62f894ae8adb3e646a8915d26f5137628284dd0e4206fc391445189a203ac22845698e061294256872123660dea1a9c54504a2151c29d83528ac70c3c5738e8723ca17ec02c41bf8b4647942f281be8ab31a74778455780ba48522a9c5e50b4a01622a4c4c50a2901b60cd806d10210b4616f86e905a2000413c86788a8313dc9ae45398d6e4ad43584537807e0fcc1bc857f0e0d14ce2f3807707910046008875a8a57004498245278022418a26dc011284d13660088e76897f004490e44b380224b6a254c0112919106e00892c0880b00449e343e78022514a1dac01126890eb600892ce874300449e5439580224f5a1c8c01125050e1e0088cfe86f7004435c436980220ed21b3c01127d50d7e00884be86a7004487642d980221a5a150c0110a6d0a6600893bc850f00449a8427b8022217a110c011252107de0089254837f00443a4405980221562011c011004500ae02480df0ef600aa028c73b01b9012e26484f50729009e013804b0b620004a4181d900b2000416f82d10db609ec0288bd683472fb41228bae805700ac0d141b58ebe061615294d282bb363c63085f31acd012e02580270dbe559202cc6e92ac6009a028c00100a23dd47c3826b1e8d014693b826904de3d22025c02700023e047d981b905a20b7c76f81d9005606d413d901504d215b45e787970c56012c02c920300a101660008f8102ba2ea40fc81f70309012e76f80011f023ecc0dc86ef0dd63e6c025928f070e406480981bf0b463f8caab8058836b08840008f811dbe3ecc0dc8fe3050e01340da8fcb1e5a3d4a110cedf05b20b7c1109203037e0a6a110c00103b23b7c85181bf1f36088480c4287836a0142110c00103b23b7c0be852a837f3e6c0008f8100563ecc0df86ed05b21bac16f85a91ece0a6414386b30d7a1b341d69014836b000437682d10dd20b7c2bf82790db619ca0c2cf11045240420aec00105c60b441058229072103561108d00804f3bcc06a815d030a40740da8027000212a47c541b580023e2c0c2901d01aa057477981b5240612a47fa41b5830a40dc80e8fbf00023e2c7798fa906be1e8c90b87c11eb5061606a81852ac240da0c2c01101aa0a847df80011f163bcc0df802b0dde0b7c25c81850dba40d42b687970c560d7c7d4814b0b42442442841859f7e0e8406a815d00020b4416f837b04f635141458f7082bb3efc35e815d06d240dc360837b2069057635e8fbf00021bb416886e90dd60b7c80e86c52aba40d4359853b06cd03567798185203a0f9c0a5815d1fea18bc0008f8b1f7e00ac0df828501aa40d42bf8fdb073e15e48168f71009206d20c2c15d1fea) (q (ReplayFast.packedGroup 6 0x9145dc414f865a1cbc11a414d8b7614520a4c25703fd023e39484dc801f244c047800f0272282c0a681490602082c03f94bd0be2508c453408f811e053a0a5c6e90efd023e298898b1226052c2da808f0dd648fa04fc33705cd023e194871a801f003c374808f061e027c8d9871b1e05027e04f833f05be04e41bc409f813e0cd40a7409f801e15442a585430aaa053c9c8800f027e235c047833d054e027c155808f067a131c4d842ab89ee052c28b8815231a21cc08d8a10813f023c518809e829f262c1208938813f023c187809f001e04fc19e814d0dd2053c78182e7066e15442a585430aaa4e44155898b1362235c19584aa867b0c3c0a681490c0a0274109432b89de235a018c2f50f3d003e09d800f06f20caa00ec5050e45003e39b800f003a0cac018858b01410cae0a6814905be0da401842df829a0524182820b002d0aae21089c8854f109c4d8426385fa0aac19e425b86061e3a11cc6d104fd087e21a8450843b0bc493286f48433133c324885c83f34764a4d41f389923b420f7c8230679027e086809e83bb03f4861411b9f3252949bd40bfa3224dfa053c4c90a29027e37583392365023e00b80318af2262a00bc031002e0b240a7814904f100c604786e50062005c194832d06560c4c2b680a7013e248447d88b711f2243c17b824d0212140c26486f510ca21cc3ba82190e21027ea06801706520cb404f8945047223da04fc08f05f6029c2b6940d0062005c194809f124a239449b824d02a60a9c8e384e8813f08e4053940d002e0cac45a809f11cd029ea06801706520c9c47f8929047223a204fc08f0212029c00b408f802e0cac0478329117a22dc11c940d1169023e00b8329065a023c49089450472503447b408f802e140c08483270626027c047813d017e046c6a8824d0dce1e3c3ca885310fa246486e890e811f0424281809f002e0c9c09c80bf011e046e11e88fe817f08f447d408f8dce042412686ef002e0c9c189808f10a6125c16f409f802e0ca400e86e7064e0c4c007814911f2250c492892905e6093405f8497027224cc446809f1dca02240758748817f0c9c1948929065a152c2aa81490d6607bc49e408f92f224740f9895c8063005c1948327065a0cac1898031011e247450d895d11ba25e43988942811f023c00b8329064e0cb418986e503f2042405f8963124225fc4a282f703ba0934163878f0c5d02fe0fc808f0992005c1948313017e23e409c888d2a12440205fc1f90236005c194832b0296096c9bd80bf043e087485f425b83f221f43ca8d5083f3046c04784c90dca005c1948327065a0cac189814b029222dc46088df118622f417d84f5049a077412d88650dee098c388887710a607e47c442638c3a232a12dc8730eea1c4410e8fa682370cfc00b40a7849a1b94189885310ee096c4e4408f806215b400b8329064e0cb41958313121e28044698971126e25344fe81dd049a0bdc08486e70eea1e048808139114500c632180310e6a3d2c007801d002e0b2438184e7014e125c1948327065a0cac18982df04c6258c4bf88df128a26ec45889e105e6093408481dd0236023c07587811df21dd2131c263047a2492131c6e705e6098c46488cf118622f4440811b049a07749fc426385e61b9c0848263113a24cc4b589a703ba1e22131c10905e61b9c0a487531252259c44981dd0236023c075878104c6427a3a9c10905e61b9c0a4824d0e62223449794d501d6023c3a4c78129c6427a398c24d02121b9c42986ef8f1e354216fc01706520cb4195892111f622dc47c8909110e4fd4a6a40318c86005c1948327065a0c4c0a581490dde00c416f892111f6246447f88f9121e13d497c81cf11c50b7e3778555002e0cb4193854b0d662814195832d064e0ca4321803105be28444ba84f502921a0c4a982a91f7207be34182f305524a740f790f885bf28044698971126e253417981090a06077494e4017a81a005c09a82de802f238c11e88e5026a005a38dc14d029e0c04a5e94a905cd1bbe4a98a050c96282a2c5c605061e52f22bcc245122515b609e8553931614c6123940d11e513be0588938896b022c1ed43b5876a12d486c839d21a912d61c9839721ad0ed68249047071e412a1bcc00f003a027c11394c686d30c3c10543678e82479216fc243048e08fc48188f90652005a124c3910ee501ae0c3922880bf546481c904301a6426a02bc42119550066046808b14cd000e10b833b03da000c17082df06524ffc0f082ff05ba530c1c3834304fa09e40b0806b06d2017c0a482e523ea09246ea810d05260064398872f02fe30ac5f28687160a307c18e8ff6803347d408584b505ba12ec08682ff0032015c5838beb185a458c343878f187a3c8439a8c3e852712d425d846e80af47d4086805715f21a0c36d8b04849337540238eed202e3fbc7dd83990b16212c3d8824880af184c25a84bb26f621f4237879500ae3c3c1c08bdc80af0e0460c401994a6287c51f943108de2922001c2df06524ffc0f091970f9a000c03f8019052646147d8816f007a0e1c30983e700ae02748868367026a0ed457684f506f10ed626583b509ea216428b82bd0fd50ed626584ef102e0ed4aa58dde89df145c27b834f170d0ed640a8817231a552c5d394951d050de61bc84cb09922baa1bcc517102e1e0c1bc8ead2a96) (ReplayFast.packedGroup 6 0x80c6e6485f9ce24ba45c8483d907a1eca42ec3911d7d0876183821080db087403640e9843a03a2003c21d000d001610e80048f6708743d947cb843a1f2a429c21d261d1d1610e87448e9b08743a64747843a1d1a427ccbf0702329a426c0b1016634423f4c5710fd1212e1208d248a734c5429c482da83a04bc562825c9053108473847ff8ffe2b72409c4271cb5203e21083b0869b0d3406680d7236d20162c48ada8fff1f7454047eda372205a3d8c2511e411d460c387508f4f1d24738475b8fba36022d4c30f011d110e0068442899f05843f9441582c20c0a10ac227042a44321ead13b23b21522151c2a3201d0a3619286e702124634439828d0ee90d2e17890eb2306551a1a4c8771dee0d1e33e83d0868b16a4425421d8eb6281c1a2884d101e214c3ff87a70996041c1a58349043a20cc28a86e5058a0afc40a899313a2053420a882913dd08761a2884d101e214c3ff87a7099613cc40989d1130a0bf426789bf0fda25a4aa382ad062a1f543ec8ffb043a46948c887f90be2190c03f8519082e0f544d194ad24560db41e2856310590d161a387ff0f4e132c1a289cb09e6145440b8783287226ca1a2c3450ffe1e9c88689cb276224521a3c85313190d16407884d0672214c3ff87a709960d1c1a487b10a2a20541a28985082a261c92280ab084247ea1a2c6430ffe1e9c265834b068a1ec428a8817100211341a4810710660afc410875f058a540442789da8f63214c3d384f3130a1e9c27984f10f6226fc23b89c28fdb213440786ad105a26fa3d8c7ff05de1e9c32184cb068a0d2c226880510021e2c40b81190f4e035c28c475b909a203c3ad83390f4e1ffc1a38349248a02ac4e587ed23f51d6e3ad867d091a1e9c4f487b113b51d6e40787ff0f4e132c0838ebf0e4e2834372875b1027204c3d3485b815647ea409c4f11025203e40788d890a7203c09a88d88eb71d6c40b8862909f19b44aa484d909a284a380c30f044e0dc42bd857f0e01126e331849a901f1ffc3d384cb101e0afc27b8515102e1e0c08c82c5019a4f52426c7ff0f4e132c083834b06921b9c27a88328dff138c0fb86fe909747e402e85bc8873138c38186ff059617fc2fc8391049210e420d4845860a1cac381441589f20d2c1a3834923de201c2de8465015619f496c8414907f0bbc07e84fd024d20ee21e93a684e709341548272906b1d0c06e482f86223ba441785928133024c04c8022837f1c4c0df45738ae615c42dd483189ee132418c911a845310dc27284730cda52bca6d822908b520be1f985ba905b141c21b8339259204bc2378473265d20a615682b312f650844af4827862a0532411c339287d20763a18ebe902713cc4e1480f86960d2408484f71065202619c9244900713cc20747ff915204e43ff87a78f4e27da3ffc98d0262236418c8ff7139507e626481f90fb91fbe321910c8fdb10844e547eb8e7e03723d8c34b068e1f248ef86608f4f1ec43d347e9a39617423d8c48f133604dc46c87b113951f5e336910c8f63107c3d847c38e66089a3d8c31901661ec23e0c67d08c91eee19b808e88a3193422847b1868e0d24280920902511ea617893ce8f4f04f44c644cf868a0d2c32484cf100624b23d1c687063a03f4764479985e20c64a9c47978f2e02d40588b808f2f34540598b328f132fdc11f8cfa8f0f1014097477fa9b60c24a4b820104f11dee10080a2836744e484881b322411dce1978187230e08ba1cfc39f229e0e4c8ad439f873e0e648a2458b8b16289224dc2512975049605993a902490ec630e849b07611dae2a78765a3ba00c23adc34906961eaa3abc32f270d01ce115807327f9187619184210c3a21622a7c4c70a9d1b4e8a88810801f0cb418284e7001d18c616991b48657167436985d0801f003c1954369801e0da21bcc00f06f1092600782488ac7003c31841bf801e06fa2a9c00f0ac5023e007808e86a7003c1a942e5801e0b921a0c00f0681030e00780c28023003c008452b801e14aa293c00f0a4d136600784d88967003c25944a9801e12a220dc00f083510160078404872b003c1ca4391801e0e421bdc00f06f50b6600782d88533003c14c4287801e0a1a13dc00f04f507de00781f680b3003c02c4023801e008a14bc2970e05005e1de84aa801f154c00b81ed001d06ae9c987a922c20e7c84541a98352447487d81ab20e51d4e928834e8e9313241a74731899247dc7c2401d866e007238dc165201d1c5e736879f15e51bbe27387068d6705b426d46738b4e08ac97e45bb862253a22c5ca371f0a28b2029c053034115e6159814c8a3f0bac28f42d18dda0b420eec31d03b915be27a87168adb0434a2d421b806e086a1d3c1cb1e090e6e1cd83a68ab30c043c24555864e48a20afc30b02bd15462739534807315bc01c42e385aa0b8a2a5c5e91531150e39685588a670f9429945318bfa49f208ec10b0239147e15287d68a0b0c249a344a9865e12a2277c6eb289513a62bd930285bb0b74a1b44dd85a65372255c4f9280d0e862b8899485c70b8c1d042a18aaa0a821bcc50724821ae431843698a0e0c14196832a867b10a4601432b8e5619cc28f42df85be0caa082c72702090cae2638c0e85bf132c16f813914990b7e26582a7169e2932155c42118390a9e5f98245176908d626494df0996294409c8bf7169e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c43e9943b1c9d231e26284c910be3a4c70582410b8a348a462c021118a3862418c8311f09231646280212a9239fa418c86510de46343fc8830918b008445bc131174122d66d494951c05008623b8021090222d45a784c7098a143c7298d651cc24cac12087d31a0e21cc45b8db6804311dc01048a98a9e0d3c5b64021890222d422e8131169e00823b4c2411655008618d84f50a1e008433c8515102a205c410918d10e646443af862f1f323bdc9bd80af000a1da445488b7199e4cac68b48a99d0254c46b947698ed235c40c28dc28ed30c6ca9890dd1a7d008628788c5118e0d3c40a882110e61d7c01088a9116e1da45a38b53030b0bac0c24769863654c43b448c7863613d428a8b83167e20843af95308043108430e8b3500422c92454c8a91745231676a881723222136a9d884d1715230e26384c51ca123061208d14917f2cb44078b7a917b131c6f948b9823e1d6e048875a916f0c3408581e1065e22143a08f4b26da180433b48b588ee22b445788b3898a3812457c6791bf922b60988b5c90bf131442f479984ae052a002c7990009220e04880228c67136c441400590e63bdc8c6917d03e622943d486330aca3b6400248a9aa762ddc5a484270041229e3a08f4a9133205c8c888a503e609042f8864315ee256c59248939a0e203c72348879bde187467648818842109c6f74879898a131c5b7485f898e395a426c2f11f0a1bd45a38643048e4fcc582484b8842109c725484384822ce241cc241166520a623f95408ed3437459d4745861a4d6a345c17d0b221564148850f02fa03d4113868b085e1d12148c1350b2105f607a85910e6e3a540be80f50b221e943958adb099604d465d8e9f17224e7c192950882fb03d42c887350e561cdc3d2833f10520784001813502fa35fc5c78e991d2e2b6417a87bd26a61e046e580310406173472c417d8006078439a872b0e6e0c140be8adb0522181488685cd03a21ebca7282a98ed203841a0429189962e543458517102a205c3c1829113fe2d043b58b70852339740188d8482fb05f45c88e9f1b023a6c5cd8dcc82fb28bc56e8a9515be224c540831d21ba0aa4126946110f205f414848298b2203d439b87a5026a3a545c88adb0996445c69248138576210a3d2c1390b211d1642680c52191197e275865e8d17204c74a467b90523a52102c1870409164633d80f50f4a383441c8b910632217c8c687d30e8a3a6c443868b15b62e4411387291096007c74f88810b211d1639982270e891eee1888ffe8f4b19ec07a8e0d1cb604ec56d94390f0246341208d250f763a7c18d87a48f771eec1878744912b06541d64887827619ea41cc1370cf52016743837a8fff47742a7471f86f61c7a33dc67b1d291d6e04b80228d3313ac33194f5299e164a33dc67b114e383456d869919764ec4738469981ea0c3c2658e71069e205c3c194391cb6181434c46d38e4e02a475f94b90da51a6626594bf00fe46c232fc5530cbd19ee3ad868a8cbf0cdc188810b0dd2521c39386991e964db432a865f033e106c1d6867b04ba53dc2c9469986221c9c7a594b90966195434c47a7830e4fda3adce0d01ea04c445385c5172239c472d84c72a91154e3938e870aa62b9c34cc41b0d321c7a081c103000f4ae40034745848a32ea369c69508351a3e30085fb00b103d607a8e9c84b7519400f41b590420bac0da40f581ea096c09e868b915232ea12dc0f5027a229c07a8591026e1a2c7068e9b17220c6409d8adb10be135c3c7825b232205843ad468b826e164410b81ed1c1a0bc44f38b91063204ec56d84d70da63a7c10187191b9a3bdc9bd94170d161a3c4528ed10bbe15944298745108220e43108cf50bed1b4e5c883370e5a39c442f801d269633d43c786231cb61e0c1bd860302ca1b4a2c8c8871c1903d607a8e948607225465f40f58f4e0c0c3ff8805027203d409c8adb115a22bc32088291ce20b2c9d88b191132553418e8f010b2122be5c888b11d3d22b661582431975201609a87a68fff34943eec23d19750c0e74a88ad0f4e0c0c09a8003060220143ff80d715b6360474d94d910210c0e45687a7026a1324180882915b62e4445788b109ee3a7c28b8641102a205c74d918d23220c0ca0187dd02c23342458c4f709920c94a84881101ae0334a6048af9a4a08fc61548ad82721e9a398c4f30e6118f61788791279d0a5614a863d29391e9e3d38e0d1d2a2e4426495491ce122ae3c8840c8f4f229c4548cbb026238341238e9515b630ac3d382f1102e20848dc875f05960c1ca1e8d811b9a1e44a6948a9848a3832453cd2504823832451c2f502312286317918d102a13dc44fc4c709bd22760099292913717c4a174899963202cc65347a5826e217a2c8cdbf276231c207cc7a50d3a36c207ac829026a223c2648b910a2e2b6c40b82fd1d364ebc3c191910dea0f543ee890d0c86317c2c88c71063a0e1407a80f900da5532447c4f7111d1ffe26487ff2372205c3a4851709ee2df23ffc4c9145e4f143ff47cb8e9a1f2a402c559026a04e43978b91100a3a7a3c6c34f0f1a525244bc7832a35225665e868318e1224e56e945f15bd224621493ae911f13cc5be484d909a2cba446c1cb295522269fa88d48ec313dc3b0862e909f213c58c48258c4220943d94887848e30aa442c6ed2459220e07180229103) (ReplayFast.packedGroup 6 0x535457940659b2a3a44a6a8af080c71f84107400d88ee143c0028431119612040318519102e1e0c10983a7001a1d04380914d211606ac1c99159240611b42cf932d0a6d0036287843111961204031821300ca089c8d5800c80cb143c00288cb0902018c21880211012146440b8783074e084c187850904ce00343fb806f00e60192133d10d0c0a4ee499e85cf0fc218b401f820e801b143c00288cb0902018c2188509067200844048519102e1e0c1d38213061e0434456826703c2003404f42679196143c2188d7506e6173c1da91cb0ba215dc0d082671aa50e9e6f18aa129aa3522109c7430c2219448b440638a1e001421888cb0902048422e806304261d0438090e7229a44dc86d908b01be00dc02481010ef24ae43b7876725320e9c8b4916127724cb2109c0050902018c287843111960084109870123564564845914d07262032109c50f000a10c4465848100c62024010830f0a120434109910d27724cf4339809f10aa18e440688290ced19ce465850f086235d431685cf0e29084e28780050862232c2408063101200841878509021a19cc0f0809f10aa2034006c5ed08de1a8c3548d8b0d1e00341b992970b9e084c2bb85d0915b44ac8368399072644c49189126901b34f440648558fee08ac037480da1a638cc6ae80eb156119ce28780050862232c24080631012008419c830f0a1235d41b9929700ca4b7438a85cf0bb2472c111c5d10aee073a010c46d004101963fb8d5f00de0b6c339821080c7232c2878431024211743a187bf0c2245a48738223101a146440a881710e61e0c89b90db211622d413580df00ca018c17888bf118a040408c86490ef202044ac8746844710c43a190e708ba20248d580a910aa088c8ac911f0b3244dc86d908b115a34f2465c421085238aa464c2411a39231e886862d288123165458a892a762a1a45fcd7d1af654ec6bc48b9807a4a5a45ad169226e436c1358d931b2e1b04a7c48ad80ce0dda454c4270ec118f640b88210ebe18f2441ce23156a00c46b0485581524cbc40448298afe173a40fc50f000a04fa406ce3d1aba193471947158482340229bd169226e447c8b590db103e422a110c2c925d9025611080950045027e37581e1013d11ae048859288d30c64a984313861a22e20ccd06d035e4462095c53b0a7e14f412e9262819713dc8cc40058902001204ed0b32112032c8634021a5924cbc2de400588ee22b400283130bd6164c04e84eb061a14dc287842f0f0e042c28386eb00421d6c04883c9098210f4098847f08d611a40958061101a173c38a87f701c20664314471584ba34f44148714901b15cc2d0880c905344ac83691270726215238ac7250296169c0f08628825704ac06281e101c209740a543138a1e00140988be3115a10bc27588290b2650840858519102a463445f88a711521c5418984eb110623142c9431385a60c4c19b8745169622d4974824119be0ab468b48c58a0e1bac0858725023a10f423480610b4e1a3c8798fb10b751c56275830d02161a8c35487150d1e16ec2938fb1283922fe09580c503c23cec31183e70c4a180429345eb8bf640a42dd407b8bd601ea45dc2411a6122d63178cef292a336a456c1310a1e1d0c5a788a98f0e143c00285070dd610bc454833727061c84235811d07bd22a6287842f2116031406790c8914f4304067906c9133173c5f648939efa48a2328c8931aaa386c3288e0691274abc6ab86491a9d223618d8815282a2082441c30d274222e2301c43107ed17f630185fd00b10886110802290bf22340d9484d8cc64432421cbef17ea10f423747878842109c72447698db609f233fccf921ba336a2e7d3970736173c8a0447588521084718443f8842109c727439f866a1e1a147c39f051d088611083c68453153c1a78e48832f480c99791c48043006c21f9092800b00845f18005032e1324263885f045239b20cbc47709020084002847502622f8c0cb84f71bf2109c28b8815231a18bc67e88172322382c70e867f1c3e44ec15e92e91c0519fe08586e90f9a22d223ac131004200140cb84752a92090468d447580424e842fa8131000a065caa482471845065e5b1884316c64e842fa8247160d00160108be3000a11dca5a802117c6001426384c5112600845f18005274217d4123906a800b11dc2408021000a22b433c832509ea14549ea8ec7102a02c433e887319de4c6c04bcdff21ba3672002c481000a11d433c84f50042145440a918d10e618bc68b90dd19be09443a282471785001623a84f50042025c28a867908ba205440b8821231a21cc8c8875f1f323bdc9bd80af0cfa001498d8e8121ba371204bc47509ea008496b859301224e8404b80230a1e229c0cb874126d9065e439918d0bf60a640cb811a88eb00840988be304be11d434c867f1152226459b880f170919fe9d085f50c2b091c58145f583c2185223ac1311daa205c8c885f508ea21341208b3688eb205443994f90cfa4e840f0931b08ea18568d088c51602220a2fac13117c63b549d0810b0de21ba42c9807f0122025c01188c709ea0c6c76a881510e61c44a7c88170fea07b445f87690c3a2ca42c7861d07b23f0430a8b3511760d642fa867f1079231e3e68475118b05849c64475902a21cc123947c804304c401088c5098e231c5a78df916f235ac18c84751cd6)) (q (ReplayFast.packedGroup 6 0xfd425b84b108de3ce40abc1611025031e465851910321d6440b8783102a4634240800501420cfc0d2833b03da143c39d87bf0a0e031c2d891cb0446174490d855b0a7a0e840d08629059e19f40ab86c70d9609a40ac879b0f8a0ae40c88761292a333a0c8c3a710222d220abc76311461cc2063c507067e0c040ec81d720420594415840f03220a4c0ab40a1a3361e7203bc7670f06220a00dc00500be006c142807f02722ae423f8135067e06942408301067607b428795410a32205c40c87830eb2203403b85b101421cec063867d0d4e1abc195868f0ab605940f181a1004a49ac3cd87c507421f1c36386cb04d20ae2063c29f053a168490d82db04b21a3c10640a18a0e1fdc8e586fd24cd01de3c1805f00fe48dc09c833f0602544c0ec81d72042173c94a80a102ca081c100818f00ee221402c85ef0ece220c39580c68ecf46443c188110ecd203623f848110111f1e3b188a315d1006e23f80050902143c09c8013004e0cfc3e38547101220342ce859b0b420a4c167929b039e4d5c39d80a10402052c00d825c901b04e419f83012a26076481092950142080400d8ea69013480c3ce47e98842109c6b147c7a402088a3ced5670447088c0eb477d83ae073c2bb92668ecf29fc559476399ae1d845a344e9a3a222e4106415782ae11ba0ccc199038a13a20dbc6ed0bfa1d8a0d9c1b310be41cc0db911c8db30784180933f23a118765cf8f17146507560ea8b328c1f129425883fc8c0f463440a88628bdb0ca40f0830123a212740d886068bcb132c575459f8b3e4114069909c8b3f033c066903e89d306b483044b9835a419a24ec2110afa082a1e9c8850bf9002e0f080c12526002c1058211267615f430385e5270d0dc625c85ed05cd087626484c71cc907565c0880f1741055e21e85ed283a016206ac4271a1101ce17b82f5155500e6265860e800b11dc002400d8c922aa2002c0050a1e04fc01c8073001a078418393a10d6605b436c403982ae136403981d5001a097c00281ed08ba143c217813f02424e84359816d21ce068486d80df08fe0dc4845914d00922b8c01c407382ae1364002848103aa03541138519102a21cc287813f0a120484006830704be117423f843121ce422c89b90db0092037c080877d0f8e3fa488f92031086094403992dd0c390356287800502ae075409f8481001a2204217821d09d2031c689916708fe03541b881ab8356422c8a685d10b3e0f4a10ec0a9101212746ba929703ca179410e474f99ee18bc5ae461d9c162ab470e847d1c3d13a630e8e1883ab13a40ea46b38a120e7a0eac50f0e82003439f86630dd2075440f8509066a4ffc2b6d3df073d13a624081d50a1e1d0c002800d0ada0784287813f1e062024274938e8c3b22043df84f5110e145c40a88170f061fd4359861d1546235470046b399de33c453582bf19d919ce1b5804289b310846fe426789b2099c5ab44d9816602d459341d5800a143c09f800d09021d043a1880903aa11dc886866b1aea103c23f8021086213620eac48102ae220423f850f000a00343a08477085e04fca1092dd10124e6c284815706e235d494b80210ce605840ea87e921bd19ce2ec8b3111311776183919c89d3141c2fd860107ce158c92044d98a123afc2378743096e1814463437186e215fc274440f8e26103a24ec8091d7e02a45628d7509b1055e23b8156882b09041238bc682af00142878157027d08a624e8548834f2dec5c2892d1705055e0ab81a70842132c1a788170f0652fc03f822909020034183850f082a1d042ee842f2346089c12391b9186d177619a81e10a120034183900d27fe4fa41cf441583c204341838809013e02f405d86b3041508a620a81570996069c1a78241102e1e0ca1c84210a1e17743a08d09044e08a4698847d1a65177620a815705de132c0d3834f10421d7c120800d284222ecaa38ce4882b055c26581a7069e205c3c19439001a09041238d09178e213420a42299a42348ca9d8d1e834f055c265850f0902069c3a08229044e39bc73d85dd102e46444968e7c834f1204460815705de00340d394210f0e146440b88210f061d7ca1c8e4b2a8e36d2114c2ef099639fc1148817241e39222eeced51cfd105620a8d3282af00142878157027d15b6886866b0cb619fa208c24114f5055e0ab8673001a001428787670902069c3a082270f7e0d3c40b919115d22baca9d892d15ad069e19a81e1021a0c1c3758809013e4ffc05e80bb080a1acc36c4157800a143c09f84810ce6001455c834f0a121084006825f03da143c21785dd0ece0cd49ff81a70e820e7c873802502da068486d80df01de1d3c3ce824702ad069e00687670a1e10842798005101210bc05e85dd0ada02ec35981a1066a4ffc2028307021a078498a881523de069c3a194450d1e4e3a0d3c0ab0152184c11584111b42447c0d38a448ecf0014298473194f218bc51a4531848229da223c427157510662738526881f14c42b143d989e60ef420c840e857f132c08384f30f3e022c1de8bf1057e111c1ec467f88360de2006c47f001911f623e91228ce700145634537a37639f21dac4211add0ec622c9398869b132c1a643a7945a28dc515873114490dce26484cb15550036002850f001a04fa133c0b119dd084e949809781360252039c097076219fa037cd971d26) (q (ReplayFast.packedGroup 6 0x51c6c447f78bf217fc1c84725866e141c3fb87250c4a188c20c82990bfe20ec33f47f7862213ac35186a9037e19fc35c84678bfe10620bdc31109d64dbc0bd412388ce475c09144e985b609540de44ad877a13e21f3c6f904f90e1e39384e882df0c3c0f0820d23620cdc37593ff02de0e1c312862307ce12b429347e586662a5a3e5ce13056630c22a9c30f0806198c169827c89d30cdc2a984a527061c8431184e889db0ab427647c7886a11420a3c2b717a905160a281470ee905b60b6802289f313e49c441798b4205e2047c30b011d1e6e3cd83828f8b4a7c79d8efd0db11106220932a84b71a0c12d47af9f62532a3cec30f0c021c6a3cdc5570f351e660f0832f0f311e6e2d2920304611dfe06f806c83df192c15981ee8d371cb434d46c189922292092c42102491abe12886af060e1b023b3c08918d51d8e1de87ac8ea331ec7918aa08e6308ec58e46a7861e1cc2140c339021a0c3c12886af283a0a04353866d17891d3601e83868e630944a0e86a68e27094436046fd990e4a046fe46fba2c6319a367c25129011b1e19687510f09100e18386eb0e4e198c43a8e870bf6100a353c25106661a9a360d19126711abe0b0830706660944086941d02de0e4496488930b791a9e7c882990d56063c91445ed83ce17b216cc25106620434183941d05b11a5e0ca85b485b3506c16c93328d17383c3408da48c5b3adc513462989e213cc73943d787ae551a313c7350f4117be9cf8c9c8bdb0cbc94345b3811a295a2d3c2ed1999160e76e90dc8b0338d4a6a8d608ad315a455f457389e615ae17d83d48ad3125c55c433f898e0cfa2adc4f309ea2e1a28dca9f1e4631e2276c31d107d00de01b929885730a4c15c44e98e4e2012102c32f040912f616d877e89771b043f2407385d601ca25cc0050d15127e0f087ae881f1b3c34b406b865e01aa1a9c32f06a5086e2b5821a88071c9c2b441ef85de07ba093c319024d098e18a826285cb0c1c17243f58996144a0c0c03703010f5e8c190dc80fb01f401143a789960bbc0a6435b8996131c536435986b60d643e543a199d2163466c437189e62caa1b5c4f309ee2d5a19fc80b26d617cc24f886c857333dc11e8c8685270904134c245189d05ee0bd803d0b25097628387f70d5a0a4a12cc04704d20b82105c81704034644100420785fa0f520d7c207223a06bc8394207838a12e2100d337112d06de25883fa812f025c31441798ae61742005c1c90376444a002c179000a002c2ac417988fe05e20cbd09901a641020bcc005001604d4062850f086201da0acc36b077104ae3b0952f0a81025e0f293da81070c9c4424077a8560364068904480b702bc056874c80374eec5f2400b8a1e0014240801b001601dc09a81e10602020c2da805b2526474424e8375081e0b3a041c50f000a120400d800b0006078418080970e760dd4886820d0b02470404140978036143c0028481001601dc11580030652078418085070e26025c25d829f06e1025e237847f032d01de94f800300ee1cec8df91c1221a020e23b867680ef100c94f8329060201dc0c98d5f04b2095c04b858280ef0c04194929f080601dc2d380830bfa10f4851820a80ef07846a0807681074a7c20185a7036e000c19481e106024744106809b00ee504c8518179002a082c25d812a80ef07848e181890836271c04a400b800a006c00181350652078424083010a1e020c1008139110a031c03b82b90d1e1cec35680e1001501de100801b000a100c0c9929f0602020c0f08329110a160c3d780c70902143c03b86270e7646fc2fd820d007a16ca03bc7870a1e10bc00d8005253e0c0404181e10652080444285830f5e04e4240872b0a32205c3c18077040e4af4029815880ef12043c3820108ee00143958e610a32205c00d80830602000c0f087af0a1e10bc94f8329110a160c03f84030326031c09c847f03c208348ca94d1242601da105c5070e2611ba100c005003604e419f82b9015608040418003026a0ca40f084810602143c39d814b113a10bc3c38efd245e082c12e8547238216d402d8f7708fe078479892130b9e11dc28c8ab9102a2d9c9ea87bd063a36ca03bc5cf00ed0cfe00d8005253e080409c808300060ca40f084810602143c39d814b238209746dc85828403001409c801b0106000c09a81e106021cac04f820105722274917849d20560972100c00502721cac00d80830602000c0f0832906e2143c94f85ed22e6080423b84ec818f065406342b983c20c04274429d8df617ec849429384560a7a041c047010609a62f893e084031bac1eb41e3863a032a0c6c4a525bd006e23f800528ee006a0accc37149a2354607401b8a1e10c4002801b0902176446588a7031a071c0ac813503c505664658005114e006c24085d9031a071c395823502b1078e16f81e282b304d409c8159183a30dc52686c50979078e58181590ec21b0c9218bcc8323301460490dd17b1063684180cf218905665e487611609006e00294770035031e357829e8143203c5d3401b88ee11fc00d850f0861006e240850f003611fc02f809b0142031c39d910d09ce181431683f50a3612dc258880908de1a9c3578059267a05940ec40c78a0e1fdc6af877d04ae063404a40a180360014240805f013601fc23f813502720c0405080c70e56443427386050c5a) (ReplayFast.packedGroup 6 0xc64264848126be34921b8c4b9063213243309327102e03f48c881f3048e190c9f98bbc864f0c1c33d41fd81ce12341b880e7040233dc18c84c91a3a120469283270cc2094440b8783232207cc36086431f2a313c0fe8a7686e3021c5994327a64e03f46724201810e143c15c8201027e039c33393f30d3233ec1238bca8403021c91982b9097213c418380e7010e1a645a78941166e33ec69087891a1a042418c8435084e144c2a08815102e03f407b80fb231a21cc4008ce9074204a47928d3b015a190c3738ef7269e11343d6858f0d12178c1ac40e7810e039c1938371103e04e425c84c92936205c17f820109721324a4d8815231a458c40b919114d23c9432186f5057a1dea40fc08701ce0c9c1b8877f89ee04e462793b514ed0dc617f84c90efe0dc409c93b514451dfe58484b92936205c09c820114451b3e18384f70cf713241058514864f021c19380e6814f013c3c18817014d013e027877f022d0c9e1938b32868f12e415c432789ee132428a8817232233dc36081f3048e0ae42f8864312b62f1a073c0870d9e2ccc69980e7027212141938d2714f234e4a1884cb064a3b1c1a38ce6864f1214073813909ee29dc2658515102a21cc19384b92a6634d2193c4f70996145440a918d0cf60c9c27b93b5189a458c620477b9fee29ba073c4851a6204e423b82f909ee145440b8783102a463422e80050cf60c949dd8ec71f3252c433e804f07a229a4670892701ce3102371d5491a2d0be626584c514e1039e17c9527010a045c01780e68d9f021c40f8b331a66164467b8d3106320d3453b86cf264e03f42f48247048a09445e38745189d1b3e24c84c50f46347436785e880eb0944185810b0b264ad413c94c300ea1dea193c3270dc51e2626484c51a4119ee62a93b514f9055e17883d4810f055c043813519ed0e96033837d074914e6273862682af055c04381351aa513e627893b518c112d6086882d25c5100e287853909e219ea1fac429084235620f2c34525564b220abc1351076021c27c8157026220a42c884f10a1e136420186bd03ca19b4a57910d0be22a9c26583f5102e1fd46fe84b51be5100e3c484031c291e260ab813110521644278850f03ca136455384cb0a2e1e2440b41e5860e1d0c0f247898cce48949f9878882af20a442186bd060e079435e850f0e860c1c11f815717e5210e70a88290b2204c4201946b154e210c1a78817244a385a421ce011bf6489441fc8170cc11f061be84130956184c25087c1259120ee09a82b8905752b41be8355074520a609a881f800a0ae22b9caab15462964554857315491c4e17d913b15a11a9e4088f1700fe226a29cc057276a202a0f2c339021a02a475f8f130b46079429c45839d6e368a27cc087026a13e2149c4f1276a0a4a27cc3b11c310ff61be84ab09421f221f4d3b518cd0f163408a9a8763203c6fe432386464d045744219855a0862181c2ad0b050a4e35e83030d0e31e2140c4f509e62b32134c4e70c0a0d9a043c241010e3352064c48b0761021e120826907d20a4c25c8d3102621c4c53b84cf0a3220843af8247102e20043c18815067204342659439297e007c03f80870d4e207c26581070a160ce425c81ed0a1e139c88686050c8619b41408435089a0d541fe939907760f141c684f9053203242c291cb29422f1c0b08f7e85030a0467046a797861a9c66f47138676143c3a084cf044e1c4c28c481f99ba1a9c5e04713902a205c43987830ade29f4a1c8d0e8d5f4eb4a1c44cf884234521f4c24104d20fa4098881f09721c4c2788307099e0bc40538817104246443af81f3048e551c32186af1e4a29a2357d19103e6190c36085f10f06132435794bf177a01fc97d44cf860e29ec1778ecd10421d7c12395471796133c674481f82620cec52a881f09924e8c1228c4908421d2423e88171036312c3c191910fe21e7ca5f86c103e6311c03f85f10c8652b42458355188a034c23b83a306fa03d240fca7b18a64ec468c43e99a6e345c3a488170f06464436081f30be2190c40f833b048e256c1f4481f98a24edc0988a788e271c4c098881e8e270c1c7668815102e2084439875f0ade091c00f8d3b179a33ac0b08712903f29eca9d8a7c84331a1c10c48138992132c544480d8d023b1a405c421158d202626584c7157920161228cb28ffb3a445788ee519951fde66493b715dd1f2e3488ec684d30a4c25c82690482335434c884d05b2100c06a835b2a5a339469a86911d851e8657993b7199909a6120826919a91c7e3c180d7297d09a61348131060e12e46998a770402205c766470d884239f235cc34f0ffa104a2d3c2f10b4d100e19c84028d3f139c3d0467f85c608ba32ac3330d3a54122ffc6010cd216ea0c7c18f2179095e12b843a8aab0944a3785d3262e16742aa4439a7e253ac20d44198d3e1c32124c419087217e42ff8659083609221b3c30b29ea0d9a2a2c25129760c2c19b866b0a8914ae33e931a883345d421c86ff0cd2189412443798a1617e42ff87f70a563afc20d86f925a9040e08185f90bfe19fc2b1865b1075040e27394fb22ea1064335862506f1039e07381028a8b196c2a2841b24521ae40ca8298828f0cec0a3454589ce06fc35c839089670cdc39394b90a8a12cc165865508361ae402c46558e4e195492345458a8a189438f41478f96)))) (q (q (ReplayFast.packedGroup 6 0x969db82451481006609a850f0e8200642c8802500561ad42878787085e45ac01f91e1108500ae18584e70e06196c23387050bf201640c5850f005600fc23a88ca807f1ad48b5911f226e0a241e2402b8cb6119c2fc805908ea10c2012c1350a1e1d04012842f014a0f7a012c1350032143c3a087fb06161ba419a810d09ce119c38287030cb600ac1558025017602f4096803507ca0f8401f82e7097e09d4021403f844a06ba012c135004900ae09a850f0e820c2c27387030cb61c1400c859109e21ad43fd810d005604b401a83bb07ba44dc805900721ce45ac1458461052620cc2628a92806b0c2c37482dd0982110ca49402b826a143c3a0830b08ce1c14012c33509d24d1c28787410b3d006609a850f0e82048412f845d0a124e841cf80250032069414181670cd611fc21888cb226e436c873908b0342037c0248141005604040d58779007e1dbc90b8747216a03bc0428034803304d419a92450a1e1d043fd830b0dd204340dd8787085e029455c900b200e42d40d1931505ce092c1bb8281068e145c00c85b3102a150418f81f103f61dd21bbd137193e0ddca1293250b4245ac361916086ef4d0c20441a385b651d40d141bb866a4914287874106161ba408684e708ce1c1438185f90532068c1738275037611fc46541bb866a484422e812106ee4c5c23f84310376436c873908b22b206848b0839900550dde2c2845d045e4afc2e1847f086244dc86d90e706ee447a0d1c50f057608947b681af08fe0cf421881ab0345056620b8159119510260458766878b0a4c1e28a9e85270f0c3408292878731d49d88dc280e3042428a8815231a205c192934f1d8e3e64a5883650bbe163c34484610f6620cc20480710785231663b824317d123067fb8cb0917f192454d48b994724e7c59148b589e62c52456cad728622a4a44dc18b00b1045626593b3022906ee0d081bb2115223e278888e9133331c63993bb1985006e61c801b1869225e5d08b5127762e72167c6250d520b3a233c53b0a7a119a449d0510392438a25dc1c7038a41e4846904d0976423a0f1c37103c617a22cbc597173d13763408bea87cf0c2c3fd94af07ce067c90384dc910f4bbc40b462989ea18a2441d42908091226333836f291e122421885c090eb0dbca4794ac875319941d441898312075a436c72710e90ea61d4841b0151218e39783c68f13484488844a98cae09dc43143f78cae0eb21d5d30109510b8e8b8915b08c643a2005c00b149508b6118822d0b360b8a1d4c6650cae1b343c44061866a04bc03084b107560ea41fb4863a41a0eb242fc8171076207a42ac335021a0b6c14a8828909b2fb46038c05125a2ff20d4c1b3261a06a2421d0e708c64562030c18900c120ee40b8783102a21cc265939f102231dc75b8ccc905b19847668ad090530b6c12a841b045d172619a810d26020a6413e4475831617240eb43ef8852108423a8c8f07de2aba40fd1910f06207ca948a5714c64eec533481faa561fda3eecb310e3a428c7b683b88f13106c964477f8456510c992477b8316464a1e3c2ff0f0906c60d8949e83cf079c1e3475195da331c9d88e7e8d7716ac952467b8a7e14ec35d45ef8e561fea2cbc2fb0b2d003e25c812b001e1f722adccc9277631da2a0ca572776298a103cccd14ce081c665400f82561504450800e8a8304ac0438005047a2c721a3cac1157a4eec5484207840e32e2007c55b068e04ac09c800f0a8211dc55c4541800a13dca0187610f1e111c3c185ee801f0d1c2ad812b0272003c23b8541222d003e0958507001e11dc3df867b0c0f13dc303862e8cf7202c3b0455b868e04ac043867b027200140a7855a8cf719ec38480050272156a33dc0050cf608f4589467b9742141c00781390cf51b3e9fd8b9d0c922e2233dc005173e2e0423b84f30cf62c7c5108207162d156e2ad86ce8e6313d458e93b514651b3e58a880f1645156e2ad8653275e28ac4078a388cf70bec2798597973a0f545c440a785fa13dc9ea80a7264d082e183820a8a83132c2628ad700822b0a294cdff1c0237ec2b58c7e87a313242658a36814302845c243a18996131451643718992131474543498996131456842018ea237820fec73116b904ae66a80e781ce021c0fe8371166634d409584c90a520bfc25c820107421ec41a443a1a8623392100c4b928620c94763867d07a204e4534412b8a52080408384cb02562ccc25c854107420c94a188ec30cfa0f44674849719c1150625c8435064a13d4373943127aa4d3c76388330cfa10241e88cde825708042658b391a7614e42408d0f1a52126c2138ceb01fa04aa100c5290a8219ec10085970971080609c82008b2f131419294311d8e19f41e88ce90b2e29a233dcb370b2e288a2a0cd3b0b2e29f2294c77f16650e8606a85391a650dc60fe80e70e5e14a2100ca7b092e29c20fec201010e039c0fe83a10a8219ec1b8848d1a390dc625c83710cc209443678817232207cc3218f911f2a091c51e467b8742021c073820103fa150459c84f505e20c9c0258af7144617c475887448a832c9c9ce8541091a33c22a0ccfd064a0424495830709921b9425c80050cc210d46798ec7269e4c9c9ea881710660944344868d0bc603ec07b80ad10021ec45358b4f1f2a33b4321835908990e860738201010e2ccc67b858d19ca) (ReplayFast.packedGroup 6 0x21405280212912010c01581710efe176441485c90d5218942d7401582620054128943d003207fca2a91e1204a124c36882390dae1b547b6803e8033006409a850f0e7a005412881ff032a4094a1e803504fe3db402486b10a7e174c00a8019026a143c39e803504a250f413f81ff032a40947b680490d6214fc0bb854d23c23c941748015291e006409a850f0e7a0944812867d287a0094304815910ea146440a881710e61e0c8c8807901c602243fe94f91c29038e83981c9227102263df850f0e7a0adc2b9811701121b148a7844b1c09022684a81cb22dd01e63df8c2517e614d461e892d0f41012613f825103fe0654a1e902508fe021423681710bae00fe14780378a1e232c2189137229a439c86d916901be060201ac25103fe0654a1e9025254a11fc042847708da4b1c8f4857f02e20a3c0058c02805711dc23f80852912506200ac015014a009409a8019007d0096287842f07bd005601a8015050600ac1e58019026a143c249848d28a21ddc39f88cb086245a489b90db21ce453406f821b23d600da00ac089006a09fc7b69379004a0054a8b860f073d009601580350902124c044827f02ee14ec1c1867b261a4d249bc8f6d0c52006424687bf0a2a205443981350b22009419a93bf009201e40c69329025d0226015848d006a120400c8135066a00249df948f04fe3db40b885910c521efc28a8025102a21cc249921500f20224205819e81131b8425181b280f3143c36a863b00920fbc0774049882e504c055804900f2019c2c381c7211e41fc231905280f301e475b82471bd901e66348089151d009640b8783102a21cc0128bbb1d6e2eaa01ac02b006a0064249802700f2199c3328335021a2a0c25440798dba0762030cdc91d6e3a4a01ac135003200ac33387bf0902164431480350cca05dc32186db0dba1b4428a80610352428c17181c1227e4394231912e80c3205c8c88783004a2eb40f98bb8807f143c39f40358056199433382d10012120431481350b2200643df8643066a043424986db0dba1b4428a921505c600d4147803f008609dc90684a905ce167c03c82250b5d00fe40b878300fe20ec1448247154100d61aa8f6d038a00d40e09073038643ea01ac8170f0600945d8402b8056006409a850f0e7a0cd401a8283010a164435a8629007e50a4245845704fe220c0b480e30a4601f409680611196145a096c1890045038e0e6822c807f1ad4287873d0b221efc3148515102a21cc40b87830202148c13f8495076e0734201803e810b4e84359406183ce01fc030407d8992132c5774061902a21cc41d8af11d6e2a6a01ac06109c250a400c802b006a04d42c886430a1e116403e848b0a32021442f807f28320e7c2588602810b205c3c1881510e613241b987a10ade1fda030c019005600d431481350b22190c287808500fe12540968061017602f420284db01c6129c25b863725ee0fea030c335025e079c25784a500c218ca096c1670ce502163df885f0a2900d619a8509248a4e8423b86b30bb647c40b3847f24ae11bc21e8671294e0762015c085006a105c0158019026a09fc7b6812d285213842e0845b291e12bc1cf412d8c521ad42c8850f0e7a1efc24a8515102a205c0fd88730f06040429183af261a00240cf4085806a11fc1f740358056006409a850f0e7a00d423b85910c5204b423b86b509161384a14945708b612bc1cf8009036100d60158019026a143c39e87bf006a16443148517102a205c439878302021ad42878495010a0edc29141018ffa3adc1404035803200ac09a83350a12491405e850f0e7a11fc28c827f102e3db43c1919103f606bc85188510b4216ac291828f08de2acc3538e42805700d4015807d89160fba015c0350c86006409a850f0e7a1efc8f8807d0b2218a428a802b102a205c40c88730f061d64125407d866a4914992847f00fa0cf201ac135003200d423b8100836348540cfc1af10a2168417181c7039241ca080c5910a1e1cf4080412d846a07ec28b41018d6a143c2458431010b00fc8b590a3108501f696381b2806b190c00c81350a1e1cf401a808523e2125419a81af10a24c94a8b81b1025e12940db4035826a0064321850f0e7a143c23f85d9086202148b081c7226d0066185801904a207fc0ca85c88033006401a8101014a198c14194c504a60e7c25294f5033e481c3318283298a514416d82530c164a8c20285e700f9040600c80350cc60c2c37785f908ce1a7c3b482551506016201ac035026a04040dd88808203146401a80a50032198c24081350a1e10bc1f388170f06124c3cd948907be1b7c2e78100806b04d400c8663090216441858335021a143c34f84e708ce531437782db04aa094c2748789025a1014244827f006a3db41ee84930dbe20b446585cf102e1e0c080c28902820402144c025175d092e27882890ffa091c12582af15c90a262788eb7049615bc140c3c31535092e1f48a8c83f720843af88170f0607c601280da838b13143308435106d00ae278802b0a923b3452341bb884e10841228c988347050483681c9226105060e381c5210503be0778101a24e434c83682472266112c0338de281df071c85680d32105036e5d68bab1476007c5db40858a3200ae40b8783004a00aa024c51910361db406d8243048e53f463d402b975a2eec5d58303176d)) (q (ReplayFast.packedGroup 6 0x1efc03684f70a2a205c8c8800b014e081ca5b93bb00f2156a053c25f001a01b43df84f70a2a20548c688172322002c17f80db063a525465784f70a2a205c08486e505fa0f541b280a681b71b1c03c8dd880db0054519801500da1b3c5cf406d962e28845908b1f05fa22d41ea400d8f7e055c27b8515102e46440368245001a036a036c7bf09ee145440b919100da4e8c1a68a6514be0f54531406d80da036a0abc01502ae13cc1b58b1514564edc3c58871034d055e3df8515102e1e0c8c8818102ae05c458f415783124ed451b8157145106265109123164106065c68a2d22022c5a0bbc3490a2905c69da8a3482b72b2c3c68a9c82b313242658a64828301f4656878d18e904be40b812d869e2c5208bcff71595040600a8b1c81df319c64493551919038ea4a8ac681b72aac9da8c8a81131c4c574405b80b6077a042c8bf152501e66378a57224631d2006c06d276a54a40068aa480db320452c91231911017e5ac8b0f0ad62d7a024c24705bd011654693b11b3900de633878d18fd00d618e80fd0f461264993402b9b3a19e46d44025884202cc065402181fa049a00cc3290dd209449b28f250fe61554a3a865b1662056c44a400b801601e400a850f003204e42c984eb289a141416982db04aa00843a083671e960fcc33581bd1e763bf4012835f035100962878f3b25ea219c1d983b902b1008679d86250c46106c14c92eb0a4d006600580150a1e04fc1948019295e19b478f827f277e09542be93791dfa06f200cc50f002a04fc00c94a7262e219c005801506520c2c118822f05b63bf4a49401b8a3636f200cc01b0032143c46584310345006e03c800b0a1e005409f848508fe2e54194830b068605f44168815102e4634439878302020d2444c8897276a54cca24401980f2005400c95250302152440a881710e61e0c00d8021276a28fc86e8a5280432eec86e8baa803700945db40198a1e005409f84850017005400580190652143c024873b06850066375800b0652143c00a804900f2006423b848b01ea176400d8dd51662428c01082db052a10c44658141112644ac23191348043122c287827d268e0b9c980949f23e60324219805e803713c411a8515102a463400d4019802a002c09c850f0652012403c802100320b3c23f8431119600ac0cc8141264a229a015ca4d006a309423e8c348043529c2e993170a8e20a45f74019802a01e412f800b027203d43df84f10a2a20548c6881700361e0c2878495071a1bac19480490e3a37543ee8b311eda105c01082db04ea006414a8625045612ec4288893008a545c015916301ee23142a58243032e0f0c1f5891100d900ae2cb8b1c8043524c0b8827c80372c0c8b18be4801701e400a850f027e0084005949708ee122c01585d901dd002e287813f0e86012401b847f0bb2036c00d81af01c6002c8518117051e12ec13a8176803708d400d40378a1e1d0c0428089035e529c98b40218a1e005409f874300f20cdca39802129b6525c25e8477091600ac12a812f1e7600dc337841a8043143c3a194730042038c096847f0862232c0a0412d8a1e12541c6850f0e8606bc851813f0092038c0058f6d0772489c217811f274a1414096827525fe12ea010c50f027e1d0c02482ab0a3220548c68b030bd2458c07a850708fe1c842ec886101b600820c0ca47276a2ec203cc0150a1e09449b2832f009201e498d4111822217b200cd331003208ca0bbd49302e347c4004885082b30cf428c85cf102a21cc0c840ef8d6a143c39e812f01de002c0718275097504be3cd828e825b524c0bb8afa822f2fd412a942481df54945ec8c07180a2fb41a58c0881b73ba4a2b40898a1e1cf407a86b5010a2cc407190a3038e0b8a042c0f5172a08d428a881723221ed41228bb1176e2eac0ee8af480f307fc0ca8f250fe651d431a800102b60eb2024c309243d00ae22c945680333bf498940158032005401f85bd04fe04c4015855d0da621b4311887a807f195c1d4402b802a006409a850f017a12042e3855d092616440f2822b119610c42788b3103ae00ac01a8a4d0b9e14447b69410806b308452893b1177100ae5d793b5148500660988019026a143c00a85bd005609440ff822b0e8602a2015c50f026a005400c881d0a160cd40158035007e0a0c31a86b723961dea01fc81d0b7a02f405d840509b6220c9708bf50d6e0b34a22403588ee021414191e9081e4412015c50f026a005400c881d005609fc15d8635006a511435b40358b7a1dfc287881d08fe11dc354846d258e47a42e1857f004310c4010402b8a1e04d400a8019103a142c19a802b25fe51fc2878135002a0064015859109e216f43bf8743036608d45268515102e20843c1875f276e036a015c0150b7a1dfc28781350032207419a80850d461aa40b8841b0cfd008619e85190b9e205c8c8884c80330054375830b0032008413c827f04aa19ac20d88552591008600a830b006a00642de850f0056008201ac25109dd00ae18580bd0176059c44184db092a11d42e44021826a005400c8591061616f405e80bb0a160cd43bf802b0c8619b4335865b105a51fc20d88171032208459892c90f061d643af867d01b60084012402b8dd60cd408693bf04fa12fc0b88828804b4edc52740218d924edc51f82ad1481006618585bd066a208c081847708fe) (q (ReplayFast.packedGroup 6 0x4fa01bc00b296e021400d8159102a21cc005800d008a00dc19b8817232220548c682ff08ee03d48b18c7714ae1f6c7908f170c8609542f8827f22ea05a402c818b1051021640b87830016006c287808505fe0f1c07786c70e7503be00d88170f0602141e38815231a003423b817d22c631dc52b88d518d502166458a5911aa31f2022c50f0e760f1c077401b801a1234006800b1e3e19b49df801b289e536c1698139295e1fec00a850f0e8210e479d401b801a0054287801b092e04fa00dc00d002a143c0a48ef5010a002c006866d04fe4efc78f82d304aa05a423b87fb02fa057ca578815231a458c00d85f900b2062c11b80451bb5006e00684770ff605f440a918d22c6205c3c180850cda4efc78f82d302be006c022c5ef0089006e3de801a810b003423b87fb02fa021440a81498a32040e24588ca81c71e1c28c4085801a3c7c169866d277e11dc0af918d010a458c2f787bd18f100665aa8ba71d6e2e4a006c015003200341228b1c818f0c2412894e502224d94a238022801b0064006801500eb04e45ae406b9fee329200cc00d0032038c06380750a1e005403587a506e2044c18c932701fa152a071c3090216094419783ab1e49031e240801880eb00342878015003201ac063807509021e9407181130291038e19b86eb0612042c12883531e4a51d41fb40c7827251aa03ac0190a1e0054006806b027251ac4578e1880d713aca438593298a53d429984810a1a0b7200cc019048a01aa00cc06b0632031c00c84f700ea040c28a9327102e4644006800b0f4a03f43d38c7718de24b463a407580d6031c00c800d00ea1e9407184c5196a00d463740e3863213dc28a9327102a03f48c6815680d7056c00683090016038c1288bf500d5056e0638019001a044c09c87a500ea0524262815b1c0d052627b8515102a46348b1854a80eb151403a40c7818e0914063833b0032141ca10833709ee143c0a481030e8614546e98721102e2064311867d23221d642b181670c86513c00541679da2332463b82ad0d9105260638019001a1c940a484c5098e326a0abd43518d9052627b8515102a463408dd4351955031e00c9421018e038e27b800d027214a426c80b303c5031e00c9421001a044c09c87250a9652d418e802b804a37f200cc019001a044c00581a500560bb406394b701c613142f483d71d11038e17684f70a2a22342a540c7818e131474640c786320bb427b8c85029a02ac0b8402b82723864a5b88b300564eec70a401989ee143c063873b078e006407181030a6a14ac44c41038992131465b40e39972333466585a707a90066646946b064a00642958ec6818f0034287813900161d047a58643018e331ca5b8899098a32d41818c6e818f00340058139190252dc2628018801b0054063800d16390066a908c88801b031c53084f7018e00342658515102a463400c866302ae126ca6293bf05a61ef463c9163090232fa00cc34d0031029ea878c8c8033003406384f70996145440a80e302060064a90800d018e038c27b84cb0a2a205400c83290016046c63c831d118100661858251065e029c8138bbb00323232081cc8919960ca408d800a81c7031c00680e3190d031e00a8167146600540b383a1001a031c00a849b02ae12045ca8515102a21cc5c88ba11d6e2d42063c181067600540b383a1001a0c2c374850f02061d0444b8f250222031c0a48195254a4c6a0a4c25126ca0cbc14d81490cfa43440118535232606cc58340c786161ba4792865b04a251d43f9811126ca0cbc00a93a1014e4c6c91192b7018e19f423f83ad08da14d40c18b6a8207060400a8167074200340818b51284215140c4949b1721062640b87831e462dd2081c015173a0c5415683a71e6a223c0818b748303060419780a7001506060068167002a0e8444b801501c62d720b8ceab18720ab45d98dda82cf1004568840102ce036e26280da823721cc8c687bd023607a40c58299277d059e00680150a1e038c09f4157866e055a0adc0351b3d055e393866303d621b49b084a50e464bac20d40e38e560f1a042c6fb190501e60b38022801b038c03c87bf001a02140ab84f70a2a20548c6801502b603d48b1858d0a950216071807909ee1efc28a8817102a0d340b8808501ea06041288189065e409c646418984a20bfc19487b1204e33320c0c4f70a2a20548c6916318e502160b8807901c613dc3df8515102a46340068085030219e4a4a8c78830332bc4588cb082e301e41a680e3001a218c64340e382e201e427b87bf0a2a09149da8815231a038c07a8aa722c60ca42a58251204e2bb2071c079001a021427b93b50f7e145440a918d01c6152a0b8c33700f213dc12293b5001a2a9c17f863e82b7143c0a7813e82af299c33c8a5c8283331c33c8caa8203323433c8c7e81b72bb4044c679158d0216350931a80f300545198015020201b69d88b80801b1efc005800d065201b427b8515102a205c3c18079276a022404287fd0fee52dc17d8a7515350216005800d00da01e404484f7276a1efc28a881510e6205c19480a72a56207c042864926aa2b5a053c1872909022627b93b50f7e145440b919105fe1b1c044815a80f31efc03684f70a2a205c8c8807914ca297c531913b057a3fdc52e40798f7e01b427b8515102e003417f807919923c84128814080f3) (ReplayFast.packedGroup 6 0x8626584c71575006e1528020802b038419795050045004609a80110052006c2de801509161234287842b0a161bac08680010f0e18343a182b922ca02a405d815d00f60f7c22a80a3007a54fa014c2b9002a138c00d813108ee123424585bd002202f40f28029005a02a40df85a30c4608ac16586ff0c163aec97f402d802a006c00885bd09161234285813108ee02f40f280290f0e02ec05284e30a1e10ac375810d000200b47a2845308b2068426083c90a7a528c2f3832b0e0e0b2ca1e805329162ed2016c01508ee123400d85bd017a07940088787014a143c245842b0a32205c3c1802d04ae1014021804d02d615dc2e7820100d3091c601404d80020cac9e48174805b4bfc0a491ad040100a63c384e30a1e10ac28586eb021a4b24115877d00f61764260851908a6205c2e791ad0f060802008c135002a04c423b8001002a0a44008802908521084245848d07ea38bc0fc8e2c80530ae4008801b002a143c2de848b091a02f40f2881d042e10c43a180a9226e456484590db0b4608ac01483df0446447c95485d90b32215c1b787e68023100c15c82170036055c1a2801500220f2c28586eb088a0484086850f091610c40348519102e1e0c01683790d5645d41fc945903ee12dc1f1402d8cfa000497f81491a7a4384869906d224e44ac89b80df009a00b41b0832b0fbe1f8c898862b04121dc41ff80ff01e603c428f93b718f5055e00a81030572143c00a801b2592004431285bd0916146411584310446205c410829f03321e0c3af81f080d304341b7845307e211641cf80690ddd05260d5832b0b9d006e09a8015003611dc2c84113884e328a073c4cb0002328c63280c78eca145a050c0d30745001e00380fe803704c409a8001003602843a884f9018e09142b38cc2818f37f49d88c8681732ecc5da40a1891a0052042c001150901a6165843a802b04c400a8069010a04d46404085802a01a409a80a1154901a64028015802a006c034808500f204d42408dff2762322203cd4d50f06205c03c406980360054262848100d253543c18817069e091465680798452114200ac01501720a442788661102e1e0ca6a80788173005409a8aa6802b0cec2c884f10cc2205c3c1801529aa4ed4053c00118c102869d88dfa810b000409a8c572762353203cc13500024ed462b406980020914630405f8ea6061200dc135154e00561228a60801f3adc8c18184801b1084565400b8c6a433a000c25f0002021c005800d001e130c264801503d62c841e88139048a2d8200ac00f098a1324261800d0016097c000808701ce0284313801b091a005200dc48d162d005611d8b58801f097c000800f001a021c00a400f85fe002c320800d04be000400784f1010e04e428a88170f061cc445c401583fa039a006c25f0002039c00680150036132409c805e802b0034005801b091a1efa006c00b04be0004007845d01ce003409c9487093608f412080a6801b002c00684c3099613140f5801502be0d2200ac00b04be0004007848d1159003600a800d0016097c000800f00d2039a035c583155901a619093d5264e02e407e823b0936367200ac25f0002003c0738321264e03f4005849b18e5003600585390ad2006a005c25f0002021c006801504be0004043800d1466097c000800f022600340054015827247f2006c015001a097c00080e70036132402fc23d0482322a00ac25f0272003400080e70036132c2648321022d003612f800101ce08f4006801504be057c000800f08ba039c1208078802b097c00685ef02720004073800f222e132c925879510fa0c8c576400d84be000400784f1010e01a402f800d237a0052006c25f0002021c00784f1001a01a402f8139145a28d4510856b146d01a6034805f04be000404391fc80d3097c000800f010e017c00680e7027228b451a8661102a21cca3684851471017e12f800101ce08f400d84c504be0004073832100d5006e12f8001222e039a00ac05f16c1003612f8001001e13c40738607276a002e12f8001010e2c72000c00d091a000412280848003021419d80690b2213c406381490016006c00a8b21144213241788001212e209c58641498016021400d800d002a19b43fd8f1f04fe4efc063816904aa0b4c19d850f0e82106c5198f3b29b5031e042833b002a48d2042c015003602145ae813914650216034808501ea031c089c4f12769031e034808501ea132c089800b003600545908b1f161e0bf4a4d82ff0652205c3c191911e42235437a86f704a2095458986430be22c3413f93bb02d222e441491751135021626580690036003400a87fb02fa13c40428653275d02160af8b1f161e2c342f793bb1645013e3c1918d0dca04240948145009d01e66448c67006a320a034c477001900de5758dd9003e3aa200dc00d091a002c00d800d006e00040348079048a003400d800b006e000403484770f4a526c2648cc9006a31da03cc13908ee1e9470a949b099200d46d34069902a4634006800b006e000423b87a5008b458c2f440018612031c00087f2806f00dc005801b001a143c02280690e860bfc23b80f5010a1fcc088825129ca4d9403c4085a9361324265807d006a2a72022c0150a1e011201bc0150a1e3bd400594b7006e20548c6881700360034042916301df11dc07a40858f064edc2a54045878e))))) (q (q (q (ReplayFast.packedGroup 6 0x122c07340bf802201b458e4057802e0234042808909c2004403680bf00ae0da465d405781b613dc265805701ce145c40a918d08e6213a073cc8f0cf2325a06dcb1908e62c4205fc0170112023404284cb002201b4a4d8815231a2c748b180bf0e56492c2458c690492311205fc06d0112005c00880850996023424b949b102a21cc58e80db2a66122c64b408d8112023405f80ee81b732b433c8cca817f0214265801100da036c0a08b1c811b021404684cb00da02fc66284f1000210a466184cd18c102fe0428ecd102a21cc046801100da036c05f8b1c81b7022400b83050aa210a41c6850f0862023427088450e5611640d540bf998654cc663408580da005c09c8a6080db0224245806d010a4ec4715406d80da13dc4488085802e04e455880850992005c03684f7011204e400080bf1509021600b81391562005c042806d0272036c0738aeb027210a428c8815231a21cc3178a77090a2bb486e94050a95039e09c8ae881b7005c0448139092e2baa05fc4290a2e205c24680bf15d1021600b81391562005c04481390002021404685d901b62ba452681530b6e0ad487b40db8a1e3d149bb81730cea05d485b80090a7652b423b83892a8210cc2e7408d891a0222042c01702720212044c089011a32ca02dd18d02120c947cc805b0ee902ee21393ac81731dac64c40a794ce044c073408d811a02e404480a714c200ae17a802a8173022400b81390022000458584c5144253543c1812e8113005c09c8088811b04e400b408981122b449d88e6e8113005c09c8089017213dc04680bb01b646ec03c8ea881b7022405c84f7011a02ec1798aeb07aa2ba205dc001276a2a12046c0b90112005c04682f30176053c07a80a500562baa05dc089011a02ec9d885368177036c05c408d8002023205cc001002202245a28011146646ec5cf4089802e04e405c8017060a13140088001017603c407d8079222e29dc0448aed0e561e1207dcae9276239ea078cb9d00f228ca05dca8508022d1205cc017027201b405c80bb05e600ac262911714ed02ee00b873529e502e600080170272023654293b11add01b600b8139002201b4519402b898a03ac015403da39e165451b402da39e18b4517402b89ee221c28a40238f7a4b5a00bc0b9190e00ac23b802b017202ec21380230a3220548f7848b0b22379c6fe80b3002d00ae05c802d011a000428780bb005603c4000803d02f602ec05c802d296a00445ae802d017213dc28a88170fea109c287842f29221bf2015c0b91c0a000400880b9011a00b4a5a80bb1c2a2d7408481050a2a205c3fa8591086a354c32681c50dfa0f3441982c5005503c6306874301f611dc308865122ed023605c802d002200040468c7d161e315c26384f7084e145c40b919101e2322c7c2848d190103c605c8011011a2c3c0168c7d098e22a4621803d0cbe0402046c0b9005a02ec0788881011a0cfa078c0f10172385a082c4f109ee2d6a068c0d11c0903ee2f98e1681e3000400880b9017600f407d8b5d273a0c4427584c7084e145c40a88170f6e04142f887071aa63864078864305e609341468ed903e9041600880b9007a03ec9ce80bb098e109c28b88170fea1bf207dc65f057103c68c680b90022368c70c89ff0e9d008e05c8022817702e40168df28173046c05c80f109ee091426380fb0176137c17584c7063213dc40a8821231a1d7c0949531279e02ac63a82b111522edc5d98c5081f7131c078824501f502ee26384f7030a1f643fc84de81730914078800101764ac4016810502420c6427b889f102a20848c6875f025206149e780ab18e60ac405c82b88243131c07dc00101f5041665084c92a92326205dc11b020a03c427b889f10421d7c0c2881510e603c4122803d0572197c05d411b848a00b464e410581e20914016800118b6131c07dd54918b9028e27a80a281bf13c42bc40c79fee3932060c3110209024e5cf8b89014a2d12016c02d018e321a016c02d018e03ea016c02d01be031c0088815231a2d743a78dfd292a368c35680c0805b031c2c880930002046c6a98e1703f200b208dc591018e024c0008e051aa603460528e16818336c41218bf2812700440638591102a46340689163000200f40bd874f1b46164c049824317e64e2c0608bb281ff178c3108755108d037e06380df01f7136428c40f39c2e1d246fe40df81a2031c40a918d1c320e046fe40d180222d74063c245018e03c406f831909ee03ec3e9918d0252034428c40df8632000440a8821231a1d7c06f40f1848a03c2063c48d018d03c60088b1c81bf50d406f40c7848a004406380ff01e203cc078811b014e32cc4188cc4823712cc15c40f181e203fe40a918d02362c72079c0ff01e61f4a07fc31901f703ec05340f389ee463407940fbaa62330a063c011048a031c078800101f646343ca87d310fa03fc1758c6081ff4f3c05d82a5014d03ee0088245018e03c427b80f3a86a015c9278ca481e32c5c262812c818f0914008881510421d7c0638b1c81bf3174a988cac818f091400080c7030a3182063c873048a02ee12382b9176a331c0268c72816f46343e98184814b148433040a38636053203dce0900f2386a029ca9d1f0a2a4a026d37b0c261dca021c427018d00f60089232805b123470a4029816e03ec56a402380222d7200ac69d0029) (ReplayFast.packedGroup 6 0x1ec2c884f101120acc17588c32936053440a82c3058a0c645ba8b89086a1d8c5c040898022044c014809b01a6015c12f8b5d00ae01ec2c888810a32205c40a91ef006a46340829403023217fc188814f02a6366c2638088829f4f9408581e1066e221420d8f3a8233015c67684c7011233ba089c05716ba034c02b807b0b2252d4a4d881523de205c6f980891bf903a63ce80c281a7026c063cb4f0021026e02b923280f70014008403785ea462408c4029802200a417b8057000a16440fc803700f62d3c09884c90a1e1d0ca4d884b102e208421791910ebe436c37a826b0f522e7203dc057000a16440fc8e14806f00a402b8011000a16440fc84f1006e2ba426480171cc500de03d80370052015c00880050b2202940fc82f70992143c0638ad315921d24aa48817104228d48c8875f0a16207437b86f5030a17c43218a9b22ea095c1c8839f06da026ca5640c780f600a402b8011000a164405281f91d12004401b802900ae00142c881f905ee132428780a1103a031c40b81210f06464418a81190dee1bd403f85f10c8645d4a56836d0722375a063c7490d4a122c71640a1869a2e7203dc02900ae00440028591014a07e427882f70992381c55480171bea37fc2108749102e206c3c191910fe2046424586f70dea01fc6f485f10c860df4a568355014100de03d8131006e00a402b8011000a16440fc84f10992031c1208a79002e342a063c0370052015c00880050b2207e41208a791a2e02940fc8d1f05ee13242108749102e206c3c191910fe2046424586f70dea01fc0698d030be2190c415407b806e00a402b8011000a16440fc84c904821b8c59a40378052015c00880050b2207e467c805700520044002859103f237fc02b859103f2029470384f102ce2d7c3a4881523de201c24581751bd100a60088057000a164428780c7005204c440e8e8100fa2bbc33e834f102a205c8f788070f065354747848b0b7a390c05583fc8053031c09885e5018e01ec01482b300ae00142c8949b10421d7c287881d0cfa20643ac86cb0b6204c41238037029e30dc2de822b03ad01ee0638131005201ec02b80050b2200a417581131a65031e01480c717460d3457780e9098e2d3c73440e9aa923a02063c02901d2131c2f28b4f24d20c6406340e980ae00142c882eb01be0c645cf407b89961042014c057000a16442878173293620544038029026220747008aab0cfa108403d848b1bd60df43e484a110b616f2014c057000a16440b9949b102e20548f78b6100522d3c6fb8e010113042427880b3004a02241de83d9058a117c3d5402980ae00145b0817d0b22386c0b9949b102e1e0c0398aab023201ec040848b1bd63804a4d88170f064eac02b8815100e47bc4c884f10e1202cc014837d082612ac07484a10782212423286850c3d05f602b8173000a164488b8b610262015c88b8b612936205440391ef09e22aac03d848b1bd638040bac0b50f8105ce92c8b4f06e504b619681810c4a1a5a02bc1350022015c001848500220c04320813900ae05cc00883b5000a03d427888130a2e205c096830123722a12096c011000a03d42788173076a204c28b88170f06015c180832d1512364c5a48d73025a3fdca7786c7057a05f43cf862521e2060c6b44173826a04e402b81730e561564008417380220c0425c864102e6015c00883010c820cb40ba40c383a2061c061418381c25414109818183c20c048e882e107a505f60f087c482eb004425c84f1060205d4309817d099207e428a87ed15d105f673e8aeb0166132c01586b91d16122c71f417583c212e412f929f1e7602ac77e86d903a205d403e8dd11bad05d60fc80351bb105ce5cf81f91739015e09a805682bf12e4008405780ae057c39581718a1e03143c3842f0f2e432202bc15f0e56089c02b416b8e922e020b4c50b0969057e09a81390022057c0b483010c82001407a812b03f234c20b4c15f099205a44058761146505a6008815f000a03d427884c902ce194c28b881702d248945a2416984be07e4049848d1739059e264911682bf34cc5758b9f09961c343b0415d955a087c705415b884e2dd20a9cdff02a62d5a0acce571c9e3894279841d0071055e262842306ae144c40b8801089e1134137826b0342488489340bf817e38743438da882a736742af8d4c829f142c05487e50e85052609591bb1a39050673791bb1add04be40b882102421e0c3af94d5030a3722096cd47006a360a092cd911aa6096c6a1412185ea205c926882082370944a3a4113862e037a027c04f0fa9043e6a9801f1a8504063e68b4481f713d4265842c804713d4265802281df2d7c4558ba281cf0cbc9c240db85b61eba05fc45d0d1502e60878798814f04ac669406d83da01b2046c6e9053902262788124810b1bb414b4017884e4eb446a4011802201b400b81390112000458e84f7010a227c40b8783011a2354530408580da021464e408d94ca00c463140898112122c042850f0856005c04484e3011a1cac4228669092e01b4465845903563242046c0bf002e01b409c808509ee029c192808d0002318401280b914b9023626584c714b5021602b808501ea11dc04440858112122c06d8057011a0214265801700da00042878c59191e32541a7842103f2205c64987910e5e550a06dc0bf011a0214265808900da)) (q (ReplayFast.packedGroup 6 0x464437a86f70c9e191c01f83250cf23b0c42c83650b1e177c412403b807e3424095807b0ed600ec3d28a728077153c40a918d2962035419284c701962164761858f0d12118408484c709ee153c40a86e710660efc8c694b101ee02b4057812b0ed601b401d8057008a04e453d403b815a02bc2a78817098e19e419286e702120bac0518365019a033c96188410e8e214c3a5835d02aa0b1c130803a808b131c192880d02561dac022849700b501160368109098e13dc2a788150dce20cc1df918d296203dc40b880102561dac09c8a711116011202dc13914f1015e03684c7064a203467c848d0212131c27b854f102a1b9c41983bf231a52c407b8817100204ac4958cf1008b0d6422781c501da0994136805a807f005469a402980f618bc8c68815016222840148f9d1cb61a043308e63091a3942014c8a10043399c00ac0570dd6143c0148337002a00049ff830703c2001401c8021007e00843758029002a000419b93ff0072015c25c84f1013601140458be301e6017c1a680fd15d6202c264838481171e1c10e851680bf05ac5cf4045860e205440b805f231a46440b085f5201e458c2f8861c80431bac014801500020cdc9ff803900ae12e40f083070aa602440868131012e4c540108045102a205c41087830fea1d7c050808b048e30d400f8a4c811737f45538df30996022c15f83db0aea3812050c54b1b4650e46dd4091802a00043758029066e4ffc01c80570972024404d805f01c62f8c3eb882c80430084a4d409b8a962d441a68da280bf20548c691630c2a2d7201fc10d0a164c5402f803f0ad9025e0f086050bba05ba048c1e1060e0cdc0b091a1008a403c79d82a12629017e3a1881d01524bfc13d4045860e058479e868f201d00e6183811104a21fcc9b2816c802b00440148015097213c402f8d8f0992011454280171ace00e41a68b45076a145c40b91910d8217c48ba81f30c861e0c408807f10421d7c2858057012e350c08782631b1a2f5c79e95070122083a04bc029002a12e4278805f1b1e13240228a85002e359c01c834d168a0ed428b881723221b042f891750f06204403f80570a1e03e43a1820f10ba091c0b28bd6808b005402f8d8f0992011401c409182ca0dec02c819d073d01e66b494391511017e008807900be139c01484b30072005402b84b91b1a2a141a68ecd168a20843af80bd021d01e6014805f0b8a004202fc039002a015c03d859109e2359c26384270a2e205c3c19439150a01160988b452a9235ba01cc057002a354a014c0150256090400a808700ae143c945802900ae031c5534029802a021c02b88810a3220548c6874e802b004425c80450052097c0488079002a132c01c80f900be0294246825f0282371c3a483150241017e73e805f1bb100e600a825f0052004403c8039091a097c0a48141062e04843a440938242145a00ac0150052024c04b80f9158e152c0da8748812f0054298409384be00a40088079002a2baa048c05700220114014825f00f20226246801101a212e203cc3390e4e517418783871d7e1a540b44045813600560988029091a01ec02b8591011200a4022807904be024c05284c9002a552473740898052015c2c8804500f200545cf831906e2009473e404589e200543c380451cc2145c40a918d011202945c494351cdd0226730825f0126552473e404580521c9c32f8170807309046994015826201ec02b81050b2200e42728029018200445a7830d02e635b408f88810a2e024440a918d011200540228b5c8113015c008817316ba33dc4408760807301ec014803900ae03442c84039807201e62df80108073015c32f80c50e4e143c44082671f9a4322014c011012e00a401c80a100f20c3c3028ae91cf6132c1a788170f06228c120807f236234c201cc0a100720224008805700f2010c03d8591101200a4271825f293620843af8185117602f46eb404380f6164427888091552010c6fa4039814200e4008802900f212e488686431d12087c5744039814201e402b807b0b2213c4744884b00722ba2069caa91c0e0044a6a84b901931e0c41f40a182620226044809700f20284574409780f2025a044c0c700f2025c7318b9d098e022204bc0571c290226aa48e7a80f301e404480290192034c008830f0c0a44342a886430cb2040c15982eb0a3209041238817103220843db87590ebe1b240c295310cfa0b049648271083605445e38ce5041a063c04b40d380220324069802900f2138c044878704be1464120881710421e0c3af8185023202f46dd94390a95046653b94391a1102f60f09445061e0ce408685bd0172221405e81188193034c03c8029029a004402b84d9221a181402b850f0a32205c3c18aa70996228c03f80c8829b015c06988810a32205c3c18aa7006237ca08cc68f0e0e0d04a65411394d60bd432e40df951a00c46cd407982be13c40698177102a205c41087830f6e1d7c06f80d3002254c418b82c105660bac014830f00f21814886864304e20544106820f03c201fc17c94bf14ed01e6a9882c505862ae4089807928723942089cad1158e12b455d40df81a6015c7028079154d034e09880898136031c00880d300ae01ec2c884f101120acc1758029013617fc06f8b75098e05341238839062a2c0c06185e881bf0bac18c80df1fee131c72440d380ae) (q (ReplayFast.packedGroup 6 0x8400b87bf006e13d428a88170f0600f4a6a82f50052004402d803f0636028c9a781210562184c0e88c2680b700a400881e100421efc27a8515102e0cbc1808023237204d45c6403f8042005c3df803709ea145440b8783007a53548c88e090f2246a40698dfb08420054287873f1f9a44da01ec037002e00843df80290022057c01e82eb0636028c9a782b10c26074402d403d80421efc27a8515102a00a401e8aa513fe04d4516403d804200a400a8595155627fc09a803c806f005c00a803702be02b474640378042005456b8af3014a057a00bc017006e017c0af803f001e01ac0568dc680d7003c2a5403f805201ac26580ad1d9a205440b88730f063adc4518d9f00fe00fc008406b89ea01bc035881480df00840bb406b805200440f0845d00420054439806b06521ef409a802c80bf017c0af40658052078418d934f0c2607442e6405f8052005c22e802b00224434113802903c2005428780458e821b346d885cc80770084919403782be008402284f10a2a205c3c180170052004418781e10c0a00dc024402b860a005400881e1080e443430293b929961c6c95282050ced005e010802900f62ae401580f509e2145440a881710e61e0c8c880171d6e004401d82eb0636028c9a782b10c26017c0e8812f00a5017e02d80ad0242309a02dc021148e0294528403b805200ac0108ab900f603d42788515102e1e0c00b801103c220544398eb72322005402d832900760c0402987bd2372006609a801880b701ec07a8017004202f405680a5155500ee03d80f50f06005c8c880210052004418089ff026a162c8dc876b015a395200bc021002a01bc05280168057008455c802b09ea145440a881710e61e0c01d831b0a6a4d3c33e86130676057c75b80a10052015e0738195065e0044a82830f03c20964442868f04221d34106403b82be008455c802b09ea145440b8783102a21cc75b803b01be00a400881e100422ae427a8515102a0ca43de88731d6e01ec00a8135005a1dac5a6403b805600ec0108ab9005613d428a8815005204d437989ff00ae28b43b58b6e80af0084078403b8042025a015c02b002a00840af8ab909e2145440b87830a1e10bc01d849300ae016c018815880b700840af84f1002a2b5c560843502ad015e0108015156e02b471b403b8a1e10bc00a843f0042057c0458ab909e2145440b87830e82019415991368057008455c815f09e2145440b8783002a00ac09a803b16f100ae0108ab902be13c428a88170f06012400a802b0062395a024c021017500fe30291d08043008401f80c7009204c40af805b00ae49a418d833b02b63b0c348809a80b7017c02d804906360cec09880150a1e056c03a84c710f22cf424686be80eb0044098815f1d8620343488b530d322cea02fc05b0dd200a400881310216040202dc0490676057c098800f0136015e02480110262056c02b84c716e9015e18d802910b2184c12381d1160501260988074807f005445b8021818e0082012c2471849008601f815f004250c401284c71b7500fe01f8025004200440148203009100fe09c88bd0049008601284c7004100960af8025286217a401f802502be0c944068011021600a402b805b10960e543f4405b80520cbc00881e1010d015e012803f00be00a4197867902be00440f0821700b61234044842700ae3942044c029010f538490591b680b70c944068029042e526c02d8ea880bf00a400881e1065e042c27580b902961e1ca7091b70c2602ac3188193062500fe0af8025286217a401283250cf200a409c88811d8619f498d8d4d005200440128325027222040f0832f02be13c428b8815046e064c01f880d1c2a1234068403f89d602e41894025804a552400a8e7e804b00fc084815f002a009421080b3069e0b14a0f881500be0ef409c8df880bf47bc27887ad08be200a01fc0150272380a014c15f005204d4014805f007e030406284f10112021c00880af01920c6c2678a770996024c699403f811200fa062c05f018903260448cf6818302241ad80c0818b022401480871a3a02b453b40c189ea0224014808701aa145c40b87830232044a054c5150a32132c40540898152022412083b0817b37c43b58aa4815f00542878214812f2a9c3b58df2811300a409a8241012e00540148087002212e40fc8e1d0de2022200bc0150de201ec07a84f10992395c00b8ad6812f017c04b8241005202bc09a8011002a143c10a8e1e815f00a404380a9015d02ee00a8aec815f004425c80151c3e1fbc0ae40978482025a056c0c929a9025e02f8096815304d40144097802212e42788029010e04d4048c015155a519c6fc84cb0176228a045c4f1002a2ab4705946701d6045202fc1310051016e17b86e709ee042440a881710e605148c887110e1e012c37a868d0d12177c3278824808b005426584c515ad00a600a802903a900ee0188a38805300a401d804502be0f2c02b8d1d00b634cc26486791a29016e02d84cb018e29da02dc325101a34c4a8a801080af0c9437384f70212131421a86791d8e4f549a788330d1a02b407f4045807e00ee014862f0f2a21f401d880f222e011426584c90022031c25c83232a2a2baa022c4c51cdd00ee01480150076132c0638aec80770c8400a80251cfd00a627b8109005204ac06a803b0dca132417b8517102e) (ReplayFast.packedGroup 6 0x8c2a586910a69000e015802d0636057c00684cb00063adc34888770e3e3b0a001c02b000e000401481e1000a006419a8023000600542878dd904d236ec3ff80a0801b00ac0af802f1d6e21f43fc8519000e0004014800300420054287844704d20032017c007000200a40f0800500320cd4011854a805b00ac0af802d099200bc18f87ca805f001c0008029000607840028019066a008c6d1402d800e000401480031c2e00b4265802b000e000401481e1000a006419a802302be13c400180150a1e09a4440802f0a2d00b600380010052000c01f402b800e057c278800100560c9c024402b802a3ab401580490996001c0af84f1000200a400180150a1e09a473384270d5d00ae00380010052000c00a8e1880470c1c16c91af204a55c4a424019800e000401480030075004637480b90071001e0158023000e00a40088019026a00b42c48b448057008c01580070032354ca9d848d1b19008e0038d8f005600b401a80190052004418081e102be0ca424b8135006e18148d8807f0996001c0148ecd0046205c5a387830906203201bc007006a057c0088029003204d401684cb03c20ca43f4949b01f600da01ac02d000e363c0af84f10022132c0158007015e1fa428b88170f06004400380af1aa650e46b3402b805a00ac01a803d002100d6015802d0992006427a8515102e1e0c40882fd0096066c8c887db000e35dc22493c3079e1784322856500da0ed44a88d53028217dca708619107900ae01684cb003213d428a881510e6001c014801102be00140f08eb7006a0ca40118043026a2d240158b3a8087057c0038135006f20544398eb7102e1e0c5a48b3d16761e7c37982bd26822d1a01ac019005a132c27a8515102a21cc0af8eb70022001c6a183b5006a00dc0328d8e806f00a400881e1002a143c70b8227008a443201ac4cb09ea145440b8783102a21cc0038021005200d403c94f9006e538201ac8170fea1e0c40a80071a9e352c15f8d4c805b001c0108a848033001c00a8d90802f091c6034007802e001c0168029002a00440af800503c200d4766881510e6010c0298329007a1ef400c405382be00d4766881510e6010c75b881700a607e43c88693091a3692029c15f006a3b3440a887300863adc6ec4043806a057c766881510e646340088005002a010c01e8ddf22c60062021c03502be3b34410875f008607e424680151bba061470e4043802a387c0c28dde806b057c278802900220784010804300a60ca401a84c90a2a205443987bd1d6e04d45134035826a00d2029c04302be13c401080530992145440a88731d6e152a029caab001e2a72021c15f09e2008400a8a9f15e6132428a8815104246343af9163030a473a01ec02909720c043f68ecc805b00b4014832f000e0054287801102be07841808559026a00f426582f51d9a205c3c191b9114601fc8e8805300461dac0218b7680a700a48e8832f0ab2008400a850f0e2e010e0c0841906e900f6014813502be13c40108049006a132402b8514806b008451b8325022d00b600b848d000e00b401a815f1d9a132c014803d0636159c29a8121269e091c33e86130eae30ea01ec035005a005c003876b0996057c76688170f06228c03f88210ebe4644014801103c2095c27a86e7004201cc197803d009607e43ed85f10086190c32794ad00e20dbc077840529ae025201ec035005a005c003815f1d9a206c3f8881510e600440148e1b0e16122c3098deb03a210a470083a517ed00d60168007002e12340af8021005200d418d856700fa14d49a782470cfa184c3ab8a4e806b008455581f9155100b600b848d002e001c024815f1d9a205c0088005005200540168e1d1d5e18f48dc8ba5048e0b2ca1e8c3c805b00a428780150e7a057c0fc8e1f0566122c722879b1d060df48974007806a001c01e8029065200440af81e1005a132c7668023102a205c43987831d6e228c03f91d10c0a1dac09a8b4c805b0044002802903c20ca419d84f5004204d40168815015100b60108029002a21cc3de802c807b005c01a80070022057c01e8ecd0ed620544398eb7015e36ea01ec15f0022008405784470a3200be40a881710e61e0c75b80a0800f00a401a80170022057c18781e100a6132c76688170f06228c03f803d0996057c76688170f06228c9d580e5005e205400a850f0102001c2468740800f0044057802903c20c3c197828509c6143c38191e50cb21a3c0ca82370f0e10bc873911f00aa050c0034053805200440f0830f000a005c12b803500a6156409a8059221a18142e681d10552127a02cc0210052111c28c8057902a27fc519405382be00d400b803f0ace12340108ae8807f008455340378cfa184c02b4035802e012401b84cb00520054008815f09e23b3440b88210f061d7c451807f007e125c8e88605006239ac6de803523a500fe0108015015e02440c294391b7900de01480490996005c008815f061e078476688170f06228c03f8037007b47442ac82e1093a17ec0418059032a16d49f8829e806f00440af8ecd102e1e0c00a80af0062399a00bc0210052005400b87bf007a00dc27a8515102a205c41088730f061d7c01f82f502be228ca6a8eb700fe0184008804b0f2217c420691d11b3d00fe01080170f7e00dc27a8515102e464440a8873007a014c75b815e807b)))) (q (q (ReplayFast.packedGroup 6 0x4d40148057286201aa00ac031002a00a402b8007063e00ac025804d00d6140c0278003027200ec0948f9d0f1e1a0c3c180450b124404032404f8052015c00c9239016e0032026c02900ae04d4098800300ea006401d800d030a1f543c1807c809700c400a80ab00c202cca16806a8063016c0038241000604d403592b3042e01e2014c0310052010600c804a8063014c014806b006201340208006809b00c40268055005600a40358019001a1cac01691a92376219402c918d08ee492c0364031809a01540158019001a005402780070e5600b48d4864b10de4fec3ae806500622044002807f0259013e00a804d005201ac00c800d0e1227fca0280510f0200f40188005048601940f085cc809b00ac19d802900d60064006806f0d7a1cbc022800709ae013400a89ff0b121e049cf8064809b3544058823d11121e3c95991910c2e186c78b87db0aca4c74323883c805301cc014833100c603e42de802b009e01349ba813500be000a031c25d29cd00a609a800700e6018427f80030636018c3c088730e22091c014861303a200f2031c07500320034031803b00fb535403dc48d00b101ce00a81350482000a031c019026600ba020c04100c1017e123803c80b702d40304053827200ea027c2db281d013611590f1053d012e017813e809307649ac81ce806f006401740118022173c1cd838a806b1a1c26e40118b9e00441ce838f20fd004683c839722850016027804d1cb6014c02d8037001a04ec6f98e630022399c00280351b76012c728821903ba39945ba8339011d00d602d8037001a04ec55d813706662dd4047831909fa00d473240058022399c02d8037001a0ab415b8dbb181e0ccc0478245048232740028d088023016c01b800d02762aec17784fb0d02012415682b7048a09046dd8c0f193a34240088004809b11ec02d403784be013401b805a809b00340298e6300b604ec55d82450482091c64e8d09181e01347338337026e16a45ba8e65063207ba026ce6315760cec02d932b0fa61f54439878329aa39440258137009a2dd2029c49100b5013e09e805a809736ec6f98e631576016c09b8b7509da11c42c84049863650ca022c045000600b439a8054808b011470a87331c2d011639c87371d5100de09e8df2806715ec031402197b6302c57f81231821000603a803300060064000801b04820084074802880670064039402180be0acc053400d801a012c5a2400d806e01ec6a9803300a600846c08d8d0e5a3644a188d43009e35dc0068241048a4dec66a8c610c260744022403380f6354c0248a85006e00cc3c78783232250e46b38491090e36346bb892d1dca363c1138c60806701ec0198d5280f704f401b40018002051a03cc0012a150146000805080eb00042b0407380020fb2038c00123cd01be00089f280db000474a406b80022e5a032c001198101860008e7480bf0004696405b8002397a02cc0011d09015e0008dce80ab000475040538002361c01084791b19013e00084871b0d012e00081371b0d0126000813b1b0d00cea1a8d6e804300046a98d87009236443948d8f0d7a0084542824518c200cc5eb804f0096090466a404f8002354c18c8d871a8613b41568d81234e11c46bb403386320adc8d380330a0235ba025c00501864dcc8e14049809601246a9404b80021c246c3812502762a12024c241048a33546308203008b091c5eb400d9aa6003454284d10e3100160c3800503a2011416581fe800b001402482cb093e50f444e404983a2127c0c381e1002636e494b834102c643d42b881d2808b07845cc91b080870cdc9a5403f84461762002c0050e8a094c2fa403d800230ba01dc00115c100de0008d86806b469c019c31909ae0bbc9398127009e1f4a017c00102763844002813b0051008609d800101ba000401087a508fe11dc00287430e8205ec417802f0066176401a8431006e0fb4894906f073a44c201bc00108621ab414f920313ea093a01ac001235a3792017c17b039e05e40ec4005827200843d284810276006c0008561005600142e280210f4a042c28380350bd600bc2dd86010ac6490420d843d08d60232017c10b061a027c01586f9005d00d601087a50a0e0cdc374813103c20c3421b93e5023a3cea017c6390cee1e7406d402b80020372002c005004700049e840218002003409d817e8037000441a400d827600046c38139001a000c010813100022e5c00082f700350036011800d00060084017802900021bc43f586550d3a038404c830d005500be0008023001a04c400180210de21fac32a869d01c200bc2e58037006a22942698e5e806f000458d8b730fa22dfa01ac00110ca4634a1a8245195100be186875b005700040f08247093a030c6174023804200043788834804300040988b970006008c001802900020034098802100062e5c000820325190086010802b005b0004751402b801a197c003402182620082014c00125c9008e00082eb003713f400d8dce8043000c0008b9700023a8400082eb05664f3c3e9918d286a39d200cc00102fd0036006813b002b0004695400d848204e4002400780023a92002c00102763842001ce110003001c000802903c2001400c83350046057c183802b000600348dc820b10ee1d2475b8dc0801b000c264802d0056001c0af8001005207840028019066a) (ReplayFast.packedGroup 5 0x4400a85a5166208c401780ab004200b4007914a8007002c96380310d6a16440f08003003e001c013801121460e24598805d002600bca86809c800f089c3088307000e1e6c00840038be2011c00185fd24c20f941ef40038be2011c01382d700220c3c34783890cb6021400480130005002e00b80430016007201ac491090e00d47788031050e18448f48307023500d6248847b090e00c401c8035002d00e69dc8611258e4a94380829f006f21a40084035865e4c6c35d9484806722ec70a4017882a005a018c2a7048e090c643402f806a2f9c3488c3c804b00947024017802e2fca001c2d50592000a002c067000900b621280048057107c002402987260012013d2370065007e16580da80371f8400840198a622a9a00bc247047e33da00ac5ad0b4200461dc80110009003e1ab8005801e00146f3400f827a0002002c715048a3244000801500462d9c0008005066e16a419d8319002e164400c800f0fa646348b18daf0a8638f471f81ef1ab90066013830727fe00643c791b91c7d00660139163007236ba00bc001066e16a434d8e3d0032005c238801a802f009c00f80168037000434d8e3d0fa61f548c69191286a006c4968e2680370cdc2d48e2e8033000434d8e3d001e1f543c1919100320d443ed8580801f003c006401988e20002002c0051c81005e1728dae801f00040c284691c7a150c6d74005a35a001471f8001002a01a4007833b001a0c1c0b085d505460d8a007c00102762ac400b8023001e36bc5b38241005a3402007d1bb0002003c00c4017800a005c0118b68802f00141208d05003636bc10180168037000422084911c7900160008023005200145b3801b005d00a6011802b156200a471e8b6704b600be1208daf1a020914648802d840601a2014c029000100ae3dd91ac80531f0c8d64023826e000200dce3d0002096c00a40199c7211c47194005826e2d9c002801b26d20034175831900322ac200dc33b027600da00cccf51c55005609d8ab0800f1f8413c4003a67e0882000c0070052015c00a8003062a00ac00d80010de20064017803b09aa0014011824500e1008e00a80070056006c00c802f00060004006803b0052015c18a84d5000a015413980590046091c1229175007a019479e81f7221900ae00c802b0e4e00b4014805700060034017824d054a00ec8b6807a802b001c09c803b020e121401684d705fa1b94014805700561cbc02a8019001a09348d4864b10d621bc43887b90eba4dc40a8813500d60c749cf88110f9e019403f81db1ef5001e0148057000e00540368eb710fe1d7c018802900ae000c00c8185001900c6003801500da)) (q (ReplayFast.packedGroup 3 0x1c23d8487000614b4297827f0fc2002c06c807706fe00a42ab91588017425413f87e12116413c83d802b0896305a002c009000e11ec2c88003048e0014005852f20e5002e0d6847b090e14b413f87e1001600dc598400b890e09fc3f0852f0a5a1244a53840b0bae548c00a859b20ca16e405f4009800e04ec248847b090e000c004800b000a14b4843907101ae071c0dc903d211a51ec82d400b801a00242c88025043e2932004c009001a00943268c348013091c0128e150c9a0032001c003000f008c02040038046121c23d849102761644296852f0a4a147401a800b0d6a005c00191f100621c0411385d9004a) (q (ReplayFast.packedGroup 2 0x8c499483de8013000c0038491090e04ec23d8591001600240c393c9007e16742cd8756801700cc00680190f8e23247024009800e11ec2c8813b0922121c011800d00122e24744855f1b8d00260048dd715d21e4c5ce40098f8e152c2af8a32800b001c001847b090e14b40eb81d910d2006a001c0050012) (ReplayFast.packedGroup 1 0x6123c0004003800204f40018009000e04ec24880050a5a14bca5385d10092166c2d081610572)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33864 : (runProg 6 (evenMask 217) (s33864,get4 s33864 0) p33864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h56 h64 h76 h80 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,Z6616,(R u1 Z3 1)⟩,⟨Z1127,Z4706,Z1127,Z1127⟩,⟨Z1983,Z5377,Z1983,Z1983⟩,⟨Z2778,(R Z5730 u103 103),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z249 8),Z4122,(R (R Z6855 u64 64) u68 68),(R u8 Z249 8)⟩,⟨(R Z1358 u74 74),Z5121,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5457,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3005,(R Z5835 u103 103),Z3005,Z3005⟩⟩,⟨⟨(R Z534 u12 12),Z4324,Z7525,(R Z534 u12 12)⟩,⟨(R u93 Z1528 93),Z5203,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),(R (R Z5547 u56 56) u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3206,Z6050,Z3206,Z3206⟩⟩,⟨⟨Z959,Z4512,Z959,Z959⟩,⟨Z1789,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2557 113),(R (R Z5639 u56 56) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3451,Z6380,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,Z6678,(R u65 Z32 65)⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨(R u8 Z2039 8),(R Z5395 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2810 u56 56),(R (R Z5757 u56 56) u120 120),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z295 u72 72),Z4168,(R Z6909 u74 74),(R Z295 u72 72)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5138,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2306 45),Z5479,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3035,(R (R Z5863 u56 56) u120 120),Z3035,Z3035⟩⟩,⟨⟨Z724,Z4366,(R Z7622 u64 64),Z724⟩,⟨(R u29 Z1567 29),Z5220,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2471 80),Z5570,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3260,Z6114,Z3260,Z3260⟩⟩,⟨⟨Z986,Z4588,Z986,Z986⟩,⟨Z1837,(R (R Z5309 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z5658,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3498,Z6436,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R (R Z6737 u68 68) u92 92),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5077,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u109 Z2128 109),Z5419,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R (R Z5785 u56 56) u120 120),Z2942,Z2942⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4202,(R Z7120 u92 92),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1473 29),Z5164,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R (R Z5499 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3056,(R (R Z5964 u68 68) u74 74),Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4413,Z7733,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1648 80),Z5241,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2509 113),Z5593,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3315 u120 120),(R Z6168 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1004,(R Z4624 u103 103),Z1004,Z1004⟩,⟨(R u45 Z1885 45),Z5331,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2653 u56 56),(R (R (R Z5683 u56 56) u103 103) u120 120),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3581,Z6534,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3866,(R Z6810 u68 68),(R (R Z139 u68 68) u75 75)⟩,⟨Z1310,(R (R Z5098 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2205,(R (R Z5439 u56 56) u120 120),Z2205,Z2205⟩,⟨Z2984,Z5808,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z452 65),Z4252,(R (R Z7345 u75 75) u92 92),(R u65 Z452 65)⟩,⟨(R u93 Z1496 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z5525,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3100 u92 92),(R Z6010 u68 68),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z920,Z4464,(R Z7807 u64 64),Z920⟩,⟨Z1734,Z5266,Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z5615,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,(R Z6256 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u93 Z1070 93),Z4670,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,Z5357,Z1956,Z1956⟩,⟨(R u49 Z2687 49),Z5708,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3633,Z6578,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z6626 u64 64),(R u65 Z19 65)⟩,⟨Z1141,(R (R Z4712 u56 56) u120 120),Z1141,Z1141⟩,⟨Z1993,Z5381,Z1993,Z1993⟩,⟨(R Z2782 u120 120),Z5736,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u8 Z261 8),Z4132,(R Z6861 u68 68),(R u8 Z261 8)⟩,⟨Z1369,Z5125,Z1369,Z1369⟩,⟨(R u108 Z2282 108),Z5461,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3011,(R (R Z5847 u56 56) u120 120),Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4342,Z7541,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z5208,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R (R Z5555 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3211,Z6064,Z3211,Z3211⟩⟩,⟨⟨Z968,Z4536,Z968,Z968⟩,⟨Z1815,(R (R Z5294 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2577 49),Z5644,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3456,(R Z6397 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z6683,(R u1 Z37 1)⟩,⟨Z1191,Z5062,Z1191,Z1191⟩,⟨(R u8 Z2048 8),Z5403,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5762 u103 103),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4175 u56 56) u120 120),(R Z7000 u64 64),(R Z299 u72 72)⟩,⟨Z1417,Z5145,Z1417,Z1417⟩,⟨(R u109 Z2315 109),(R Z5483 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R (R Z5869 u56 56) u120 120),Z3042,Z3042⟩⟩,⟨⟨(R Z748 u16 16),Z4374,(R Z7691 u92 92),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),Z5226,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2477 80),Z5576,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3293,Z6130,Z3293,Z3293⟩⟩,⟨⟨Z991,Z4596,Z991,Z991⟩,⟨(R u108 Z1846 108),Z5314,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2615 113),Z5662,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3506,(R Z6448 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R (R Z6755 u68 68) u74 74),(R u1 Z90 1)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5082,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2146,(R Z5423 u103 103),Z2146,Z2146⟩,⟨Z2958,(R (R (R Z5792 u56 56) u103 103) u120 120),Z2958,Z2958⟩⟩,⟨⟨(R Z352 u103 103),Z4218,(R Z7151 u64 64),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),(R Z5169 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z5506,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z5978 u68 68),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4436,Z7745,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5245,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z5598,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,(R (R Z6192 u74 74) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u24 Z1008 24),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1920 u103 103),Z5337,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2664,Z5691,Z2664,Z2664⟩,⟨Z3589,Z6546,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3875,(R (R Z6829 u68 68) u92 92),(R Z165 u12 12)⟩,⟨Z1322,Z5103,Z1322,Z1322⟩,⟨(R u108 Z2217 108),Z5444,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2989,Z5814,Z2989,Z2989⟩⟩,⟨⟨Z476,Z4266,(R (R Z7387 u64 64) u75 75),Z476⟩,⟨Z1500,(R (R Z5187 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z5530,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6018 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z924,(R Z4483 u103 103),(R Z7816 u64 64),Z924⟩,⟨Z1749,Z5275,Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z5623,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R Z6276 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z5361,Z1963,Z1963⟩,⟨(R u113 Z2714 113),Z5714,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3642,Z6586,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,Z6656,(R u65 Z23 65)⟩,⟨(R Z1145 u88 88),(R (R Z4718 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2001,Z5387,Z2001,Z2001⟩,⟨(R Z2786 u120 120),(R (R Z5743 u56 56) u120 120),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z281,Z4140,(R (R Z6873 u64 64) u68 68),Z281⟩,⟨Z1382,Z5129,Z1382,Z1382⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5469 u56 56) u120 120),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3018,Z5851,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4353 u56 56) u120 120),(R Z7545 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z5212,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5560 u103 103),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3235 u64 64),Z6080,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z972,Z4545,Z972,Z972⟩,⟨Z1821,(R (R Z5299 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R (R Z5649 u56 56) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3463,Z6414,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,Z6696,(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),Z5068,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5409,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2893,(R Z5767 u103 103),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z308 8),Z4186,Z7013,(R u8 Z308 8)⟩,⟨Z1424,(R (R Z5153 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u109 Z2319 109),(R Z5487 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,Z5883,Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4392 u103 103),(R Z7706 u92 92),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1591 93),Z5230,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2481 80),(R (R Z5581 u56 56) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3300,Z6138,Z3300,Z3300⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4606 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u108 Z1855 108),Z5320,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2628,Z5669,Z2628,Z2628⟩,⟨Z3547,(R Z6510 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R (R (R Z6768 u68 68) u75 75) u92 92),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),Z5086,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2159 u44 44),Z5428,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,(R (R Z5798 u56 56) u120 120),Z2965,Z2965⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4232,(R Z7207 u74 74),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1488 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),Z5515,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u108 Z3081 108),(R Z5990 u68 68),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z883,(R (R Z4453 u56 56) u120 120),Z7761,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5254 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z5603,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,(R Z6204 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4643 u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1936,Z5343,Z1936,Z1936⟩,⟨(R Z2675 u120 120),Z5699,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3613,Z6556,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3879,(R (R Z6836 u68 68) u92 92),(R u1 Z207 1)⟩,⟨Z1329,Z5108,Z1329,Z1329⟩,⟨(R u108 Z2269 108),Z5448,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2993,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2993,Z2993⟩⟩,⟨⟨(R Z481 u12 12),Z4296,Z7495,(R Z481 u12 12)⟩,⟨(R u29 Z1504 29),Z5191,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z5535,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,(R (R Z6026 u64 64) u68 68),Z3158,Z3158⟩⟩,⟨⟨Z929,Z4494,(R Z7842 u64 64),Z929⟩,⟨Z1759,Z5279,Z1759,Z1759⟩,⟨(R u113 Z2549 113),(R Z5629 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,(R (R Z6292 u64 64) u75 75),Z3417,Z3417⟩⟩,⟨⟨(R u24 Z1098 24),Z4692,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1967,Z5368,Z1967,Z1967⟩,⟨Z2734,Z5718,Z2734,Z2734⟩,⟨Z3656,Z6596,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,Z6668,(R u65 Z27 65)⟩,⟨(R u24 Z1152 24),Z4728,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2032,(R Z5391 u103 103),Z2032,Z2032⟩,⟨Z2804,(R (R Z5749 u56 56) u120 120),Z2804,Z2804⟩⟩,⟨⟨Z291,Z4152,(R Z6890 u92 92),Z291⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z5134 u56 56) u120 120),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2298 45),(R Z5473 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3030,Z5856,Z3030,Z3030⟩⟩,⟨⟨(R Z695 u16 16),Z4358,(R Z7580 u92 92),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z5216,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5564 u103 103),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3246,Z6092,Z3246,Z3246⟩⟩,⟨⟨Z982,Z4568,Z982,Z982⟩,⟨Z1828,Z5304,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z5653,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3489,Z6426,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R Z6713 u68 68),(R u1 Z45 1)⟩,⟨(R u24 Z1202 24),Z5072,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2115 109),(R (R Z5414 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),(R (R Z5775 u56 56) u120 120),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z320,Z4196,(R Z7030 u64 64),Z320⟩,⟨(R Z1434 u12 12),Z5158,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2323 109),Z5493,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3050,(R Z5956 u68 68),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4406 u56 56) u120 120),(R (R Z7722 u64 64) u92 92),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1595 93),Z5234,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),Z5585,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3309,Z6150,Z3309,Z3309⟩⟩,⟨⟨(R u24 Z1000 24),Z4616,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1867 u68 68),Z5325,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2649 u56 56),Z5675,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3566,(R Z6525 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3857,(R Z6800 u68 68),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),Z5091,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2176 108),Z5433,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2978,Z5802,Z2978,Z2978⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4239 u56 56) u120 120),(R Z7257 u74 74),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1492 93),Z5178,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z5519,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3089,(R Z5998 u68 68),Z3089,Z3089⟩⟩,⟨⟨Z905,Z4457,(R Z7775 u64 64),Z905⟩,⟨Z1729,Z5261,Z1729,Z1729⟩,⟨(R u113 Z2521 113),(R Z5609 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,(R Z6228 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4656,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1946,Z5353,Z1946,Z1946⟩,⟨(R Z2679 u120 120),(R (R Z5703 u56 56) u120 120),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3618,(R Z6566 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3883,(R Z6842 u68 68),(R u65 Z232 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5112,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2274 108),Z5453,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2997,(R Z5831 u103 103),Z2997,Z2997⟩⟩,⟨⟨Z529,Z4314,(R Z7520 u92 92),Z529⟩,⟨(R u29 Z1508 29),Z5196,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),Z5539,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3195,(R Z6035 u74 74),Z3195,Z3195⟩⟩,⟨⟨Z933,Z4506,(R Z7848 u64 64),Z933⟩,⟨Z1763,Z5284,Z1763,Z1763⟩,⟨(R u113 Z2553 113),Z5635,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3424,Z6366,Z3424,Z3424⟩⟩,⟨⟨(R u24 Z1108 24),(R (R Z4696 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1973,Z5373,Z1973,Z1973⟩,⟨Z2768,Z5724,Z2768,Z2768⟩,⟨Z3675,Z6608,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,Z6620,(R u1 Z9 1)⟩,⟨Z1131,Z4708,Z1131,Z1131⟩,⟨Z1984,(R (R Z5378 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2779,(R Z5731 u103 103),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z250 8),Z4124,(R Z6857 u68 68),(R u8 Z250 8)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5122,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 Z2279 108),Z5458,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3006,(R Z5837 u103 103),Z3006,Z3006⟩⟩,⟨⟨(R Z536 u12 12),Z4326,Z7531,(R Z536 u12 12)⟩,⟨(R u93 Z1529 93),(R (R Z5204 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z5548,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3207,(R Z6058 u92 92),Z3207,Z3207⟩⟩,⟨⟨Z960,Z4520,Z960,Z960⟩,⟨(R Z1812 u103 103),(R Z5289 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z5641,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3452,Z6382,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,Z6680,(R u65 Z34 65)⟩,⟨Z1174,Z5059,Z1174,Z1174⟩,⟨Z2041,(R Z5396 u103 103),Z2041,Z2041⟩,⟨Z2828,Z5759,Z2828,Z2828⟩⟩,⟨⟨(R Z296 u72 72),Z4170,Z6951,(R Z296 u72 72)⟩,⟨(R Z1412 u75 75),(R Z5140 u103 103),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2312 45),Z5480,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3037,(R (R Z5864 u56 56) u120 120),Z3037,Z3037⟩⟩,⟨⟨(R Z745 u16 16),Z4368,Z7625,(R Z745 u16 16)⟩,⟨(R u29 Z1568 29),Z5221,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2473 108),Z5571,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3261,Z6118,Z3261,Z3261⟩⟩,⟨⟨Z988,(R Z4591 u103 103),Z988,Z988⟩,⟨(R Z1840 u44 44),Z5310,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2612 113),(R (R Z5659 u56 56) u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3500,Z6440,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3821,(R Z6740 u68 68),(R (R Z87 u68 68) u74 74)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5078,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2133,Z5420,Z2133,Z2133⟩,⟨Z2946,Z5786,Z2946,Z2946⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4206,(R (R Z7127 u64 64) u92 92),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1475 29),(R Z5165 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,(R (R Z5503 u56 56) u120 120),Z2329,Z2329⟩,⟨Z3061,(R (R Z5966 u68 68) u75 75),Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4414,Z7735,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5242,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2510 113),(R (R Z5594 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3316 u120 120),(R (R Z6172 u74 74) u75 75),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z1005,(R Z4627 u103 103),Z1005,Z1005⟩,⟨Z1894,(R Z5332 u103 103),Z1894,Z1894⟩,⟨(R Z2654 u56 56),(R Z5684 u103 103),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3582,Z6536,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3868,(R Z6812 u68 68),(R u8 Z148 8)⟩,⟨Z1316,Z5099,Z1316,Z1316⟩,⟨Z2209,Z5441,Z2209,Z2209⟩,⟨Z2985,(R (R Z5811 u56 56) u120 120),Z2985,Z2985⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4254,(R (R Z7347 u75 75) u92 92),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1497 93),Z5184,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z5526,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,(R Z6012 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z921,Z4466,Z7810,Z921⟩,⟨Z1735,Z5267,Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R Z5617 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R Z6260 u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z1076 93),Z4672,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,Z5358,Z1957,Z1957⟩,⟨(R u49 Z2693 49),Z5710,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3637,Z6580,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z6627 u64 64),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),(R (R Z4714 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,Z5383,Z1994,Z1994⟩,⟨(R Z2783 u120 120),Z5737,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z262 8),Z4133,(R (R Z6862 u64 64) u68 68),(R u8 Z262 8)⟩,⟨Z1370,Z5126,Z1370,Z1370⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5462,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3012,(R (R Z5848 u56 56) u120 120),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4344,Z7542,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),Z5209,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2424 109),Z5556,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3232 u64 64),Z6066,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z969,(R (R Z4538 u56 56) u120 120),Z969,Z969⟩,⟨(R Z1817 u103 103),Z5295,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),Z5645,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3458,(R Z6400 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z6684,(R u1 Z38 1)⟩,⟨Z1193,(R Z5065 u103 103),Z1193,Z1193⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5404 u56 56) u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R Z5764 u56 56) u103 103) u120 120),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z300,(R (R Z4176 u56 56) u120 120),Z7001,Z300⟩,⟨Z1418,Z5146,Z1418,Z1418⟩,⟨(R u109 Z2316 109),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R (R Z5870 u56 56) u120 120),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z758 80),Z4377,(R Z7697 u92 92),(R u80 Z758 80)⟩,⟨(R u93 Z1582 93),(R Z5227 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2478 108),(R (R Z5577 u56 56) u120 120),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3294,Z6132,Z3294,Z3294⟩⟩,⟨⟨Z992,Z4600,Z992,Z992⟩,⟨(R u108 Z1849 108),Z5315,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2616 113),(R Z5664 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3519,(R Z6496 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R (R Z6756 u68 68) u74 74),(R u1 Z91 1)⟩,⟨Z1254,Z5083,Z1254,Z1254⟩,⟨Z2156,Z5424,Z2156,Z2156⟩,⟨Z2959,(R Z5793 u103 103),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z354 8),(R Z4222 u103 103),(R Z7162 u64 64),(R u8 Z354 8)⟩,⟨(R u93 Z1485 93),(R Z5170 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z5507,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z5980 u68 68),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4448,Z7746,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5247,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z5599,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3323,(R Z6194 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z1009,(R (R (R Z4635 u56 56) u103 103) u120 120),Z1009,Z1009⟩,⟨Z1924,Z5338,Z1924,Z1924⟩,⟨Z2669,Z5693,Z2669,Z2669⟩,⟨Z3591,Z6548,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3876,(R (R Z6830 u68 68) u92 92),Z194⟩,⟨Z1323,Z5104,Z1323,Z1323⟩,⟨(R u108 Z2218 108),Z5445,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2990,Z5815,Z2990,Z2990⟩⟩,⟨⟨Z478,Z4276,(R Z7390 u75 75),Z478⟩,⟨(R u29 Z1501 29),(R (R Z5188 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z5531,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6020 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z925,Z4486,(R Z7817 u64 64),Z925⟩,⟨Z1751,Z5276,Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z5624,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,(R Z6280 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z1091,(R (R Z4680 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1964,Z5362,Z1964,Z1964⟩,⟨(R u113 Z2719 113),Z5715,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3645,Z6588,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z6660,(R u65 Z24 65)⟩,⟨Z1146,(R (R Z4719 u56 56) u120 120),Z1146,Z1146⟩,⟨Z2002,Z5388,Z2002,Z2002⟩,⟨Z2787,Z5744,Z2787,Z2787⟩⟩,⟨⟨Z282,Z4142,(R Z6876 u68 68),Z282⟩,⟨Z1383,Z5131,Z1383,Z1383⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5470,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3023,Z5852,Z3023,Z3023⟩⟩,⟨⟨Z671,(R (R Z4354 u56 56) u120 120),(R Z7556 u64 64),Z671⟩,⟨Z1553,Z5213,Z1553,Z1553⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5561 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3242,Z6082,Z3242,Z3242⟩⟩,⟨⟨Z979,Z4547,Z979,Z979⟩,⟨Z1822,Z5301,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z5650,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,Z6416,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,Z6704,(R u1 Z42 1)⟩,⟨(R Z1198 u88 88),(R (R Z5069 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5411,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u49 Z2895 49),(R (R Z5770 u56 56) u120 120),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z309 8),Z4188,Z7014,(R u8 Z309 8)⟩,⟨Z1426,Z5154,Z1426,Z1426⟩,⟨(R u109 Z2320 109),(R (R Z5490 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,(R Z5890 u75 75),Z3047,Z3047⟩⟩,⟨⟨(R u80 Z806 80),Z4394,(R Z7709 u92 92),(R u80 Z806 80)⟩,⟨(R u93 Z1592 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),(R (R Z5582 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3302,Z6140,Z3302,Z3302⟩⟩,⟨⟨Z997,(R (R Z4607 u56 56) u120 120),Z997,Z997⟩,⟨Z1856,Z5322,Z1856,Z1856⟩,⟨Z2642,Z5671,Z2642,Z2642⟩,⟨Z3555,(R Z6512 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3852,(R (R Z6773 u68 68) u75 75),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),Z5087,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2164 108),Z5429,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2970,Z5799,Z2970,Z2970⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4234,(R (R Z7240 u74 74) u92 92),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1489 93),Z5175,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z5516,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3083,(R Z5992 u68 68),Z3083,Z3083⟩⟩,⟨⟨Z894,(R (R Z4454 u56 56) u120 120),(R Z7762 u64 64),Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5255,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z5604 u56 56) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,(R Z6212 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4644 u103 103),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1937,Z5345,Z1937,Z1937⟩,⟨(R Z2676 u120 120),Z5700,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3614,Z6558,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3880,(R (R (R Z6838 u64 64) u68 68) u92 92),(R u65 Z221 65)⟩,⟨Z1330,Z5109,Z1330,Z1330⟩,⟨(R u108 Z2270 108),(R (R Z5450 u56 56) u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2994,(R Z5827 u103 103),Z2994,Z2994⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4298 u56 56) u120 120),(R Z7500 u64 64),(R Z483 u12 12)⟩,⟨(R u29 Z1505 29),Z5192,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),Z5536,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3180 u64 64),(R (R Z6028 u64 64) u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z930,Z4496,Z7844,Z930⟩,⟨Z1760,Z5280,Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R Z5630 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3418,(R Z6358 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u24 Z1099 24),(R (R Z4693 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1969,(R (R Z5369 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2754,(R (R Z5721 u56 56) u120 120),Z2754,Z2754⟩,⟨Z3665,(R Z6598 u64 64),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R Z6670 u64 64),(R u65 Z28 65)⟩,⟨(R u24 Z1154 24),Z4730,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u8 Z2034 8),(R Z5392 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2805,Z5750,Z2805,Z2805⟩⟩,⟨⟨Z292,Z4156,Z6893,Z292⟩,⟨(R Z1408 u92 92),Z5135,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z5474,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3031,(R (R Z5857 u56 56) u120 120),Z3031,Z3031⟩⟩,⟨⟨Z696,Z4360,(R Z7582 u92 92),Z696⟩,⟨(R u29 Z1557 29),Z5217,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5565 u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3254,Z6096,Z3254,Z3254⟩⟩,⟨⟨Z983,(R (R Z4575 u56 56) u120 120),Z983,Z983⟩,⟨Z1830,Z5306,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z5654,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3493,Z6428,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z61,Z3811,(R Z6723 u68 68),Z61⟩,⟨(R u24 Z1203 24),Z5073,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2116 109),Z5415,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R (R Z5779 u56 56) u120 120),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z340,Z4197,(R Z7036 u64 64),Z340⟩,⟨(R Z1437 u12 12),(R (R Z5161 u56 56) u120 120),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2324 109),(R (R Z5495 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R Z5958 u68 68),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4408 u56 56) u120 120),(R Z7725 u92 92),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1606,Z5235,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z5586,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3311 u120 120),Z6154,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u24 Z1001 24),Z4618,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1871,Z5326,Z1871,Z1871⟩,⟨(R Z2650 u56 56),(R (R Z5676 u56 56) u120 120),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3569,(R Z6526 u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R Z6803 u68 68),(R u65 Z126 65)⟩,⟨(R u93 Z1299 93),Z5093,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2187 u74 74),Z5434,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2979,(R (R Z5803 u56 56) u120 120),Z2979,Z2979⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4240 u56 56) u120 120),(R (R Z7271 u64 64) u74 74),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z5521,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u108 Z3090 108),(R Z6000 u68 68),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z906,Z4460,(R Z7786 u64 64),Z906⟩,⟨Z1730,Z5262,Z1730,Z1730⟩,⟨Z2522,Z5610,Z2522,Z2522⟩,⟨Z3335,(R (R Z6232 u64 64) u74 74),Z3335,Z3335⟩⟩,⟨⟨Z1042,(R (R Z4659 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1948,Z5354,Z1948,Z1948⟩,⟨(R Z2680 u120 120),(R (R Z5704 u56 56) u120 120),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3619,(R Z6568 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3884,(R (R Z6847 u64 64) u68 68),(R u65 Z233 65)⟩,⟨(R Z1355 u92 92),Z5113,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5454,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2998,(R (R (R Z5832 u56 56) u103 103) u120 120),Z2998,Z2998⟩⟩,⟨⟨Z530,Z4318,(R (R Z7521 u64 64) u92 92),Z530⟩,⟨(R u29 Z1509 29),Z5197,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z5540,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3198,(R Z6036 u74 74),Z3198,Z3198⟩⟩,⟨⟨Z934,Z4507,(R Z7852 u64 64),Z934⟩,⟨Z1765,(R Z5285 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z5636,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3427,Z6370,Z3427,Z3427⟩⟩,⟨⟨(R u24 Z1109 24),Z4700,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1974,(R Z5374 u103 103),Z1974,Z1974⟩,⟨Z2769,(R Z5725 u103 103),Z2769,Z2769⟩,⟨Z3677,Z6610,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3715,Z6624,(R u1 Z15 1)⟩,⟨Z1138,(R (R Z4710 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1987,Z5379,Z1987,Z1987⟩,⟨Z2780,(R (R Z5734 u56 56) u120 120),Z2780,Z2780⟩⟩,⟨⟨Z255,Z4128,(R Z6858 u68 68),Z255⟩,⟨Z1360,(R (R Z5123 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u108 Z2280 108),Z5459,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3007,(R (R Z5843 u56 56) u120 120),Z3007,Z3007⟩⟩,⟨⟨Z618,Z4328,Z7533,Z618⟩,⟨(R u93 Z1530 93),Z5205,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z5549,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3208,(R Z6060 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z962,(R Z4523 u103 103),Z962,Z962⟩,⟨(R Z1813 u103 103),(R Z5290 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,Z5642,Z2575,Z2575⟩,⟨Z3454,Z6386,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z6681,Z35⟩,⟨Z1186,Z5060,Z1186,Z1186⟩,⟨(R u8 Z2043 8),(R (R Z5399 u56 56) u120 120),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2831,Z5760,Z2831,Z2831⟩⟩,⟨⟨(R Z297 u72 72),Z4172,Z6963,(R Z297 u72 72)⟩,⟨Z1414,Z5141,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R Z5481 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,(R (R Z5865 u56 56) u120 120),Z3038,Z3038⟩⟩,⟨⟨(R Z746 u16 16),Z4370,(R Z7688 u92 92),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),Z5222,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z5573 u56 56) u120 120),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3263,(R Z6126 u92 92),Z3263,Z3263⟩⟩,⟨⟨Z989,(R Z4592 u103 103),Z989,Z989⟩,⟨(R Z1843 u44 44),Z5311,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2613 113),Z5660,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3503,Z6444,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z6747 u64 64) u68 68),Z88⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5079,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2136,Z5421,Z2136,Z2136⟩,⟨Z2952,Z5788,Z2952,Z2952⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4212,Z7146,(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1476 29),(R Z5167 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),(R (R Z5504 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,(R (R Z5968 u68 68) u75 75),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4418,(R Z7740 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5243 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z5595,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,(R Z6178 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4628 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z1905 109),Z5333,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2662,(R Z5685 u103 103),Z2662,Z2662⟩,⟨Z3585,Z6538,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3873,(R Z6816 u68 68),(R u8 Z154 8)⟩,⟨Z1317,Z5100,Z1317,Z1317⟩,⟨(R Z2210 u44 44),Z5442,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2987,(R (R Z5812 u56 56) u120 120),Z2987,Z2987⟩⟩,⟨⟨Z465,Z4258,(R (R (R Z7352 u64 64) u75 75) u92 92),Z465⟩,⟨(R u93 Z1498 93),Z5185,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),(R (R Z5528 u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6014 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z922,Z4476,(R Z7811 u64 64),Z922⟩,⟨Z1736,(R Z5269 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z5618,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,(R Z6264 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u93 Z1077 93),Z4676,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,(R (R Z5359 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z5712,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3639,Z6582,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z6628 u64 64),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),(R (R Z4715 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,Z5384,Z1996,Z1996⟩,⟨(R Z2784 u120 120),(R (R Z5739 u56 56) u120 120),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u8 Z263 8),Z4134,(R Z6871 u68 68),(R u8 Z263 8)⟩,⟨Z1376,Z5127,Z1376,Z1376⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5463,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3016,(R (R Z5849 u56 56) u120 120),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4345,Z7543,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5210,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2433 u103 103),Z5557,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3233 u64 64),Z6068,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4539 u56 56) u120 120),Z970,Z970⟩,⟨Z1818,Z5296,Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R (R Z5647 u56 56) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3460,(R Z6408 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R Z6688 u64 64),(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),Z5066,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5407,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z5765 u103 103),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z302 8),Z4180,Z7010,(R u8 Z302 8)⟩,⟨Z1420,Z5147,Z1420,Z1420⟩,⟨(R u109 Z2317 109),(R Z5485 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R (R Z5871 u56 56) u120 120),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z759 80),Z4382,(R Z7699 u92 92),(R u80 Z759 80)⟩,⟨(R u93 Z1583 93),Z5228,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5578,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3296,Z6134,Z3296,Z3296⟩⟩,⟨⟨(R u24 Z994 24),Z4602,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1850,Z5316,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z5666,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3524,(R Z6500 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R (R Z6758 u68 68) u74 74),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R (R Z5084 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2157 u44 44),Z5425,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2962,(R Z5794 u103 103),Z2962,Z2962⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4224 u103 103),Z7165,(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1486 93),(R Z5171 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z5508,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3079,(R (R Z5986 u68 68) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4450,(R Z7747 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5249,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5600 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,(R Z6196 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z1019,(R (R (R Z4636 u56 56) u103 103) u120 120),Z1019,Z1019⟩,⟨Z1930,Z5339,Z1930,Z1930⟩,⟨Z2670,(R (R Z5694 u56 56) u120 120),Z2670,Z2670⟩,⟨Z3595,Z6550,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3877,(R (R Z6831 u68 68) u92 92),(R u1 Z195 1)⟩,⟨Z1326,Z5106,Z1326,Z1326⟩,⟨(R u108 Z2223 108),(R Z5446 u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2991,Z5816,Z2991,Z2991⟩⟩,⟨⟨Z479,Z4280,(R Z7490 u92 92),Z479⟩,⟨(R u29 Z1502 29),(R (R Z5189 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2381,Z5533,Z2381,Z2381⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6022 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z926,Z4488,Z7835,Z926⟩,⟨Z1755,(R Z5277 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z5627 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3395,(R Z6286 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z1095,Z4684,Z1095,Z1095⟩,⟨Z1965,Z5363,Z1965,Z1965⟩,⟨(R u113 Z2720 113),Z5716,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3649,Z6592,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z6664,(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),(R (R Z4720 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2003,Z5389,Z2003,Z2003⟩,⟨Z2801,(R (R Z5747 u56 56) u120 120),Z2801,Z2801⟩⟩,⟨⟨Z283,Z4144,(R (R Z6882 u64 64) u68 68),Z283⟩,⟨Z1401,Z5132,Z1401,Z1401⟩,⟨(R u108 Z2289 108),Z5471,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3026,(R (R Z5853 u56 56) u120 120),Z3026,Z3026⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4355 u56 56) u120 120),Z7559,(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5214 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z5562 u56 56) u103 103) u120 120),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3244,Z6084,Z3244,Z3244⟩⟩,⟨⟨Z980,(R Z4558 u103 103),Z980,Z980⟩,⟨Z1824,Z5302,Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z5651,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3465,Z6418,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R Z6708 u64 64),(R u1 Z43 1)⟩,⟨(R Z1199 u88 88),Z5070,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z5412 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z5772,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4190,(R Z7015 u64 64),(R u8 Z310 8)⟩,⟨Z1428,Z5155,Z1428,Z1428⟩,⟨(R u109 Z2321 109),Z5491,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3048,Z5942,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4396,(R Z7710 u92 92),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1593 93),Z5232,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),(R (R Z5583 u56 56) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3303,Z6146,Z3303,Z3303⟩⟩,⟨⟨Z998,(R (R Z4608 u56 56) u120 120),Z998,Z998⟩,⟨(R u108 Z1858 108),(R (R Z5323 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2644,(R Z5672 u103 103),Z2644,Z2644⟩,⟨Z3563,(R Z6520 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R (R Z6795 u68 68) u92 92),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),Z5088,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2165 108),Z5430,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2973,Z5800,Z2973,Z2973⟩⟩,⟨⟨(R u8 Z366 8),Z4236,(R Z7248 u74 74),(R u8 Z366 8)⟩,⟨(R u93 Z1490 93),Z5176,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R (R Z5517 u56 56) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u108 Z3084 108),(R Z5994 u68 68),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z903,(R (R Z4455 u56 56) u120 120),(R Z7767 u64 64),Z903⟩,⟨Z1712,Z5256,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z5605,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3330,(R Z6216 u74 74),Z3330,Z3330⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4648 u103 103),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1940,Z5347,Z1940,Z1940⟩,⟨(R Z2677 u120 120),Z5701,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3615,Z6560,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3881,(R Z6839 u68 68),(R u65 Z226 65)⟩,⟨Z1342,Z5110,Z1342,Z1342⟩,⟨(R u108 Z2271 108),Z5451,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2995,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2995,Z2995⟩⟩,⟨⟨Z524,(R (R Z4300 u56 56) u120 120),(R Z7514 u92 92),Z524⟩,⟨(R u29 Z1506 29),Z5193,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z5537,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3181 u64 64),Z6030,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z931,(R (R Z4498 u56 56) u120 120),Z7846,Z931⟩,⟨Z1761,(R (R Z5281 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z5633,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3420,(R Z6360 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z1102,(R (R Z4694 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1971,Z5370,Z1971,Z1971⟩,⟨(R Z2756 u56 56),Z5722,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3668,(R Z6600 u64 64),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R Z6672 u64 64),(R u65 Z29 65)⟩,⟨(R u24 Z1155 24),Z4732,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2035,(R (R (R Z5393 u56 56) u103 103) u120 120),Z2035,Z2035⟩,⟨Z2807,Z5751,Z2807,Z2807⟩⟩,⟨⟨Z293,Z4162,(R Z6900 u64 64),Z293⟩,⟨(R (R Z1409 u75 75) u92 92),Z5136,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2302 45),(R (R Z5477 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3032,(R (R Z5858 u56 56) u120 120),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z712 80),Z4362,(R (R Z7587 u64 64) u92 92),(R u80 Z712 80)⟩,⟨(R u29 Z1565 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z5568 u56 56) u120 120),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3258,(R Z6100 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z984,(R (R Z4576 u56 56) u120 120),Z984,Z984⟩,⟨Z1831,(R (R Z5307 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2603 113),(R Z5655 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,Z6430,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R Z6728 u68 68),(R u65 Z67 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5074,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2121 109),Z5416,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R (R Z5783 u56 56) u120 120),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z343,Z4198,Z7087,Z343⟩,⟨(R u29 Z1468 29),Z5162,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z5496,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R Z5960 u68 68),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4410,(R (R Z7731 u64 64) u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5238,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z5588,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3313,Z6156,Z3313,Z3313⟩⟩,⟨⟨(R u24 Z1002 24),Z4620,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 Z1873 45),Z5328,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2651 u56 56),Z5679,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3572,(R Z6528 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R (R Z6805 u64 64) u68 68),(R u65 Z127 65)⟩,⟨Z1304,(R Z5094 u103 103),Z1304,Z1304⟩,⟨Z2189,(R Z5435 u103 103),Z2189,Z2189⟩,⟨Z2982,Z5806,Z2982,Z2982⟩⟩,⟨⟨Z406,Z4246,(R Z7285 u74 74),Z406⟩,⟨(R u93 Z1494 93),Z5180,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z5523,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u108 Z3092 108),(R Z6006 u68 68),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z907,Z4462,Z7789,Z907⟩,⟨Z1731,(R (R Z5264 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R (R Z5613 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,(R Z6244 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4660 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1953,(R Z5355 u103 103),Z1953,Z1953⟩,⟨Z2681,Z5706,Z2681,Z2681⟩,⟨Z3620,Z6570,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z244,Z3885,(R Z6848 u68 68),Z244⟩,⟨(R (R Z1356 u74 74) u92 92),Z5114,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2276 108),Z5455,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2999,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2999,Z2999⟩⟩,⟨⟨Z531,Z4320,Z7522,Z531⟩,⟨(R u29 Z1510 29),Z5198,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),Z5541,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3199,(R Z6038 u75 75),Z3199,Z3199⟩⟩,⟨⟨Z936,Z4508,Z936,Z936⟩,⟨Z1770,(R Z5286 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2555 113),Z5637,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3428,Z6372,Z3428,Z3428⟩⟩,⟨⟨(R u24 Z1111 24),Z4702,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1975,Z5375,Z1975,Z1975⟩,⟨Z2770,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2770,Z2770⟩,⟨Z3680,Z6612,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z6625 u64 64),(R u1 Z18 1)⟩,⟨Z1140,(R (R Z4711 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1989,Z5380,Z1989,Z1989⟩,⟨(R Z2781 u120 120),Z5735,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u8 Z258 8),Z4130,(R Z6860 u68 68),(R u8 Z258 8)⟩,⟨Z1368,Z5124,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z5460 u56 56) u120 120),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3009,Z5844,Z3009,Z3009⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4336,Z7540,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z5207,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z5552,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3209,Z6062,Z3209,Z3209⟩⟩,⟨⟨Z967,Z4531,Z967,Z967⟩,⟨(R Z1814 u103 103),(R Z5291 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z5643 u56 56) u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,Z6392,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,Z6682,(R u1 Z36 1)⟩,⟨Z1190,Z5061,Z1190,Z1190⟩,⟨(R u8 Z2045 8),Z5401,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5761 u103 103),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z298,(R (R Z4174 u56 56) u120 120),(R Z6984 u92 92),Z298⟩,⟨Z1415,(R (R Z5144 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u109 Z2314 109),(R Z5482 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z5866,Z3041,Z3041⟩⟩,⟨⟨(R Z747 u16 16),Z4373,(R Z7689 u92 92),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z5224,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2476 80),Z5574,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3291,(R Z6128 u92 92),Z3291,Z3291⟩⟩,⟨⟨(R u24 Z990 24),Z4594,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1845,Z5312,Z1845,Z1845⟩,⟨(R u113 Z2614 113),Z5661,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3505,(R Z6445 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3824,(R (R Z6754 u68 68) u74 74),(R u1 Z89 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5081,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2145,Z5422,Z2145,Z2145⟩,⟨Z2953,(R Z5789 u103 103),Z2953,Z2953⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4216,Z7150,(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1483 29),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R (R Z5505 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z5974 u68 68),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4420,Z7742,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5244,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z5596,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,(R Z6180 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4632 u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1906 109),(R (R Z5336 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2663,(R (R Z5689 u56 56) u120 120),Z2663,Z2663⟩,⟨Z3586,Z6540,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3874,(R (R Z6817 u64 64) u68 68),(R u8 Z160 8)⟩,⟨Z1321,Z5101,Z1321,Z1321⟩,⟨(R Z2212 u44 44),Z5443,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2988,(R (R Z5813 u56 56) u120 120),Z2988,Z2988⟩⟩,⟨⟨Z466,Z4262,(R (R Z7376 u64 64) u75 75),Z466⟩,⟨(R u93 Z1499 93),Z5186,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z5529,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6016 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z923,Z4478,(R Z7814 u64 64),Z923⟩,⟨Z1737,(R (R Z5273 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2528 49),(R (R Z5621 u56 56) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3355,(R Z6272 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4677 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,Z5360,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R (R Z5713 u56 56) u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3641,Z6584,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z6654,(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),(R (R Z4716 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1999,(R (R Z5386 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2785,Z5740,Z2785,Z2785⟩⟩,⟨⟨Z267,Z4136,(R Z6872 u68 68),Z267⟩,⟨Z1380,Z5128,Z1380,Z1380⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5465 u103 103),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3017,Z5850,Z3017,Z3017⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4350,Z7544,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z5211,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z5558,Z2435,Z2435⟩,⟨(R Z3234 u64 64),Z6070,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z971,(R (R Z4540 u56 56) u120 120),Z971,Z971⟩,⟨Z1819,Z5298,Z1819,Z1819⟩,⟨(R u49 Z2586 49),(R (R Z5648 u56 56) u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3462,Z6412,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z6692,(R u1 Z40 1)⟩,⟨(R Z1196 u88 88),Z5067,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5408 u56 56) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2839 u103 103),(R Z5766 u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z305 8),Z4184,Z7011,(R u8 Z305 8)⟩,⟨Z1422,(R Z5149 u103 103),Z1422,Z1422⟩,⟨(R u109 Z2318 109),(R Z5486 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,Z5872,Z3045,Z3045⟩⟩,⟨⟨(R Z776 u75 75),Z4386,(R (R Z7704 u64 64) u92 92),(R Z776 u75 75)⟩,⟨(R u93 Z1590 93),Z5229,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5580,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3297,Z6136,Z3297,Z3297⟩⟩,⟨⟨(R u24 Z995 24),Z4604,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u108 Z1852 108),Z5317,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2626,(R (R Z5668 u56 56) u120 120),Z2626,Z2626⟩,⟨Z3540,(R Z6504 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3843,(R (R (R Z6763 u64 64) u68 68) u74 74),(R u1 Z99 1)⟩,⟨Z1278,Z5085,Z1278,Z1278⟩,⟨(R Z2158 u44 44),(R (R Z5427 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2964,(R Z5795 u103 103),Z2964,Z2964⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4226,(R Z7172 u64 64),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1487 93),Z5173,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R Z5513 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,(R (R Z5988 u68 68) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4452,(R Z7758 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5253,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z5601,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,(R Z6200 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4640 u103 103),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1934,Z5342,Z1934,Z1934⟩,⟨Z2674,(R (R Z5698 u56 56) u120 120),Z2674,Z2674⟩,⟨Z3596,Z6552,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3878,(R (R Z6833 u68 68) u92 92),(R u1 Z201 1)⟩,⟨Z1327,(R Z5107 u103 103),Z1327,Z1327⟩,⟨(R Z2241 u75 75),Z5447,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2992,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2992,Z2992⟩⟩,⟨⟨(R Z480 u12 12),Z4288,Z7493,(R Z480 u12 12)⟩,⟨(R u29 Z1503 29),Z5190,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R Z5534 u103 103),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6024 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z927,Z4492,(R Z7841 u64 64),Z927⟩,⟨Z1756,Z5278,Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3413,(R Z6288 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u24 Z1096 24),Z4687,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1966,Z5366,Z1966,Z1966⟩,⟨Z2731,(R Z5717 u103 103),Z2731,Z2731⟩,⟨Z3651,Z6594,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z6666,(R u65 Z26 65)⟩,⟨Z1148,Z4724,Z1148,Z1148⟩,⟨Z2030,(R Z5390 u103 103),Z2030,Z2030⟩,⟨Z2802,(R (R Z5748 u56 56) u120 120),Z2802,Z2802⟩⟩,⟨⟨Z290,Z4148,(R (R Z6883 u64 64) u68 68),Z290⟩,⟨Z1404,Z5133,Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z5472,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3029,Z5854,Z3029,Z3029⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4356 u56 56) u120 120),(R Z7566 u64 64),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z5215,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5563 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3245,Z6090,Z3245,Z3245⟩⟩,⟨⟨Z981,(R Z4560 u103 103),Z981,Z981⟩,⟨Z1825,(R (R Z5303 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2590 49),Z5652,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,Z6420,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R Z6712 u64 64),(R u1 Z44 1)⟩,⟨Z1200,Z5071,Z1200,Z1200⟩,⟨(R u109 Z2110 109),(R (R Z5413 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z5773,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z318,Z4194,Z7029,Z318⟩,⟨Z1431,Z5156,Z1431,Z1431⟩,⟨(R u109 Z2322 109),Z5492,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,(R Z5954 u68 68),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4402,(R (R Z7711 u64 64) u92 92),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1594 93),Z5233,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),Z5584,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3306,Z6148,Z3306,Z3306⟩⟩,⟨⟨Z999,Z4612,Z999,Z999⟩,⟨(R u108 Z1861 108),Z5324,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2648,Z5673,Z2648,Z2648⟩,⟨Z3564,(R Z6524 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3855,(R Z6798 u68 68),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),Z5090,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2174 108),Z5432,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2976,Z5801,Z2976,Z2976⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4238 u56 56) u120 120),(R Z7249 u74 74),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1491 93),Z5177,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z5518,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u108 Z3086 108),(R Z5996 u68 68),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z904,(R (R Z4456 u56 56) u120 120),Z7770,Z904⟩,⟨Z1723,(R Z5260 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2520 113),Z5606,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3331,(R Z6224 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4652,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1943,(R (R Z5348 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2678,(R (R Z5702 u56 56) u120 120),Z2678,Z2678⟩,⟨Z3616,Z6564,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3882,(R Z6840 u68 68),(R u65 Z227 65)⟩,⟨Z1351,(R (R Z5111 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5452,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2996,(R Z5829 u103 103),Z2996,Z2996⟩⟩,⟨⟨Z525,Z4310,(R Z7516 u92 92),Z525⟩,⟨(R u29 Z1507 29),Z5194,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),(R (R Z5538 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3182 u64 64),(R Z6034 u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z932,Z4504,(R Z7847 u64 64),Z932⟩,⟨Z1762,Z5283,Z1762,Z1762⟩,⟨(R u113 Z2552 113),(R (R Z5634 u56 56) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3422,Z6362,Z3422,Z3422⟩⟩,⟨⟨(R u24 Z1107 24),(R (R Z4695 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1972,Z5371,Z1972,Z1972⟩,⟨(R Z2757 u56 56),Z5723,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3672,Z6606,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,Z6676,(R u65 Z30 65)⟩,⟨(R u24 Z1158 24),Z5057,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u8 Z2037 8),(R Z5394 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R Z2809 u56 56),Z5752,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4164,(R Z6903 u74 74),(R Z294 u72 72)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5137,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2303 45),Z5478,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3034,(R (R Z5859 u56 56) u120 120),Z3034,Z3034⟩⟩,⟨⟨(R Z722 u74 74),Z4364,(R Z7611 u64 64),(R Z722 u74 74)⟩,⟨(R u29 Z1566 29),Z5219,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2470 80),Z5569,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3259,(R Z6102 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z985,Z4580,Z985,Z985⟩,⟨Z1834,(R (R Z5308 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z5656,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3496,Z6432,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R (R Z6730 u64 64) u68 68),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5076,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2122 109),Z5417,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),(R (R Z5784 u56 56) u120 120),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4200,(R Z7106 u64 64),(R Z347 u72 72)⟩,⟨(R u29 Z1472 29),Z5163,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),Z5498,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,(R (R Z5962 u68 68) u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4412,(R (R Z7732 u64 64) u92 92),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1642 80),(R Z5239 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2508 113),(R Z5590 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3314 u120 120),Z6160,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z1003,(R Z4623 u103 103),Z1003,Z1003⟩,⟨(R u45 Z1879 45),Z5330,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2652,(R Z5681 u103 103),Z2652,Z2652⟩,⟨Z3575,(R (R Z6532 u64 64) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R (R Z6807 u68 68) u92 92),(R u65 Z130 65)⟩,⟨Z1307,Z5095,Z1307,Z1307⟩,⟨Z2204,Z5437,Z2204,Z2204⟩,⟨Z2983,(R (R Z5807 u56 56) u120 120),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z408 1),Z4250,(R Z7312 u75 75),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5182,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R Z5524 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u108 Z3095 108),(R Z6008 u68 68),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z908,Z4463,Z7792,Z908⟩,⟨Z1733,Z5265,Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z5614,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,(R (R Z6252 u75 75) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z1065,Z4668,Z1065,Z1065⟩,⟨Z1954,Z5356,Z1954,Z1954⟩,⟨(R u49 Z2682 49),Z5707,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3632,Z6572,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z247,Z3886,(R Z6850 u68 68),Z247⟩,⟨(R (R Z1357 u74 74) u92 92),Z5117,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5456 u103 103),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3000,(R (R (R Z5834 u56 56) u103 103) u120 120),Z3000,Z3000⟩⟩,⟨⟨(R Z533 u12 12),Z4322,Z7523,(R Z533 u12 12)⟩,⟨(R u93 Z1527 93),Z5199,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2396 45),(R Z5543 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3205,(R Z6040 u75 75),Z3205,Z3205⟩⟩,⟨⟨Z941,Z4510,Z941,Z941⟩,⟨Z1788,(R Z5287 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2556 113),Z5638,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3430,Z6379,Z3430,Z3430⟩⟩,⟨⟨Z1114,Z4704,Z1114,Z1114⟩,⟨Z1976,Z5376,Z1976,Z1976⟩,⟨Z2777,(R Z5729 u103 103),Z2777,Z2777⟩,⟨Z3684,Z6614,Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33864 ok33864)
