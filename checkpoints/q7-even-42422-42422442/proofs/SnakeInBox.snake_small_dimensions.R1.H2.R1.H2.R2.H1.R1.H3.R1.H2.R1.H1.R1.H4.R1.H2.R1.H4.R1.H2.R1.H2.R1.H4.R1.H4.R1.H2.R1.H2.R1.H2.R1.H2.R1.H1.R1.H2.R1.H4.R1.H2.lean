import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s37718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753864851644) (lf 114360350015526) (lf 57349)) (node (lf 119307280507017) (lf 131952938606636) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558569) (lf 1080962877084827676) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401685) (lf 8265105227498765598796) (lf 5973401685) (lf 5973401685))) (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 8560262142076933308496) (lf 79791760605864921497911300)) (node (lf 99517413499013) (lf 6715299469142098378768) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 7527136360068471586846) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 972862741596012564) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7527046286980976582788) (lf 3375457) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1044936279962452104) (lf 7379517363785671557136) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027399365) (lf 1080959579623637036) (lf 14027399365) (lf 14027399365)) (node (lf 1958119) (lf 936856482887630916) (lf 1958119) (lf 1958119))) (node (node (lf 83417800140907063963435012) (lf 83568521404440) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 7527091320773662916632) (lf 12148170899) (lf 12148170899)) (node (lf 1958031) (lf 1080981569990737966) (lf 1958031) (lf 1958031)) (node (lf 16040911023) (lf 114358605185036) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335443) (lf 17248821441) (lf 17181376568) (lf 1335443)) (node (lf 1302683) (lf 819754092724666420) (lf 1302683) (lf 1302683)) (node (lf 101717107974313) (lf 1080973872201269276) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973286937) (lf 747682759421771784) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187435657) (lf 3375413) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005338443943) (lf 8264843985735028801552) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564855) (lf 6420241649148895789096) (lf 1564855) (lf 1564855)) (node (lf 843811) (lf 11007123492) (lf 843811) (lf 843811))) (node (node (lf 96217938911371) (lf 3309933) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926403915789) (lf 1080976070419251216) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 864785692092792876) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110232232) (lf 1098992668690514000) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 17044108140563) (lf 85767544659996) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973740181) (lf 1008889885857841176) (lf 101716973740181) (lf 101716973740181)) (node (lf 16175079633) (lf 7896125296833490157620) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837136) (lf 114358739402766) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 134154915053656) (lf 13221568645)) (node (lf 34636696838159) (lf 131953610481718) (lf 34636696838159) (lf 34636696838159)) (node (lf 499739) (lf 1080956280149180446) (lf 499739) (lf 499739)) (node (lf 1007711) (lf 747682759690207244) (lf 1007711) (lf 1007711))) (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 57727112241189) (lf 6715371526736136437776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 1080959579355201576) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 16510050422) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361882121) (lf 3416479) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449468971) (lf 7084261376612771282968) (lf 7449468971) (lf 7449468971)) (node (lf 59928551661581) (lf 1080987067414741036) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 81372987424776) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171548823) (lf 900809546275553310) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 6346436651858344083484) (lf 1499191) (lf 1499191)) (node (lf 133055269986450) (lf 7896125297933001785398) (lf 133055269986450) (lf 133055269986450)) (node (lf 134706416615604) (lf 134150351650836) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 10134560903) (lf 3211543) (lf 1153012775078117412) (lf 10134560903)) (node (lf 1400995) (lf 131955086876748) (lf 1400995) (lf 1400995)) (node (lf 1400987) (lf 783713202218582046) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 828747553117241358) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835723) (lf 3244369) (lf 112711552835723) (lf 112711552835723)) (node (lf 57728185999369) (lf 1080958478232944656) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909065) (lf 1080973873006575656) (lf 15503909065) (lf 15503909065)) (node (lf 16443547845) (lf 882796796832153638) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 1008885487811190800) (lf 10134659219) (lf 10134659219)) (node (lf 4362461229) (lf 8264916047727113371672) (lf 4362461229) (lf 4362461229)) (node (lf 121509793800333) (lf 864786791604420654) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648378493627318318) (lf 8560036922513145774088) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 31337759301653) (lf 1008898686447255592) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 7895981168451274506268) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419557713788950) (lf 1080976073640476736) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986683961) (lf 17181098006) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 155659) (lf 17249001711) (lf 130853024677926) (lf 155659)) (node (lf 119309428007061) (lf 864786796906020910) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825655849) (lf 8264961085922410414108) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348761) (lf 131955757334612) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 84122371432583) (lf 3309861) (lf 1153049061915164752) (lf 84122371432583)) (node (lf 8412526040113757855906) (lf 7895891089861657165840) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 1080969474288910366) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 140747891441684) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 25840603750407) (lf 3490145) (lf 25840603750407) (lf 25840603750407)) (node (lf 11611234443) (lf 1080963975791165456) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 7527082324569524437036) (lf 14564335817) (lf 14564335817)) (node (lf 1892519) (lf 1044942876092203076) (lf 1892519) (lf 1892519))) (node (node (lf 99516339626131) (lf 131951596429336) (lf 99516339626131) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 7527136356769936703512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 7527091336166825705524) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363565) (lf 134149814779916) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 129755526299716) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 963869282075697204) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717107875993) (lf 1080976071224557596) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622395033) (lf 972862740790706184) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 7379382255801213173892) (lf 3522869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 6420178585559972954128) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 7379472340983537303592) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 12349300792) (lf 1925349) (lf 1925349))) (node (node (lf 10671480967) (lf 3285391) (lf 10671480967) (lf 10671480967)) (node (lf 130304812884133) (lf 1080987065535692816) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 7527172396562072010796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 1071975468972752984) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830433718279) (lf 131952335355932) (lf 47830433718279) (lf 47830433718279)) (node (lf 134702322573461) (lf 1080987066072563736) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579145) (lf 131953475616820) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986913395) (lf 135249460641806) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 135255500439656) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 918839888039215168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007679) (lf 7084324430306089467934) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 972862741059141644) (lf 1810643) (lf 1810643))) (node (node (lf 42333143965709) (lf 3178821) (lf 42333143965709) (lf 42333143965709)) (node (lf 31338833174537) (lf 7895963147455695224848) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 8264952085320225423400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 2097275) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059469) (lf 756694357259911184) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026049777679) (lf 7895918115857467949080) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 810743596075876398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177957) (lf 101164197019656) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782145171) (lf 86867056287774) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508503) (lf 7084306414808068325404) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 131953609834550) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 1153035863748902932) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 8560172046994641551398) (lf 11208351879)) (node (lf 29140078338053) (lf 16106815555) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575917) (lf 7084360459103108497438) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1044920335231418382) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293082253) (lf 3490133) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716168335497) (lf 7379481334988652527632) (lf 101716168335497) (lf 101716168335497)) (node (lf 126458200129670) (lf 1008898681950863400) (lf 126458200129670) (lf 126458200129670)) (node (lf 1892455) (lf 1062940781927301158) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 702645109250031640) (lf 14161207443) (lf 14161207443)) (node (lf 4362461201) (lf 7084333434206809341976) (lf 4362461201) (lf 4362461201)) (node (lf 8117504253868195217548) (lf 7527172397661583638574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194347) (lf 8560172030501967134728) (lf 16175194347) (lf 16175194347))) (node (node (lf 48932092846103) (lf 810742501865848876) (lf 48932092846103) (lf 48932092846103)) (node (lf 135801968320663) (lf 6715398554930970476572) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 8265105220901695832128) (lf 119311441748119) (lf 119311441748119)) (node (lf 7047159865) (lf 91270471270436) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1138821) (lf 17181884606) (lf 107764488110136) (lf 1138821)) (node (lf 972878684850667668) (lf 918829992434565166) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543157) (lf 864776895999770652) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 1269883) (lf 6510288981) (lf 6510288981))) (node (node (lf 110511187370119) (lf 3227943) (lf 1153055660595642472) (lf 110511187370119)) (node (lf 1368103) (lf 6198808649475800924176) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 7896125284738862252062) (lf 4228309023) (lf 4228309023)) (node (lf 123709823844560) (lf 747682760361295894) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 96216999387275) (lf 3178857) (lf 96216999387275) (lf 96216999387275)) (node (lf 8633859947400709554314) (lf 8265006115321614434320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270217) (lf 1080962878158569516) (lf 14564270217) (lf 14564270217)) (node (lf 132506789404873) (lf 1107993270875504708) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516339626117) (lf 783715955829489692) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 1080969473886257176) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513262256791027728) (lf 7379562419573154644020) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 141303419363537) (lf 1153022669072302092) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 127557308317776) (lf 2483134469)) (node (lf 85837127663780156267462668) (lf 131953475477556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288604825) (lf 8265105201110486532124) (lf 106115288604825) (lf 106115288604825)) (node (lf 1008925627905540248) (lf 1107970729612066824) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7379454317793767399556) (lf 3522871) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8486322024707362447522) (lf 7379409277394614468624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 1080958479843557416) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 13959913552) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 3309943) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674276) (lf 7379400274593406222360) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1925323) (lf 7896125292435443646508) (lf 1925323) (lf 1925323)) (node (lf 1071986469458493610) (lf 140753058881640) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47830836371463) (lf 774706001822973982) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702591025301) (lf 6641539521041959993372) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579089) (lf 7527136373262611120182) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577880275) (lf 8781623034677966864398) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1105927) (lf 3244301) (lf 17181802604) (lf 1105927)) (node (lf 87421510402190) (lf 1008911880586788928) (lf 87421510402190) (lf 87421510402190)) (node (lf 1548467) (lf 7895981169550786134046) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1098963530625744908) (lf 1728667) (lf 1728667))) (node (node (lf 42334217805837) (lf 3342661) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751766537) (lf 6641602564839673528336) (lf 2751766537) (lf 2751766537)) (node (lf 125358017413317) (lf 1080963977401778216) (lf 125358017413317) (lf 125358017413317)) (node (lf 6778560549) (lf 972867689868099620) (lf 6778560549) (lf 6778560549))) (node (node (lf 936828446616682632) (lf 783715955024183312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403384938639) (lf 8264898033328603856920) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 7379517380278345973806) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 127552476479496) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6715326495144419672198) (lf 131952335372318) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 1080956280014962716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974708232082422267924) (lf 7527172407557188288576) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781943) (lf 91269531746326) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1368199) (lf 3391773) (lf 8560226100085774745656) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 131956429054048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 8264952079822667284510) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 140747891392526) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093893) (lf 3424599) (lf 112710479093893) (lf 112710479093893)) (node (lf 128105521160357) (lf 8264925050528321617936) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 6641611587432091074604) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 140748629696550) (lf 7986864231) (lf 7986864231))) (node (node (lf 29139004465171) (lf 783715955561054232) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362412049) (lf 8264925054926368129048) (lf 4362412049) (lf 4362412049)) (node (lf 8707854109071898083468) (lf 918829987132964910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 1153035862943596552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48932092846089) (lf 864785697394393132) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 7895990175650529263644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650899) (lf 1080976074177347656) (lf 16577650899) (lf 16577650899)) (node (lf 1693417238545760312) (lf 118758262374436) (lf 1693417238545760312) (lf 1693417238545760312))))) (node (node (node (node (lf 1204359) (lf 2105569) (lf 129754720993336) (lf 1204359)) (node (lf 1269787) (lf 1008901980485607470) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 7527172387765978988572) (lf 4362543145) (lf 4362543145)) (node (lf 5973385241) (lf 698140414741495816) (lf 5973385241) (lf 5973385241))) (node (node (lf 92919001325701) (lf 3211569) (lf 92919001325701) (lf 92919001325701)) (node (lf 88859811084653856798556166) (lf 7084252365015470014480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 131951999221790) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1071941933532561430) (lf 843877) (lf 843877))) (node (node (lf 9731956871) (lf 3342697) (lf 9731956871) (lf 9731956871)) (node (lf 4094009381) (lf 8265042144118633463824) (lf 4094009381) (lf 4094009381)) (node (lf 114912455598217) (lf 8264961094718503436332) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 972891879123910736) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 810731505810817156) (lf 819740898585133084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 1080973871932833816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 8265006135112823734324) (lf 14027432081) (lf 14027432081)) (node (lf 141303419314385) (lf 90169483231246) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 17181573200) (lf 4630814725)) (node (lf 990895282651873428) (lf 100061195821110) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864792845495894168) (lf 6420223629252828135454) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761931) (lf 698140415009931276) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 3506491) (lf 11476770955) (lf 11476770955)) (node (lf 1384489) (lf 1080950781651435536) (lf 1384489) (lf 1384489)) (node (lf 140750441906360) (lf 7379481348182792060968) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990819) (lf 15838961772) (lf 1990819) (lf 1990819))) (node (node (lf 1140973577) (lf 3506553) (lf 1140973577) (lf 1140973577)) (node (lf 1062952877763625100) (lf 6346391613663047041048) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 42336231399437) (lf 1008900880974118956) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639370194860736556) (lf 140753461534830) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 100615582834835) (lf 819741998096760862) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 711654508668895260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1080969475899523126) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 101165002326036) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 17181868148) (lf 1543626759)) (node (lf 319523) (lf 918844280247222339) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 6715398556030482104350) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 698140415144149006) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743115) (lf 3457357) (lf 95117487743115) (lf 95117487743115)) (node (lf 57727112224777) (lf 7527046280379342618640) (lf 57727112224777) (lf 57727112224777)) (node (lf 125358017388676) (lf 8265006128515753967656) (lf 125358017388676) (lf 125358017388676)) (node (lf 15638241445) (lf 1098968479434702884) (lf 15638241445) (lf 15638241445))) (node (node (lf 114358941221000) (lf 918813493921341456) (lf 114358941221000) (lf 114358941221000)) (node (lf 1071961176664260750) (lf 7084324427007554584600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724033677) (lf 8264961095818015064110) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 6125057697579801018376) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026205551489900678) (lf 864783498371137576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 7084324429206577840156) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 1080973874617188416) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913369) (lf 129752439291926) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 22541666230281) (lf 3359007) (lf 1153035866970128452) (lf 22541666230281)) (node (lf 95119098552453) (lf 6198790635077291409424) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581245) (lf 819741999237611550) (lf 1581245) (lf 1581245)) (node (lf 53332555800657) (lf 747682760227078164) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7526974222789667537028) (lf 3440987) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044936279962468516) (lf 810727103401459728) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333810761) (lf 7527055302971760164908) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 1071957876786708536) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801155093) (lf 864780748853870616) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 7379508360984463310872) (lf 1466419) (lf 1466419)) (node (lf 1712271) (lf 963865983540953134) (lf 1712271) (lf 1712271)) (node (lf 1958123) (lf 78074720927756) (lf 1958123) (lf 1958123))) (node (node (lf 84122774184073) (lf 94563637682220) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558581) (lf 7379508363183486566428) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108004270019068054) (lf 1080987069293789256) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17248919773) (lf 135250937036836) (lf 17248919773) (lf 17248919773)))))) (node (node (node (node (node (lf 90119) (lf 140753864720572) (lf 118758396592166) (lf 90119)) (node (lf 119309428007063) (lf 810743593928343587) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558553) (lf 7084369465202851627036) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 1080981572004003916) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 79791760605869319544422404) (lf 3195173) (lf 8707836094666878156880) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 7084234350616960499728) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548461) (lf 864777995511398430) (lf 1548461) (lf 1548461)) (node (lf 1585320401457315920) (lf 1044920335634071572) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 1400875) (lf 7527091316375616405520) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 6715425585324827770924) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 972885277557686299) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840614172431630340) (lf 963853888912908312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 8264961083723387158552) (lf 16308936883) (lf 16308936883)) (node (lf 130855844003982) (lf 1080987067548958766) (lf 130855844003982) (lf 130855844003982)) (node (lf 16040911023) (lf 118756651761676) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 729663413244969092) (lf 17248952545) (lf 114362363281476) (lf 729663413244969092)) (node (lf 1269907) (lf 864790095440904244) (lf 1269907) (lf 1269907)) (node (lf 101717107974297) (lf 918820091528314908) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509769) (lf 828747552714588168) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110512261177481) (lf 3391797) (lf 110512261177481) (lf 110512261177481)) (node (lf 100616656707719) (lf 1080949682139791376) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 6641602578033813061672) (lf 12819226783) (lf 12819226783)) (node (lf 942147) (lf 11006861348) (lf 942147) (lf 942147))) (node (node (lf 10671480971) (lf 3342701) (lf 10671480971) (lf 10671480971)) (node (lf 95119232770189) (lf 1008885487811330064) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013001) (lf 7896071249239915102252) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992018976014504) (lf 1107999867945271376) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 47830433718291) (lf 963859940924637212) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702591025331) (lf 131951596568600) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206673) (lf 1080976072835170356) (lf 15101206673) (lf 15101206673)) (node (lf 1153054011731804368) (lf 118756785979406) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 135254426697816) (lf 10000375941)) (node (lf 52228882882575) (lf 900825489529700416) (lf 52228882882575) (lf 52228882882575)) (node (lf 1007677) (lf 6420241643651337650206) (lf 1007677) (lf 1007677)) (node (lf 680011) (lf 828747552983023628) (lf 680011) (lf 680011))) (node (node (lf 24740957888523) (lf 3506497) (lf 24740957888523) (lf 24740957888523)) (node (lf 3825541159) (lf 7379454313390888255504) (lf 3825541159) (lf 3825541159)) (node (lf 46734412161093) (lf 7084360464600666636328) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 16509788278) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 3154436111) (lf 7379409281792660979736) (lf 3154436111) (lf 3154436111)) (node (lf 100344237589254090412032012) (lf 6715425586424339398702) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726093) (lf 82472499068936) (lf 15906726093) (lf 15906726093))) (node (node (lf 100615582834823) (lf 900806791725080606) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772796951) (lf 6420223628153316507676) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972369477) (lf 8265060179407863906358) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 135249863294996) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208302727) (lf 3277079) (lf 8560118002699601379364) (lf 11208302727)) (node (lf 1466531) (lf 131955086164035) (lf 1466531) (lf 1466531)) (node (lf 855787295240175770) (lf 7895990176750040891422) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241755165) (lf 882790748645785614) (lf 6241755165) (lf 6241755165))) (node (node (lf 86321394720901) (lf 3375445) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716168335525) (lf 6641611572038928285712) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430052487) (lf 918826688598081576) (lf 14430052487) (lf 14430052487)) (node (lf 16443547813) (lf 936839992360697894) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 131952335257616) (lf 12013707411) (lf 12013707411)) (node (lf 3154485265) (lf 1080958478769815576) (lf 3154485265) (lf 3154485265)) (node (lf 130305886822541) (lf 7896071250339426730030) (lf 130305886822541) (lf 130305886822541)) (node (lf 201218077835310) (lf 8560117987306438590472) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 48929945346069) (lf 131952670957608) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 8264916049926136627228) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856315822102) (lf 963875879145603136) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7852597337) (lf 1153035863883120662) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 548883) (lf 17248936127) (lf 134151559610406) (lf 548883)) (node (lf 119309428007049) (lf 864786790463569966) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655833) (lf 1080963976596471836) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 131956428505172) (lf 5973401673) (lf 5973401673))) (node (node (lf 92918464454791) (lf 3326245) (lf 1153049062452035672) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 8264825971336519286800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 900806792530427934) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 10403102742) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15772000427) (lf 7379562399781945344016) (lf 15772000427) (lf 15772000427)) (node (lf 15638077641) (lf 810742496564248620) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1062957274601717828) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657349) (lf 711654507528044572) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 864774696976515096) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 819754093865517108) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107217) (lf 135249326424076) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 135253084520516) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 1008905279020490804) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288703145) (lf 963856087936303132) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866687688) (lf 1044920334828765192) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 7379454313395251101828) (lf 3359031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 6641539514444890226704) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 7527046293573482151976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 12349038648) (lf 1990885) (lf 1990885))) (node (node (lf 11745222791) (lf 3342703) (lf 11745222791) (lf 11745222791)) (node (lf 130303739076749) (lf 5829873772398985314328) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 900814489111822380) (lf 1679563) (lf 1679563)) (node (lf 15906726091) (lf 140751985139800) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 131951864864796) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 6198817663272125448220) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724066449) (lf 1080981570393391156) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577896691) (lf 17181032462) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 17181769832) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 105564055699520) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 417819) (lf 7379472335485979164702) (lf 417819) (lf 417819)) (node (lf 1810635) (lf 1044920335097200652) (lf 1810635) (lf 1810635))) (node (node (lf 42334217707533) (lf 3195205) (lf 42334217707533) (lf 42334217707533)) (node (lf 57728185999399) (lf 8264898028930557345808) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 1080962877890134056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 747687708499165220) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059465) (lf 774698303698001936) (lf 114908697059465) (lf 114908697059465)) (node (lf 96218744414351) (lf 8264852997332330070040) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 8264952088618760306734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 107761266884616) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488007) (lf 963859941058854942) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424633159703) (lf 7379454319987958022172) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 8265105215404137693238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 1153040261795479572) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1171591) (lf 3408153) (lf 8781623047872106397734) (lf 1171591)) (node (lf 55528894341157) (lf 1008923970718318659) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575901) (lf 7379508364282998194206) (lf 4362575901) (lf 4362575901)) (node (lf 1810637) (lf 1071941932995690510) (lf 1810637) (lf 1810637))) (node (node (lf 112710479126669) (lf 3539285) (lf 112710479126669) (lf 112710479126669)) (node (lf 128105521160359) (lf 7527055287578597376016) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 131952670310440) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1071947981182058534) (lf 7449944167) (lf 7449944167))) (node (node (lf 7748434236364146507923) (lf 711652308504789016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362444841) (lf 7527055291976643887128) (lf 4362444841) (lf 4362444841)) (node (lf 8707800064226900869260) (lf 900815588623450158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090799) (lf 1153029265873731592) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759285257) (lf 810742495423397932) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 7084333436405832597532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577667287) (lf 1080981571198697536) (lf 16577667287) (lf 16577667287)) (node (lf 1693418338862825560) (lf 101166076067876) (lf 1693418338862825560) (lf 1693418338862825560))))) (node (node (node (node (lf 1204357) (lf 17181819070) (lf 114361557975096) (lf 1204357)) (node (lf 7969822186296669536392) (lf 95668451049518) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825639465) (lf 7896071240443822080028) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332377) (lf 698134917183275016) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 84122371432581) (lf 3309863) (lf 1153056760107286632) (lf 84122371432581)) (node (lf 30239724216359) (lf 6346382602065745772560) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 1080976071358775326) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652184) (lf 882790749182656534) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9731956875) (lf 3211625) (lf 9731956875) (lf 9731956875)) (node (lf 1417261) (lf 1080969473349386256) (lf 1417261) (lf 1417261)) (node (lf 15638012041) (lf 7084369473998944649260) (lf 15638012041) (lf 15638012041)) (node (lf 132506789404841) (lf 140750642249755) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 6641530511650192507012) (lf 783712101566103580) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864357) (lf 7527172385566955733016) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 7527136372163099492404) (lf 14027432137) (lf 14027432137)) (node (lf 141303419347177) (lf 1153040261258608652) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 129756331606096) (lf 4630618117)) (node (lf 103914386137229) (lf 864791194952532022) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495992488) (lf 1080981568782778396) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123159866572952) (lf 140747891343368) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 1138699) (lf 3359035) (lf 1138699) (lf 1138699)) (node (lf 8486285992611741450374) (lf 7526983229984559317008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 6641611585233067819048) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 14496784472) (lf 1892515) (lf 1892515))) (node (node (lf 9346855575561) (lf 3342711) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062944631225090188) (lf 7526974227183351070744) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663115) (lf 8265060173910305767468) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 1071986464089030764) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 783715955963707422) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322458773) (lf 7084261378811794538524) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178546321) (lf 864791189650931766) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577880243) (lf 1153040261392826382) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 135255903092846) (lf 1006706695)) (node (lf 104464276209814) (lf 1008911876090257472) (lf 104464276209814) (lf 104464276209814)) (node (lf 1548459) (lf 8264916051025648255006) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1107970729880502284) (lf 1663131) (lf 1663131))) (node (node (lf 80999653353768227677749252) (lf 3375437) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046766629) (lf 6715389541134645952528) (lf 7046766629) (lf 7046766629)) (node (lf 112163609419908) (lf 7379562412976084877352) (lf 112163609419908) (lf 112163609419908)) (node (lf 15906709733) (lf 1044925283906158628) (lf 15906709733) (lf 15906709733))) (node (node (lf 936828446616682632) (lf 819734300642795536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 855780147877691534) (lf 1080956279746527256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871693) (lf 7527091332868290822190) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 129751499767816) (lf 15906676941) (lf 15906676941))) (node (node (lf 7895918115861830975622) (lf 131951999082526) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 6420241642551826022428) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 900825484228100160) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 101165136543766) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1122313) (lf 3440925) (lf 8707908139066776682552) (lf 1122313)) (node (lf 88255274414891845003001860) (lf 131956428505155) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 1080962877219045406) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 698140415546802196) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835717) (lf 3539287) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104447385737) (lf 1080959577744588816) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 6715398563727063498796) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 882806692436803640) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509587) (lf 810731500307120152) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215908652483279650832) (lf 1080959578281459736) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1712331) (lf 7896125293534955274286) (lf 1712331) (lf 1712331)) (node (lf 1974511) (lf 8560262102494514708488) (lf 1974511) (lf 1974511))) (node (node (lf 10330573028832560988180) (lf 900814494413422636) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651826838) (lf 8264925057125391384604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134423) (lf 963880277192114248) (lf 14430134423) (lf 14430134423)) (node (lf 1007731) (lf 127554355527716) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1335431) (lf 2105537) (lf 130854232637496) (lf 1335431)) (node (lf 237595) (lf 131953072652323) (lf 237595) (lf 237595)) (node (lf 4362543129) (lf 900805693018800156) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 10402988040) (lf 6510288969) (lf 6510288969))) (node (node (lf 110511187370117) (lf 3244337) (lf 110511187370117) (lf 110511187370117)) (node (lf 88859811120682653817520134) (lf 7379400270195359711248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581247) (lf 8265105202209998159902) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 1098963531296833558) (lf 876645) (lf 876645))) (node (node (lf 96217938927759) (lf 3178861) (lf 96217938927759) (lf 96217938927759)) (node (lf 3020201997) (lf 1080973871395962896) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906181) (lf 1080963977670213676) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461608) (lf 1044949473161969744) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 810733704834072708) (lf 864780749122306076) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93091568025198314593337364) (lf 8265060162915189489688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 1080969475765305396) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464107210014928) (lf 91268994875406) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 127557845188696) (lf 9463472261)) (node (lf 990895282651873420) (lf 963870381587324982) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864792845361676440) (lf 6715371534432717832222) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007709) (lf 10403020812) (lf 1007709) (lf 1007709))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 2751782949) (lf 6346436645261274316816) (lf 2751782949) (lf 2751782949)) (node (lf 565315) (lf 7527055300772736909352) (lf 565315) (lf 565315)) (node (lf 1089999768121016482) (lf 15838699628) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 44531361898505) (lf 3539321) (lf 44531361898505) (lf 44531361898505)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 131952938745900) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 140753998405750) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118207768879251) (lf 864777994168983582) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 7895918118056491204636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 8265042165009354391606) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 114359142055956) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2617368583) (lf 3293455) (lf 17181884534) (lf 2617368583)) (node (lf 417827) (lf 1008916274136809539) (lf 417827) (lf 417827)) (node (lf 1564827) (lf 7084333437505344225310) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 10403037198) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787531) (lf 3539277) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825541129) (lf 774698306382430224) (lf 3825541129) (lf 3825541129)) (node (lf 1761481) (lf 1080969474959999016) (lf 1761481) (lf 1761481)) (node (lf 16443613413) (lf 1107975678689460260) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 918813493921603600) (lf 1204243) (lf 1204243)) (node (lf 1071961176664227982) (lf 7379472332187444281368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301325) (lf 1080963977804431406) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855504637150434525356) (lf 6789140484234552836104) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026205551422750854) (lf 900812295390167080) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7379472334386467536924) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856315822162) (lf 918839882737614912) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7986913337) (lf 130851950936086) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 40133852274697) (lf 3408159) (lf 8560262135479863541828) (lf 40133852274697)) (node (lf 125905692598437) (lf 6346364587667236257808) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 8264961087021922041886) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 828747553519894548) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044928033423917192) (lf 8264952072126085890064) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852041) (lf 783720898799976492) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908967) (lf 1098979474550980664) (lf 1908967) (lf 1908967))) (node (node (lf 29139004465157) (lf 864774695835664408) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 8264952076524132401176) (lf 3691421747) (lf 3691421747)) (node (lf 16040730767) (lf 1008901980485746734) (lf 16040730767) (lf 16040730767)) (node (lf 16040943791) (lf 81373255860236) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715094462613) (lf 963864889196724268) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813353) (lf 7527082315773431414812) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 963882476215369804) (lf 1777753) (lf 1777753)) (node (lf 16443613405) (lf 17181212708) (lf 16443613405) (lf 16443613405)))))) (node (node (node (node (node (lf 155655) (lf 140753327849660) (lf 127554489745446) (lf 155655)) (node (lf 101715094446217) (lf 810743601377476654) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543159) (lf 7527091322972686172188) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 1080987069562224716) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760605869320014209030) (lf 3227941) (lf 8781623070961850581072) (lf 79791760605869320014209030)) (node (lf 125905692565637) (lf 7379382255796850196496) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548445) (lf 7896071241543333707806) (lf 1548445) (lf 1548445)) (node (lf 1585320401323098192) (lf 1071941933398343700) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 25840603766799) (lf 3440993) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154485291) (lf 819734302656217104) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 7084360466799689891884) (lf 15638012101) (lf 15638012101)) (node (lf 2023655) (lf 972885282054144068) (lf 2023655) (lf 2023655))) (node (node (lf 86321931657363) (lf 1008889885857701912) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 1080963976328036376) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 7084369478396991160372) (lf 1712209) (lf 1712209)) (node (lf 1958063) (lf 129751768203276) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1089541) (lf 17248952513) (lf 118760409858116) (lf 1089541)) (node (lf 1269899) (lf 864790088998453300) (lf 1269899) (lf 1269899)) (node (lf 106115288719529) (lf 7896125283639350624284) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509721) (lf 882790748243132424) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 6198817656675055681552) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564847) (lf 6715389554328785485864) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 11141341222) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745222795) (lf 3162479) (lf 11745222795) (lf 11745222795)) (node (lf 130303739125925) (lf 131951059697680) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 8265006130714777223212) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 140751448268880) (lf 1925227) (lf 1925227))) (node (node (lf 30238650343447) (lf 963856087936163868) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 8265105198911463276568) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948497) (lf 963869282075836468) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011597586640) (lf 130851414065166) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 17181638744) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 900825483422752832) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516147) (lf 6641602572536254922782) (lf 516147) (lf 516147)) (node (lf 1007699) (lf 882790748511567884) (lf 1007699) (lf 1007699))) (node (node (lf 42333143932939) (lf 3522881) (lf 42333143932939) (lf 42333143932939)) (node (lf 2751782921) (lf 7527028265980833103888) (lf 2751782921) (lf 2751782921)) (node (lf 46734412128261) (lf 7379508369780556333096) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 2097179) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435957257) (lf 684626312694005776) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 7526983234382605828120) (lf 7449468967) (lf 7449468967)) (node (lf 100344827885064449117683724) (lf 7084360467899201519662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726061) (lf 90169080578056) (lf 15906726061) (lf 15906726061))) (node (node (lf 118207768879239) (lf 918821190502998046) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 6641584557038233780252) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 1080976072969388086) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 17181081620) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1122439) (lf 3293463) (lf 1153049058962374692) (lf 1122439)) (node (lf 1351717) (lf 117653516222531) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 8264925058224903012382) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 936833944174329870) (lf 15101305037) (lf 15101305037))) (node (node (lf 95117487743109) (lf 3391829) (lf 95117487743109) (lf 95117487743109)) (node (lf 92919941079177) (lf 6715398548333900709904) (lf 92919941079177) (lf 92919941079177)) (node (lf 1892567) (lf 8265060171711282511912) (lf 1892567) (lf 1892567)) (node (lf 15369543845) (lf 972868789379727398) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161191059) (lf 131951059558416) (lf 14161191059) (lf 14161191059)) (node (lf 4362461225) (lf 6641611576436974796824) (lf 4362461225) (lf 4362461225)) (node (lf 130306960629901) (lf 8265006131814288850990) (lf 130306960629901) (lf 130306960629901)) (node (lf 201218077802542) (lf 7674728314962298044424) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 31337759301641) (lf 783720904101576748) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418967) (lf 1080958479038251036) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384979) (lf 1008911876090396736) (lf 14564384979) (lf 14564384979)) (node (lf 7852597305) (lf 1153040261929697302) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17181884654) (lf 135251071254566) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 900815587817930787) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542185) (lf 7379562406379015110684) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401625) (lf 1080987070233313366) (lf 5973401625) (lf 5973401625))) (node (node (lf 110510650499207) (lf 3162407) (lf 1153055659521900632) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 1080947483116503056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 1080973872335487006) (lf 4362592287) (lf 4362592287)) (node (lf 141302345441489) (lf 10067337238) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9961448974183116652550) (lf 3539297) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11745452171) (lf 7527136352371890192400) (lf 11745452171) (lf 11745452171)) (node (lf 14027399305) (lf 7896017206044386557996) (lf 14027399305) (lf 14027399305)) (node (lf 7047028777) (lf 1071964473856475204) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516339658901) (lf 756694358065217564) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638579237) (lf 7896071238244798824472) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750363153) (lf 8264961099116549947444) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 17181016076) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 17181474884) (lf 4630585349)) (node (lf 10478164998020038606868) (lf 131953475354659) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288703129) (lf 1008892084881096732) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866687640) (lf 1071941932593037320) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127005875298439) (lf 6715326490739862650896) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197744825) (lf 774711500521963560) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 13154607172) (lf 1876131) (lf 1876131))) (node (node (lf 11745353871) (lf 3482023) (lf 11745353871) (lf 11745353871)) (node (lf 130304812884109) (lf 6346382606463792283672) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772262603) (lf 1080973873275011116) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 140751984877656) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 756694358199435294) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973625493) (lf 6346391615862070296604) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353741) (lf 1080987067951611956) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662547) (lf 7969741115451901263886) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 130857722298476) (lf 13221798021)) (node (lf 86441664369572064459407374) (lf 105558753960000) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 7527046288075924013086) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 1062934733606715404) (lf 1810587) (lf 1810587))) (node (node (lf 24740957888517) (lf 3227973) (lf 24740957888517) (lf 24740957888517)) (node (lf 57727112241161) (lf 1080956279209656336) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 7084369471799921393704) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 828752501791981604) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697043081) (lf 774708755769425936) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384971431) (lf 1080950782188306456) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 1080962878292787246) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 114358336749576) (lf 16175177933) (lf 16175177933))) (node (node (lf 118209782210711) (lf 963857187447791646) (lf 118209782210711) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 756690504942682140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 1080981570527608886) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805995245751) (lf 1153049057888632852) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 1153049059096592422) (lf 11208417415)) (node (lf 88253503491431971867082756) (lf 131955757334595) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074925) (lf 7527082316872943042590) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1098963530759962638) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552868493) (lf 3359063) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447402121) (lf 783705505637187600) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852101) (lf 1080981569588084776) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 1098969578946330662) (lf 7986815079) (lf 7986815079))) (node (node (lf 1220629) (lf 756688304778575896) (lf 1220629) (lf 1220629)) (node (lf 3020234769) (lf 783709903683698712) (lf 3020234769) (lf 3020234769)) (node (lf 8707854109071898132620) (lf 8265042160611307880494) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 7969930263337716285448) (lf 16175194343) (lf 16175194343))) (node (node (lf 48929945329673) (lf 819749693805658147) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 7527055294175667142684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384919) (lf 1080987068756918336) (lf 14564384919) (lf 14564384919)) (node (lf 1693418338862694456) (lf 107763145932836) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1335429) (lf 16510730430) (lf 118759604551736) (lf 1335429)) (node (lf 972878684850667656) (lf 963865988708352046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825639449) (lf 8265006121918684200988) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 698136016694919176) (lf 5973385289) (lf 5973385289))) (node (node (lf 92918464454789) (lf 3326247) (lf 1153056760912593012) (lf 92918464454789)) (node (lf 88858040197222780681601030) (lf 6420169578360718196752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 963857187447930910) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652176) (lf 936833944711200790) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 87420906365063) (lf 3228009) (lf 87420906365063) (lf 87420906365063)) (node (lf 3020251173) (lf 7527172381168909221904) (lf 3020251173) (lf 3020251173)) (node (lf 119311039013061) (lf 7527091331768779194412) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388457) (lf 140750642962500) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 702645114753925252) (lf 810737553593761820) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 64324987297813) (lf 900803493995544600) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 864790090139303988) (lf 15101206733) (lf 15101206733)) (node (lf 132507057856721) (lf 82472901722126) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 134154378182736) (lf 2483200005)) (node (lf 121506572181645) (lf 864791188510081078) (lf 121506572181645) (lf 121506572181645)) (node (lf 864792845495992472) (lf 1080987066340999196) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778333) (lf 698136016963354636) (lf 778333) (lf 778333))) (node (node (lf 1006739467) (lf 3391803) (lf 1006739467) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 711647911599128592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922748) (lf 6715398561528040243240) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 14496522328) (lf 1990891) (lf 1990891))) (node (node (lf 1140973581) (lf 3424633) (lf 1140973581) (lf 1140973581)) (node (lf 1062952877763674252) (lf 702645110390882328) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 1080976072298299436) (lf 1679437) (lf 1679437)) (node (lf 1639370194860933164) (lf 1099009161364930670) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 84023517546404981246148614) (lf 783713201077731358) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 7379409283991684235292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353681) (lf 7896071254737473241142) (lf 132506252353681) (lf 132506252353681)) (node (lf 16309182643) (lf 82473304375316) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1543577607) (lf 3162383) (lf 17181818990) (lf 1543577607)) (node (lf 104464276209806) (lf 131954281570368) (lf 104464276209806) (lf 104464276209806)) (node (lf 1548443) (lf 1080958479172468766) (lf 1548443) (lf 1548443)) (node (lf 120960373571738) (lf 140747891376140) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 81000834017446539126980612) (lf 3391821) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31338833158153) (lf 7084324422609508073488) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878649892996) (lf 7527136365566029725736) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443580645) (lf 1062939682415673380) (lf 16443580645) (lf 16443580645))) (node (node (lf 114358941237388) (lf 864780748316999696) (lf 114358941237388) (lf 114358941237388)) (node (lf 1071961176664260774) (lf 6420241640352802766872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510062301381) (lf 819750795330633774) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 135249057988616) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026205551489900690) (lf 774711505823563816) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107957911) (lf 6641602571436743295004) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400518164) (lf 7896107289032050409536) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1112522164304265398) (lf 114359276273686) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 40133315338247) (lf 3490077) (lf 7969930296323065118788) (lf 40133315338247)) (node (lf 88255274414894044026257412) (lf 5756068777307456864272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 7084369466302363254814) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 10403086356) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552966797) (lf 3359067) (lf 112711552966797) (lf 112711552966797)) (node (lf 128105521160329) (lf 6715425569931664982032) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 7084333445201925619756) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 936849887965347896) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004497941) (lf 819744752580083736) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369119578441187344) (lf 6715425574329711493144) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 16040730827) (lf 8265060175009817395246) (lf 16040730827) (lf 16040730827)) (node (lf 16175194287) (lf 1153040260990173192) (lf 16175194287) (lf 16175194287))) (node (node (lf 10330573028832560988168) (lf 900814488306475052) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653868811560468630) (lf 1080959578549895196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 1008916274136907848) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248985325) (lf 129753378816036) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 1204363) (lf 17248952545) (lf 134152767569976) (lf 1204363)) (node (lf 253979) (lf 131953073610798) (lf 253979) (lf 253979)) (node (lf 3825541145) (lf 7896107269240841109532) (lf 3825541145) (lf 3825541145)) (node (lf 53332287234073) (lf 9127813128) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 110512261111941) (lf 3309873) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617059377319) (lf 7526974222785304559632) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 1080981568916996126) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 140747891458070) (lf 876647) (lf 876647))) (node (node (lf 10671497359) (lf 3195245) (lf 10671497359) (lf 10671497359)) (node (lf 7315234853) (lf 918813494458548240) (lf 7315234853) (lf 7315234853)) (node (lf 119310502109321) (lf 7379562415175108132908) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855486620552901755048) (lf 1062963871671484496) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810733705035423876) (lf 864776894858919964) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93091568025198314593222676) (lf 1080976070956122136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 900818887158333492) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731837160) (lf 101164599672846) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 129756868477016) (lf 10000343173)) (node (lf 8117414155484147122316) (lf 1008906378532118582) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516157) (lf 7084306415907579953182) (lf 516157) (lf 516157)) (node (lf 778323) (lf 9396248588) (lf 778323) (lf 778323))) (node (node (lf 11476787339) (lf 3375425) (lf 11476787339) (lf 11476787339)) (node (lf 31338833174565) (lf 6420223621556246741008) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 7895990182247599030312) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 15973179502) (lf 1876069) (lf 1876069))) (node (node (lf 5435957263) (lf 3187075) (lf 5435957263) (lf 5435957263)) (node (lf 3154468903) (lf 6641539518842936737816) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 8265105209906579554348) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639370194458083372) (lf 76974940848136) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 87421443301511) (lf 864780749256523806) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 8264852999531353325596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1080973873946099766) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 118757188632596) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 6789149506826970382372) (lf 2617434119)) (node (lf 1351843) (lf 112155823800387) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 7379481342685233922078) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 738675560569667598) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049483) (lf 3178833) (lf 95118293049483) (lf 95118293049483)) (node (lf 7046897705) (lf 7895981161854204739600) (lf 7046897705) (lf 7046897705)) (node (lf 1892553) (lf 900812290088566824) (lf 1892553) (lf 1892553)) (node (lf 15906676933) (lf 140748495478820) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 79170474893328) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 7527046284777389129752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 7379562416274619760686) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 8560027915313891016712) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 918826693899681832) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 7527046286976412385308) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617996333166656897046) (lf 7896125303430559924288) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7986815065) (lf 134150485868566) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 79790579942186610048679940) (lf 3440927) (lf 1153040265016705092) (lf 79790579942186610048679940)) (node (lf 99517145063557) (lf 6420151563962208682000) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 1080963976730689566) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 882790749048438804) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046286980976582794) (lf 3539291) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8560118005452542083208) (lf 1080962876279521296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 7895990184446622285868) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 140749837656120) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190509573) (lf 900809545872900120) (lf 46731190509573) (lf 46731190509573)) (node (lf 92487031301390908245950482) (lf 1080962876816392216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1958091) (lf 131953072963630) (lf 1958091) (lf 1958091)) (node (lf 16040943791) (lf 90169349013516) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507029) (lf 1008900880973979692) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772813337) (lf 7896017197248293535772) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348821) (lf 1008918473160163404) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443613373) (lf 101166210285606) (lf 16443613373) (lf 16443613373)))))) (node (node (node (node (node (lf 548871) (lf 134156258083004) (lf 129753513033766) (lf 548871)) (node (lf 119307280490633) (lf 819750800632234030) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772715033) (lf 819740899725983772) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288983) (lf 1008923970718318676) (lf 6510288983) (lf 6510288983))) (node (node (lf 79791760605869320014209028) (lf 3260709) (lf 1153040265822011472) (lf 79791760605869320014209028)) (node (lf 6641602578041397330052) (lf 684626313834856464) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 8265006123018195828766) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1107970730417373204) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 25840603750411) (lf 3473761) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745468587) (lf 8264961079325340647440) (lf 11745468587) (lf 11745468587)) (node (lf 13490495625) (lf 7379508371979579588652) (lf 13490495625) (lf 13490495625)) (node (lf 16577781927) (lf 972885279906660420) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 131952335323160) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 7379562404179991855128) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 7379517383576880857140) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 130851279847436) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 872488965) (lf 17248821441) (lf 127556503011396) (lf 872488965)) (node (lf 1286173) (lf 98961684193332) (lf 1286173) (lf 1286173)) (node (lf 106115288719513) (lf 8265060165114212745244) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441666201) (lf 936833943771676680) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 6198790635083801870468) (lf 3506485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774343) (lf 6346391609265000529936) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564831) (lf 7084324435803647606824) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 11141079078) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 3244399) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739125901) (lf 1080981567977472016) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 1080969475228434476) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 1044953871208480856) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 1008892084880957468) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573477) (lf 1080981568514342936) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1008905279020630068) (lf 123709085556937) (lf 123709085556937)) (node (lf 1990771) (lf 134149948997646) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221601413) (lf 3260681) (lf 130857453863016) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 918839882200645667) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516123) (lf 6715389548831227346974) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 936833944040112140) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 24740957921293) (lf 3547567) (lf 24740957921293) (lf 24740957921293)) (node (lf 7046766631) (lf 756683907872915472) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 810740297540993064) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 2097307) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724190736521) (lf 702640711203520528) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449468943) (lf 711652309645639704) (lf 7449468943) (lf 7449468943)) (node (lf 100344827939109294114947084) (lf 7527082325669036064814) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 91268592222216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782161559) (lf 89620801552414) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 6715371533333206204444) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 1008906378532257846) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798700558169410289718) (lf 7969822183543728963604) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10134610055) (lf 3326231) (lf 8560118003799113007142) (lf 10134610055)) (node (lf 29140078370853) (lf 123151745450051) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 1080959578684112926) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 972862741193359374) (lf 1843421) (lf 1843421))) (node (node (lf 112709673787525) (lf 3424597) (lf 112709673787525) (lf 112709673787525)) (node (lf 128104447402149) (lf 7084333429808762830864) (lf 128104447402149) (lf 128104447402149)) (node (lf 1761415) (lf 1080976072029863976) (lf 1761415) (lf 1761415)) (node (lf 9003074085041038983332) (lf 1044926383417786406) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 734172511369134104) (lf 12013723795) (lf 12013723795)) (node (lf 3154452497) (lf 6715398552731947221016) (lf 3154452497) (lf 3154452497)) (node (lf 8707854109071898132676) (lf 1080969475362652206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194347) (lf 7969876220142187741192) (lf 16175194347) (lf 16175194347))) (node (node (lf 48929945346057) (lf 810742494416699427) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 6641611578635998052380) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 131954280923200) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852466233) (lf 1153049058022850582) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1106053) (lf 140753999085758) (lf 17181229094) (lf 1106053)) (node (lf 972861642219094152) (lf 900815593925050414) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542169) (lf 7527136358968959959068) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332425) (lf 85221547401228) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 92919001325703) (lf 3211559) (lf 1153056759033544792) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 5829873768000938803216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 918821191039942686) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214430691536) (lf 738675561106538518) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 87420906365067) (lf 3162467) (lf 87420906365067) (lf 87420906365067)) (node (lf 15772016811) (lf 864770298930003984) (lf 15772016811) (lf 15772016811)) (node (lf 15638143177) (lf 8264952087519248678956) (lf 15638143177) (lf 15638143177)) (node (lf 13282128667113555558440) (lf 1098986071620747332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190661) (lf 774708756574732316) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 8265006119719660945432) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513254010118275088) (lf 1080963978207084596) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 132507192074449) (lf 7674584201973245181964) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 118761215164496) (lf 1409392645)) (node (lf 10478164998020038606860) (lf 131953476263988) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101716973658265) (lf 131951865004060) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311374549144) (lf 1098963530357309448) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 7379454317793767399558) (lf 3424567) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6715398561535624495238) (lf 7084261372214724771856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115624304824) (lf 8264916056523206393896) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 13154345028) (lf 1925351) (lf 1925351))) (node (node (lf 6420178585566483398790) (lf 3252619) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 846771849111306380) (lf 7084252369413516525592) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 918828887621337132) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1071984265065775208) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836371475) (lf 774708756708950046) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025317) (lf 6420178592157042720796) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556881) (lf 7379562420672666271798) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 7674728318260832927758) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 135255768875116) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 963875879145463872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564861) (lf 774706002963824670) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1071941932861472780) (lf 1728715) (lf 1728715))) (node (node (lf 42333143932933) (lf 3293509) (lf 42333143932933) (lf 42333143932933)) (node (lf 3825541157) (lf 6420241635954756255760) (lf 3825541157) (lf 3825541157)) (node (lf 125907840311429) (lf 8264961092519480180776) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 882795697320525860) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724123619464) (lf 774698305241579536) (lf 79724123619464) (lf 79724123619464)) (node (lf 131403384971407) (lf 6346436649659320827928) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 7084369475098456277038) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177901) (lf 118756383326216) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782145159) (lf 1008893184392585246) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730989123407855654) (lf 8264898035527627112476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 1080987068085829686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 90170020102166) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3375389) (lf 8560172056890246201400) (lf 1237127)) (node (lf 88255274414894044227608610) (lf 131956428505123) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074909) (lf 810734799982854174) (lf 4094074909) (lf 4094074909)) (node (lf 1810589) (lf 1107970730014720014) (lf 1810589) (lf 1810589))) (node (node (lf 95118293049477) (lf 3408215) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716168319113) (lf 7895990169053459496976) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 1080987067146305576) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1107976778201088038) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944596496403) (lf 774708756306296856) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362444817) (lf 7895990173451506008088) (lf 4362444817) (lf 4362444817)) (node (lf 8707854107422429315212) (lf 1080973873409228846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 8560226073697495678984) (lf 16175194343) (lf 16175194343))) (node (node (lf 48932092846101) (lf 819749701120606252) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925142) (lf 783712102706954268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 918844280784126024) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338057388088) (lf 114360215797796) (lf 1693418338057388088) (lf 1693418338057388088))))) (node (node (node (node (lf 1138823) (lf 2105585) (lf 127555697705016) (lf 1138823)) (node (lf 972878684850651272) (lf 1008901984982138926) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953443865) (lf 1080969474154692636) (lf 35737953443865) (lf 35737953443865)) (node (lf 48933972287513) (lf 698139315229851656) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 110510650499205) (lf 3178801) (lf 110510650499205) (lf 110510650499205)) (node (lf 88859811120685952419553314) (lf 6641530507245635469328) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 1008893184392724510) (lf 12953575599) (lf 12953575599)) (node (lf 140752589619408) (lf 1044920335768289302) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 96216999387271) (lf 3309929) (lf 96216999387271) (lf 96216999387271)) (node (lf 3020251149) (lf 900799095949033488) (lf 3020251149) (lf 3020251149)) (node (lf 128107132035269) (lf 819749695819005996) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 140750642700356) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 810733705035423890) (lf 810733699330375708) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93089501971846011145191444) (lf 8265042148516679974936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948557) (lf 7896071253637961613364) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347153) (lf 1153003977508569102) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 135253889826896) (lf 4630683653)) (node (lf 990878240020267148) (lf 900819991971561526) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 833265998702641304) (lf 6346436652957855711262) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761939) (lf 698139315498287116) (lf 761939) (lf 761939))) (node (node (lf 9597722763) (lf 3440955) (lf 9597722763) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 8264852992934283558928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922744) (lf 7084333443002902364200) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 15570526312) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898509) (lf 3449251) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709974640019669132) (lf 1080949682676662296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 963864884029325356) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429720636300764741676) (lf 1108016360619688046) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87421443301523) (lf 810734798842003486) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 7526983236581629083676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855446076609772716176) (lf 8265006136212335362102) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1108019665060905138) (lf 90169885884436) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2617319431) (lf 3211535) (lf 135256305746036) (lf 2617319431)) (node (lf 303139) (lf 131954280783936) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 6641611579735509680158) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 698139315632504846) (lf 1810525) (lf 1810525))) (node (node (lf 86321394720907) (lf 3440973) (lf 86321394720907) (lf 86321394720907)) (node (lf 57728185999397) (lf 7379472327789397770256) (lf 57728185999397) (lf 57728185999397)) (node (lf 125357748953220) (lf 864783493069537320) (lf 125357748953220) (lf 125357748953220)) (node (lf 15638241477) (lf 1071946881670430756) (lf 15638241477) (lf 15638241477))) (node (node (lf 114358941237384) (lf 864770297789153296) (lf 114358941237384) (lf 114358941237384)) (node (lf 1071952929991475342) (lf 6641602569237720039448) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323589) (lf 7896026214343152943150) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 17180983304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026202252887867526) (lf 783718705078321192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 6715389547731715719196) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 8265042170506912530496) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 118757322850326) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 40133852209159) (lf 3522845) (lf 8560226106682844512324) (lf 40133852209159)) (node (lf 99517413531813) (lf 5829855753602429288464) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 7527091324072197799966) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 738675560972320788) (lf 1843297) (lf 1843297))) (node (node (lf 6346382602072256233604) (lf 3391835) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 828755251310133384) (lf 7084360451406527102992) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 7379481350381815316524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 972878684984377400) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190542357) (lf 819738699561877528) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369129474180055056) (lf 7084360455804573614104) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1958097) (lf 1080976072432517166) (lf 1958097) (lf 1958097)) (node (lf 16175194287) (lf 1153049057083326472) (lf 16175194287) (lf 16175194287))) (node (node (lf 10330573028832560971784) (lf 918828892922937388) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1515577) (lf 7084360458003596869660) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 131954817794120) (lf 16577650839) (lf 16577650839)) (node (lf 17248985309) (lf 134151425392676) (lf 17248985309) (lf 17248985309))))) (node (node (node (node (lf 1335435) (lf 17248952513) (lf 135252279214136) (lf 1335435)) (node (lf 1286299) (lf 131953072824366) (lf 1286299) (lf 1286299)) (node (lf 106115288719541) (lf 8265042150715703230492) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288921) (lf 738675560167014408) (lf 6510288921) (lf 6510288921))) (node (node (lf 92919001391241) (lf 3195187) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218610196615) (lf 702640712344371216) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292319) (lf 1080987066475216926) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 140747555692566) (lf 843843) (lf 843843))) (node (node (lf 11745239183) (lf 3244397) (lf 11745239183) (lf 11745239183)) (node (lf 7315234829) (lf 8265060158517142978576) (lf 7315234829) (lf 7315234829)) (node (lf 128106595131529) (lf 7527136367765052981292) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 1071971070926241872) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 900809546141335580) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 963853888913047576) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 1080973873811882036) (lf 14027399313) (lf 14027399313)) (node (lf 1085498367919587536) (lf 107761669537806) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 130856380121176) (lf 11074084997)) (node (lf 1302559) (lf 131953609588771) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 756691604454309918) (lf 499763) (lf 499763)) (node (lf 778315) (lf 738675560435449868) (lf 778315) (lf 778315))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 22542605918217) (lf 6641584550441164013584) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 8264925063722461151272) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 16375832692) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (node (lf 3154468879) (lf 6715326495137909162008) (lf 3154468879) (lf 3154468879)) (node (lf 59928820162573) (lf 1080981569856520236) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177963) (lf 78074452492296) (lf 16175177963) (lf 16175177963))) (node (node (lf 100615985504407) (lf 864777994370547742) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 1080950782456741916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 918834385179476022) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 129752305074196) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 9597689991) (lf 3162391) (lf 8560036937906308562980) (lf 9597689991)) (node (lf 1368227) (lf 1008918473160097859) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 7527055295275178770462) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 747682759824424974) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093899) (lf 3211601) (lf 112710479093899) (lf 112710479093899)) (node (lf 7046766601) (lf 8264916043329066860560) (lf 7046766601) (lf 7046766601)) (node (lf 1646727) (lf 8265042157312772997160) (lf 1646727) (lf 1646727)) (node (lf 15906676901) (lf 828753601303609382) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422740499) (lf 963849490866397200) (lf 3422740499) (lf 3422740499)) (node (lf 3154485289) (lf 7895981166252251250712) (lf 3154485289) (lf 3154485289)) (node (lf 130306960629957) (lf 7527136368864564609070) (lf 130306960629957) (lf 130306960629957)) (node (lf 201218077835366) (lf 6789149491433807593480) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 13745439023113) (lf 92369916166184) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 774704903452196892) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 8265060184905422045248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815033) (lf 135249997512726) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 79791760533807327459983364) (lf 3522847) (lf 1153049061109858372) (lf 79791760533807327459983364)) (node (lf 125906229469349) (lf 6641512492847125954576) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548469) (lf 7379562407478526738462) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348696) (lf 936833944576983060) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044936279962468488) (lf 7084369458605781860368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745161) (lf 8264925065921484406828) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 936856485035114564) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801187861) (lf 918817891968114712) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 7084369463003828371480) (lf 12282405043) (lf 12282405043)) (node (lf 1663119) (lf 8265105211006091182126) (lf 1663119) (lf 1663119)) (node (lf 1958119) (lf 101164465455116) (lf 1958119) (lf 1958119))) (node (node (lf 101715094462601) (lf 131952939393068) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655861) (lf 8264952078723155656732) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 131955086229580) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753864851676) (lf 107763280150566) (lf 140753864851676) (lf 140753864851676)))))))
set_option maxRecDepth 524288 in
private def p37718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2903c6d5240b1e348b952038b8e2c5a8bdc71b0d760c3c3b58358911b45ec44651ed8dfa0bb428f91ec919300dc2e3815d099606d4464885f927a217a900c3c5053515860238560a3ff17bc1ef81d487570eac1d08462a3fb14ac2c143c784b20f1a8fdc7270e6d47e61d88196a3ef1ecc231425384a646928fac15d0369470e37d850f238547ce3598022a3e31b4c02385050ac3158c26a45518ac2154432a51e98dae47a2898c5f10ca90f9e37c850f22610f8e1f183e708c524ce45d8932856b097c15a51ef8df614148f6c6d70e3d0f1e37a83c6810f1ca43ad4085810a000404351eb868a1d828f4c5050e31479e1ee82b4a3cb12ec01684caa3c721c443d5181861e118a465d18111954786119819aa3bf00b42e251dd8096477289bc6fd226d477628d84d6a31309640f283c5231202128edc3430531476625391488bd317a432a51d7868a0a622e2c4bb0d9a171426551778a0e45da8eac7ab0dc21aea8e9c5c70995474631984db0c5924a61e589289f1f00ac0138f8e909323fc42451cf8e0a0fce03284e887e30fc422b83f2a39b00ec0a391a2a3971b5438f515784ae455a494c2591251472624d90d4a38f075c0ea8013023a02a28e2c89110b324bc42c51c38bda13a28e0c013001e07428dfc00f03a524a6377805d0535218e4948862a37b0bd429380ae877f168c34843bb877e11441dd50f180e243c28ddc5a10d2946e63b9880ca207129488151b78a2e1b5c38c41d9894220420eac1d9003207528dac161032546ce00e80df216146c64118694a35f02dc07b41238246008a15bc49f09460ada8d6c49d07d546ae35c8022a35305840e9491991762462138c25700620c8413851a782c206628d2c0b7025d468e05b80faa3431eac3e050c38442430c32a519f8dba46762b184d8a337097c38382b6a333199434848af926e22ba8cbc33106720c2407c42558946095211dc21f0475465605b80f8a327089410f80f8a32309841848022878f0f1c14d518f86fe118a8c6c45508c20cba8c5c25f0e061aea8c4c29b230f2314420518585d21c0c03182b2a3070204441c883230324fc421489b925e226a8bfc70f053245f64628910a2f724f444b48e7926e239a8bcc51d22ef010426b51758d761ec432a51738dee1c6a8b8c41b081636e28b7c25721ca09d28b6c9030cfd24d623584aa907720ec49a44c9897613228b5d16b200a0aec7f9516b85a60b1c7f451698c9a194c2b45167800603528b2c25704e12a2603080a895032a2454081b314ed458e37b8718a2c33b0475987dd1d6d457e25d86c309de13228aec8511109456e2958568a2b31eb432a515787221b1401a8272a2ab0c1c05e812ea2a7454c0a181351f41454e7bc813d1f0145460b081948203129c40940fd81fa004408050ad893e42b28a7c7d31021453610e8491034a09228a5c9091216230a8a4c22104a518e624d882110221bfc23c86670a972014394819c8a8b151431c854aa28f1964307867aa28b20848a1c49b102545062ef913fa1d221f289ec66b100912e6298877910261164398419d900620143d586db0d75065e0cb8013033912de12e803f0dc60ebc177828c816312e422784b6815f02c400780ae905f012c269482d801a20bc416486d926e21b289dc4a5102944e636b84d0a26f097c1ed82eb056944d63628270a267128440751318bd613a2897c38708c544b61bf83eca257012c0cc512984ba0134011512789b2164c26b51258dba157c26c4925927a2492891ce6b0ca9448688e8912a23f1b9402684d4919f23fc467511d927e220a88dc7ab0fa944661c58434911717b428484e8907320e444540bf844a02fa88bc6650a5616542b4511584f2008a883c5790aee0d6241fc87f0d0220fc4864879a20e21e2889c9010d01444615b87030e0e2052887c7070569443612f82b6a217059c0e8510982c20742883c94312014416183835884ab08840968254a1cf087c87351038f0a204a880c25f0e120ada87fc477096943f64668851925e214287dc479096943e610f866f04792176494885c923f24bc48f50f78e9a1d646a048a9907e22a287ac66708fe2012879c93f119543c638482b4a1df001c00086c90e6e132448f892f119943b648088ed928623b2875c871120543a641d88f0a1bb087c86e50e78cda11dc11d50e5919e23fc44450e38cd615ba43ac66d10e94386452893710e5437633790dca1bf232c49f8912a1bb121411d50db860e0d523abc6f90e311c8e183875704f60cc2390c7210d4e1c8a86cc475095d435e21884aea1ab10b484e435d88ba0d72869c0f104754346130826308c5433e1838334a19b120c3ac8806a1971f643eb903aa193122485750c7917e21c64a08870a18b09dc23d832ea18705a412948a39282228a860c3ff217f0dec1cd50bd8c0216ec2e750bb8b76177a85cc0f305020cda85bc37f216b0c1c23d8462a16711f40c68238a16308ec11b847d033142be1bd83d0a15b08840df8252a1571b8426b490f9102231649e888c905720fc46246a59056243c35250a982c2008a853c22104a90bf613e82fca14b22f4851c94310f142860608334a13f10ac84ec473095d426e23d833090eb087c07a8481047520f641e88748473087c11c509984361974235822c8d0b0874339848d04911a0e34286350d05425e39884610ca9) (ReplayFast.packedGroup 6 0x14148e552fd8a421c8297dc6fb25f3143c38f52f78dfa1c7a97ac50509a94bce38482b2a5e313ac38f52ef80c602b2976c8e10b1d4bae1008a88a1bf132486f870ea5c7016c97152e980620c6c8b252e7806e0e4413952e580ba0f1414d52e3816a04d488852e191ce23d296fc6e305194b761bf849d07dd4b6e23d90cea5b31b6496bc5130df61c7a96ac1bb02d54b4e179803f00c64b12968c6d905154b3e88e89130e1d4b3636b9176a59700e436892c90722234441c8272a593171c26552c785a613cc963526b8dee49aa963c6d122ca439426552c58dfa1b64961c2b505660a3485b828a8343068441452c18082134a95fc03f050d4af688e83ff04e54aee032851301554ae642e8886a56f063423e92b58cda08e2959c0390d8a1c3c48990f3223a13248b2853506264732923c039248e09ca940c6ef25014abe1ed9101255e482a2b8c6ef059a0a622b5c56b0c9615c2263c037098d4ac6384811f056546a61a887032219043e0b0810f235143261a890c8a55f0a7409681d4a46348c48be5299884e12ba193c3270e5a4a62956c49509614aae33f88b512054aa61bf83b4a54f1c943b052a58e0e0aca951d0f309914a8618786baa53f0d6422e830d004605ac94ec64f0b054a6e397929981720c42931d17d0a7a498a94bc49b09694a5624c84b4a527187c3038ba6a1fb1b2405a8033063e035487e84c8a5231bdc36987870e354a3e29d915ea51b457c931d2630b1d131e2e384c6a51712842315289a16e10e2943c6670ffd4a164389098a5070f540eb520180ba4802940c6c30e1e244446291d2a2fb00cc8be527f8d9a132a93ec8c5053549ee361892ea4f30d0c14c527785da02b2418c831021949d602086d709a944461a19110a4e71be438f52718eee0aca937c477047149b63bb8720a4d71e3438c526985da018c0555267961206cc593526584be008a869d0d320c60b1c82e483190b220c2931c8e11199498636e917ea31301040329188a4bf01944a0525d893e093a921c52f017d490629e84c8a463437c8e351dba38e1b0c01b891321e6132a8e9c05b06861bbc14c51c78d861c3a8e2c70109d1462627486a709ad45f629e915ea28b035c01151358cd208da888c10d238a0a62869c2dd0586417a864c703056542c625390a692871c2427449418df613a2464c1e3119124fe03391c6927b0b248c44937843e42c2497c6ef22f924b635f924292170884920490984be444247fc053246123f602b91da91f7095c89a46398c724512116c21b0459091610e82448497087412548f98cda434a137c25704dd09d612b827484db095c136427384ae09ca117c21b045d08c610d82308453086c114422b843608aa263c4bb098d133625d84cc91ef0fe4864424d843a0932124c21d0491091e10e8246852b096414a429984b20a6214bc259052d231e27991d29163231c458487f918e21fa43bc8c710ed22de48588b691d3242c48448bb921623a241bc8bb106d212e45d884a906b23fc41a486591fe219242dc8ff10b5214e47f885291b324b446c48a5926e229245ac941116920ce4a0883291ab250446a48b9928622e2455c9431155238649788e086fb24fc1be484f927e213a414c93d1051191e47e864691eb23e432348b991ea191a45bc8fb0c8d22d647b8646889b22e4226489f916e1132419c8b508990df644f837c801b20cc006483190620032414c829001920d641a800c906f20dc00651bd841646f215bc25f056d461612f918484e31b2c138515785ae455a92dc49721b1222e037888a82d7088c0b5431184c20c42159c25f05650ac612f82b0846f087c11b423d843e08f2147c25d051d0a3612e828c85130974144428b84ba0a2a157c25f055d0e261318388850f0974143425184420942127c221049d443e036910ea4471c14911513780da44da8a7c4a1229d44060389100a19b19ac86652598ab2135292bc45d08b20fb292ac1b70045043e087802286731a6c3b043338666114c19c52538c96160a928c6e122ed493e0b68210a493191c226924911f5474e01b91d2a2fb0b1c8be524d8a2217ac8e745618dba158285bc49d216d492e0b381d6a493242c45c524787160662922c06305d2479a921c2dd0e1d4806165920087a70f4c231517f8a5615b28bec259068a45fa499d17d0e1d219e4998866a21f097c1f4910ea483097c15b824ea36719b48d951e784be479a91fc90311cb250447251d389761b0c8e9523d8e0e0f7488d4169a2b219540b485c0a477059432a44cb8976132a14dc2590535480612c86ef240148e623f8462a46f04cc04050f184be43c291ac02903da020a919c1250045475e12c91d691e3176c32388f1126e23e2878c3db21e148c637791daa45f1b0c375870ea45b04fc04051e78e0e479a48cc84b12321c3a915c919109548a63c2913aa44f1994910492b840a24aa912d18700f9470e03791c2a44701bc2fb84e880130024086491d927e2472910c52b0ca9215649e8854924f24bc493521f863e1b242a091faa43b22341ba51ff840647fa90dc207125700f405648958ec2225445d892aa3bb1b5c8ee52198166043290bc31f0a82035290ac11f015d22ce4a188b3089947a637d91e8a427126c40f84b4a3b7096416291daa42303d40ca520f8da61ca43c3875aa41b081c01e80a8a417097c878520983f2)) (q (ReplayFast.packedGroup 6 0x8aa4dc48d095527de111822513ee008aa4cd4990a7e14ec72254999c8e150477f5497a92e0aec1688e20a92f3b2c1628e1e9e3b3c7416982c71d953c7676982bb1dcd3c2e22a8461066a524c11182251c9a3ba4011825d0d5a3b5418d82bb13aa3c7478593578ca61934a4b935709a9525e283850505f53c7622a8461066a097476a8e4d0636194c32684c10ade27dc29e85771e3952560a5812ea927088c1129264a923088c11289e50045523e18e8e3ea917097c111822529160b7c709948d807e008aa45c22504461bac12f80232913089411191291c8a009401f80491c2638dc27b91db0e1e172448b8e5110921b8ca4381eb1c860b8c1445487a6f615e471a4247834e091a9a3c70900e24d1a144c3af05115216068822ea9070a7421482fea9031844592547f915e2302a3ec26104be0d4aa3dc65d275151e686e8043286551de1868358a8eb1d2439f86baa8e71ef43df86baa8e3127c0e69148a8df1ac435387c0a8db127c0df824ea8d707048a441cb893e072c12754698cba515aa33c65d28ae43ac33f54658cba515c8758680a8c71b8498e84d728c303c411e545f8c9e17e2a2ec24b28b721e433f54598b2e47f2a2bc471018e08baa2ac52b0add021e3c58086a8a713c42778f76a8a341e47b584fd20fd513e14e8356a89b1214401544b8b76180c2e753ff8cde4ffaa19c66f2865512633790b2a88f10a415182f686b71e141abc35b08b20d5aa0dc47d283551163bb8358a8870a741f85441903a50ee3ba943aa87f1f4ca104d87882210146c3543d853a495c1aa53b588224ed23f5c70b0fd550ee2528812a87319a4859543781d64372a1ac66710321a52a19c485047150c624290dd0aba44f29fbc66727ed50be0758236a85b126c4109424a82b199ca0a542b8b7e05aa9c0c03d0155209e23c8827270150a62ca8690a84f19242fc542588e610b425942af80d20abaa11c667276550860e383eea83f126c40d84b2a83b11b41338413073902fe29980bea837063487c5419892e4352a0bc6db26bb4d743ad5415904e2012a09c1650f631ec42e054118c222e52a07c3db00da4422a06c7b326d9502e23984b2a81320cc45683cca80f19a48dd45ad8b5a19948d85405904a02c2a01c6e30dbe201a873c0eb21cd500630885cea7ff121440253fd8a56159a9fdc16d0b994fe62dd86010bbd4fde41191baa7c314cc9f053f5855246b23a0c74b0e821aea94cc49525314fce08f8352a7e309dc1c083b4a787120407490f9030a062c044809f23224f0a9f7c6670906206425088051022204c3a293cea7db12849f5c77310254f2624193c8a33316bc8cc53e381ca4f8a9f4c307023e1e142528358a7cf09dc1da53e58dfa1c629f1c0d900454f8608980bea7bf09dc17b53dd8dba135a9edc39b115322a447553d990321a4a9ebc291079d0936248867503661f1412683d127ab22bc43e53c98cce4f229e9c70305614f463ba84a506aa01a41ac53cf8dfe067249cc8bb12714f363bb8354a79721dc47553c990464eba9e3c8230b6a1a5a9e2c61118354f0e07490f9066a0cbc0c586df05194f0624d93bf88ea206c25a53bd84ee4ee49ddc7f506614ee613b83b6a76f03a486e53b58f761fb29d9c5a30d294ec60348022a75f1d3c402538f85de4e3a9cbc4a3272d4eb63038682a75745643e053a982ea08b29d3c3bd274b117419853a389364e8641084b4a73f125c25a539d83560f429cdc46d0cbe03449ccc17f04614e5e08d90a6a72b10c4058539390424e4624d90fea71f00fc056538d81d208ea9c5c87110d54e2624a841f21394e1e0cf87c307dd4e1614e8352a70719a411d5381892a109c259537f8da24ba29bed25f0a26071c056525f8a26497a9bdc053027201f29bcc1eb25ce220c042537780724c2487285c4a6eb010c0cd821f046a1952854c06721514dce0a28084a4731f041bf9238a6e34ba409f9182a6df1a6414c536d82c60e229b5c28f01ea065a9b4d33508c54d9e03491a8a6cb00ac09f918326794d8e09f8084a6c31bbc9afc6c50e1d4a8e9518842a4ff172493f50c980d243228f0c04323c2066c8689144a6bb1ad43e0535b835a20b29acc841118a23fa9abc5770ad94d5601484f525914d4e022828aa6a30e44136534f8f1e46da9a6c2d10d9e0e5403e888304e54c4e0249312a48f1b4492351738daa0bac8b9534b82ae03f29a4c7af0711478602191e0a68f1b9402692c2a68b012437183b3051923c633885bb11e14d0e02384d2a683140c26b533f8a06134a99ec6c525d14cee372804d09b14ce624a90d4a66f226c1ba53358e5e0c42999c6b50d521f02967c6c50dd64b3c9745237804e014c91b53318a2a135a997c2e321e14cb62f685031285246648c8080a6571b9402684d6a65315cc993c5e50ca9060e0c18272a64b14d4264532383e2021292cc50124b14c8636892c8a63f1b4426491650a6a0c4c8d145178dae145c92c531d809642aa92cc04724b14c6e18d8374a63314d489c53178a0a135a962c2e7258915fe2bf8654a3af1bcc8eb53158b1e2384422531385e21b64988c3ad05194c3e37988fca6130e4c98447658daa1c623b1c7630d3a1d92986c53526171b4426453098d9e09ca983c391198949063689240a60b14b439852b986fe0fba0c1d2b903054c0e3798298a603146c38f52ff8df6) (q (ReplayFast.packedGroup 6 0x38b418f80410ade3c342a08cab012a2b6244ec46108b601dc1aa8359067627dc012889d1c9a24b43659165110a226c1ba846108b63cca44ec46108b601dc1aa835913ee115419a86530446193411291290ade2274799c145027e441c723489d809208941119129067600941108f3321de485c8fa831f06ea226444e891d1092487c03e8e7d03ba077c0f58e931de650861ed91c0a42f089411191290102210c42290f311360dd418f8e451c6e1b249aa927f0992392472894992916392c17386fd0a42472a877ce4f1e1a0c7c2a08cab04fa0a741718d091a2a0ffc77c4f33844a088c89480031e6650840428843108a43cc427889b21de393c90b8f0ca1df01548778375063e391471b86c926aa1c242648e4911165262a10c055044a088c894822103ba508487781d300aa43bc99794950bda07ac0f88e80a1df1c9c71c90ef1d2552563938e431de643be18f854121dd508602a8e851d3207ac9978ef89e67000c79991f4a6af15e478f51f59c8a13c42bc8e469e670c7c1ba8899109e03544f5c579293124b60128e4d1c7e3b5c09f83751132227448e884f1092487c767804b1cee223403e800301aa14fc2bc8fee911b088c11081dd03d6077c7668e8f106b0f6c0e84077911a01dc75046a5827e009441a808126c601540f886a4906b04fc72680250ca6193427587cd26f601f472e80551d1e15e44a181c70ada3fbc29f8b5c8f9b07c40f286a59da2470c7474077a6ae223403b82b9292e0b4416982b30dfa38aa03bd3571c361a9422a8461066a223475e87271c9a1b2c1388885123e1cdc29f889b294e487c4449357044a088409f8375068a3a9403b94991cc627ac4964077827e095c72689f7004a005422a8461066a087c0258f331cfe1c2488082b30f9a2f94062807709d614149678f1a80ef280410f8be5109234b44a191f516c605bc03b8834a3eb07740e3807d00aa3a523e6c7091cfe19343298651212e115422d845f0f3e0bac36b871712823bd41da86bb072207ac3e6942116ad3cce22a8461066a0894110892d1cb627ae2d2812e925b2b842bc814e8f4f19cca2e46a5a6ae1154230833513ee223475e8e4d0c9a194c3289097004a38fc70986cb05a2459444088c5125a1a94720805723ad1a963938e3f0d9600941689165110a247c39b911d12262224424888110be095c00a845508be3ccc72586fd05d6443472189eb1c8a526425d91f50d4a1e9c35d86d50e2a39441db83931a2147d63788e5307ce15e47248e3503e24dea4f5ce431c7e095c00a845508be012c36b8e37076a1aec1c887a713d61a9437887cb1ca53cce375870f09d613dc27f8e451c92012c9968943220238dc71c85d7078201540ef91f4925b11542308335044a08844968ca1196239041a382b31c6a1bf4799812ea6af4d5c71d548f844a0884a4a53578c9a194c4fb80410ade11542308335111a3af43938e4d044a08849ab948f0d9609c4442891f1136487c39b9499294e525473154a7868e04d41ba548f808208941108ecf0a8233e46558347012a04bc72e535780820ae4a478ecf0a8233e469a834506ce3b2c9ab8ad8a91f0ae402082d30576523c2a08f09112a3b82a47c2bb0d960ae401e8727004a087c67c8bdd0e6e34d41b3892315b220e4049935704ea2d740ba8e78a91315046554f0b81323a140bb8b5c911b223475e48958dfa0aca446c64d0ca6089411191290ade27dc01f802508aa118419a8727111a3c2c709889525e6390244ac2c511293c2e18f8f0b0a821b2490f8cf91a6a32ac490834506ce233c56c84c926ae388427885a51dc54d5e15986fd1e6716943cf4f0b863e389449692f31dc124b61a282c519412236024803f044a088c8948025057209f4785831f1e66389473e813f125a3b841a286f300ae0dd44468298925b0ae4112822322520b8c1738ef31e1207ac37592d1125a48ac9b152d188b6117c27584fd09fe3bfc782910112861c2444592658bd60fba799c31f043e1504364921f19f22f746848921068a233c26484cd02fe39e470b82e709ee3a0a785c2b90e4e00fc1128223225200947228e130d92225472082e305ce390c72584f70dd652244968e47122643cc9474895868a1bcc02b8895053127dea5189f69dd3020476ad22b238d27de785845508c20cd4111845b044a4b444fb926506a927de7268223044a524476a89f71e660d149328ee893ef52444fb8223044a14fca4793571e3e0d149328ee2a91f088c112926529494d5e1118225044204bc2d289ff00453b56a488223044a393c1a292651c81393676a948f1c994b46785845508c20cd4329822308b61934112856d0046097c1aa92d1294a524476a93571c993b5618d831f1da95296a52834706863baaa52c6530c9a194472f834522454b4611282210b3204ba785d4a308b611542308335292616041a98f0b044608949ab92d10045528677083431cc54d5e7208e351c7e0d0c18e9490a5a3115423083351e160c7c96893570b2e27fa9abc21f063e263c4fb80c9129a16944ff52d188aa118419a8f0b29264b444ea86ad0ca619342b689f726ae5262968d4930ca6088c326822525a20c7ca518f1d004627fc3c7856d2941528e111822529394b4615c8e4105760b1c71f92d11c9552861118225063e27dca4c853f22523b8c15d8feea93f461c040549d84ba) (ReplayFast.packedGroup 6 0x1454726c55709a934c627584d696bb0b240f8808295bb1e5438c49f7844608948f949eb8f2a4bf2496c5c719c51f3636987950a421c623c7c6d30f1b1e1c38c45d98dae146c97b437389d624b48b784c882df050c29e8ad88007000c75c407780aa077c03e400393ee115423083350ca6193403b800302de0c7c2ec8373008215bc3c68097013a1e3c2868eff2932050c56c478f863e150456c8cab06ce33e43bb8d348f1b1934020803d0ca615bc0b7831f0f1a15046948d2f0f1e3a0427685771cfd1e3e2e38eb28f1b0104756437388aa118419a89f700ee000c0b7857706e51d8605a813501a90dce18f845508c20cd4329864d0ada389c29f814306e5176622a8461066a27dc03b80031c3605bc0208ead0c9a194c020856f007a00fc18f86c90a82176473b85771cfe050c69a8ad9012a32ac15d8e790e0649c22ecc5770a4f00fc3528cab0bb2025c2938ad91e3a04d40a190c91cc91a9604a8ad902863ac22ecc5d91a5200fc10f8bdd004a32ac78e90c90d4a2d740ba8177099a234441c870d04ea3b4a352c09322a62b622ecc03f007a1a9437b85d923951a9610f8bdd08aa117c1de87cd1a11176610f8bdd007a00fc22a845f01320bd45ae83b502ea34220b7c0250ca61154326845f1c26010401f803d0ade39147268e3f02de392c37b85d90d4a52643b085272396026417a8b5d1c860ed420a8d088ec338dc7228e490b8e34ba352c6f70a4a1e3c3b245d99c6e38fc722845508be1d820b7c2d311f62224467928f0aee391a001ce3b00ee15dc001813f063e01cc03b89f7004a115423083350ca619342b685d90a7e526478d804d05be3fbc12b933d11022224424858102a63994029816f26f51766329864d0ada04fc18f807308aa118419a837382b22b620b7c025043e2b64549894f0a7e5264062804b105205bc73f400386e601dc4fb86a505a21b2c974888510a21bdc09f831f004a1b542ec80d500064dc4275878d0f1e1c623c6c13f063e01cc22a8461066a194c326856d15b21bc62c081528bb3176428293188bb31b5437b94990f1e0f1e285871886e701dc09f831f13ee009422a8461066a194c111864d044a0dcc2ec82b90de244a402486d904fa0bc42b786a50f1a15047798ee11cfa07ac02b807d108223141e391a11e211e3615c86f708aa193468488050f1a1d94275892d1cf239f473d80570d921054951807c925b087c5ee87cd82fe34ba378c02508aa19347658057100e0ae409f831f00e61b543e6892d0b021bc2496c6f70f1e46dc38c8ecf09d61b24491c4c9113b232c04047cd8dee150429f8ecf269e3fba2ecc37300ee176435286d5240a3b72352c4550c9a201a2ecc07708aa118419a86530446193411291290db215bc2ec86a50512201a352c31f1dbe3bcc16294888bb30c7c16d86a486e70c7c03b89f708aa118419a86530446193411285d905b61f341b991290db215bc352ccab240a150478a43738dee0acc19d82b505b60fdc09f831f08aa117c3528edd108a481c44d83b706e6104465147cd8bb201dc37b813f063e01cc4fb802505ce160472e86f1016a1e3c3e68843109e03542a091b71d9d1f3616d80250f9a4dea2ecc5d905ce0bac76645d980ee1bdc09f831f13ee005422a8461066a116c86482b3113a1b642ec86b522f5227686480731d9a479c76d86f10f1e4bf48b98ed10fb23b62378c45508c20cd4329864d0ada054c7f7853f15b1176686486f70446089489486d9231617647308ef30a824bc487e45d988be19448f3892280ef27dc00a845508c20cd4329845b0c9a194484b807706aa227415c85d905a20b7c16d86f108be194471f8e4b1c861b6437e91e712591bc6326865313ee194484b846108b601dc1aa889d0572176416882df05b61bc42b7835908aa0cd409f89eb063e047c56c492d8d76248e14487b68de3005422f8651009a3b4c4918ecc8bb3227415c846108b601dc1aa864d0ca6194484b89f7002a117c2ec86f109823ccc16982cf1c56388c491c6fd0dae479c35d92ff0f6d1bc62ec8e13063e1154230833508b601dc1ac86530c9a15bc7128541023e485c56c45d988c2116c03b8359023e27dc01f8e4d0c9a194c020856f08aa118419a845b00ee0d5444e8ebd043e19443788f331c8a0b4c1678f091de6491489b91bd1e223a4c78285f90bb22f8469880c915b91bc6230845b00ee27dc01f8e4d0c9a194c020856f007a22741aa833b004a115419a86f11c7e150456c8143220e3fba378c2b908aa117c16982cf0de21504a4c8e4b1c6e149437e91cb0ec339441de85c9072a342a378c6c90e4e087c5ee8737123624844918925119e20e43b084cd04ea1ba4378817f056a39ec1ee8e86913b118403b833b13ee009422a8335113a24b47858f33063a1b2c8b28885123e522c71680411e19522e79986cb063a118422d87270e6e485c02091072931485e230845b242d3c2e22a8461066a0cec496845b06b2194c32684c10ade3c2c87792179c26050c8838e26a1df00fc7504f0b8d92009410f831d22ca2214444891f119e43bc7278e2d0a8200f45ee8cab1e161332877c6c909821c9c4f58736925b009449690ef1c26010401f8e451c9a38fc364837522ca47d688e8898a1df0c7c1ba8899123a447490f82711e673ccc02680411c3d3cce712803f1d9d24b6329864d1c9e)))) (q (q (ReplayFast.packedGroup 6 0x88479d8e131c5a387c713831b05a64cf40a188851136529c1ba8e15067646a60ac812e9e77088c11284ff05be13dc27e91ab1dfe3c647238f8f1e3e3fbc18d933d110a222444d884906ea0d14771825f265a008c74a804b00ee39fa50dc04f09d6000c50d8f3b09ee46a479c8e44a35346a479c8f0ca35315e416f8f391d9e398c18d933d23ea529a84bca950b4a2fd279dca1b1c2638b470f831b05a64cf4442889b294e15e470a4f398dba425a50dc04f08c2116c50d8e131c5a15e470a8359026a0d1c79c82b9058e4bcc7104f39844a088c12e8023043e3ce46608af317ea09e468080d10b3235da79cc22504460974011821f0b4a165c55e8a9515d609e4707c0d1159d286e112822322520974230845b05be13dc7228f0d027e1bac011857906b2398c47880b500a60d1c2d29111157a3b8417192d091e3012473e813f004e3c34230821f08b60d6473180b500a60d1c50f8cc117ea286c13e8d4d02e205d44168219908601f2027cf391c36013c10c8e0f11e20894111912904ba46a40118049027e0b7c230845b0af2441c79d88411092231442f8917236e14249038e6b00a623fc77587091286222c2eb91f8a40f48bc6b783471cc547e67358e851d3223fc0ae81df1dd606d41e0910ca36f3ca49178f04a1fb014c02a8e671116396279dc02726c648dc04081dd1cce01540e98e589e7315dc10c48f19c92089411191291c8a00b436188f09c1f08648d48e1b05be013c7078f39248a3b4279cc45508c20cbc10f85770a1243f46108d2d01a216646f84e0f9c9238fc362802b11e30b7c2bb8e4f21fa1bac098870f24563ce210cd1a91c360b7c0278003043246ac8fc8e0f1c92391c8db8e3f0d8a00ac79c8843108a212487988e1122e1c3c37586ed1c9e3cec2f591c50a06160472285910b1e054c26586590a6e23c459351f98ca61934112822323f244a42b480030dbe097470d91ab23520b7c01192070e521d6c13c86f11599481e329864d044a088c8fc91290ad2386c8d591a9009e1c2c90392171e0a14a429e8df0a42f386c8d591f9044a088c12e80230092194c32691290ad209948d482df000648f473e8f0d242e1bac38786c11e1e49c40ac8acca4e31b7c13e827926b9498e0e98e92a40f089411191291e3248f477f51f99c36013c7509207248947ce1ed8300a353386c001804f235247cc16f870b0ca6088c10f864d044a47e478c92451da2097489480231e0a15a4294804922fa14f474088d1183237bc0bb884b26c5491616f9365259e014c79485811ccd47e6001804f1c3646a48f992071d421c2c8d480031c36013c8f991f90f4646ac90382df0446089412e91290046012491e8f0d1cfa1bac90b870f0d823c3c3fa8002a42f009c489891721e621249b1807703ba074c90b523d804e0b7c9228913122e43cc424923d22fa4d8c03b81dd03a63a52922d22f24c63c7a8fcd1ab240e009c16f8223044a1ca43c4870123f2210c42490f3122e3b7412e86df225248f435d8f1522fa471c93f86ed1e421eac791523d8446089412e91290046012473f917d1cf9485e11182251d1e3a54894917d1d2547e60139363246e02040ee805503a647e2903c2df267a4d94967888900a60154424936303ba074c74c91f98b0239628f9d1ab05be39248db8e3f0d8a00ac79c8849122e4d84720825f23e61c3c72286eb0dda140c7278f3b0bd647128f9c2df08aa193491791c71c9e1ba437687290f12067479d4f399e7202040ee805523e546de16f8223044a097436f91290046391401280491c6e46dc79c807703ba47ce0e98e38a36f210c42490f3122e49fc91791c71ca2393c37686ef0e52394c72087ab231546ae0a2813f1c8d46a670d82df009e3acc001878b0b4a43f62bc850908c2115422d845f06b243f45618ae9294a1c248868943111617ac1f782e3084a0cbc585836115ad43f609c813f1c693bee169933c9d3717ac91e404f8006013c77d87e31d3520d6013822304424d8c04081dd03e2079c02b8ecd1d1e20d47654f39a90e3b5277dc2df0006088c11287e90fc61f7474e91291e763ce47288efb1db24d94967805700a63cd47768e6d07ba46a279dc2df1ca63b6c9b292cf00a63cdc2c08e6e9e730894111912905be1fd472a8edd26ca4b3c02b91aa9dab02149b181451c8d3a7678787f51e29013e00187e31d360b7c0274e9b9c5e1fd4719404f80061fa476a804f21e6244c91788cd11c21f743f184c10e16000c79c8e9b1d3a15dc2c0814502a652042c84e9b8bf61e2c3c485291e76488c74d4ed58fba1f8c421884921e6245c9178ed50dde47cc8db917d1ca13ce679c87f51e693a7674e8e471e3e48dc2c08e649d3b15dc2bc8e4f246e39aa74dce9d21fa3952027c2df005a130446385c51d52485c09f9363010207740278057043e3bb48fc8e78809f485c9b181e703ba088c112825f240e0b8c74d804f00453a6e10f82211d35485e10f8e371ca20ec40cb81dd03f6020c02a8e38a40f087c110936303ba079c9038e9ba81e065c1d88e9aa40f43c47395205805a07c40429363028a521c72351f3a3be46dc79a85771e4146de8d587f51e7546ae36d87ab0fea3ce4778917b8e52462a8b9c223043e06528b7c6dd1c9943f60f39362a12f155c26841d3844608842f681d29e170a041974e87844608948d545158dba) (ReplayFast.packedGroup 6 0x250c37891ab125a387c7159245076a2f6c91182131ca62d6c18d8fef1da220d473b8845111a238459880d10b1d2f6e22d881496b7087c5ed8d0716b605d473dce8103e239ea729c45508be0ed471f8e371c8607ac1c88b789c634bcc716c11f158538ae32882eb21e2388693985f89c3f116c70cc3e7102924b68ae800304f211542308225044644a419786f1235614144a185d704be008c02580250e1224b47238e3f1c6e13ec1688e4907ce470c7298e3900aa05740ef8077269a2104728885f239606d417583c91c8524b632985050b06250c112822304be008c0259129004a115422f892d1fde39fc18d8e1f1e3207b470c9137076a3bd41c88ad116ae047c0e391009c330b4474a8077108644749a88e1923dd387e168870923863a5402a81df00ee4d344218f21223a472c9a88e1985d63bd2496c50512860894111825f0046012c894845508be13ec496910125e60bac1da8e191da23a0477b831b03d60e445ab81c70425386622d845f07ce470c1f7492d823e1414112822304be008c02591290da61c24496831b1dba385e3c98718925b1b4c5708793125a2aec16893011da124b622a845b08be0bac14e83b509622b4c5688ad507f23bf2378c2250446097c011804b225213047098f33063647bc70b845508be0bac71183b50722344419cc7931c6509e68ae84610446116c11286f11c56384c7138e2102863a6413c892d06aa38b41a286f31c3244a470f803106360dd444c8897223a249419c91649c3338847138e130ca6116c326845f0ad23894276853d1c520f9c8e18e3107ea38641e58d52925b09e4275915d0de21bec98c948722d109e674c915d1c56389c70986f10df6000c3698653044619341128edf0e521e1c8d4825d2252008c2b48e2500924c643ad853d1c2e143c13c892d1c5146a600186f11dbe1e1c394915d0da6194c23084550c9a0cbc50d85690eb53b7e74c8e2b1c42457470986f108c2088c22a845b044a0d5471683451dbe44a4282832f1c3e0c6c67b4edf9c4e384c329864d0ad2389429e8cbb1ad21c5c6bb4e999c5638848ae8e271c261bc400186d30ca61184111845b0c9a089415c82c3292e388c894931325f615a47128e171c5214f42e3929106aa38b41a28d709c57000c37886d322ba194c111864d044a46ac71582b9058a0b6ca4b8e411dc63b7c894931325f615a47708e791dca14f42e38159163938ae8ae91ab0de2000c369865308c2088c22a864d044a38ac72080571d3246a42b492f70102210446291d7269e393a8d4ce991c56390402b915d2356088c1129129290e3cec7278081230e475a74cce2b1c82457472391ab0de2088c11284f109f639147249129290e47748e18f3b1c9e38dc71c81df244938ae8ae91ab0de21bec00186d3044608940138e2b09d64d8c8948e991dc63b2c27d8ee523ba470c73c8e9100aa077c9a68eed0eca1d342684e99a2ba46ac71586f10df64d8ca43802700ae46a478f84fb1e5252041f391c300fa3cdc74c88410dea0f2c93e54878de2286c00154819e5247748e18e8503be3a628d4c461044a4574329845b04421d748d4536389d64574329846108b6193411282210ad24c648d4c3552352160a98dd31b1d9d4d7677184f11dc1489602b922523ad4c6600186d308c2088c22a82250e521e1c3ad871d065e09e4a4e4e2ba2ba46ac37880030da6194c230822308aa19341128e2b0ad24c649a7c7290f0e1d6c197825d004609e49485319804e4c6402b80811082211446288e123ae3c7c786853d0b1d4c6698c8225044609740118049004e3b8c7708e790a7a4c54042807703da3a448e18ee4a633009c98c8ee31dc23b2c9bf933da1ca490298cc02700ae02044218841223a23148eb8ed726fe3c32715d15d23561bc400184610446115411291290a0a0cbc50d8e2b00ae4c62715c225044644a471593199d960c6c69687931de138ae0138081108a238442088c51086447411282232252087c12c91d71dae0c6c13689f513e62f6c011804b1d0a05c441680c50b1e3c7a50dc78723d11bc68ae804f08c2088c22a82251c9638ac78d8ee7027e0b1498c8f2f14363c24894832f1da60bec18d86f11575286e98c8f2f00ae0b1409f80270a7a13c40408843108243cc46284c90d3223f450d531980ae0b1409f8027044608941a291d71122224c44d884906ea020418d84f11da644a47844abd829e2af297fc223043e01241d68209032545760278eb70df6118422a915d065e000c3ca86d304ba088c112850b004609e438e52f7804e00b4722523d8dfa48f28aec00322ba164c978c7950da61bec38c52d195e62c4c951c36115c14576285915ca4e3210c88e8e151e29491616882db1d9948f6175871aa2bb000c3ca86d30eb61abc38c40d5a2ba035290bc223044a008a7c7c90f05313cee01580271c7d3856168937e94371604734494f85721c6a0d0c2e70e35013e50d85770006286c02784eb0446089490386dd225206847098e1f063600c4169933d110a21442c08e150ec214d426841a188aa11841128223009e481c894832f143613ac11084ff05be13f48d58f191c8e3e3c7f7825706364cf42c091c5110222240a98e650bda21244a78aa7016a014c74a81a126f5286e0278223044a286c79d9129240f481c27b84fd1dfd481e71384ef1c493cee50d804f044a)) (q (ReplayFast.packedGroup 6 0x523404e8e470b8a2f2c0b790c91cca04d4027825f19723bfc329864d0ad2118422a821f065e2d6c7f782d30fce32ac04b8ca9098632b20b7c04f0b8a097c65c809d1c8e194c326856908c2088c22a822505d20b941978b5b00463fbc77a8455043e117c01e80951cfe0ed4352839117aa0324568409d8ca6193402785c504be32e42b484610446115410f845f044a38ec0a1837305da0ba4172832f004600f404a809d01320ed455d816f09de253c73e8a9314f605d4568416f9e123b4c18d816e8a4f4394264437386e6000c2e286530c9a013c12f8cb90ad22f2c3819291056638ec0a18461044611541128023007e0cbc2938d2922fa234441c8efb1d4134a601f821f129e38a404b8ca88a4f13bc3bb894f1c5232c21b9c0030b8a194c326804f04be32e42b48bcb252238ec230822308aa0894784853d0066008c01f803d065e3b4c741831b0da20dcc2938d2909da3c9a21dc4a908752f2e02785c504be32e4111821f1c2a2f2c15c82e905ca387c7118e3f1c96393c7228e4300721b14277922f122644741399157071638dc01e819a9c47013c2e2825f197238545e582b905d20b9470f845508c20cbc329864d0ad2050c172825f1972194c111821f044a08840118095013a2aec2c1812f067638ac0b784ef1c45387e7238eff1e3e3c6c77a8fef259e13cc78c924d0fbe3c8a5e5ce150ca6193402785c504be32e42b484610446115410f82251c3e2f2c7238f1b25e6008c19d803f065e3fbc1698efb178232ac44280c9266d2f2e02785c504be088c112948d009e171470a8e1f0ca6193412f8cb90ad2118422a845b065e485c012803d25e60cec1ac8bcb028638ac08f816e9c573c247678e29263647d477d4bcb9c9639142778bca9c533c241698ece9c3f389c70f8b5a9c4f00fca514e1f84be32e44a78e1f09de38967258e2386363b4a70fc25f1972253c11182250046009401e8bcb02860c6c29e928d1da52f2e10f8e3f1c96393c71b86d105a61bac8ed922f0b8e244c724911d0a2209cc0bf8bca9c2b013c2e280030da60bb437e8e1e96b7391c18d8fee929f253c7224ac58f261c6a496cea1059e3aa22e2c04f0006118422a845b044a0884496832f0b8a2b1470a8355025e2d6c15c8f1d0da64b5a70fc5130e3d2d6e0988e1716b638ea70bcacf292138562c085c4958b17142c0885b9d4a0d1475e45c588aa1184496832f1d62013c0018ac510b652942e28f1d162a00c418d8e131df622144448851119e38548be94a09c2b050c36e8041197225343f380a309aa14d43b08cb913fe1e247384e139cd20d0c7734b159d960d0c72e45c5a41e1e1c2e2485b9d622b140a1845b08c20d4c22a892d065e000c329821f162a27944c8831b01a2030c7658e5d1422016c8b48583021a216c4498a1b1d963c748e98ed2962b3ac4562814308b611841a98455125a0cbc02780030ca6088c3268225197215a458a80231c263c74567831b1d9e13bc7694acf959e02546504e138ca62f6a65cc223044a01040114b159d622b140a1845b08c20d4c22a892d065e013c00186530446087c32682250ad2008c58a8f1d17b7483c2c14b15812e2aec04a8cb8958b118422a892d065e3ac402780030ca6088c32682251c8238d471f82bb0b062c5401180410ad23914562920f2502392a58aceb108b611841a98e411c6a04f41a1815512a12b16329864d0ad2391490784ef1c952aee58a8a9b01a22b5a04bc09d012e2a4456280d115752d6e18d8ea0929f0c6c767492d844a088c12e948d009d23c612e948c906b118422d8225044204bc2c083548fcf088c11289d500451bc621782f683431b4c3c39162809f013c0d08eb684f313c499e8e14834309e48ae800308c2115436981a10e521e1c94882e7065e1d6c2e2d1e922d1131e1759290834309e40d082eb23ce2f6a0d0c0030da609e438481a109d6385c37881a122ba38cc78a84f11e490ce619c8f0509e23c6219cc4f509f63bfa0d0c6f1044a088c13c825f0046457400183390a1e20d40d087931caa3bf479582db03e23b54421927121e63c9478a8edd0a7a01242638e888343457441a91ab0672143c329864d0de215a413c81a11caa3bf416d85c5010a07c475945c59e4a210c88e82db1e2a14f470a8ce705ce3b720d0c8350672143c3788225044609e412f8023004a000c0d08e431c8a392416d9205108643cc2e287f51ca1068641a83390a1e1bc400186d304f21c248ae87e71dfe3bd478c82db240a210c88e8e1503423fba3f3d15d106a46ac19c850f0ca619343788569044a088c13c825f0046009438480030fce3bcc49682db1daa210c88e894f05ce23c49588acc929f3b3c98487f51e1d1f9e00186d308c2115429e87e7129e339c173832f1da20c6c69a47e78a7a000c369846108aa1c6c173832f1a6a0c6c3fa8ecd0fce3b6241ac3390a1e000c7118e291c661f9c3fa8e2e8673194c8ae864d0de215a400188351c26389c712853d067237c241ad15d0ca6160c13c91ab106a0b9c71882db1d5120d68ae827912861bc4230845508b60cbc41a9223102924b677981f11e0920d68d586530b0624b471d831b106924b622d845f15ae047c88087d307dd20d692291ab1fde3b347478ecf03ca14f498a8ed48de3000c3698225044609e412f802322ba118422a821f08be44a4282804b065e) (q (ReplayFast.packedGroup 6 0x3932729c08100a6396a728c22111a243cc4258913010202148e3805300aa07743768e591cde0fa48e04e4f82f209ca726ced71db63b64725c7290f561b6c8c54e45828a14e47098043001e391c1618e450102021402b805503ba39e474881d303da3b92722c5391c2601140218047002a391c1618849122e39147258849122e210c87982c31d723b847148e790e521c0493f91c71dda1bb436d8eef0f561aea725c2c31092245c9b04e459d9e3b2c36186ef0e1d384e723853905863ae411182251956391429a8563028a392c72680811086210487988c522be3b3c770825d11fe008c0358e129c9b088c112805100ae008c12e8eca9c9714e47238e45028a32ac1618e4b1d72158c29a82c310862124879891722be4d847704e459956391c29c82c3043e089407f9193062604c472288fb11122124725c0811c93015c7524e45a32604c475c8225043e03fc195831319560b0c76580570dde02540408ed710822124462891711fe471c7224e478a7201cc75c8025005a00ac0148cab233e38fa722c5811c2538fe7678e7d0dbe1e2c195828f075a0bfa712c5350d4a387a710c31301fd387e2ae85631dfd384e10f82251cc639742b1832b01fd155e2ab894f88b6117c32887b70fea2042352c6c30991155e404819c8a73013c001807305863ae4038806b0aae0bec35281530a4e14e456646a580e6000c038855705f6116c035846106a6014400782c31d7215dc65086a51dce3b2c720894f1dc13286280916e8d4b000c02886a51e5e3b5c7278f0d129f13dc9b246a59e7646340018051009e475c4498849010238fc1a48ca1129e13dc7124557800601ac038806f00a2013c0398eb90d4a0bfc70f85770aae0b0c7098e211cd639a472f927b1cc5388671088411092231448b8e2911fe4c3c7974e299dce3bac9178ee08aaf14042ab4e1385863ae4275855725ee38fc70984f711e23b8474992ff11fe39f4449884900ed384e71f92f71c963a5c7738e131e1202d427a8e289c7f39a427b8e629c3f01cc00180710d4a0bfc035806f00a2003c0278e1f1c7e39a427e8e649c7f13ac03982c31d7238fc9ee92069c7f392c74b8ee71c263c6c01380b509f638a60858f2710824bfc03b8e829c3f01ac037807100a20b0c7148e4b1d2e39a47738e131c3d38a603586531c52160a70bce651d2a391c7718e21004e02d41a18e169c53006c75c87290dbe1c0435d806b00de01c402882c31c52397c72c8e350dde009c04088411092231448b89290e1e39bc36087ab1cd938a603882c31c42210446291d31d49388691b8e3a8aaf155c88f46a5800601ac038804f00e60b0c3528e13294a388403584df0aee054c5614e21a94a13f42bb8abd9dc60d0c73246a588b6000c035846100e20d4c027807315790b0e75c82b9058638a43528e210f1601c400142c38df60b0c15c878b00061b4c26f871e8f1701143c542c385860ae4a4b86fd1c7e2b147194e3f8586525c15c82d10dfa3b74562c6d31589002600481b49c6f012c8b94e298586386a710cea105b23ada496c6dd09a11e2e36f832b05150b0e1618ea500c61e2c713892c85871e2c1618ea88f170ae4714820b00ca1e2c8f38e2122c138c62ae91929c43082c0ff865123ce17e492f478b9c5207fc10582b90ca21e2c36985131c42497a717c147000538a67148e2b801e00ec00145c5844608942e24e2980ca38a415c80ad2926144c78e4e2985721b7c145832b1c4701940014243919648d2120c241048649220c1c6cf072a060a70fc027246e02d470bc10b1081385617892fa9a530b141a181e5078a4dec8c382949973118422a821f044a03e407e8045066132b60a6803b015532ae111822504be01c40114ca98da200e48c1916484b31b6497d41ad857e0202085c25910aa231414c829502161a7c0d6882897970d0c5754b5ba40e3ba477f4acf828238ea4eecf1f23ae3b8a4a4d0a5095523c627b84ff1e091f9e03892f28f173adc1638ea48d4b0b1416f8ee68a731e2476345278ca6160a04ecefb012f47d41ba4095868a48748eb40878a7222e2027c0031c7604d409f8e5b00be386a001c04f012e14340278223044a23c4001804f012e05bc7568097013a0ae40438e3b0a6a00cc750831b26fe2214428876101290dce01c86d10a4e4dfa04ac5791cb5021e04b800308aa11840278373007e0cbc04a8087013a0ae422d8e3b1d7a1a942bc83588d4b00fc750831b291e396c09a8347159d025604b8003012a1e2c22a804f06e600fc230832f013a0ae422d8579220e38ec7508ebd1cb60c6c09a83471c2d025600186db08aa013c1b98097013a025432685b71032200a1b9c223044a0dcc2e2c6ad00450dce111822506e6008a28cc05b22210dce001804f012e118422a821f08b6097412f86b7065e1d6c043879706aa523ca529491132228440688e5482df1b7402085191c99027604e8097009e118422a845b02de097412f832f1e3a27541b9831b0b8a523c2bd83548b8b097c720845b28fa38d41a189d686e7087c4c6825d1c7e034406389dd0b3225220b7c373009e485c0b7809721de38ec18d8efb110a226c2bb85791d7a529c72d4373809e485c01f816f05a63a820b7ceb7013b025c02780030da61e5429286fb0e39025e02780030b8a2f2c04e80971e360bb49484097809e171412f8223044a) (ReplayFast.packedGroup 6 0x2d44ac8ab326b62c0a47fca1b11fe3a4c4878e588a4f3ae417892910a4d286e7798e61121f14f45e548ff88b6117c1fb83c51a520fac731853d160523c60288cab00de01ac70b485ba2d2000c02780251d72074c039846108b6216c655806b06a6054c5748a1b2949216e8b4850503a5155e173878a8a73051472544c7843e089407c875901ed0f9e26490e522c901d629a8e20804b003c001804703a63ae4230845b0df601d414887cd004a0f9c8e1850f0f1e0d542638eb109e23ab2263c45f08b60a441fa885b1d823a2c1e58d50804b015c37d80450086011c0128015001e3ae436982c30672131c29c8e771cfe05140408ca91086210418990f3118a4c2c8eb8535241e3a1229cc0470672015c022802505863ae42ab8843108243cc46291d711e2051429c935509923b44794853519520c4c9074539808a3ae436885391dad23c67f793211e31155e0409235028a3c6229cc0150da6115432687290aae1aea263c33900ae0b0c75c8e7d1d9e3bfc78288f1028a48d4912934d10823c3478788c50e521aec3d58f110dea23f42c08e6280eb074c37d8eb90da614e4752807503a61bec0078003008a010c02382c31d7223fc2638145121e0bac5628f24898f3ae40e9800f0006011403a8ea511fe011c01282c315ba131c70981ed010a210c879911d1c3e3bcc9908ecc9c3f003c0018047008a009475c8e1f1d9e49fc76c87f51db9387e1618eb9158e4c2474e4e139e0a3b4477b8ca18da24de2563c6d125cd2afe55f8a7f02ee2a5a55fc17f02f229d2263c00f05863ae4230821f08b60bac263920b0fce0d649588ac7152205dc0bf8a7908462afa56ec00f0006010c73a490f9dfe39fc7f78ef525963c6247fc6fb001e116c1f3850f0f1e20523e6c6fb0da614e63ca83c680eb074c37d800f0006011402180471d7214e427a807511fe4d743e68ee491ff074c00784eb0df6000c0228043008e009475c86d305862b7427883391cfe3fbc8e188ff0da23a5477a807711064b9a03ac4f109d63ae436982c325e23b8c73f807500f613c427589410bae0ce47f783e723861b447918e9502ba23fc77a92e70792220442f81b491ff0bac97d4539801e000c02180471cfa3b844788539028a04e447f8efe91e307b46508f048a73003c0018045008e3b3c0218e7d03a613ac37d80251d721b4c161853915ba0ce229cc9410bae1bec1f391c31e223a4c02a807702ba4d344208f0f10be472c0da82eb07923bca0e9c07305863ae4230821f08b614e40e984eb0ac23adc27e84f7240e23c470f890f001e009402180450aee39f47678f0d0af20d643628e6300a604e41a39097194201f4912884310823b8488e885f0e12250c88082731116175c1e08171036a3a4a650c1dd03be498a487c2c31d72087c1128cab1c6203fc770814906260cac3778e631d9e23f4015890f11f52d6e12e80450045074e0e98eb6911b43cc99280fe87bb1b74023919c83a714e40398eb9043e08941ee81d3004a00b401580291956387c71f80ff1c260cac7f741d387ba14e40e9888d1c8a32ac02385771dfd223629c83dd03a60b0c4468cab008e010c0228eff1c9a04e447fc5791cc5223629c83dd03a623fc1618eb90446089444691291c263fbc78f8ee30d8a2d6a446cee1111a015c731813919420202709c6dd24b13286a528e2491ff3ae470f82c3001e0144038806b232623fc0988ca101023b849ac8e6283a70f7429c82c31d72087c11284c103a6384c007805100d623fc2ae85771c6203fc0988313065602046548b151c4923fe47f8ee29c27074c1ee8e131c8b15dc7718057058615dc2c088ff9cca04e4a4f88fe9c27074c36184c107ba14e4161888d294a384c0298e251c5304e40404e259082212446289170ae238a2709ce5f1c262d6e02b892e911b01cc08188351c2604c40a486eb1dc6015c5ad41d387ba14e4655804303a604e44468e7f0af2395a446ce4f026232ac022870900e21b0c1618eb9043e04e47098e470dd6244c48b91db21e6447442485c7111a389404180fd1c8a0c4c2bc88fb1fdd393e2c085771c9704e473241d38a7232ac02280430d860f7416181d31c9639fc91785771d09392e1618cab0a72010c02286c303a60f740398eb9043e392c421884121e64474462885f1c4a231c72785810aee3fbc47d83132695393e6558045008601cc230845b1c9e0d643f3910106020f6c3848e4500e2130491791b71e3e47e428485d71285393e0818e469c9732ac02180450d86074c3848081010a014c0f68e450b02391e9178e129c8b014c87e8e649c27194c326865126ae448a1eec5390586391c709800f008e010c0228e45028a392c2c08e4d0d86074c91791c71dae3a1437693791e6e3be41ee919b0676393c46688d11136212c41c8377010a09cc25481dd2231393e917927f118e3cd474d91b683a7003c1108913122e43cc88e884909960204042805503ba2234739942103a639ea446ce4f111939361108ecf1cfa1b1478686eb0e1e244c48b911d1092455c04280771de60774a108e929c97011c0a2804500860b0c75c8e4d1d9e39f473186c500a602044218849223a245c139870f072a1bb43758f0f1e22392c7864e4d828a0114021858500e60b0c75c821f1ca2457c29a815701fa0c4c72988431092447448b88fb245e471c73b86ed24fe))))) (q (q (q (ReplayFast.packedGroup 6 0x117419b476f86f20ee23b4c7690ede1aea766c27706013b2e23d82831d7b0c1c1984eb98ed61dc435d4ead85a24dc2752c04326d53a8671c93c29d3b00d49a64e599cae396274dc2c5244934a602b8d2896bb015c5ae4e998cb2500274bc2d326c93a5601c92c69d2713bc9184e9189de4a02747c0112365391e3708e469c8314ac7204e138ce2384a744c369254509e601582789d0f1284a1f4e85811e511a123c675048d01de01480769d0711bc9d44e8188f64ee273fc03526a139f616992ce9cf701c49584e798062490273bc037259139d60b3928286fb016c93c425b84b60df2729c4711ca52af63328abc8a4f01942934e7380724c2a144c6e3051139c623c941e9cdf13d48ef4e6d806e49fa735c1fb281d39a6240938c9ccf199c9ec4e6580964d02731c06f2659398616391d291f3087c47c46f58dbe1bd22b8c3a90ae1117e370845e9cbf11e4a0a4e5d8cde513228fc51f24e9250e03889429cb7087c24288070ea61d0c32a85bd0d7539660808bdb215a1bfc3ea4e57893251aa72ac4a50f020a8486d4e538cc65212728c6630956431ca424e4f8cba11bc30f867f21d651ea726c23b28f203ea725c29d2359392629585950b05391e268866d28c524ce33189329c8b128c096824e9c871c142f884e89c8349842b44e3f8702286a71cc0e9283538d6150877121b538c6480867e9c5f06943424e2b8ce2197433f4e27839a4972712d1410491388e22c844f0661388633a81a70491387e081824a9c33209487d4e17823a429a709c5fd217532ae24e938497b7129c4084bcb837e127c1f54b158ee6040256ec45d08a228de13b833094370d541ac80b72761227623d93a5076d20d624d889d1bae129450d8a37237620d251bc49b094a227451b8dd6957b14ac2ca856c946f207441a4a1b893622743338dd692fb01a48cd48f191e2160a47fc04b27b9227624d8b0b094e113c33b88ff12fa22742c58dd113bb19b411d48ff894e126c63f8487094a357458581050ce6092c43d8871181a51a468e849b1616129c22c844f12fa16142c588ff1bb237443a88337265615aa4edc759227925f633b849b1bae25f432c8dd292fb126c2538b0b1bae31fc3398487094a35740828959907e092a49ec59722fd24ce064822e913b126c63f8487094a357458581051bae19cc12590a3120223fc44e490f8c22374a47fc49b161612942c58dd91ba21dcca2c88f180d6469244ec49b161612946ae83631a3a03d46e8885b8cb61a02407c4a50eea203a41acd6f1bb21e361b48b1a8deb0114195828e8aab14ac32a85550b05157e2a7855f0ca9171636d917a8ae3058c9a4453980ae15c2293c50d1959131e88e924688bf012c26c43c780721b4426543398dae4c5a161c223044a2d6a14ac933053101d636184f3125d00960128e1b052a01d402f8e2e80eb01d475c82c300ca13ac71586530446089400183390ac232ac01185831d623ab422d846106a613bc2768f271cce3b943c3834314390b0e14a8e2b0586088c1128065078e008c72d845b04be51f450783431d490f1e7158223044a028c011845b04be51f44eb8ea50686396a14ace231d7238ac26341a18da20f1a03aceb9052a38ac0328511195617144fb80031c4e068403a871907cd0686161829500ca14447158cab044a088c0118e2700063ae42b0833913ee13a42f6924d08be116c1fa85270ca6051c2c181a11d6d149e0018e2b0e160f9c0a38ead1d620884293809f09de270451b897d034a3a2a293c45b08c20d4c4ed89d709de2af21f3c0a90156082c17c43c780720f9a19cc14d1c610a560128e1a83a700e4368916480eb087c11280f70ea203e2012c1d31d72194c012800300d623fc03a4025804a13ac75c856103a6116c14a857900d6160470c8338852b00942758eb903a61bec369878d0ca601d62c1802509d63ae497881d2804b3ae40e986d3004a1e5437d83c6804b149c01281d305863ae465591f1121e0a5441a81311c923ab465582250446008c12e8075005a020442088c523ae1604478407580ea3b8214ac02519560a5402b80531cbd0a560128cab0a720894111890f00460974743852703a63ae48f882c310b61e1c14a8e631dc23b3c015808110823c54462880924f21bd4788429584ba074c75c91f1004a32ac161802d0102210c42090f3118a01d414a85352616132458a936e852b0b0c0128cab03a63ae48f8825d00ea00b40408841118a1bec369821f044a03fc18987191952136c58a8299052a1bd41e087d51db501d610f82251d96227403a8ca8921f149c0e98eb923e2009465582c3043e0894028806f00d614e447f94a510b61e2c19582f101fe14d449e802d0102210c42090f3118a132448786990fea0a64778493d9d263b847868ef30de624f2487c02d09921a6436682991dd923fe37d86d30f0e137c38c485b8a7223c442d8eff13ba00b4a4f48f1843e089476b8f0d005632a40408313108603fc879930c90b7087c112885b062603fc29a889d23ae4bb4448489d9d963b84015889d2615216e04a8ecb19523b82293ceb903a6194c001885b00d6149c8c68bda8a4f0b0c0128003009e23c442d80511d72074c369807308c2116c655806f00d64bd41a9815325ee0204421852711fe390471c8e351a52390a47fc45f08b60fac11088ff1dc23a4472f84bb0a7a) (ReplayFast.packedGroup 6 0x37b2967c7c5251316ec712c6751c493c6e94b891b14a2029c217827708f6497492c83b5066203cc0c384590616464478d82a728e5485e0538131085e09dc23d9216a3cf1de49804cdf971e337c60a515da71607da3b5c6610ed52e0e23591e71705439640b89da9e1b46940079194814f4c6c99280a7252e3c34399802525113bae7758dec9e1b4c6c1839325014e4a5c98a849d0871337e0bb8de4973706f41284b8388d63c34116893302ee2e6a20bc417170633625a8c66108d61dae0bb822c8b530b047fe40a7a52e04c498d9321264a029c2d490b71d52386c16d915d19b116a6098931b26424c940539297259e105c7548f491dd60dc40a2874f0ed62d4466f90130b524392967ccd9171e4b3c6db40a7860e029c02fc05f00c60d4a992c91b26491e0e3c182b506a54c9694b931b244a37b2990c4a52635070e0e193f4a6374a5c65f43a788ba0e9c198531997b64f3c0804f21a2ba336420e8b8e997f32fc790531588f60e7c198864d075e201a94bc81b08f64a5a987c17728954a0623d828125014c3661a81771c152e0e204841d17054c2e40988110ef23ba2980c77f28e54bfe23d87bf0eaa200297dc0c904554bde16d92d785be0b1483350ef8e8243bc35d40a788f64b5c05352f58f0a48a4383852e814f3c2c05352f386fe0faa978c42122814bb68a48067214d4b9e23d819101de43e2129c22104a6093a96bc03b014d49e6091824ea4c301840e84f9b8e261aea78fc6f910293c6e23d84af1aca294478f827705ee0be478d8db706fe0fb41f58e81076a1be493080610f561b5401e80230d7608948e34f1b88f612bc6b28f1f04ee0be417b81311e362e3c2058ffd06860d146f68f9d20361e1c38b805f24b23e5601d80a89e3711ec2578d651e3e09dc17c82f70262026404792d7190e3c6c0828f9b1f3a0d141e28ded1f4a3e543c3926124f14b5e52892489e3f11ec2578f1ea59f01e42038f48a00b017c0558011025d3d1e7a382cb05923d427a3d00505c23d1a964c8ab10dd4b1e0b68212a493452492490a6a563498403081d6a547102c5c752a180760cba259c49b09654a36141889c8ee3018c15a476b8e961dac3b88f3aa5070a941f65255894a4952765c4a321691d2e3a58ecaa50303bc19750bb8c0642ea93fc1cd07dd49f60d283d0a4f7067c8a4475f8ebe1cd293cd191066149d603d862103ed49ce25087d30e7149c6336917ea4c7122420184aa99bf04c420b8cdf015e01ec7a44417a4c6105c2018ccea4c72e0c2008b50a283129c8a05261870205841da473d8fa6205239cc77310291a6e39e869b0e7149763a78adca4b309dc19952558f021dec79d5249836e048a76ec52b0ade3b749955245861e43ba920c4591029481629887790e6129c623f93bc9237246c9028a70a46f48a4297870706a929c648d8a711de548ce13e83b4a3eb12943c083550e0e3bba538c91b23ea440c183847b1dd63bc472a93bd0e8a1d541c18a70a4631f0c91451f5923644a2782c3130a6a1d6480c86cb04de3c1439d51e78cc23c3248dc91b084648c248dc91b23ea10bc8f38f22a3eb47d448d5231902e4fb448dc91b244b205c881521d88fe09dc3a79217a32e2b740c783b4a27b1d3489e491b92360da46ac521188d624ca48dc405102e40823afc75f1235481e3e18eeea40b10bc7754f8f80ba3e3a8fcc77311e1479e183877727a212948f39228a3eb10bc65f51e7a3ce436a71fc45708ba38fa8f8c6490c9e15ba8efc263212d476e3ba81008383070472251d3833e0fba878c78521e1471e1858462a37706f492a51b780be02aa8d9c123214d46ae1b08c5282530944091c129024546a622b8814a33f124c125519d825648ca8cdc223070242d2090c1270241464e140818f077546360c89460a3070be403183009dbf04142498edea2e7458c810516f80da0aca8b4c1890322008a8b1c41b080a2e0a8b0c7b90fd9457e246841b12923882773c7171dcd457620c841b16a145563948330a283242403490a6a2530da46c15123835607ca88fc0432421446622e845308c23cca5a5cba503662d2a888c45d08a60eda090c1210045372e5c18dcb034e31ea883c3830f6d43f61db83b900920a2a538ca710d7543c6252812d220943be2988730a1cb0c1c23d90db06b24b6c198825f016e01a465c8281216a425e1c080229e7711ec85a90d107061aea79bcd2506c6359279ac36d19b13ba63e88ee88a5f0d5479483588a5b14b429783109e67434495084629e5f12342448c7a9e570da41b78cfe9e33122c78c4f2980d20ad2793c23b0472010c8d14f2386e20dbc6574f2199b20d9c6b24f1f86ce336278ec27705f53c6e8aa91a521893c662448d589e2b12948824f118706118a787c1b304893c3661689331bf93c2635586a70fa93b3e76783bc9e0b247c4424eff88c6434418586ba873f11ec1cf4efd929245323afc9250ebd3be600e81d6997f0dc41b48cbe9def19b481c855d04753bd605e83109de70dbc6a0439f86620e7c2314ef188f60da47758d8304ee3af2777c4a710293bb63c086ba9dd70dc46774ee98f961aea773c29d014a0bfa772c30b26093b8e41584aa9dc30dbc6874edf8cea092a76ec59322fd3b6e24080f506693b663bd93049daf127c2314ed584ee2b741da4ed3836619d41244ed188f609dc56e83bc9d9f)) (q (ReplayFast.packedGroup 6 0x377c064893310de428ca558c871bda04142498edf049637a4320877324e636dc1bd88b3067a0d048048fa51f0e01a48d254aba77e4ea434d54a9a77e52a466f54a588de5292a54c9db102e1a6aa52d35726d5528e0708336a943007c00d812ea93f1284a498779102952763e286010fd952663a287551dd1448e253822121a2448c40247238936507a150c72305414efe24d93bf19bd4c661fe83d0a2471d1498c483d8c1a448a31dc46f0436228445388b3107a18ec741489f82ea11bc10d9495072e18ec44f549588de05d49ad8e82a9271aec774877f10291ed63da85bf071152461fc9364a91f1d3c9a98800a91b52347dc48a5a91e22946cc548f88220ffc6db548da38246d2a45c38707d9522614e849d21b5521e28680a885430c1c15083510d761d1c9825485803a004c07c5481833e3912a31c3fd072d51860bc8c2ca89f103c8638e82a89b097412f82f8a88f15ec127535782fe4d5aa1fc19702ee3ee2a10c03b01f1435e24c90d6a83f11d425a54158e9a1ffa99bc8711266377a66fccdf102e4cda9ecc1771b4d4cde9ec9336a81f1f4c9145401834e07ca9fac411082a2e3a9ecc81b19bf440c66f53d7a1c208a29eac817279f44f422793ea99bf337c795473d89421cf29e1c17f277b1eec1cd539d917e21c49ce536f8f724dba7afc66b0e9a14ac7af53b98b7617329d8cd9908362dea9d4c81716294e3630093b4914b10146c6489f914a227a655d38d19554e9640f9102a73b4dac69c538d88ba392a9c5c777289d49fe93f8872a70b1044255434f870a392a05ec34f01794de63e193d6a6e30e14231536f84ca0e629b5c46f0cc205fc1165365891212aa769c4911da54d8e1818334a6bb21c4116535b90e622941cb5359836619d41e893d5049110062008d8d081a36da200c3fb08023662258c49709614d5e870839aa6a70cd41989351808a4b7a2d4c5a9202d4d3e022804307693efe40b91da814f4d3c7df80a7266d3efe9128fbea69f3efc9a6c81b22054d2e23f92a3902e44f28cbc4db0b6d43f623f90fd100d458e8b1934a974311f45d04df5851600fc1da4ba1831a465ca0d4b97972e188430c8df4972f2e8430a8b96a2c7458c951509d894a42729a5d1631b6d164e0968e450a561e1491485830b26488a9a0c30d01be490a99ec6d90daa0eea99bcef31bd9326e0d581a519354cd69058356a65b1ad435787d4927722c449d47078e0e1f52992c30d017d4c86130825f06a90a2e1da8f3705153bb63be8eeca6371e0c98ac06d06a51e0e3c18358a61b19ac3a6893c87470e8c72e40bd817a4cd2980c6191c0d1ca633793ff26321ca4080518d8cda11f48c652f3971e18346f452d78f8a4e7294bc5bf0ca948ce23e819124654a0e43e927f90da07ca92ed4710c5948763dc816d2895465e79b9353076923c6295855d11e1462e0ea862d1fad3cde1da86e307713b5e1bf8ed69e573cac79b518383e6447e0b69432a1fb0edc36f90fc9f7f029c88f8fbf230545ce33591729f7f0da47df5183a23e029c7958d64a2e71d34403511f814e337e7b08cdf1ec2360a872c1cd25e53efe1b18d249f6f019c0e8441d883a01e40fb4f61893638627afd17f0ace011c8d74f598936207ca124f478ee6488c7774f3b86fe49fa78fc6611e3d39ce29d8e729e3f05dc30c85d49e37126470c4f05883a07d2778c7c50b7618040d985de9c7f0dfc7434cdf86c6350248dc49921a91c4e36d86d50f350e867af8f5905ae3d82129cf4725ae3d22053c253043e1c4c05384a5216a0e84a1940a788f61c4c05382530cde246c40387450eaa3a041c0845704c60c1c940847b04ee0cbc10f8cdf1c7e1bdc79d4cdf81ba460c011491b84a60e8c23d80a704ee1c4c75e87f50e8a094c10f90b70f7e1ef494b8cdf123645ca66fca511caa1aea389ccdf0e253b4637b8f1e99bf1d3c1298b83902e4ffa1d1c3b12865094e12983a30e9e30d2129cef107461ccc0538025216e11ec1838277065e3b443a78253219a3c6c5c1887310da337c1fb8ba91c16373c986861903e6069412a8c9e99bf09dc74083bb0702337a778ced107461d3c8944ed187461d3c94b8dec99bf010c0ca43a38262029c12990cd04ee11ec768921d24b1094e129874f186a337c1298733004a42dc3fa87590e9e4a5c78d8ded22c640841d190b5090e497266fc2530e9e1c4e94b869ba25237b22a3c5470c86173a129c69b04a63bc22fac5f51ddd094e23d80a704ee3af487282528d3711ec05382771d7a094c29a92971e360ae4189838b19be1c4c1d88fbf1f6e1b2c1378885123e1a6a389d2971e362e3c528847b014e09dc75e82530e26102c6db837f09420ed4782830b238e0cdc111911e9e0b12841bf87bf28e63ba49414713a52e11ec05382771d7a094c52882b907163fac80c8f050e4a1c9ca39877f2035094e1298ef1014e1efc3de813104ee11ec92c8331232e0984185803b28e61c4c17d918b102e1e7292ec46b1706431e86384aa84a704c494b8f1b014e09dc23d8b8f182a379466f8ddf0c32198497d887310da37b492c925d0662465c1fb842108b2003c0f98db7033e06941298c86a4bb09dc23d925d24b20ed490ec043232d3c6e05392970262246c2178f1b219a48746f64f1ba52e246c78d874f1bd9485e2db90389e37029c13b847b242e3af494b891b1e36) (q (ReplayFast.packedGroup 6 0x37c62c6858b1be133866708b5300f62b32a9fc479100154f630f8682aa770694248905ca74311e49d046918b361a42a9cc74d102e1ffaa9bc4ab22961a0aa99c479104a44f2982c743260954b62339384a8fb206c8a7547b8ce2181c33f532580d22252778c6751de14bee33192fa9dcf10a47734e91858e3a42747c21f1d1d3c3e2488f0e837310a40dc4ed9861e3b6294ac475252948f636a923ca63f11bca3d5245824a4c923bec77d24894a7e23080250e66115419a528da8fa4a7a72dc66f1cb5090610e8240943700e498f410fa642286a085c0590215019e033810e919312ec464506b88d654ca7d8c6d525193dce2f6952c9ecf3d9c2778f729f5b41ac7d683451f6154d6238822eaa67431c11752d5830e4b52a98c5030c55532e08294caaa5f12347104935891a24d28cfc105233d18c62818630aa5b01bc274552b802e003c07b55298ce621bc43890a31206092c09e86809e7f3cf479f813f1ef153bea778f3f028a3e82671c65b0cb2338aa72d4e509a51b9e14186e6a1df1aec18590eeaa4f1a9c274552588e208b2a91c47f100d548600e801301f5547e2a08f80aa3b05940ca551584ba5452a8dc66f100d0abe03482aea0eb13dc83a4ed784423b5a728c4711ca154668b48238aa2f11ac117551584c20cc2a76c65b0cb2376aa68c65b0cb235c2a67d4cf29a20dc4a7654c588fa45a48ef94c4aa271ccc01252d58b7e4b52952d2a517b20da45e952a586de0d8c5f542af855e4a9495c55118b1a162c3088dee9e4f19bc79354dfa9be2c325c9c58b0b1a37bc3098b92aa1f543c5c586091bc5543e30985fd1719543645d88c29847197432d86591845539602694e4992b181c3088c94874f11ec1d3550b86de2762a84c47f28e6201aa83c65d0cb22a7aa82c66b0acd540e23e91df07720edc12e9168aa03067c82e54ff88ae0ef2a7ed4fd154d53a612e94e8a9fb2a3c7298ab2a9f703245d6495592a22554504836313e12546a7c895106c22532a7cc36f06d22792a7bc61b1ba953d66248e531765039e0738022a9e70dfca78c4a107d54b561c092d4a9df04e409e8f4ca9db2a9c1b594ce825f0044007812e9ba3162c6e84eff88f63bfaa75c8e50b953e8e817900320763e8c7489024a78b186c9e254e984be0bdaa5fc8711ca5522e1b08baca8b7124c6af53a788f64e9a945c4a10f96522a79ec139026a3cf282fd05f20ce4a2c7c04f5b8c3e3d6a945c1331e99419e09b813b1e79418e032803f0155417e7d08f7902823cfa82ec67328b609227b1c0cb018e2eda7aecee910293d6e30394be87430dfc94542cb9a262bfca338c02857b0af41658f5b05820b641d042cb857a0b8416583a09eb73d6c166905c857b3d747b182bd05aa0e827b1d067057e3d8a7aed06320be0b247ae54e7831e061c09154e588f6011c0258ecea9b35354a6c50cba1964102a71c6070c22378a358c4e90d621702a70c187031e4672a6fcaeb06c22b62a6ec3631ac5425e868909708c540261a383432011536e308861b162d53666248c5b06c62aba835c347068641aa8b0c3f722c1535e30f8611168d1bc613b86f093bb03ac4ee54d5a9aa310c1b48aa6a9ab0d841b78aa8a9a719cc2468958a9a32a941b78c36a99f30f4624836d155d0f3e24483cea983187ca6054cd9292092aa65c4930f4d53262028c46921f186c48754c78c222b6aa62c23d004619240b554c381de0ccaa60c61117155176339848d28b952fe3088b9ea97b19c42ed4ef9802e3be2a5dc363150552e604f8156a96f047485850fb893643eaa52c7bb29494e4630681a7250638826e5c4991c2d1a6e14e93f2849b093488193910d352d2e5a58dca9f6f19bc0ce44b388ee12ca64dd4b71f6d2d2e64d8b4aa6d300741c29368880310046678cc907f23362394c4a7043e12148688728a7eb03bc0c590f887cb10d4810416787ca059a9d8d3f527610a3696f828d0dbe2002a5bc01d003204ba8d0d1a1102152d6227880282cf059c1c4c7b307114d662489358a96704ac1ab539988de4e62a02d433030a5014a3653998cc24e62a54c21b043a2ef21a7c66d031652a20dcc1b9069d502e215940aa21701b488554b1830a50caa30c17528c11cb63968ef4a95f0deca5254ad88ce0e6aa55c10319bd52a60788236a80b51e409053bfa1ba51e472691a328ed0f3619e83cc9737048c5cd8022a6c71c148ba53378f861fb293ec1792895151e32f8546a36715cc8ac519788625012861c47725293bae1bd83fd24f9337e8cb858293b70ff41cd48f9a86651e40cc4341843e434433688f90a56430c8d9424da952205c9df824d1dd50a8624189da849b0d049df8cdf295252ac40b80a7295a22941268785094a436c1489229014e36b43e180a726c63cbc25588bf10e251fc604936b1b8d093624180a7114a30546438db70f0a12440538d9908de0dec52884a51e2a436c0818291049a37a489d87c30f920f3c1509337115952b63c29488a8ff0dec244936528fe0f3aa55ccdf21e20d02a54d10306814d8e233846b17fd3e96241846286834efc1a08cbe9f0f15ec8bf43418682120c66f4341a77e0d045f983691829285e060936286830d047c38fa5142e0d0466f91290e9e20043b991b909721e743d58f9b8e2a3e6a7d2c36906813e1e40b91288683086c9df80a7026235946cc846f2952) (ReplayFast.packedGroup 6 0x373c32d86730cfe1a042c38dbd0a2a373c26d8dcd0bfa372242dc58b10b539a668d80f506de36e230ecd5b01ea36e428a8dcf1cd221d45848dc50b16151e32d94d302063c5228ace671482145463e84a7214d1456a3c8dc9090a03d46dc94350a8e20642c28b8527fe3bdc31485151b8a36f4261902c89671844aef40f5903603d2146c497213d03d6259847701ea2e1421684311b92363c66887bb20b251bc9ff943328f20a3436d82051ff61c6c7ab82d9209503d623b80f52746373a07ac1dd0cee03d48a18b092072167c6de861d0c6641128a1d0c318fa19cc07a953d1202428c8cf91031ab503d610f8a410b0a4e7c584858b1b8a19b4295849b22861dfc88188110ef2356c8ba83631c8203d468d539fa18631f433990e71b8a196c2c38dbd273e428c48092aca73f430c63e8477273e356c2498e2109b63732b04c6090cfd581e2a58810a187206c86156058ce2577ab01c6711206577ab00c7bb0b9d57fe3e787c90d7557f63048e2aabf719cc8cf434189320d02afcc5fd0b7619f491f85ceabdf0da458455c3860e44141a990cf2b860cba092c30701ba049405f4f1f8af60402483c619083649fa2a3c5fb0a8e21ac43d952f1b9a188c6de841b0cce2064af795f9181611ac5a8890710e6239c03d8f1f1612130c2d78dc4abf350d4a19816d03ee01ec2d18b088a8f17ec43888d511ca2d446058819286a4374a198e5d27fe1614060855d02da1ee439985471b8957de410849b10213c563c28f14abeb428c34255f384aa356aaf8c48d25074a0c12455ef8f721eec6c795ed903257ae23f8802abd3199c408854b1025579e235841b2bcb431c3b553cb8cc205fc9e543298efe1de435d414189e20502192c3250652118aaf1c6f90f661aea048c09b0122008aaf0c2c523ad248e01684f100ae248a9c1c0b7008642a2991c4f52645429e333848504724e0ca3c90a7229202dc854454b8dfe152aaebc05b23ad556636885c72ab138a60298e28aac7077caeb48cb8da2575c4659558878739848c3937a804f014c013956284b740dc7d4813b1ea9057e0af83c304b621840da55df8cb219fa2d7c6650b5e1a52aeec5310ef2160a38ec6d30e39576e1d087d4a57b011c1ee84d90dc2201a739c4f11ce50a6e377805705aa00acaed829b257a102c04152bd8d8a4af442155db80ae1b1416a802b111e224c88e884904e6105404151b7829646daaecc0492589090e1219354abaf00ac02a8082abab05840fc803d098d574e09e810ca24344848ab55d18642328a7cdd4e91f35050673c88cb028106b602b81acab9f0ba4aa955cd82720c7465455cb829a3e52ae4c1350139571e2fb8250aa531234235865d2a5208baae2c40f214908ae0bb822a91ff15b447f915aa22b0cd419880b72229039e22e845307690276169831b0139036e06d80e6a28b038c8a252f3aa1e4bcaae1c6df22f50b0e1618002a37f004c8df55c1a5163bb29f3c18d27cd56fe21192dcab7b10448a555bb905656e62359208ab6f046ca3648d791ce235aadac8bd293556ce3e18e12a50b4a1448155b188ce103c25555af8942204aad6c49721b50d26806905306923ea2ad5c0e9065d434e238876a9ceb39d423145a9a1a60b3c2d455a98c0e519aad3c81b22854ab630f867ea53311dc94c506588e64ab2830d065058e41820d0c31d034156960608154ab4714f429d8f84ab431f14709559f88ea4e8aacec81b0541547e811951f2065566e0508156a8a7514ca28559982da030411552fb82ee4bea8aec477095d4296a9790a52935241e3b5817722b9236646c8906a88b1294a22514ba29612aaacbc81727d54fb640b93ecab2b120c40255938c5a4112ac8c17503e5563e8a688792a7955ee4ee93b72af55636330958b8f7642f2ac4c66f090a4ffc89e9582ab0f120c3a78800a75f120c9d75585902e0a82ac1c74f1c994f2e9b593cb0b9d0cf619e88b2ab03206c12650fb903643eaabfc74f1d7955f633680eb047955ee3ad93fea55b107c9565579894e51aaa17c66d285d55de23f83b8aaeb0dec1ff95738f8a4d62909c477242555c656e8e80a083410480a83931fe150a63329428aa8f1b2caa3556f863a074aab6c475242555ae25190a6aad321cc47385cc896b11cc25a55678a7e40a2ab2c5c909990f6627e86c3005a1324465956087a70f641e946af8d4e1abc3ad437d86fa1a7439b492b80c624aaab1c13300f95586029813b09fa0202aafc0550056079416a8082aabb015c91688cb00650dce29e837280671b2401955578d96555aaadccef0e1a37e2aacc0390995555e18e82cf22c9555602b82c5012948ae16686ef028a48aaaa9c20b0159553e1a28538806700ccaa7531180924c4238ec7950e3949969059265128555460a2858e87670ecc37a51e58d8613dc8f2522b8e1e48acaa04d879b0e36bc1ff8d908283009c0a08080aa9f1504264554d89d64caaaa5c6e522ed24fe28885ed040224faaa4c06305d202aaaa3c31d22c90a5602d82c706860a529a8c063007e0b9405546f78dee1c0c17d42958dde0a5293fc17724fe1daa7aec49d1eb94826202936484eb00d43678274830307840ae803703010ebe1d7935080c3018401e9208aa8b220c9845167a2ce01f2aa1c0eb0ad548b601382c5245906b601581acaa83015c16280809be337c458d85871641)))) (q (q (ReplayFast.packedGroup 6 0x55fa07bc13101ee208c87d827106c653e4504482384c20974241874f066d14562378932884b04c400f86671cbe121421293c9104644f472644259cbe0fb4252842512ce397a212cebf130e008475f801b1cbe0fb425081d1103204c4a50851513a206942128f96936726cc0d28a069d7f397c4d686ad0d7250e43e04e9588fe3b5a71dc015003e3a5471d85a69cbf4fdc0988e5f1d2b098412e8e950b4e120c1974e9584c2097423c832f0005397e09880f7802a007c07b8e3b8d9e03e258ac1ff041617e2517c4a5279918163028e2a92eb106c20289749447127c8724a158b764f2a509d5132a2928462109304941f097c13084af27e6169a4cdc81d162916d62da91b0863f266c7c2831f063a3df2502c31b1d2927ee339914c93e718343e287ec93c306cc85349c788d6271a4efc46b2bc9272e3359538938f19cc32e84ab20d622f446180c1214623a41258681020616140a949c188ce11a44f449ad903239724c6c6132bbd259e25383ec8ca753a4a26800313e6028c38b85a6846f19bc11b45a794aa169c4b144af943a27fc1b08a548007126c00a82610036098c00f847907da118c32680250006259c39980ff1cbe201ca9989c1138e26342578653085610b40564653804a1ccc32985ab0a0e54124c6c01b00060304110825f04ba525c17d898d135a277c4f089d50ce61844330867f21d654d24e3c6b30d5a1c6c3b2842b014653a24e0c26104c611e4231864d004a1ccc403899f8d5a1ae43e049958d661ab438d499184be0974830498f89de437a4b3c0150036007c10f80f700051ff6130826308ea5454a8984628d9f1d642ffc4832a29169e1b789fe88e7027ca74442592c6041450e43eb8cea069caf8419388de513a09fc5a70d2d013e131825d032604fc3dc804f08fe0eda027c04f094227a41f5825f04c20d543bb8a2e87d70d8c502404f88e604fc0c983eb009e04c400a802104ba007c1c585ff014a1b3c07b83ed089e066421246cf9efa0e4c7bf45ff8262006c0c9825f04c611cc00a80a9179604fc3fe92eb038e502c12e87b9208204c4a5086cf12ce04144e089cb0bfe271a4b3ca0f142a17fc50947fd88e604c400a801b015209740c9813f04be098c5e58131235a528436787bb142604144e346cf9f3a0e4c7cc447387d6064ca74413f894204fa212c015003e03dc95a80fa827f04fc02781310d5a005413086b9003e0fb407b8e3b24710fb610f826104c61214231413f8326013c098801504c2006c131825d003e3e2475f901d1fee03dc09f950307da118c1198fc1072211cc4f443ed84be402c24f849d29423e9c4a883431411064e0988015003e013c1f58421084a10a40c980f7004223e20c9d0dd04ba3df4356801500421ae40c98f7b07da11cc1ca87c11f1111ce1b78a2287db27a44b78175131d0fae1f5953d13a90fae027826104c60db41f58e3b06de276424a847908c50fae0988015003e03dc09f836d2a1504fe10f95f2809f57bc09f940b009e0d8c4eb404fa81604fc06380cb0182008435c8263009e0fac50889910cda14ac4ca865508523a1c2e043eb86c604fe23995ef13aa04fc2108429084a27a44b789f108ce0fac12a89af2b6a428ca97940f13f50faeaf789d5027e1094138d4f913e104fe2398131027e2794138849f135e52840828f9c84e3097c2398ffd04ba3fac75495ef13aa098c1f683eb21a209c488e8913244627fc275871726c2405a138c03104e104fe12e84731fd600c412f8ffd1d5257bc4ea86b30d5a1ae413183c1067612747258f3307da04fc447911d04e309c48b290190d9e1ff480e413f852e1bbc09f9223202e144c7a4447392ce0fdc12f84732bde275412e899f014a0bdaa05c25f04c212744d1c78506a9267e00d86b307ee11cc27482631d0d11ce4b395ef13aa25bc1fb80c1002a0084131825d133e125420a89e908e6502c1da83b70fee08ec0ca499f92de106c4f8499b863e0c6c7fa4995802a00844ca4967933e268c06380c112ce52ba4cac66d126d259e23f848508f226544b3840f133552be00d800321a1268e0988135093e1274a50825d06363e624cfc3f704be582c4cf94f32bde52bc131825d13460ed40fc94e89347031c239836f1335267eaf7960b295e031c12e89952c1a02944cf94f103f2071c10089a30c163fc41c88fbca9e30fdc12f826329e15836af7960b295e0fdca74560b81824372af9c49508ee4342af7c36d2a7b097c130837106ce27c44f289ff092e4f32a57c9d5018e26324b3c967018e25ba98cc37b26314e8e39f8813089e1164402864b0e6144ce7749132a7431f3c406539f87f252ba990c77510294c1614e912ca59f0d648bd8352a2eb029c565514386b24c840904017802e003c07c449989324e82857c1b307fe1f1424890aea14f180496749499292092284fc2e50ee10ee61bf84230771416633180c920d53b6e3ac8eda8c87150c32185cc9def0c3c98240f581ea4372734c59922fd29060d3860920b9187608e8250849f128c08d824e81eb187463e95f301ea36e41b48361161203a468d461d81ea36e430e95ef01ea36e40748d1b06c2187633784851ab618747348b0901d6371406b80f51b72346c23485151b9e19cc2468ef712022434851882b0496526c081836b19a203d46dc8a410f0a0d5c14f95191e2b10446c74ef78a2a) (q (ReplayFast.packedGroup 6 0xaec76081310a3240dc0a18f8b007614e4aa381d3209e0c4c8d185350aca154c3c790530de6286c4c784ed2092410c993925e8f1f01d43e6453980ea3ea444088c50a7215762c090528a73146481b80751f52042c7aa82bb0de60d1450d91d7052e13b402e83c1208624fc7ef451980ea0a662bc8fa880eb00e40858f5500ca0aec13282910686016c14c8f8b00761464098813d206e14342bb90530de6475c4478891223a249caa381d3209e0c4c2ae853920920f9c03a90428a731b4c3ca92a70eb514661a180390576146481b8e91209214e43c7809703a51e3e0858f550a261bec18e878f209d14e602d81030576414c2c191fd0a620254189831d209e1b4c3ad879320b514660858f5505323e2c01d805b057615dc0a690530de6475c447911d2a8e074c82783130aba03ec05985188533016c36882bb06364dfc09a80b511020354462853d23ae145a085c02b053240ac7cb90490df63dec27a84f1208640dc44585791fbe3ea429c813902163e2a7bdcf9720920a6481586d10056015c15d80311f1614e47d48579206e05147bd89231952414c29a853b0626483c8274539827214e27cbc29920561b44015805709ee3a6e497922b0a2f3e64829429980ae0aec14c90490dde145c8eb8e611ccb414c3e6c5811f51145e015888f118a44747cb8efb2a8e13ac7c58561209d0a6601580570576141428b87cd1f520d0c71488431082447446295470532413c34c856125d23e2a3e6c5790b0240dc7bd90528a2f141436b86fb00ae0aec28b8fa90af2160481b9053028a13ec8eb9043112639947b988491f8601dc7ef45178f9a410c27d8517206d1f3609c85050dae1bec01582bb1cca3dcc7e18fdf00ee077c4218e9b223a414c8f495470f0e413a29cc34305761b447d8954703a6413c1898fc10a72412490787cd20a640dc0d6c4f1035914e615d86ef09ee14e44628f969f8314d42ae8923206d3ec602b88811112231442491d71c52414c2788f998aee40da085c03906860aec9bf80b50216220228bc5791f520aec28b8f8b1f323e9e2bb90529f331bcc9714f978d8a24443874f8984e61eec7c2c7f520ad1d767308fa8878b0aec1488065257602a417a901f1f0a3f7c1f883c516021d7482985770b0240dc09e8fa88ebb0a443ae83451436354481b857906ad286e15d8f7b1eaa01943798131027a050c7d48f8b00760be481592b32092144c95d80a905ea407c7c28fdf25ca223c879911d14353e168e181f920864b2c7e142f980ca099414892cd0a0e412405580a90d8a24bc17c81ff00ba3f7a7bdc145035b06b4775d18714253b96375825f028a13f448c870f00aa245c7ef8849270602147e181dd03da4abc2f690429d970ae4172832b201a4734aeb8fa89d8f1f9480f4ec58fd2410a263c7e9203d056e242951a800b00b40ad8005098e210c0414ebf8026003c0eb4ead82ba0f240f081b49cbf00fc9774e3b84464f8c94f4e19a63e43acafe4ce3893a0c1c1a982a90906338c9f1822326e1338e241849d060e4a7c89795c29943104419e4c0b88d622f445f90a310e21a140f1822c979b1d342d8954293d3119c4f449e189222782530c4672b8908ae330822a94ab05fcac64a5184423b2a519c0372ac9287602b922c9427015caf04a07902e4e8a131c2632bc524ae2529320872b0ba44954275872a09d24ffc459223127c607a8c0a8e8f1d1c77249ef84464da24f4c3f928fd279625292f4938324b4a7249bd88fa54624d9c76921dd26be25094929353102c96b483d881620f2018c0311d59268e16a8ca0933f1b4c7d8499589223baa4b7c4832245259e250930a92a344ec77b95fe929b14ac2cc85828d37125470c465388f2126c2ffc81b2c0e569a239cce30cb219745e68485254633aa19ed14b0cfd0cbe40c95e8865b0cbc2418a1306590cbe2418a06865b098413180f71f49013e02785ff009e0cbc1968733004a0984131874f06790cbe027826104ba0cbc241804e867b03dc23141d1890256aa027c00313e2013c4ea836503a227fa027c4730d661ab412f804f204251347fe865309d61c64935901b068a074641189e4809f09840e889ef009e253419e849d0d350cf600181d113de4fb425741d1867a25bc00189f104be006c01083c10d9e12bc4f28951296e26bc0e881a51fa20d143b98fda8d9f097c13086ce867b000c4f8825f04c210a421789ef138227a419e84af0d9f12944d1433d800627c490488bd06f6122412f882313ca205c7628ec9067a403a239c00313e20fdc20286cf13de25bc027847312991b3e20d800313e1035601880d522c903de4b38487089e109407b826104ba129425786cf276e0cbc06089e312c60fdc52a89a9132229824b8c9b312e124a602e91d720a624a482349918cc641aa4bcc25f13220aec169906c92cf097412f82b9132a45aa4b1c6b30d5a5134a7480a30e311ff63fe80028d6f03dc35b86ad2af5109623c849b10363b1c86840f792c603dc1f684a11c76267c87d8a1d1466109452880f7289225e4a608a4b0cb2259ca9d89bc9c7703dc242866f0262007c4038e3b22e6560a71dd0fb143a2952517c3f906f652b250ec0f707da0da451784a5143928be07b848507da281c25294f8940f1d3ca8a49d1890a4a8a07bc13121f638ec41180f6930f1294231482384be098451742718906) (ReplayFast.packedGroup 6 0x1847aa87e70dfa1c74827901f004e40ac76082db00e2250c90595d90ae612747fc82b709ea410c8e192652396179496e845108ba0e1482b937507263e2c19b95d0856f1c748278053004e5734815429b800a01847aa901f264a0b6c1e2810b804e40ac27881451c5900160308f55203e097c013902b1d8213ac287850b00e2482c82190372bb20f0416d81f11ff2042c1b981451f164c8c9c1804310823f7c10a885f00aa00140da410b804e40ac9bb90571eaa40dc12d9323012f210c8798e73209e1fd482d4061812e144c030409780c6225437e8771093a4b741f78513007a097c03186fd0ee20e14011845d112a1274760926923c24f8201ac2f302dd009e0138f55259a141c01a9048804f009c04b90490dae012c98b40978216025c806410b806a140401a829b0a6a042c42288e109d6554481b429ba67605ba085c10b02df01d47fc410b82160b3401a84eb004e1b941d68a1d1f164cec2ac8ea5206e07749b9410b806a13ac013810b012f01c404b410b8e1601cc80f900d05fe0a6c7fc93450215025e01a8501206e025c82986eb0a06410c38484eb05be05140b780850fc6212482b905b122e1c3c3fa86bf209d05be12f8027009607c40f3901f1fbe058473583db00460adc886812128ed025e16f80350a06410c0868339203e00d4280903709d6009c0258ec10dc2117c29a809702de413a04bc1450d7e025c1718ff90056131a04bd3450fce3fe419d802b012d0ce601a85031d8905be8bd91250a9e456201ac027263a415c3f28035203e05bc013931d20ae1b04025833907ce01d480682e91eaa00ac41793dd0a6a413c263d547063a221488e891f12261cdc34e870e87cf0ce416b80271d820ba42638f548673009c76083391eaa01d480683e7098f13fc27e9043206e250c2f285790aee155441743e780ea403412f816f004e4c7482b804b07ce131c41784d727ba337435386a90c6619943dd95091989131e013931d0786415a1f3c20907871f8c8214339804e0e5416bc075201905be01382b902de407c16b8ff905b20b047aa839520190b5e372931082df0b5c01ad32b1ff100a615c82dd0a31009e01a8ff90dca00a48bc802681a7410c0b784c6804f009c8248029208600d47fc80d302df12dc08640d381a64122086c7e320ad00a601a8ff902de3ea40138fc31eaa00a4086954d0af23d54806805720920b7c81b814501022104462954f0ab90be63f182b285771f94159cf8520b504360139049006a3fe4760810c84db0b7c27e814500ee02147ef81eb265e407a01ac16f1f52009c8248fc3006a09b417c904f0566244c88e8efb07ba3e2a159cf5520920b4c15d858105650be67aa8075201a4124169803504ca551c444911d1092244c15d935f2ac61bac7ef9053219247cc9b342bb89fa0f12136d0490d8a09b4442891f0576413c18e904f00821604283905323f614d426942bb8dba45da136c2d31df623ecaa38f8b0626413c2b191cc82df09b40b785071ea905be13684eb02de3fe4013904900a604e474b82bb05f23e2a159d0530dd64d7a136c16f1ff201d4806802720923f0c01a826d06760d1c82982b3209e0ce47aa813905750ce60139049230a407c928810a8577009c824816f1ff20b4c7e180352a8e22244248075201a38a403b84ff1fbe398c82142b382de3fe403a900d004e41247e1803504da0d1c829870306760b4c36286dd0ac23e2c09a80b51df60c6c06a88890a6a212426a800f00820acc8868f55060201dc1ed8fde84db09b47aa8139012e413c2b095c91f15025e1699547063a025a136c075201a0b4c02095c91f1615848279547063a2214928889b20ae0dd409895491d8d05be7e1816f005209b20b7c16f04db552c7aa416f8dca013401390491f8604e40b781eb03be407c7ef932f201a398444988491a6255020b7c2df1d820f0c806810da6564d1c28182e301a7131c82140279f860aec7d48027201a01d42824027a59a3d5409c802900a60ce41f380471ff23e2c168831b016a009c086833b0fce0bac80f816f1cfe220c9bd4027816a00a442b8859109e447442280d304da05d401342bb80d60aea28cd553203d0aee15d85059ff20f9e282932a85770aec1e2c579206d0aee7e18075201a00d436b82bb2086146c8f68f5505a205142ec82eb203e05bc1c884d109ae14d40238f8b063609b4442888910a221248b342bb9f8601d480682bb0a0a0f147aa82ed008202aa1e2c5fb00e60b440a284fb03da2b0c54282eb042d0be61ee904e857716148f68159008e0ce20b7c1f103d6410c8ee8fc282171f9482b409d83f23f0a03ac10b1eaa01d481592cd20920aec7d4858120a60d140b78131028e02747c5416f80ea40ac0858f5505763ea42c0905302de40dc96690490082141c032826505220f9c17c84f920850aee0858f5500ea40ac966904902de40dc28382bb06863984ae4813d11223e2c44d856106ea0c74827416f82163d5403a902b259a4124362857702de414c827831d0e4e15e47d48e61111e247439a407580ea146481b407580ea3ea42ae80751f52042c7aa82bb0de614e41b98f8b0076051c95990490a260f1229cc53900ea3ea40858f5505763b0427584ef09da412482186fb24be3dcc2f28fdf0afe017404a8313063a0c6c8278f8b0aca473229cc0751f521b4401c810b1eaa))) (q (ReplayFast.packedGroup 6 0xd60029049058e01d47fc803f000a412437780272056016c7d48061006a46dc7c58e93206d016e013902b000a41243618e9100b640dc4978fa680c3019403a8ff900c2413c01f800520921bbc013902b0d861604829892f245e0d14000805d1226244486f8fdf21e6231429a8ecb052e3e2c1e08e93127e40dc821814b1cee0274054406180ea3fe401f825d000a4124377802720561b0c3878913122243cc46280331f1600d4177901f1cc248047d48fdf028e4e0c9758fc3118e410a01ac0052092009c81590630a4e051c81b8e911f5100c635a875a800b0014806816f006a00c496c8f54806b00c47aa8005006a4032018c005201a009c8158061203e00c427a904300ea3fe436c8e148063001480682c500c2407c013902b000a403403480831f86025c7fc82f10062015c12186c900fd025e02b86d1057e090a041c061203e0014806931302dd01fe948904e8063001480682c520a601a4030901f000a403402b80311ff24c4c7e18eeb246901a6002900d02de01a47ef8061203e00148068057004e40ac016931305e23f0c0ef82c50106210c42090f3118a39b4509905720a60ebc9488f8b2aba413a034d1c320850186002900d00ae009c815802d059201a4030889310922d74041904303ca470c7ef4069804e40ac0168005201a13d42789043206e470c2bc80691fbd01be013902b099239dc29d853d1f86413c1d98f8a80d334a47d44061800a4034013902b005a01a47d480611a523f7a030c005201a015c1648027205600b4034807300c215dc12d80811082215481b8fa900623fe48e1806f208601fc7e182430d3223f203fc25d000a40340248161004602cc1a195d280d3001480685811426414a030d00d20a60d24981403185ae0016013902b0dfa001415c82ed05ce0bac7aa8ff9203e00b401884eb09ea13c48219037238615e47ef8fa903ca4dec421911d26120adc3b290568063009c815800505da3d5401682eb203e0b9c7fc82b90062210c88e95572612010e159904e806300c47e18027205600141768f55005a0bac80f82e71ff20ae412f8e292abe3ea47ef8579270640dc1b98f8a8063009c815800505da3d5401682eb203e0b9c7fc82b903d6010c444884926f63ea42bc9037012e13c44d14005800a01840188f5502720a62021c2d5158d001602180311eaa009c81580051f8600dc0348fa900a60354468884b26f601fc16884f51ff2096482140d580d2018402180311eaa00147e186fd004e40ac06a904f0e3a0a6c2758521203e085c4d182db14f23fe42ab814e81ab00c47aa80691f52014c0308043000a3f0c37e802720563b043649355208614848e5905714663a742a08ff91f16011403892c480d315e4030c04300623d54013902b000a3f0c760903709e2025c030901f13463fe416d813b00d24c94962810b008a056406a413ba06e00c404b8061203e3d5416d8005004e40ac278804302ae2b0c06aca790a1e085a04bd037028a3d52030c0311eaa44dc7ef8055004e40ac2788043000a3f0c01b86fd00fe210c8798e6d20ae472c91e80611f160ebc7fc95590a1e410a030c027205639e40198ff9209e1d3c144404380623d540028fc303d6077c80f91371fbd00c6013902b000a3f0c01b86fd1d824b4c7fc80311f16010c7d480611f523e2c81b8137004e40ac29e80b50da20c6c3b0815501aa214416788cd203e39e48de84ed20850186292871d209e0c84013902b0a8200dc3b088531112472c13a9056808700c47c5802720563b049698ff90da2018c44a86fd0ee200147e190c920a6010c81b85250e3a413c2a0921f1242233c8e58a3320ad010e013902b006e050c92f8513242a047c0ee81c71fbe057402190432396082c82b901f0b920b3c0c1404389da480a018c0630076010c01881472575010e2928cac806300ec03188950dfa1dc424e80050062144c936928c806300ec37e877100c64df2002c0050bae00c492f8f548063018481b802720563b04039802d09e207c47ef805500623fe498995d9268a407c034905703ca096c366807f108643cc264853b0a7a413c2ab8f8a80630b44030903703e23f7c018901f00aa009c81584f10dfa3b040a08f8b0086025c7d493251e520d2c1e98145046632a41898e7b235d025e013902b09e200b437e813b0102210c8798e73209e2b1482d4031804e40ac278802d0062557c04b905683e3018481b86fd04be009c8158ec102c244dc036916f203e576419d82db1ff2470c82181f1059a3ea49c182791f150b36013902b09e200b4029813b0282020c7c588410086215490c802280c3142c00285d7128500c6aaf82d52a89001600293131ff200c40308f550a4a0e52030c027205600e489b8fdf00aa0184468884b10720adc97e904309ea079c1688082856f009c8158795209e0b44ab7406180c21e6482d4061804e40ac97e80608537009c815879513d6018691e90431cde415a018c7e7000a00c47aa8513072900c681b8027205600149898ff90da200e489b8fdf0dfa3b0402a84f100c23ea4794834b07a60b440188145010232a47c58843062602dc02182331119018681b8073020604ec030815705a2136c564406185a240dc09d8103004e40ac278807305990016013902b203e01847aa800505360adc81b825b09e20b6c166c15715850ade14d8fa9000a) (q (ReplayFast.packedGroup 6 0x3dc1f6409d84be292c5248a431412130c8048f9e803f1214337832d0d5a097c35c825d003e51243e0815b1cba45cc3c98e4d013e0bea04bc425012e0cb407b8a0e812f205c196801504ba007c7fd804f06360c747c690510e9a03fa042c085084a2762042c32d13aa278c1b0882313ad020e33385b4810311f44ee407588b6204a010c52b00421ae49f591b900ae116c03a857e80ff5144a29908909ee3dc203ad1310b8101be24286b680d318443d340618b3203ac938405baa3e568cab340578ee65162029c47b0741010e40e9406807318a4348403589463e92019c27b1d7900a614f94b2804f1fcc3e3400580b202d441840018066001482480272056000427b8f5500ca13cc82184eb005100ce0029049004e40ac00084f71eaa13bc81b857720a613ac0348065006a407c0198ff90072223c448891d124e1f9482d90570fea413c393921f1f1632b417291eb201900e60029049004e40ac00084f71eaa13bc81b80331ff200fc2bb806509e6410c27580390bda3f7c494900d0e124d44172909f0fce02b4adf93e9257d00e60029049004e40ac00084ef206e13ac4a1900d0af21d72019c035203e000427580272056001482484ef206e01a4279904309ee3d5425d8ec104ae00e40218201040e3f7c7e1815d22ae0e444408887118a21749728181201a089c4a185790ae63ea4993803300b23e2c414803b029a156c05980f88087000427580272056001482484ef206e13dc7aa80652b963e2c019c0052092009c815800109de40dc2bb90530d8600ca01ac0052092009c815800109ee3d5427790370aee414c03284f3208613ac361820b2b963e2c9c78ff900674ba418d88851136529c14c402daa4223e2000c027205600047aa802d00c200cc48b88491c523ea42bc806100023d54013902b005a00cc48b88491c523ea448990f30086403412f800520921b0c81b814522fa160404080851f16414c02a8ee51fbe407c9c180348067016c82780572086010c8068061000a4124013902b245e414c0008f55005a00cc7608509206e051402980811086211487988e10afa164433b91d10576407c1048fc31cda415c2e287fb22b1014e02987cc80b7015c8218061000a4124013902b245e414c0008f550066142481b853b07b21f3202bc061000a4124013902b245e414c0028027000200cc2fd85770a51010e013902b00023d54016800520921b0c02b8e9a800300cc00290490086403403a8ff9000240dc29180d2800300048278043201a01d47fc803f04ba001482486ef00c2009c8158e931d223e2c7d48147016e1bd41958065239a46bc2b289bc800300148248043201a1bbc0308033004e40ac361870f052a244c7d490f30a1a40dc9478001125e1572021c06100660014824802720563b0403180430dd2143428890372086016c037904f0a7606847fc82e525861b8c086406f80661444821800505f24122021c0330a22009c8158061000a412402186c30e1e01fc81b8e931f16437c29b891321e6132c32f89151136447429a806300663b0c82187e30b8639dc38490571f8601bc7fc81d304e657549598319062a0e2c7ef8fa9121604f404180a1014a0814552901f071a0902041c1d3062600ec923952102c6028c90587e7093a0cec1f7843b06ed01fe2868032808700148248027205600dc01c8fc31ff20b949a2905700863b1a030c00520920b7c16982dd1eaa3fe480f8043896e415c0198005209214441e1403583d63f0a019c06100d2009c815800520921b0c01a8f550106415c02190f3012e413c0198f8b013a1c3c48b884900fd0276002904905720b8416c901f075e3fe203fc02d00fd025e159808380c2001482480351eaa009c815804321e639bc3f28e6d2086407c82d8fc30d1a0824319407f8af238a47d44069800a41243758fa680c3416c01a8f55004e40ac0029049005a010c87986a5206e14f47c5928f209e018429a91e50d8601a482986eb0e1e244448b88c5109255847d4806b016e01fc7fc825d0dea011419580ff22d2553c7e1826d201901fe88e80272056001482486c31f110186002904905720182034c027205600d47aa802d008643cc0029049206e4a3c82785810f12096c0ab8b1a80c30b643c58ff88087244c4218027205600d47aa802d000a412416f922f1c52399201ac035201a018c002904900c2010c014c2d3005200fc7fc4043806a40344a180610bda010c90587e700d23fe401f93511cbe4fa4adf828680d3018401a900d00c6010c90d8fc30fce482c4a185ed00d23e2c01d95cf203e4b74983404380c200d48068943000a4124013902b1d820b941748ff9203e01a47c5807f206e020c82985810afa3ea4993813d012e237c2c7853b0fca010a04bc027205600e400290490d8644748ab82731f860e2c1038235032d020e0029049004e40ac375922f256624447d48925068e1d8a03fc035201a0b947fc80691f160ba480f806100c600148248027205615dc0a69053241a48bc8908fc280d300148248027205639f41b9851680c3410c0308035201a0ba480f80050fd24122030d04300b600d480689430bae018c12f80272056001482486c31d82482c3f383c1093a02b405581c72b7e047c7ef85f91f5201642df88c900463f0c8f0924480b700148248027205600ec01e803f1f163f0c7fc85c71409) (ReplayFast.packedGroup 6 0x2394b014455858a0304065823d090227f21b9c0c10a15038e0e584c701c612dc284943321ba0b240b680c106e6271422a858709be270a1b9d43321ba035ca3c83728a1b0b141908a670cbe297a275c36114310e8e25f84bd0a1a22e2071c4c709d60c8433a80e3276e087425d89f92866117c0b68eaf07450c8632c865b14b9038e26384eb0cea38c433a821d097e12f445c80e30641144e22f8eae864312ec7578eb51c7a4cec2818ea3125a0c8475d40e38976038c757933f1d69143625d8eae89d719d410e82c5097612fc25e8a6714be50cc22f865f02da173447184cb9d5e22e2263d437098d0f6625f83d8898f132c26343a3897612fc25e86590745132ea99943302da13ac33884bb097e143432c84cb0b9914462138e708a1b54cc53444eb858a56044b044c7898e0b1424292a314e5131e26384852546295a263c48525460bc45344441a546274a178c671097612fc32c84b309d60e3448187db29d5072e1788969058a261433885d7058a26142638980822b04540e5438d897e12f433f850d1202110c22088b885e30e340d3819f05e247644e4450f897612fc25e8f171e264aaa286c4bf097a0cf422384492555142e33d88d90a8513666e5895c871b136417889a1071a142613d89c8871b12fc33885dd11e621fc10e838d0492112416b865b0a0b293414b8a5c89b30bc41628a6688bf121433792bd046e012c22f84d90dba056a280c0a712c113567b089d2868352dc4a342f185e20b1425f8341134e13544c544eb897e52f4876960489ab19c4aef890111da17740cf91d8868312ec25f866f090a12dc33886590682132e472916c898f1964242866f058a12ec25f84bd2bbe18b4480890311ca17342e5816d0f7208f40ad83dd1e0e3c0c45c44b7858a273c13dd1d921ba50cc13d90b085ff05e417f42f1858a12fc25e821d071a19d40d382f111e643a443f8249089223d432c865f134e294c52f847710364a8c873824d12c1115625d84bf097a1152175c8e505d512be40c9102895b372c4af44558cbe11462a188d70b9910ee25d84bd0192198c2a142d7897e0b5a212d50d05d50bfe3dd82ea858b0bfc25d943510320b1481643eda86a2064a1843e7a96e25921edc47f05f10f660d98ed307a744fc2ee43c5891612344da43c386d2264a1d9c81d135a4ffc36d873f075f09cc8dc43ad89a61344007952687474b842e6439593120cbc5344393808202a603280a887231ee40ad438d8cea0bc489f952e86ef2064a11435f86be42c21b9c18503390d7e40c8f1f28690d7622d845504c10d2e25282608693100c4ef4341a7f608e219cc7bb27950cbe25d84bf0cc205dcab48b50865b10fc4d4432986fe108c74342d785ae23bc2ee4319843a12fc25e864710fe092218ac6752a5e183443e90e905e10bfe2cd943485f3128413042f1897e069c2ee42eb8ba218dc2ea42e7864603ea172c7b90fe10b8e1838451070a0cc45ad90ce85c30dfcabb42dda47644aa16dd0eb0a290b663a78b8285af12f425f88b485ab1274a1e42d388ce05d48638228859f121433793be859b101420583ff16ed0b260c2825c858b199c79c88050ffe113c23f86e123410afe23b83408577121479342b78ee616943a787a0852f126c23c866b052d0ace240823a853f115c1ae429b85360a7c598817f17290a7e0ba817918350a6e5fc8b7902ee3672001c00319c50a660018e3a852f000c2ff42958006194a144c00312a109ee001938284f3000c89940918006024213ac003065109ce00195fe84db000c2a5426180060cba12fc00322290976001914481b7000c06d425b8006570212cc0032151095e0018f5c8487000c4de4241800626ca11ac0032a1108ce00194c483e3000ca7341eb800653820f2c00322d1074e0018fb6835b000c9b141a1800652620cec0031735060e00191ba8303000c4d7416f8006527a094c0030251058e001940482c3000c776414b8006479a0a2c0030ed105060019278827b000c924413b8006259a091c003233904860018122821b000c090410b80063ba207fc0030e8103de0018e5a81ab000c75c40d3800651d204ec00328e5025e00193e2810b000c9f740678006019a037c00323a9013e00186388047000c0ce401f80061aea00ac0230007000c00f86cf00dd000e12f801504ba16a415c86b30d5a1c6c411804f00de0c4c001406f80de282400a835f009d007e00f84ad0ff901be00a836b009d00863359414803f109400a82b90d661ab4027897906d60d7c38d88231411005600a94b7084a01ba00dc6690b69005604b866f003e021404b80f7002a006c06988170f2a4ffa00dc42504c209740e8825f00360bec05195cb029608ec22783530b4a12ba00ac097002a034c40b87730f45005600f8085012e03dc00a82f50042205c4b1402181a603dc05182f5084a035441187870042006c28f83ed21ba50cc2508147221203fc4ba809c81ff097c7fe8f9d1fa60d0c4b84015803e021404b842504ba03dc09886ad04be005417b815901d6034c38b84d50ee603fc9f584a1074610d207fc25f04ba1e4c02780ff063a3fbc7f68f451fd214ec364892281ff097c12e8ff5200e3d4c8199029035a4132037c32d00de169a07bc32d084a034c037c82312a9007e0428097003e205c069401f803e01ba06ac25d20a23fec18e804e81a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11fc1bf84230a2221bc471822d0b9605b43dc83b88a2319d425f90a311da09249c385da8a1b038c25f83388a170b1453380f714d6038c25f8601296e25840538339145514063e284bf0c1a06ac2f044eb88d606cc33a89488997205ca5a93ea81ef0b1407b881714e511562de910681ef03dc1628811101a115c227849b094a294c50c8455100619243db8801058a0d844fe875504e911561628a6701c603dc408849b14a6453c51e880d0f724e7c0a58a2a875f204c03a844f00461954395880481ef0b143e98a3d0f9e038c25d84bd14ce19841d788090ef209cc07b8a2b08fe4bfc04e826d13fa200433584710e66297c068854911b621dc11740f781c61984237837b0f760ffc0bf93db01ed0ebe07182c514ce19843e98a3d2b4e294c23583af09121154325866b14be56e48358e51117e03044fe887126d608b4515816d09960c2c3a287308997120c3e78273013a1d541418ece88ab0b14ad38a53075e299c3e98a3d0f9e132c139848901c60b14adc88bf10e24dac51582350ea61d5422a44cb858a281c539445593fa394452f444b8ece281a1fac7d3125503de07184bb097e05fc2e940e3858a03dc0718a670c0229ac4d3866f052a294c30c8985089628ac23387bb2af2273c24683af097612fc86e943302da061422a84ab117e228c4728a2f295a174c51e83790a1a12840e383f500e301c406f4455858a03dc0718a670c3226144d39433030a51e486e860114d619bc30a8a5b043e138c89880bb0029112e16280f7134e038c2fd84550a010e8e24080e904790c8604c81b9011e005207bc0f701c618444d0425d84ba184c265425d9302182453240f781ee038a094c4850746391c09482368273071406f90dc81ef111c256813901e3087c337852b0caa16fc2de848509b6139427380f71c8e037c11b90e3031a1b6c3e040df81be03c400a4139888e12b4abc84c7043a19bc14a84b70ce6087c162832108be13ac09c864f09b644c4273825d29b6112ca88880d102e52aca69444b897612fc25e87730aee37c4780844a84bb097486e426d901209b209cc4ad09b604e2284c6d50da6056a09cc5fb088e12b4275821f0cde195429990dd08be12ec28485f90afa07142b9857f101a005412e88170076536c6f88f6502723eba284c4ad09d6087c337865521ba14c424287cf0046205c10f866f0caa15cc256850909ce0972284c45f097637c481144eba962111e30f8446899717f44c144c78c22272225bc611149912b6303861114c911560c692d5283609740e28089041d112e45c9112888f18444c044258b1612b21eec4bb097e19642e643a380964c749ee815a82530f740ad40e38252038c1d143d188ce1eec21284aa87470b141d18a72878715f439e43af858a0fdc2028411083628f45158e3f13090e8e162866f052a294c16c8817287613ac4fe4373902e4ffc39f8749075d038e09480e30cb20dcc190434d8e7a12843e98485043e0e841bf92b907ea0ec4381834d219a14b407b4373890a4a8c53442d78eda4e82071c1290cde0a540718129097e12f416b8373144a0f0c4ab83a312f655e44df821d0ce64aac33f8449120a1e9c41d81051416503c9148a350f860ffc3f687bb14990e8e1b983a30ce626fc1e2d3a914ad0e8e51284bb0cfe240c47283a2878712ec25f84bd04f626fc10e8673255650dc28943a385fe29321b9c66f04f642cc4df897b2a7628d48a7881714ad0b5e071812906e60b5c1c6867304f60f0a16bc3f7080a106420d83a312da25dc3e984a105ae284495c896b078a54021d1d44902510dce0718373071a19cc09483a30787274c16c8817287626c41b089b4874709ec0944373880a1044510914f102e28c2071c0e302520dcc527866f04f6273433983a3071a196453243a38822106c51490b313050dce09483418cde0a52090c12123b10b5e25387d31e75072e25f84bd043a19cc955412981c6269416289a7097612fc25e81291316087433981cb133a126c0fe947d1036266440889a12a7625a416b88f511ce172ca1287bb132d0b5e2f58f2c83fb195c14a41cb858a269c094898b0ce6038c4d289ab102e453c4cc93eb089e10149518c230719062e3c2910482530d04094899d216204b41e1412981c626948ec8121103e26aa090c5f717b5038e16284bf0396038c4d38671025226740c5898b23b242b40cf89990bba04844798447089622c43e283d107ee39c20c5c0e30252267410e81cb024206cc28889988243038c094899d02420b144d3867103960b5c40d8e711e5a080c74f412981c60b144d3867103160f644cc81210942123425f905d0cfe0e340cf890107ee23b4a5e87c30251062e071898b01c6048416289a7094e19c425f838d0cfe0fdc48088ed297a17743e1819f07922664094d2b90822265a090c0e3058a269c32c89a081c7072c16284c701c60dcc4b0850d058a297c25d84552866062c0c2845f0242087478189cf03fa04a2090c18503160b141d18675139e048485844558cde0b1425d84bd11a6238c25b84550a921ccc5c18a72896f0b1425d84bf02da173453343738396131c1b994330ce212ec25f816d03160614286845f14ba173447188ed0bba067c25d84bf097a04a44e2821d09950dce26380e3096e19c425d84bd0b16196c1b990dc896f256c32d84bb097e50cc0b6895d0b9a) (ReplayFast.packedGroup 6 0x131e336926f030a12fe29592290f62195225ec78513ca56b225dc6111c1112de8cf91e328d1001e339883f2bf500160038004801b001c00644ad800e20da226c00710511126003882c888f0da46b94441891a122c631443b82ea05dc6d243c9894608843a8847b060e1d2c96d8f1101e60f22212c4a107cf20749f543dda05a1a3481243cd86de34fa1e4c0d52336450a086c10d26810f1676692f11e390e568cd90b703ad0c5618a8d2306d233f21c7cf112bb50e362c58e02868f100c77e4319aa5204d609a814329a50c5e3098d78862b0dbca6e42f18c3e519a171c61f2a750b16253822108f2569c40d8e59017a47dc5ed413da32604f212ed56b229206dc086419d81fe0b8a0b5d2e72166506c0c6864901ba060c8a4845702d60672101c87b10fa20cc45783cc8397120c13041c18cd6433429587590caa1eb48f8917f0dc2449c00985c082bf205c394414588360cf209bd5870e9e4bfc3de814504821c443cd40f781ee205c593413385060eda07bc0f7164e048619d93eb0ee646e42509055068e0d147d5897d201d03de8818aee81c722f48518e1f00ad02fe8c880be80ef0c1c76d400b902e4eba003c00701ee12b4005400781ee002c00384a70a01002e0058077000e4ea40718a630b26433450f83611401038e00393a9001603dc090867114da038ca5b81c112ca0da450f40e3800e4ea4005839501c5048600380e301ee197433f890310e248441f3400b800e002c1e240778f72038c07b865d097e12ec03b867f120623942e5812080ef001c00580770789048600393a914d101de03b80f70ce204cc0908a648267038c23587b9000e482420288c110761fb43e18bdb102e29a2090ca3928e2001a03bc0e301ee1ee432e84bb097e143418a85cb11d6239441589032b72048403b897312ee052c39e412181ee19c40038121275229b2090d579000d024e235926280ef002c07b80e304ba38ac5328a4f062a260a003c00701ee131c003809300ee2732049c0e3000e002c4df846b01ee197410d84bf097a19c471592ab071a2404486844907ee23b441585dd297a067c3e183c91372128495c9385136d01de0038077102e274a03bc007139214344db847f01ee01dc34184db1386161c22089c480ef001c00589bf229e26e40718027ab762432005c0070016126c03b881b004e27242869425136d01de00580f71cae12b400591d91ce2206c1019044804f002c00380f7004e395c2634027895a03da005c317000e03dc07180770016009c14b868312fe25ac6e58903128a235421d407790360c5c07180f70cba086c16284bf097a4aac2878f2d0a0618ca013c4a9000e03dc071800b0d06240c46a88e5004e2724282843b09b1009e07b83dd01c5002e00384d5052e03dc338881b00160484212400b9e36298a003c0e301ee19740af8027000e110c235800a804f057c07180f70cba1124246800b8016072a003c15f000e002c17880f70ce6038c32e802712920c6474685f70fc20002013c15f000e002c2fd82f101ee19cc071865d043612ec25f84bd033e009c03b83f7062e084410a816d045a21bc43888b91206384475786810be245dc28385850dba20bc335855122fd01de2fd80f70ce6038c32e821b097612fc25e906b095622f445f88c3214622e443888e904963abc1168681020605b42c28137088e142c1078809012602848fe84d2804f057c003800b01ee19cc071865d043612fc25e80010fc212ac45e88bf117221c411684bb1d5e00040cf815f000e002c17885d701ee19cc071865d02da009c75584ab117a230c85188e90d02092c8358585018204dc2fd945f01ee111c285820f01262c5405093dd09a619242b6400b81ee206c25b400785e203dc33980e30cba0b1425d81cb0cfe1e9c82e890310e208bc1168eb51d5e17ac28185e50c66175c76180271d56002c00381dd162a38740998077036a0f041e58ea72452440203bc6a30d3e21944318931108e1f1c03b83c107960ae49058ea6804f001c34f83c91d5a219c013432f813e084a0afc0f701c619740af8ec90395057e25d902d05e2136c0af4317888e03da0afc0e301ee197433984bd097e086c764864710ee20ac43f88b705e2175c35180070a220cbc2388e53045a144ca9a848d09561a140f78317089a0e3c0af451381ee144c30785048a27291414b8a588a23120c15084d1125a1b8440043d98dc21342197c0f713f2183c4fa42f181ee19cc071865d097612fc25681cb0cfe110c481890d10e22394415822d02da144428982f1065e293c532838d2412172c1fb8a3b0f720b82178c0e301ee19740e584430ce619fc4818871045a05b4224905d033e243441588e5120223b425f83d9297a1f0c1788a4d14720e349c284a107ee4ae451342f181c603dc32e84bb097e0bc428685cb146a28943dc847f0771144e07b867301c6197425681cb103603dc25680e30cba0b1428795311e59144607180f70cba12b40e582c509763ad43188eae8a1703dc308895c8a0351ac22343dd82ee0f72197ca650a1a28a218ac0f701c6184c19740f7858a299c07b8a6b0c020b1418a8a531036126c0718a670cc203dc53584bb097e14345159425130a05dc2e688e311da14048328a3c862b038c1628a670cc203dc53584bb097e11ac28589cf091a180418a89e1130a28f4250850d1456)) (q (ReplayFast.packedGroup 6 0x59c3138759219a19ac070d0ab08b65154070870681f30da46b740f3802200de079852b09061d64866866b21c63b7426783370f8211848ac401daaf20722008c1c902ce19dc2fd86271be20374abc86bb0b6e3ac461185ed0bca17ac7ea80012452004426981cf003a040c2c08f0d0afe1cf440a8f810ff2121c02d86bd18ed007631384d3204617ac00085ed1faa3ac40ee85d71f42454c02c80f9003a02cc299819b264e3eec3fb815d006e40d43d4812e839f0f041e59101200104be0da886110ca112449886a10f8d0046097915300225084a77416782ce14ac0e481cf0eb24334335804188b614ac26d84e7008242ac34c85790acd116e1119296808303cc2b780410096083a0e7c16703921d64335852b0be617dc32a822508b6170c40a80f30aee45fa0b3c4db0cee16dc6f881c90906059c0e3873d0fa61dfca1385f90b7a40bc0008531100e1d943ee903082cf19dc24185b71be203740e48eb1205e059c0e792290a2e1f3c3e48389281a14c400e80130422083c07c843305de0cca0e7c1cf205d059e7588483039e48a40b38516839f1a7448741c989b61ab43e980dd0cee1cf4319857d0d3e1d643358709039217e427385770b0216fca82856d008e1a620e4c66b0eb251c439e940f039e1c0c0e44709832e1c22381d1a51f0d07260e481cf0e7a15dc381469f8cee18cc0cb8df10b6e40bc34f8fba8e13536c2f08fbc8e071a6407991528d331a6407080148d5b136c06e81970cee10d41668633202a3ee434fc61b0535178655f8a9f150e05d457c4517860e261a11ccaff15ea2ab4077c48d2a59037626d80dd0d3e19bc27385e081bb08e4a6d851701ba1b642f586ac81bb1a7c33790dd01ba03bc381870789ce0052381c21f030a4a5ca15857d2351145e28b869e8deb4174246849315cd1bce38b87a510121e7a377c435059a405234fc69f0cee474234fc4db04721a7c377881720891bbe33b88750dcb16dc37246e98b6e37c484346e59be240ba35ec67312b108e611c90dd01de037427394b100291ab643a82d90cde120433b83130f921f3c13682730a621af428484db0b6e37c4842908321021c9c375875e8a2f07140dd86ac847319bc10f86770a2e21d411c865507860b3421a91d1202a136c2b98b9320251b663a2933302b51b5e1b48b728a2f50cc0c490dd09ce145a367c66f0902052c3bf815b0a6209b422a43a9a8660624a3c90dd043e0c1c25290b50752056c3aa86cda4aa043a35fd14f0d7e0b3616686b48d930a0c84d469d86d21a72362c36918cd1b0e2ec86b30ce61a0448090a32bf61b063088d608d6f0dc43088cea859b0b3435b42418ee646e49d087c901fe090438a879c8d7f453c1f246bba08a171e2e390388d7309dc84d46b7883610445ba46b5859a2dfc20a8d848d67162c6f046ad8a2e4372352c61116391a8ea4081f28bc312040c692d50bc11a7e308861f150d1a6634c80148d3b18446be4699a322490a329c58d1ba1193e298815a8c9716f43db46478022066411b46398b16534a318c467292117fe486882b2a59170e0e285c28bc308f428bc0dd0a2d17763a790ce870b119cade868085670e147d24239890219242df82b3047203bc0cc45db80ca521a2ecc6111905174632c865b191d172e3088a9e8b8f189c2db45c58b0e451a297c307094a1dd4495873d0f921f3c29780ff006609022e1c1bb002916d649c87ec8b530ffc99b45a789024f9a2c8c6111af101a6249810500d115c607393bb0775159613b90c506661fd488845619c9a02e423180318ae24db40ad86ab0061157687d83148ab74f0418a45538216203a274cf5b26022e9218ac31527ee13a2286c4452949142e1558f3289d3142c07b8315071a1432223c01909d10e36241834a862b0c5407b8de9071a0da49128d7e87a3103c30c817907a10f2672e815b0f120b3a18ac38d062a0f24223854b8e9a19ac2cb893d27fa011c8d780568a733d6cac94447862a27441c643c9871a561418a40d5a19a09c437184830e9a433c022830704420f2425192df1f4a38d43d780d50e8e007a18ac553071a111c07b92250629111e16c84468a1f21c4908444781ee4ea428785390b16111a287c74f0906143a29cc5390a960da46b98c63019254a22abc98d1bf5155638281d28a1f433c65c850e855f0dfc2118a5128da06fc24f82af1795154e1c68817220604846b1451781de00521c6c38d1c190f3632c865b1bf50e361c680f70a1637ac28b90f1079915463088d368a972fc42a58bba8a8f18446fd438d81ee151c1c6850c8a8f03dc2868deb04f6142c03b8c9d0a8e380a285c50b01ed152e08294d28a9306d4431800c8a8705e40f945179866197428b453d894a0c1c10f8fa509064a0456e919b1e221d540b091428a73197432d8c248a6f3954298c7550e8a007a296c7b90296481c3f6452996963f4a293c48308420dfc74091c70f7e1ef40c0452581820702291d1b51f7114863dd81792959147e784932d03590e3643a838c8a1b143469f451b86f60ffca52451999da0db469f44bd860e12f228bcc3306323272289c3e321b5143e18384a50eea118c86d873907c70f8c3d9870684bb128c26a825c8a1b0dbc6f5450b9b020da46f5450588de08ba281d0eb24211406afd90a3120219cc42d44d988ea435a190c7150642520a26ac48127e9) (q (ReplayFast.packedGroup 6 0x310c4158c5908d24d920e2c0a9038a1944a6c41c5832202a40e2823307231dcc2258817101a4e843e4827301a61c5a119c36118a907160c8848b0152120c0a181c50e7a535c341890d10562d341b295b1188231cc210837f04ee052c1db41c589162d341b28c7d1882100c30f871d0d06119c235890518e62efc41d82770d9e0e4492081d08323064439e8677298215dc26d8698832319dc0c888170389064605481910c6a196c5c48c812b1e36c20c8cc890ce61a0448090a31b7245345c840bf846e06440c484e7017e08ca1c8c7c30f9e1f243f6853107211cae5d98e8318d1050e40b814301c11c8e1b08b628bd711ac38e40a98e464ea4a5b85eb01521ca22f5d0b10bd602a478f4723894e385c008471d8c3e106ca9b47178e1e0382389c46924111c465c295b9166d1c3e23f87bf100109fe13f83bc8dc347442fc429b8cee07168dc87c90ee64e849f5844f0896034c0e281d310021c4c3df86e10daa16741668435032e18cc80890171f721bbc279829a8e13359c1b18d26851f3a241b78d0084774cf438d40a989b602a2024c28f0092011411b402d805a08ea054c8170ca219dc2db8df10bd64b4415d9479015253ba2f5c0fd1f024b4495280c7019234d20cec30703390d4639e87d306a112f62f58654870f00941c3929e885710ac25e47078a121c62381c6fd0a610ac615893d30dfa1e7237acf711fc6077c7e446eb9df61bac1a28f8e89c3138438d46e986164552328c6510e460042373d46f10010676154819d0586118a1a8c35107e10e1e3998cb8833b0e1c155819c8d930e0c29846c38fbe000235dc0e7218915c613b85708ca3206c00842c7a0760b1c801405f8ca217aa01fc30700be02ac01f92a08d3f09dc88890c48bdb4f748ad45eb8f6a118a267c58b1aed07162258273003e1db440640dd86f605d44ed406989fe13cc7b2405b8efe4e8200ecbeb2bf62eca008c05b00222c3c30881c50039004600e8011287600740088069099e14ac2cb8751048247e435d406980b6037461184cf0bd6162c6ed8d5f00d232022f5c01d0022016c81c859d121e0712267d3a9003b0044150801c839f359cafd8c8882cf18446f3401d8022136c00e401182ce205c02d8b130d92136c33b869f2af2016c06e8c230d861acc00883290b6e134426790230d6e17ac33b85b7000217b40e78fd48d6f36cc6d884c31b5d1a7e00886b700b6530433b80dd0d661a0c4808903214621c434f86e72bf635845f58d5f25f62da2373cc8317662d0497d8c808d5b1dfc0a5845504ea14c4373469fa1621b942bc902e8b9311ec85c42d78e8a1d5492a82732275059e35680108287561c22582d70139016e34f805b028617ac8dc4143902e016e364869f0bf603740a19507002219dc3748627003a16dc6f884d10d06408c1948903121a21c441581670dea4264a8b85c9018240d43fa805b16411bd654e84c315351ba633b91d10d3d1b9626d86328d3f1a7c364c0110d6f43343ac814b0e8e13942f946a1a382454234fc69f208a050c26d94da8d3f205c0a184db29b6133a34ec47b1da9134626886e1138114be3aa9522863341646b44143802211ec34e852f0d3a004435b869d02861a7c32e831908d6004423d86a112062434438882b24224264647817724122d141948c768d43197418c8c930b161a84341469d82861a7c32e831908d6004423d869d06d23184904837118b230e41bf842104ee3a041da87b902da4264439887111ce240c74c86bf8c7a12ca34ec69d02861a7c32e8319002222fc438921108f64a8c647861103891aee3b988170b2e15ac8f7879a8d3b1a7c32e831902861b122fac4c10ad5050e9d48255028600448ec852b044219ac8668655029617d20a1c69f08d651c40a18903121a21c441592110d75050ea38869f08d6050c34e86830b161aee9048dc482871a7c45f88710cba545c0a1869d0d051ade3c282890f7e433234fc0dd00221a7c06e80110b8e1ab618392290f9e1f24298877d0d9209ca350d2290f9e1f24298877d04e600cc35b469f88f614bc40b824106d20dc45e146998c6640ba2f9c66b0469171e1b48bf48aff4ea4614456f82c20a222b3c611067914463e983f0889b113442644d38cba0c6211ccc8318d24dac5d941c98cba1964608412f87fe1fb201ac3070069004626d8011025e07163b98817101a066e2f59044825f00443b99273102e281c40695870a2240b4120827308661b54810904b09e6361a070c8170d7d01062c58006806f322c3098b42803b19dc097401189b6007415081c90022007401b86771be2171a01bd4db054219dc374401d803a14ac3ac90cd0cd600dc070401d8022536c06e8df10d06066c008801d29b637c4341890d1056134c48188710cee03742db8eb1039201040e28001245208e439e8567206a1fdc2be93268acf159c9b58af715561f6c49a45678f762a5a269cb0f15f203bc55a423980023f540e78238838b541c0cf85ef038e48a437a8a8f15562ad428d8aac83371f0c3e9819a8083120c00894db03923acc267852b0eb24334335803722b21f043718041037607142e191912945133e33b86e48337240c482890d10e220ec415816703360cde54c936b15ed066e0cd936b2b722bd20cdd3b5152d059e5878a9f2b722c12097cdf1242d03ce2de8530802303cc008852b0392) (ReplayFast.packedGroup 6 0x716014830f1bc2004412a830f0052187c64087e9038a36c21c8c617072200a43e68a9d0ca20dbc5ee47cd80520e4430b801103d209543288ab306de313230bc30f072219440148011161a347c607865d28ae21c448182550f9a32020f4c46b0cba19cc24681e90cfe0cf430b905c8f8f3a0c6c9439180221f1c08d878507211f1e3ef80110052503c3e38c93061e00a433987f30f9a19746078c0517ba123423483468fe72404851914d1b891fa61fa80108f9b19cc956479d80f2101c0fa4769976e3a0c636454387fa150a3a5c46908ce2b42367c3fd03e5102e205846d06f605e49de402980220954014434989120d2235ac48908063b8a01bc36f167100a601b87df00522d321acc9030b890b960468156805300dc3ef80290e96194400886730cb619dc340830f05ca51e486e82bb01f602ec3c28cde861f4d340084029806e1f7c3ce86cf00221f1c35a940f0ed2196c5c894d302061e1433784a522760d6401487cf08ba0c3c21c809d21f900a624284a5005244ea35ac0110d9e1e7432d86730d022434415890111561f345bb87db16fe0dec35a84910d7a040c3f3c78522764de41ab47cd891a54b45be47698cb619cc340876912051e7636786730cb61f1c340890306821da6438817a8d9f161c367417b96c6394c59b417182f605c400243cf8c6a23e2172c90310e20b947298a7506de2cba172ca7b165a134c5ac4037806e004417283cf0ed248943288c5506de32223b4c0370ca20b941e7834110361b3607e879c879f0b9401b8011244a2ae2172c0370ca2004417287df0cb619cc2c58681281e1f32172c0370ca2196c00886cd079e194432d83f505c60b92366c6730ca2196c9d286cd25590f3e3398ae1079e2c4a172c67315fe123417246cda8fa1f3231ac49d231d0f3e246863485cb2b4c31a8afe806f004417283cf244a1ed401b43cf8fbe2434415890111561da43ed86cd0022047c91487c301ea0d6c2019365052210fc1e741d1860e07423b4d0fb05ca1f7c64447318222045c00a42e58cb619cc95687df0d9a1f6c33989012146453407a427f85ca056a014c35928ee1f243e7802908ba0c3c4ff81e5013a09fa0f7c36b199507a623581ef0e62526c43781e92be907be84c846b0e6207bca4d46cd8fbe43ec3e387db0d9a1da443888bf177e32243bed5b918f900de34184db006d1b3632d86730d9a19fc34084db0ef91b3633987cc85af120c252830723360b5c3268025253e1ccc072909b100e043c14187bd02c10b5e252830705ae4b6c84d80e505061b323f2c65b25591f7e91280108fb7503c00847cd9202240c8518871229a1dc23e3d3e900211ede20f909c8f6b161c26d8c8c8f634eac27281908f5f162c57947ad8b0e162c56b47a98cb234ba3cfcd471d062fb23cec7951f191e6e8d390f88f2b032ca7d478f9a9a4c7c5fa47478c3e1d1a01bc61b006d1e2e7298cf2868b400c1a2903e8f1303f43b18f8c8efb161c30f8b988ee327c47298d1a850b025c298833506660c2c8c88285003d1da662a8e53177d1d8e3b180c901962f4a3b1ce0f15291d7e30f861b2821004687d80108ebb206c2988e7122c254fa3a5c58b15191d1e3088b6c8c2f078494240a98c2e02a2290c41b0a4104de2ce813689d7124427542d3881e0b4a398c65d18151c263388730851f1c24098828e81bb11bc06e474188f64fc22d3c42f0b4d0bfe2fe96048377186417f4139837604e215bc817056d0f861f0910a8e6f19a401c45dd890617722adc6510ab5141e28391888727141c1c94735893a2842179c2f325b10b1e1638fa28e631964afc4717891a2522356c40b13e50e46ae38eee83a712140e94011872200420a1c4830e9e201a05fc0e9046d00460a180bf09b62e7400887170e26187c0948c9302de19cca9d81451b8a139423484670e0e34d46d187d30d5a1cf238bc713192630a4339865d08d60512008c4db002252dc6f847138916123462f40bf87221c5c389865b0022161c0a1871d09b632346f8861f083619cc3d3905d067a040c0cf846908ce11ac6968d9f017e308238ec48b091a319a38bd3a90022162ca5b865125a11c4e008858707221b3a388d5b916551b3e26d8b988bd7205c22585ea8d3312340a246138c2654ea31ac469028917ae23f8191013a1924400874901a609cc883457da1d626320a2c61f02890a6e32e846b0679064623f809d1005050e0c8881702850716a76953a832300446f0858709b637620b7c65b0cb237fa0a1d14f053502a626182fe8023050c0b78b6b032202a424686730c3e1c74341846908ce11ac4808cf91a8e2fb485180110492092c0cf8103017d05be1c88143032205bc1b08d3482df06440548143173a05bc2468dc50e7a1c74233846b1b461b3c614416f8ce6563a0a1c3910152064432d86730d02050c48090a31c5e19dc0b7873d0aee136c319861f205d05be24685eb13e1050e05486730cb61a04486882b032205bc0e288170286453c5aa871316cd07160b78b72817f03a405f416f87220644054836116c6196ca69848d0ce61a0448090a30492067c08186770022120c0e2873d0fa61dfc26d863309ce15f42fc942708b616f404b816f0a62201c3718332838b0044340890d10561c4407480bf059a12ac2338b7c8153064405481c51676187c20d8c670d06205c0a1890d229e)))) (q (q (ReplayFast.packedGroup 6 0x441298111074a187c644865b0ce219fc48081a7078a23b41db8de6878b196c0148d66876f48c470943a58c3e19dc192c8172b25044600882530222094c033865b002219dc19286710c1219fc480890310e22394ac9881706a6394c60b435397b2021c69043259826321469186730fbd0a6640d959284a7206c00881d18cee14e208bd4b701ed04460888dea81cf047c07341118cde1214642865b102e397440286db0276187ca9d8db4817b129c97691d92162088423c95a71ce202f473a40e7853a0d6a036c01100da206c30b406d9036065c03686770c3e207a036c43b17fa05e461540678cb60044073806d21f6045c033831515fe19c4304867f120223b40d587c521762c3a033c47b002203a408891d921623afc03390f882230044a8781111bd6196c338867f120223b4074821f04a612940e890b5074a08da129c3ab101e06acad041118cb6094c08886710756203c33f81ab120223b4ad0411781ce01b487d865b0022045c18a8a990ce21824afe8901120621c44728828822f0a6425382210022045c131c30702360f3c12841178022187c1a98299094e11ec32d91411bd619c433f890510da045c13b83d723b20c941fb81f503e601cc0b683c51da2098c374809d076e4e9a131c4a71da23bbc88d932d1e12098c1de43d7833e187208bc65b0ce219fc482883b10da240445584391b7206ac08b8cb7091e20f435689a902da1ee43b74117880e07d40f9807302da045a1dbc6c907790d4e9d48298864b4ac417b42e3902e561c2258bdb02021bfc04e429980224fa41714111894a466c183847b288a4f440888299012e3c2c84b42e38cb60b8c3fe8dea85c7075432d8253075606ac40b8fe084a7196c6da82e3190908ee215909c822f094c768823a80db039c32d8011278201b408b86710c1219fc482886d064a2bfc57b81ab0a862c3a192c32527d203a432d86710c1219fc482886d106208dc0b683530757353c0148c7486a706ac367411780da03dc08b832581d212048ec8ebf0f35045e6da865b0cee3214979953a80db196c1d587fb064a19c43048307094a19fc4818871022e54ec3958221023609441a9806d24963e921d5c3151532386457b43258ff60eac32d86710c1219fc4818871022e24044558d9b03561f1419243ab8cb619c4304867f120621c408b89051076205c1d59586864b4c7c98c848f17d5045e6c2931f1805039e32d801107ae0dfc07387b7216e294410f8003062a2a6455795fd1482240c21e88710ed62c3a001d0b70532045c00140e787ae196c008847510461f9433886090cfe240c482886d01ce2b9c0148aaf02be2c4a073c8e5043e0dfc23d84a10cb603a4073880f05b208dc0b6944b0f72056c19283b707ee12f4644482d8b3e1342411c4750022208c3f24829810e2c3a411c65b0c1219c433f890311ca21c448093ed1bce021c60b475d86fe1284210875c8ffb1824338867f1206239443889010ffa021c407cc83005235823fecbeb00522eca3f2d3ed1bd51d76740809d0fa20a948964475a7120f5e32d83d7068211d433886090cfe240c47293b7106e2bda23ac011101d0f5e3ae865b00220f5c3f286710c1219fc48188711052196c30486710cfe240c43889012146000c081811b048e1caa1ebc75d08ea4fa41c3851724b60f5c91447e5a7d203da3aec65b00221d743f2880f0ffa09ec40ec41510611ff625083f722b91f963ae87e50ffa196c33886090cfe240c43884151202239440e47fd87ee128486c47e580221ff43f2475d8cb600443ae93c1104619c4304867f120623944168af70cb620de3ff8b0e906331a40148d44905b03a413d865b0ce2182433f890510da240c472823702da12f463487ff1905208e16c8dea901f4edc07b475d8cb600443ae87fd0ce2182433f890310e2203c411882995323a0c57b48238c1219dc40d81970bc2207e3168fca901f1d74304865b0ce219fc48089031b962394438880f103b2fdc6ca8087843616ec3b5822b02ee021a407c65b0ce2182433f890311ca21c498f8c110fff1eec93e47fd81ee372c3fdc2b71bd51d7632d87e50eba19c4304867f120a21b448188710e5600a425e8d4502ea2faa3aec65b0ce2182433f8905107612843ae47e58ff61f943398c851ec232723fdc65b12062414438883b0ff6128430f875d903604ec40886ab0d4e1f0c3ae47fb98263a0c6cb47f78dfe0e3a3f9c30d0c691fa645589a8822b0dfc2108277076a487474040e781d2120497390f9022a06248c88ed6811703a42108277218a039c18481e501160a8c9ef47df9ca621c448187e48fb7122c0a247cd86ca319a3cec3651b011a7e56a8e531531185e30486772b25110e0d5879c810f173422180868bcf33f47298bf0897b1824a0043bb84ee1a7cacc83ba879f4c541ca43ab8f721ab21c8c11b2636093a046c119011a054a172c11905c900a62498a40802300443ef80291739071632c833c8023185c32881c50722087c00883cf0836187c337848528664374726830d0176129425e8655075640542f39228879f185c3288391043e0044337848521ba3934a90830d079d1ea623484671a11185e0089397038a0e4401487db08361f7c30f93b70c2e11a468a8c4d0f5254ea30bc347095622f446190a311d2324c339914d131a36fa1a3c489091a31da187c48d068d) (ReplayFast.packedGroup 6 0x36c21e7cdc1192236846ee81a50ce6119c38b43c58356069c63b43b7817203ea1d5cd3506de2c821d2c4cf15d50cb6196827b07560e94196821f003a004433781911926187c70183b7216e0f1432c94ed1a5e11a48af43c5834e19cc33f8a41120212344768ddb246242ea1dbc3cf214624040b780668323205c225819104f31a9c13c43ab865a0e94250841f22b90e96008801d07564fb41e283b7074a53b21e7d52f28b638821dbc011003a0eac9f683c500ce240485183b6878b37746488da1091a19ccad888c311d2155a1d5c341065b007400883ab065a0f5c61483d7079e57f44818871078a2d446ff43c5878a37841ebc817089604045ed876d01a71f2c08580d30e1d0f3e9d48e02878b11fc76b881b2b4e107c5ed872f0fa2042c04e870f0dbe4442196c3ab00db0074008806d065a30945fd8c0f0ce2119c6148fbf17da122c6118144865b19741e2867100ce240c438832d1d0611ac0a2848b1a8e3efc6d143c58cba37746d0841b03264c7c0ba861f091621cc6b9886d0d450eae00e80110cee07f49c483ab184a1824ac9881718510eae00e8011078e57f44808903214621c41d5952f16a2323a1d5d5fd120621c432e8c81148210f43b58dda83fb007400883ab184a2edc5fd8a61181e07f45fd8a61181e206c014910317d909e63b6827887570074008865d078a0f1c03389011206428c4388e8307550f1e6ee81e919210f1632e801d0022206c1e28067120621c43b4802922061e7a1e2cc910ce6393c6d043b7992654bc6f043ab9b2654bc3b443a5992629846d1439789221f14712427f8e161e4c13f4353861a0052196c7c7181d0c463098dfa859f1214225855523710a662079590817b4a5405e414997b61d3cac382e30f561f0436a86e30f4a0ccc0a490b0822f04043b391db17b6129c11087ab0f66561c23183111dea045a131c2790eda27bc069912f2536191c188418b859a10d47e9411d84ce3df2073cc691766285464140678ce2582200ec06704f6019c00e865b002219dc08e82630ce2182433f8901121a428c455882b2a5e0c940c580f5094208cc63387850532039c167429998aa0dac62042638952196c18a82470c3e106c64e8673091a0cf42348d3e848f121433788170ee6132c2d2880523721eac06986f90f450476242821f0cb60b6412386710c1219fc4808903121a428c45588e5105654bc0c5811d04c6044618384a50222145a131c2d90f9a1b1462c8c391552022c62b87ff18c1091e254865b062a4fa42208c9d0c3e12a418a86732a760514233879d044e27c46d5808b19d906a614792d0823b19c4304867f1202428ca97890d105622ac113848b06ca0da40a295b118822ae421f8c731352022c4f840878896205c2a987491009019e0338087003a196c008811d035219c4304867f1202428ca978361048e4ea412a8bf4848f0d845d79225177d06a6234865b03524ea4619411d8cb62f84a3d8901214654bc5d693a917c9019e00e80870022019c33895fd120621c47298b51023a091c12a8cfa848f019cafe890310e2394c30481e90cee564c40b8c54823b11ac123406788d612a418a80672752047412882531a7e394c439887110da20ec45f92631b0248a43e1819f09520c549498dcd08361fbc07383e907be07d438592f719d9094e1b08d3e80cf07a4628836118c6489403342478cb61f6a0d4cbbb0ce61a62043c01d002206a432d86090ce219fc48090a32a5e2434415890311ca21c408a82470442129c87882530f1e021c5fa42538c1219c433f890d10562404455848b06ca56c43ed843f08d630045e889a90a4e27c2123c65b177e11ac908814515724fa438e41a989520c549f481151866360420d848b13be38220d1c33126de201a0c5c489065a4822043c22108d6484404392631afa062c85b8b088317129c1108262822b205c0e840b3891656c2033cc3303d2327200ec01100ce007405981150c3e19dc1928255051d045600e90c30cb6019c00e80b3022a18242c586710cfa240447684a70262004433b80fd1036569c5ed862d0f86421c7c99447019603240cf8e1317bd045e77c8250822b04c412940b3803a196c03381310ab618242c586710cfa24044768677002204c42ad86090ce242c4059857b0c5a40ba059d1d9033e062c777401d80ce162c098865b04a619c4304867d1206241443888a311aa23944368117003a0454a7a8c491376087ca1990dd28f21214065816d01f602cc05c883d18ea12841d0846318d20de420a87ff08da0e5c1cd81f324ea09a43dc81a9034612b40ad88d10e660f1c2a2411580ce04c408b865b04a618242c586710cfa240447690a31482069c24381152452062e3e185e2822b565c0e7401d80ce045c00e80110262094c14c8c88803b196c033858b0262094c08b86090ce219f4482886d120623944388901214629041238487087a040c499818b1da63b7c2418609003a0eaca19816d097a107440e8cb7022a203a14cc6770c120c9208bc65b0262094c304858b0ce219f448090a3022e206c14c83410d990a6640d81311dbe0d04881878884a700442ae41178262156c304867700220a6203cc0791e0904463c285132451019e033801104a6044408b827b0cb619c4304867f120621c41a98e532752305a1a9c65b0ce2182433f890311ca21c41a989008223)) (q (ReplayFast.packedGroup 6 0x11a420d827b186a0f1408d8e2704a238340cf860d24fe382a1e8c4a90a6a03140ee83d122c612a429a80c51b9e06946a08469091a39442558c35118221b4705861923050f462548535018a3504234915f1c1a503c2964049890a19bca018048873b198c0c94055891a119c20784ab117e228c3dd83d102f20154368839c80ab1234233840f0956230441d886d117e23943dd83d102f2186405493b5098a07dc0f987f10dda0d9402a89188613108c35c82770d3a3a14184818e8aab3b3418587bd1f35154e778913f1e1d068e45188330606068a2a2c45708ba0e0c9674533a73605fc9ad44eb93c234e210bc20d0bde085a1c7c0c5244a03141c78262887b205c2d291b9253a494c38283ae87d72ef46048c2d13c230c21c7c44b102e4fb41f5843d18ca356467f822102be55e485891d9094e2f6c0808bf31dea067c3e186ff1af613ac1c78d4a89d723dc964939a887b0fac2258817087a11fc28991ab095b088485884a717b6040477a87f6887b12b440b93ed07d610f41b08c5317c634648ec8bdb033e1f0c47b88ad114613ac69c443d84f646aa1f5d3ed1e320fac6ac8cff048e11045f943eba7da091c21e84ad0a260d841f58be28a27205c289443da7da091c21e451380b617aa256c3611a1d10f61b08be31a324e7431840d38896205c0ec87d101a50c9e10f90dd289212149ff8e5d064e44bc3a487c0835f108c0d740c5818a381221dc62b0425025e183809687bf046400a4395823e167cacd4285800a092a0c3c429090609dc1bf8e81076a1ef40c38284872318ac10a410f89060c1c19890cf094a466c141810f0f021dec92a864d046903160628dec849f11bc9e1421988de4e643dd935682670dfc24187d10216027409941bd861648120d8d4b7190d025e12795b70946046c0db81bd0722025c28941af86fe2e82062c53327d20314a5b8c9e818b4edc61a8263018a373c0d7843d1c1a016c2568e0a835f373c9db8c351b0611ac33183e92412383445f88711146382c2758dad0856136c67791011bf213441498394818b4edc61a80c5229e10ec70640c5a76e30d46c1848b08d603141948e0b1b5a1044863936a818b360c2458e0d018a033e1b28cee818b19d49db8c3508d6198c53781310572027c21483df1b5a104483587171e92033c06281b1035e08622a1c4eb21c24e620d1c483034514f697f813a8a73471c3e8809c89d705fc27542e58b3e0b92299c2631a8252dc64f848d0a5a047c2998c350cc60344835836b080a0d6c677829d1b9d14ce91487c30cde4374a1990b302da0b246d68e0b09be104432f87bb1bf2130c30a85b50ba914b66a083611b05144e04f814e871f11fc1c74219889208620c7c187031e0052275c7bb145d133e33790b327fe505c72e44cb833e4b1a25ec429195512e628d8de4895b146c6d692ff08f220343e482730a6212e223cc779029609d4139845488eb09dc21786ba88870c249f04441880a394221ec9e11c1510ee09d92ff1b5a0f5c705442b890610bc188441fa6b210fc38b44079a4a034460a43eb9a7a34641f4c40509d50f7e3ae837f061629c20feced103fa1c6a1ebc5bb0c020ce21e3c41919910f166c183611bd90a06140801487571bf4383432d8e462e42130c47f04c1098e1318f6106590e562618ffe865b0cb413193c9065a098ca20839507562da45aa836f14f90eae1d594bb16b10eae1b0836914f50e56196808304c50cb61318f61065a4894131432d971e098c1968a8b06d22dc2196d2250659052640b8148865b0cb415b8b60865b2e3c192c36116e10c462b295990ae1079633783a303124b9c074821f0906167caee81e510161dfc11a85311e2202348c841e58b0614cc26f81e4856718049dc42639752013c1318b9116c612bc1b08b7284c70e345b98b9106ee0da454642598bc23ee20fec4830eaa1b5440341d7a0ee420427a8f6e8067120c3aa803283570c1c24e82b283232da436b8a7c822f087c2408516817f4ffc3a482d90cde112c242821f094206440438262817b2f6c08b87d4812701b40498227017a0cb400e80110cee075c30480bf064a27c40d5918b1bc20eac590837106d2339c29e8d76817f1824338827b078a02fc0fe825901d21f141888637072e177c62688f308d21ad2188c403091254ec19e846918990966201823702da57c40f98c8f10d21f1447693f883fb18241ef8c80817f36c463b841b22be0fac234816d017e34520ebcdc104f6187c64883cd2a75024e00e81fd0afe0e54036832d002207f405e801d0622476475f8ef9094e4bb48ef81d72162096418a86090ce211fcafe8905121a21b441d882b01262c34a3384431a3e335413b8741077a0fdc296439583fa129c05e801d06224bb48ec8011062a1824338822100da0cb46d88c051606519c68a839506d2354a188d4b703fb02f4196801d002207f430483c506220f1c1ef8bb6878f182432e95fd2a762434add8c80862336c460281e918ed07f61e38c24817b0d04008881b017a206c611832d003a004433b81d503fa0c4430483c50c5a3f92188c311192107f66118dc1180a36fc63b806702ee2904481843d26b901b60fe827b00d90f3e244829a83fb07f41a0801d065a004416683cf0c120f141eb8d8918da0f7e1cb86372a750f5e1eb834714c256c463b88bd06f61fa21ebcc812aea) (q (ReplayFast.packedGroup 6 0x3140ee9163023600ac051cc87177a3cbc4ef8c968057000c080805504ee120c01587f5074e1ef43df92591c460cc42308eff029a3b44051414d854e2422015c0c503ba046c00191630202015413b82b907160c4c09880a9113a548c92c8e23274e192406080e50d42065400c890901460bd40a681a51fb23f747e78fd11e861b1c1379555005622247ed884910121b84aa0862d0c423f5a0a6cdb71e5e06ea051c10100aa09dc06281dd05f6051c0a680a309a218cc16340a98202015413b8003018a077424187450eaa014c05481d50d4209cc22a83bd0a62115c1c083e11da2498417d40a9818a0774054862d01e63f5c3068e06815304043a280c503ba02a2079c1dd0c5a3f5c30184e880a7067c0808003018a07740548b4a8007015408080032712014a067cded019e360a029c055020214f406281dd00aa1284080811b00a611842938f2101e60c9c64340f3818a077402a84a10202046c02984610a4e3c8411a83b10202031402a84a100a6118429382350616034c1bf81dd03fa03cc39e87d3055a11e40a5864905064e9c370833301ca4542079c0c503ba3c8402a81010c5a0e7407980c106463fc47058177045621cc438886d117e07dc49a82d119b108d60698c3483fb12840ee875503421fe43fa84ad000207f431680f32195014e080848300a60e3c51b8234873b077431680f3207a0e747c143b19bbe1c4c2b6439d8a8214fc812882d205d08d606984a1020219340fe8eb72ab60e3c0de84dd04690e3e3a287550342253c0c042ad8e7a11e40a5852e836319bc0ad823507621f4415692568327198ca4a40f383ba15fa02ac101278201549f4810080ab0154079811b1b6e366425c8c1481e70154079811b018a3634201852c81e70314207811b00aa077421a84ea81531d5413984db0c6617e427280f280ab0e3c02a8d650362377c6cc80c503ba4ec4249811b182a05d433193911d0637a443988e71bca02a426d8dd680ab015408d80c503ba4ec40c99471064f31945de839d192d064e06281dd276214b40c98327186914b65ff8da71a960e7624589de832703140ee93b1186a198c0c98445091652946bd4055818a07749d881310236123402a856d184d01562468055185a0e746d34055891a277c5f9805517fd13ae0ee81970bc23ee49ec8bfe895b1fd43e9864b030108c6118816d087b0844106840b814218aa203c74f0d72027c21785552ae106ee60489911b8503160dd838f01890cd619983350dc611648d040c582024f0406240ed81da1d642d2438f856e04020ddc66b020205f607687591cd1046e9db8101823605f423f92a3020206ec08d817d03ba034c28980bd1a3234f42758c5283770404699817d0236098c7ac838f1a49040608d8f61020102f640b80d30179040620381dd02fa177c0dd811b0baa02f623f81010a261db405e44078bbe06ec0be811b04c611fc22591db2af212b20ddc1bb0baa36dc643817d0236144c6f48de50aa6040c182c77308790b3e2d98156837705f408d85d506c248946328d590a2635fc4f08d7a82fb05f47b0811a82fb05f40dd81dd059e50dc5f1811b1a1e349440b89cb0f7234e49cf83d71a32453c69e42cf9a4a0e3c699417d82363d8408d817d059e48946a542cf86c236620bec5d5114a0b3c0dd8305080e379460a8db706f605f4abc8de8880f06ec18285d503ba046c40b844b2af2476c5ed81011e121db400f87ab13960e3c2bd4305860a1754167811b244a178c6ac4305859e52a423685d5114a046c18283611bca321c60a8db70f7619840bf849106f60e6c10c88a1114e030420388b31176377c32285d30e9a16c42fa43498c2a375a037c56b00de2042193cdfd07ae3802192c81709420c9a0ddc11b1ec2175408d82cf03764ea421a8b611a1e2f8c0ba8d25081e346462981a50a5906ee16785d5037636645bd8bff1b1a0d246d341bb864a175421a8b8f059e30540ba8db706f60ff408d81971bca186420582191f8e229c06084070c6622ec6ef85b303761d342fa45e397e6146c6bd43258baa0b3c8b1843502360c942f0c19728c23ee2192d22506490b3e08d8817059d177e40b811a858f2e5c16345d5a7da046a05fc817017d046e08d90fb1bd916d6664837b199d16963358e68858b0b14858454981461522262c4c52af915fe30684e88ad319ac39a84210aae093ca91452da91a062a16ec66b043e1214075957d0a56166416e85688237046c70283c50a5915ee1b08d7484af19aca9185f30f7e1e0412b456f8a0e054a2b6c9df1bf915262d5815084db19ac211837f049e548c87e85570e69093e23f84a50f7e09b20beca551152093a002c15d02fa0012144c2890e861d4c2b782730f7a1152144c66b2a463b642f987bf0f020a2206dc1730a91013623f866b0a56166413a845b0226046406d801522fe15a4720804b0e86013423c8273101a20543fa94fe84eb19ac295859923fa116caee84e701b615b4720827504e616f44a7865484db1ef41368161225a3bdc155809c84db19ac1368ef702150f1608f83c48acb371c1f48e06878f10441e345578e861d4c085413b9006201436d813a898b03ac295859909b623fa1e8c7530be50f163c2894c84a3180c93f411b8236373c2448d4107a2327c2548535018a07748b1827b1ca230d208dc3d1095214d40628d41193e) (ReplayFast.packedGroup 6 0x240448190a310e2001208dc44d0ec10016342824b21320014a8b406d803a472408d806d0a26079a036c11b003a01e40c3806d003a0714a248150838b0074339867f121a20ac48188710462123482e847f01a64a8ca2481db05460a9c20381b3038a09bc65a42a3854606cc0e2878b1aa50a8e2f38d7283b7076c18a42319ac608c448082ff1ac108c68518ed301a6353a036cc5b18c619c4118867f121a20ac069806d18b108c632c8c60830f144c08d41518cba054206dc4712a6a030c116802f01b5046e08d818703cf181c2c8418780f2046c6338673003a19dc0f394491ace36045fa848d0cba0fa42358e2b0536517482e8d5b12060fdc20c8103033e21c4660823129e6426404f80c105460a940b6821302a6061c3158d010b5603446bb42ad82664ae2153cbf1054e4264adc842f04ee05b49548d56854f2fc465e826f88320a6a0f3c01d062a359c579848d09a62fd40f3905d036603d41b8836f06fe33042d38d0083cf19646be41db838a134c1f48ae4838b2fbc4f08be8833706cc1cb417d88460dfc23f821f031a08dc1d083b5269e02e4173411b80f2319c00e8329023602f4a24817c8237007408d94d1065219cc33f890d105651246b38d5b2b722fd20c8c99f27c9007e217809f08560eec9ef8ecd003e1ef4381417d8c3618446b08d551ad62fbc24684050142271a08dc04d0179044e23481c4817b19440d4406dab7251245d7401d803a2d940368297003a2d9403c8c571a8a07a45f3806d090a4a8c6a6801d803a023624d881b0969007603c811b011a0074089801101262dbc59d8b6b017a123432d905d0366034c5b34113a696023200ec08d16d2187c62d8673003a11fc07691730f72358408995df2afa2f34481816d09820baa046c08d01262dca046c66b02fa02340898c6717ea07a45b9411398b62da46b081130ce615f2089cb6919ea35848698bea811b19ac23f80eb2afa46340c481910b0a0134295915b11fe023400a81130add064623f957d02da03ac3a3866b0d06240448190a311ca06446b08659009a16648ad8d6309820aca0c8cc67091a1a140cf8b731c4227ec6ad834d1b01046e08d8747102e46e40cd81d0828309dc15c83130a6a1d64316903d1fe21b2c1378885123e1cec39287270be61c0481f411b80f206a40c8809310ea359c63381e917e902f62eb81da80f301e405e811b028235140f3956d1a9908d632e946910e207c6481947a83cf02f403c811b02820b146a24141923605020a8c65917dd05069d48d66803b2da400e8d5e827b2df400e8da280f352dc09e80bd028201e457b956d15f901e60a08079027a02f49d48d9b09b20d9c6654141827a050457e8141027a02f47b08af6828304f40a8814082d719c4ad48d1082a304f405e8f6106c6341203cc13d017a054403c8a7f03ce2bda03cc13d017a05ac0a8807903cf5674049407982a204f405e81e70ab618240498bf72bfa4764482819f10da01e46618d9b23b2129c3a887390b2e1bcc7a341e783ce430c5bb41e790ea01b20a8c13d017a054453f82a715ed054609e80bd02a205ae5bb8f6116f905460a88093027a129c05e82971a0a2fdc30f94670ce2365ca388d95059a079a0a8c13d017a054453f8af7057e01b20a8c13d02be05061b18d10827b129c70b811b094e43540a880bd02364ea458984a704420504abc8315094e4504858813d085e08d466d413d83e205ac0e4947b120a20ec48088ed0c0e36e46f387c506ce384c66d819f0279050629382ae827b1d0409e81410f7202643f582fc82a3046c25390d502a1046ea5b811a854f0a5c049411ba1f6046a0bdc17b17390a0e59b946716c5046e05e93a902a2194408d827381262e4211ac3671625087630394f68407344c308946683fb17f4a3341e788e249ec93f40bda96e02f20b4c1691789076e0ed8609062d076e5b685fd16dd07061b28b528377181c3088c2a832b0d845f241698b6252e205ec0bd02d206ec05e816915c60654678855b0c0e1944110865d08d638ac48188711266545c2928d46837709ec5f3419582d202f41b78ae282d302f40ca816905c62bca0cac0bd02d2156c3288221032a512425393a917ea181c32e8e2b12062434438882b2422545c1b895b9018207046a98527197506560b486512752046c04986d6817b0da405e93a915f902f61b480bd02d20b8c2548651062a19c4a2495070442065433f890d10560d945668aa32b72129c2938b08832b12a40a64169895205469d481a8829b181c18a40bd86d202f40a686510236024c546414d895206a208dc2210cd64334295816923b104061b08bde81e744bc2e040cf843a0694101824506860cfca0440c5a15e24eca4e40a98b324f841ef8150814719b4262402b80aa00aa034c013001e076a02ac05500d2075a02ac4ed09f213ec7b440539f7a3ed40f38f4080573d9c7b64003820203b4a5b800327820402001c055000600ac06281dd02020c1c24184a505ae458c0ea8b4b01463a2c21c839f1e2214da015c0c503ba000c01584170872014c81040a383aa14a2029c02b102e033a015c10100aa000c01593b7018a07748b1801f00a6028a00fd2ff04ee120c402880115ba388c32687bd238e204c40886ff003d014e062810100aa000c01593b70e8a02a4029809d00b607740ea83eb01e615946f2402b8006))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec15294c708d212ac38b88bf033e21c4107816d2132172a152c06907ee022c21684230406512410b82730517134c26d93c484e71234339829b04e62a4c13cc36b152109ce339848d04e6308c9a581da84e719fc19e890d08d220ac1b8819a842f022c034842d04aa533a101c08b00d210b412a83150c0e022ca24842d062a108c1fb81138ce2044ca678217039219fc48090a31da636cc1018afe842f09e413941138ce2085c0894279891a19c40d9905d0e2e1964234837115b509ce1b8836b15a5085e10b8ccd13c2335a10bc67108e6123482e833d0366085a089cc3d187e30dc61d84890225085e2348ca4841b184461f41e5904a12c20c7c37f038608940c7416182c21294161850b06ad01a6045825504e611fc3c2922900d207ac99a4069894a083410b910f00d23c240f2828a84ef125c86a808a84e7022c1bf81c308fe08940c782e10f7a0dfc04581c3044a063c79b92a9093a0b0c31a8f3305561f4492b4225844a1fca121cbc7080a2f22101c203180508ee34f8b0c8337329c65295b9178105063088dda81170504045838b27d2019a045c38b00ce0504121808b070e42da045c38b00ce1294acb81b10282156c0cd823b04860e2c03383a9054651ec480890d214620ac04582731da62e12139c711167d090e0a086770716019c252919b0ca218b43358f5b1d6612fa11dc141071608ec03341b182820e2c0338093060e1d642e4810e809b0044303804c828305041c5922500cd06260cf95b282f719c41e28314828311fc12180110716019c33b8093054a050424e837f02f6087ca3c94330c6a46047ad862d03a206241868015055206c480187f50eb6142436f903b22223fc421082c104e62d3a0bdc24302f509ce049827306d62d4a0a0c243054a05040bdc2790c0e05ea0a0c243033605020bdc093054609e4338867f120621c40bd414180223d6c0498279169a050413b848d09222dfa152c81b0716440c0334257968a2cac7298b3884870e2c03383c50485093e35386a907a1090e1218f5b09b61d7a121c38b00ce19dc29587852452090c33582890ad23bdc3168f091d6606b2121c38b00ce19dc152825709be090c12742a58c6602bc3908f4f20760b7c6704257a4521e1487d8ef70872155c12b424f83360e2c0338677213a0a24127862d062a07543388fd7299e069c1418a80848719b474782428547197432d8b3285274d744814279812600445d3426f86a61e0a129c4710cba08b2127c66b06fe093c87e41e588ba0e0c0b0835483830c1c23d8f0a83370e2c12a80668283175c7ad86370cb6066c5c040f59da606cc8518901275a51ec31b8679072d019e04685d704a6023403385d70229022e5a08ed316fd019e03c801d011a09bc033808b17222cdc32e848b08f619c42eb8ba305fe17f4481829b10e207041fb831103a1022e5a6849302822e8c32c85fd20ba532c0d98a8d01ea022c0e04141892619bc23d85d70cee4bcc5c5865905fe16ec82e87a72996240c43a81b302062a0c4728b8916fe0e8c09d816d03ca17342618b8680cf09bc04685d7003a01e433b860904f2024c86681410f72019c0ed802880cf01bc033890310e22394149836517562d4461f429397664c3c641427990ea024a13bd05d036603d2137c079003a036c046801d0bae3d6c19684930ce200a40d38e210c6e0f4a129c81b03a1079e308861b1bed071630d8d2a8243184464c408d811a007c00e88170241041e308861b1bdd0186336806101d617b205bc0b7002902063088c4e80df197432c8bb8809b024c5a4401f80de0074040804d020e37ac61984bb03d22e9c32e86730cfe0d941b0890319da007c69f4107809a00740378081038a041c0c8c6110c36136c6fb41098c2230ba083c4930ce6079c0088c2328ba417433f81070212240c26d887103220a6ca8b9099005e0574202823183ba06d44308449065228fa0c8c36117ca0d945e88277085e027c37881910601079e13a810328ba076e32e8659185d007e438801e838b013400e806f0102305c0b3865d092619cc3d3867f0206240c43882750022378426d8e531bce376469384c309a23764194801f1b7244043908cdb05261c34834404d80f2327403c801d00de02040e281db177e01346498c990c220ca463e95b9118623a43da868283b701e464441c5809a0042040c1db038a020471c8093174d076e0ed82531bd5071671c81c483b751240e2c0810021036e1198c88817b12cc6f3406f817a0c5200ec06f27820072037c06d1a8a00740e293b717ce01e462b813114063524002c673000a12ca00ec06d003a35140ed8be719e201b46a4806d00f2315c33984b3120621c472982971a8d0076036807918ae076c5f3865d19e2071400e947b07d2240c6a188710942353472995350896205c6a380c104f2272c3a685b100dd007603681db17ce33c403c8c57140600740ee8d49091a197433986110966517414d905d12060164202887101b5076e03681db00da33c4234807918ae123400e81c50ce650dc024943321ba3524a6882c90c220cf420284191a863a1465941c580da2b8c0e28cf103ce4f046a241e780da2b8c0e28cf100f2315c2698be705b235320e2c06d00f2315c33981e717ce51a443889030389079e036836f03b70d046a241c5896635220c3c7af0749001632e848d0ce6) (ReplayFast.packedGroup 6 0x6440ca867105fe240c438936b058a06220cac2c5062906461628255254a06420b5c191296e0014254831505fe240c438819526d601e47df816a832b12a40c892a503220dbc7df8be4832352dc00280f705fe240c4388191058a0cda0c8d4b701ee0bfc4818871032201e49b58120832352dc07b82ff120621c4002819126d63efc57e41919f7e2a8a0c4c005062a2bdc0fe8d0482e70dbc681412195260d8454a41138852510a080c19517e90336289862a800b03341c5800500f201b4045810103225124a458bb2820303341c5800500da022c0c894490226196408081c882270e2c002808d0bae0334045944903760644036849320ba06cc08983611806034c60b41138716001404685d7019a022ca2481bb00da124c82e81b303222f5c5ec80d3032903361c58005011a175c03c80cd192a38ac481887100da11fc0898e5306c2064464092a301b5044e1c58005011a175c03c806d01164724624811301a608ca066c38b000a0234303847f0716022c0b9842302421974002808d1c56240c438952502da0dfc79b85d7019a01b4249905d033e1e9c08184a129e60fbc08595dd0b3e250a0b9c38b000a02343038121071600140368493019a197404685d7011619dc3d38e2b20ba040c481819f036621c472995352a4a0d84060816d02e636c4127866b0b32456c8bb815282e710b421e412187160014066808d0bae01bc09080d30716022c0668005011a175c0378121084601b4249865d20ba067c3d391c9044e175c03782bf120621c4081865d0cee349c84c951706ca05b40608cb1013e084c0a9859f0c5504861c58005011a01b4249865d20ba06cc3d38103060a346a066c0cd01a6033423f82270716001404685d700f2048464a8e2b120621c495194fd28d2044c7b08c4882431974113838b000a023433885d700da124c0908173029a41740d98361059505ce7b080cc82c3181ca6540cd800a0334045933903510336113838b000a023433885d700f201b40b08c951c56240c4388173019a519c557829729f905ce1c5800500f231520b0c65d044e19c409080f50c0e05843358361052a0b2a0b0c65d0ce2181ca3d9467120652fc58141218926175c03794cb20ba06cc569411398a2532462386070ce20f3a066c6710cba181ca3d9467121a56ec55640c386d62f42034c42f08fa0dfc0dc8225038648cc00a4005811651242529597000a09540348c54800b001403492250c2234ea037c6070aa100169128069000a2f92013c405087e1f9a002c6730cba19fc486882b120621c423f808b00de11aca2e90992936040c0b683f7000a0dfc0e183b925523cdc3de8160800b134c034833b004e27b40028d1680df01a413b8d2680d3489412a8069177e0954034812101860954034806f0116033463e832904da044ca3d8c9c8227240c4388e531925033612a84890952101414d8e510ce203340bd8c90819b0a2464940c380d2095413b8c8880d3489403480c3185e1964308848d08d219cc33f945d067a4174486836b02060fdc0cf882b17a232ac90489f0818701a40459419182d01a60458113091a01a406186071c120ca41448dc9088237fa061c48d08e21974339867f28ba0cf482e890d06d6040c1fb819f105633acadc8cab1b9101a6089861109a61234238865d0ce6022c33f945d067a41744808903121a0dac081805907ee067c4768871105654d4a928e5301820334061816d02e601a4904819f0cee066c0f28e031b8a062467341e584da334404f85490875066e2eb823080d301a465595b91611044e089808b2832379a089c6730336519c0988113051a059a0cdc6730966066c48188711ca6022ca0c8de11bd609b44f08db88337197448188712a4a05cca9a80cd1ca62404851808b283219cc19d8329051236c45238491050a09220c4c37f0e6a062472540698116044ca24806929b6181c26d80f680d3022c8e480688323472404540698226541c045806908fe0a9c12a833b0322066c0f2820d04f22a62106c6730cfe2434415890310e20cec729820d2b720a24586420d95fe2c144a9800483cb2b545498adb129600120cdd5070ce619fc48090a301ee0abc7698aff06d62b020c8c11304aa2a94553836b155d044e0459449011611fc089819b085a07940c886070975066e089814d0476044c0cd828b0299066e10681138116512413b82a50ce6044ca33808b00d211fc153824304e6072416584910f4e040c3c2933482270a94339808b022601a423f82a70a260b0c486882b03360dc46934113811601a423f82a704aa0aa433982c128ce4d3408942c383b619fa089c3150226090e121841908120b2a160c2a9011601a423f82a704aa4d34157c31502260abc15fce2b05fe2f7a157c67312022434851882b1da6066c20c82ca854f0dfc21182a6855311fc12a808b0552533c21681e50a3219c4a338bbe855311fc12a808b186e0dc4624842d03ca31520e2c6110389083612a808106da0832153c18f1be90a9612a808b2832533a10bc37106de2f02101c7951ec63132034c08b00d210b410182a5042e08ee26d890e842f022c034842d0406512415281c9042e19cc33f890310e20a9c144823a854f022c034842d0406512415281c9042e108c33982cb09221e9c0818f3f051203f2152c2170ce6022ca248069084610b41fb848d04e6)) (q (ReplayFast.packedGroup 6 0x4760868101013600240bd80fd023a313455380c90b1615e47c041b786de2ae20bdc101021a536404d810d000a047462281ef023a043462a8101154e00146228631188e05ec2c68c4b1dce0dc461b417b821a047462a809b000a31143188c4702f6197434081b7120505ee1fa817a83df22fc0dbc87126d6313a0a6c36f15550476080809b021a00141b781b68203002408086730206123412590a3117a047c08e952d214624043398135800a12cc685411d891a0d84a96801c8203026c0868005026a0404622816b189d0406086812102d60d84630409b8012040c0868005013604740808673091a092c85188bd03fa2a4c5ee865b0c7104760048103023a19cc246824b214622f408f814c826b047c004409b8012040c002809b03de19cc246824b214622f409a81fd88d20dbca4d8411152d07be086809b02032eb41b78a8e81370024081811d0ce6123412590a3117a040404d814daa5a00140908bd4813716c43ba809a826b54b45ea41018012047c080411d801204345d6811f06c22eba04dc74d102e1e82004c10d000a002409a81ef0cba053404d8c4915aa347c68286730b16058a04dc10d001204d40f7814d03fa03f400282030ce6085c06394651ef2194c2c590671b26029404d8cd5050e047210bc0fd161a0344118420383fa03f45578203046107f66938c890ce62c4c3599464829b015c09a8d2703de04d400481fd0ce6085ca3394650b1a376426d814c842f001457b816b161d07f609a810d191107be09a810d00122a645ec8bb303de03f4607865b0b1601040658f8117d63e3460b87970f2216741ab8f3f26a20c7a0f7c057182e04d60868009000a04d432e81ef09a607f4101951710e222fc481836906de31346228c430b1618c43408c470ce2503c18a41fd826a07bc02b810d06de134c62a41ef826a1974004800503de19cc10b81fd15b22b4406186810f5a136c11641fd83fa002410b80fd06c24894a6f87630463205c7c6422da8f603da10bc05703fb0024570800903fa06a41b5835b24522b3414887c3053a27a458441fd800a2bf20f7c135001207ba09ac10d001200140fe80fd045a08c4246836f17aa2f7432d858b00821af45e98135042e3cf41ad82e908223dfa118c36f175908b60868009000a541c3a58a8f152e19cc2468411067a181c30d831509b62a6a0fec1fd00ae0dbc5f241fd8012015c55141ef821a00140dbcaab032b05ac55a41918822159a004c3050011046e086800503f900260048de70c22064400481c9021a046a0c8c009021a064413a94e28323072400281fd1bce19cc33f890310e2001460b936b1b35046e64486730cfe240c4388005182e08cc11a4009860a0022084c6731941030e24685fe80130654339811b0012308c0618109032234d469d936b10e2240c17f85c51a7e136c6964191823606540048c230186042424681911bfe104472841918186308c0b581098ce6001411882430cfd030e61181910212030a004c195023606dc129800902d634ea004c11b032a06dc12981ef03ba00241e283611af905c645e88bf214621c4342824b045a05c411740098cba14d4246867302624dac2fe860f10de21c485188bf12060d84342824b0c621a0402c858f11ba215442f800884a707bc00282439b5217f43078d9f09b636aa118c46b0cba00144808903121a428c438882b0d0a08b4a4d819f02da0fdc19781e483df11ac32e848d0ce60a6c82e867f07ee067c4818871249e08b20f2c1ef1a2106de0ca8c2f0c2207940c84195860a04340db823081b7036c633412186c2007208dc3050242046c61185fb021a001464486730cfe240c4388195047708cc6908235a6d63412119ce5304a6376c0bf8d92832b305c090c305024105a61b092250039048608d8c230bf605a4339848d0cfe2434415952d0bf6308c33f890310e200140c881211a2105a608d8c230bf604341188169032a19fc31e8339193108c60028c72841b0284167411b80ae046c0e485fb021a001433b81fd0ce619fc4818871041a08cc1188504846717ec339867f120621c400286771a0a54d4118c0c10cd6166413a953122b5083608d8c1683fb2ecc63481bb82d6320a08dc5fb023606ec02b81e5891a19cc0f28411053507960ed80c28377046c02b810d036f05a40cdc16b19310656481887126d632620b4c10d177d046e2fd819b0ce6046c2d881950bf6066c08d800517aa0dac0b4411b891a19cc29a800503221974a2e867f20ba240c02c88712132545c0ae802f016a06dc4f3811a836f19cc32e848d20ba067c14d836106d6007466584bd080a363a0cdc10d000a015c63941958cba0652061c48d0ce6119c82e833d033e0fe420680c2832b19fc48188712b4a545a0c8c0051801030e08080c3030712f44f840c381862f020b9d20902e5058e16d86808243394c6d1410d84f60482018c10d09460884a19866f02c612140c28e4d061a118c9a483c9006104361a78e45036e04340c14189a47e562a090c1210322062472b93a91bcd0626a5b8121032206240ca819b046a0b14690419b858a30420c8c255024252dc0c88adb06c22bb20c8c36f06d233ea0c4c2c5161d0486090825500f205ae9b588711206184435f8338824305aca5b8e57024209549528a9882271f4c0894121a96e05ac72b8255254a04820b5d4b702d6) (q (ReplayFast.packedGroup 6 0x3972061c0092866437417282c88103018432d821d0b0e19ec48088ab0cde1214a1990dd02da030404480511bc636548578db3010e0c92037c027001250cc86e816d018202246f340618ce219cc64240519906022463f4027810201bc030867300a2196c01380c30d0219fc2c594c6804f196c0378061091a19cc028800515a2162c020868129a600744808103214622ac3428371033e328c06b80e3062a009ca078d0281c70144002806101ea12f468140d7800a19cc32d858b0d02243441583711946534c0818041003a1234075938b02e50206030805100ae035a037c00900c21234339805100ae035c32d808108ce01bc04d81c5194101be233848d0ce601bc650408180ae0144030800901ae196ca1990dd018205b43398005026a342c04089030136239468690bd0f72397440b8d1081af00143d48d091a5e02f632c807c8103001468580891a0d0186028810d00ae31340308aa70b1600243378081023e1a0a030c051001204341238c5480a3018406b836f0cb611a405e805100120014071837300fa2c92071c36f02d22bf206bc0bd00a200240868373036d02f600480610cb601442348005009250cca3c90dd02da030406b82c90b8602f404d80e3020e04242c382471bed042624686730709041e32d807c81c71234339865b08d2038c6ce861b28ba0cf4081836b06c20fdc2028cc7003a32ac6c540e3891a19cc32d84690112184419e836b1b0e3a1466240bd801250cc86e8051018205b4030810d013602f40448c8d244a0d8462e40bd86c202a663092251931026ea1990dd09c60b22044c65b0b0e130c3078089120619ec31f863d08a1022646a88e50c8501f6246867303210186044805700c2489403e40618112018402b816f000a368c071836f0d4902260308005001201240288057286651e486e80d70592170c044824708be1234339846903ba368c04d821507ee1c5ca4d88c311d202f432c80a91fe23d3c812868304ce13c446540bd867a02a62718106813717ec0b780e280c3015c086806100ae04349128c9280d719c404d406186c2317a028c0a9091a19cc2348009000a014432d80bd062a042440b806b00c1042670481911b5502f6028865b08d202a405e80df0241040622588171cba51bc01191b881bf181c06f40bd80a2196c05480bd0c0e196c071c46901bf123408440bd891a0014303945d20ba040c0cf81b3244a363c25e81e480a302a4246867308d2015c0028051079a36842a38ca080a3002402b845f017a0014004804900ae0d8403e8d77003a205c02840bd8c0e12143378227017a196407a8dbf010e37fa05ec48d28ba4174081836b033e06cc912818319cd01f61b794de80a339743dc81dd026250cc86e902d1ff605b4164826b04d2099c02880891eae01f442190f3099a132427887088153002408680a9017a0c52054c005021a002402b80a9192a1744338867f12062434472882b021a00143378049090a037c0a6863129aa0dbc55680871571037ea1990dd02da0b2406f836b0c62562c61f8e8518f1037e86e9433059205b463782b30986137c63540bd848e3272054cc950ba211a46368c910ce2104419e866f090a1c4c1a380871925026e3038ca080d701ac308861b1be501ae86e9433059201ac10640618cee0184205904480c3123433b945d20ba0cf4081819f07ee08341c84057801227440308057021a322433980bc80c300244e880610136241441d89012146015c08680051b36073c6f381672452503c3dd87c3025e36e2030c09b1206239402b8061001219b410f800515ee2c3c32c86110f7614ac910845b0b72173c0b6823709ce037a04dc09b00c2015c004810d000a02a418a890121463b4c482883b0cda087ca718d9b039e36e46f39229097e1eec3e181b90fda104c66d40a9821a015c644409b80c2015c004800515ee240c18a88e5161e196488f958a80af026c0308009021a02a40bd81fd0ce6123402b80e30235015e3398369091a040445e90a30496040c02b80f100dd07f60bd8c4f05fe0c5404086830b1a136c625417b8cda2434415811f090a4a8c080411f921a20ac0028c450c620da46238c43090a021c62a411b8ce603bc09a4101891a03aea9680051a2102a604d8061021a2a9c56d8673091a02a4a6395de815300142ff8ad081370dbc04d40578cda087caef86830b0a015c6be8785253a488204dc09b00c200240548673090a4a8c2598b2481531234002890d105654b44e88afc81370184004810d06de12149518ab8812316e49ba406180122774229942f030a0d3c075859927c202a404880608013002404d8101042e046c08681fd0406040c912817a8237085c080809b0012040c08f811b02f719cc32e800502f608ea10bd3d503f9046e04d811a83fb040404d80051b3607be0b58de682f721bc43890a31206092c33f84930d81047600e936b1ac1040604d8009021a2ecc080811d153205ec9128c0f0a022faa0bdc5971ebd047604d8c168203043404d8bb30ce60024081811f17d6124c12590a3120212cc608409b8012040c04d8101023a19cc24684d3049621ec43881ef1ca60d840bd8aeb244a2c820f7c09b023a19cc0048103091a092c85188bd09a60404002952d15a105ee08e810101361974339800902061234125887b10e2545c06084d3261a001457e936b1649) (ReplayFast.packedGroup 6 0x2e8a013c00d0126009c04b8b90804f00340458093009a2df49128026809b009c0068093244a2e740068027244a0044049804d174d009e00680110126009c5b78ba7056e0d845af4027801a022c0138093012e2df4049806d1739025e0068011022901b6233802e809b119c013802f8cb6037a013c00d296e024c5a68f61001a024ca5b8b4d001a52dc0498b450cb62d040088b49004e022c59e8467017e2cfc244806a804f003404994b71682009c59d800d012600445a48b2b27d2095c4388903009a38aa013c00d012603640088b4901162cf4233809c804b019c03c8b3c801b00341ca90fb004a19740178027011a01b400e84930c0e41740cf87a7020603d4004800d0b3e02840a982b70cba0234a3d890310e20304a8b80b50011015e25084230559009e017806d003a003402b802709b6365a013c057092603a400680a1004a271c1fb824308d6124c01386271b55015e24980e9001a167c01280a10cba181ca3d87a71206040c43881530182545c6cd402f80da002402b802f2ada126c86a8c72805f01b4004805701d2322400e800900ae00bc0468c72805f002402b80250cba51ec4818871005e31ca036c00d0142009432e809f0ce6167c036849302b2025c0ab40278cba009c265905c80db01b487d80e280db0094050806c81c700940b58d6080db1234036409fa96e03a4080409d891601aa04bc1030182092c8f1850480db10444e3400d80124fa4006401f8ce6123404b400d80124f04074801f001a01b46ec801d013a02346cf409d804a197430383e928f6240c48688711056027c6cf406d804a007c006813102d601b46e9801f0926009423780e90ce6197420881e7067901b623786730cba28346ae848d02e203ba00fc01f001a00240368057191901b6006802502d652dc645401f801a0094004867702923174645816b0c22007c635400d80124fa400640599b3656e46c7400da1f6003200fc0d301390036074800d0716007c03680250c0a2434415890310e2186c32e800900b203d4249905d033e027c05ac0eb1b71027e012865d092641740cf800908f611aca4d951721320d941fb80c102da4a7c23a8cd109420dfc1dc8539257101660128605120621c4004838b00ae3224017c0090716015c012865d2a2e42641b280c102da11d4620400d81d2186c012800d00b2027c6cd80250c3603a40068059005e027e32e86730cfe2434415846b293656e478a4059801a03a4a5b8025044e0164481890d10e220ac3be823880b3186c00486830b0e038a006c0e9020e00346cd802f83de0092006c0250cba186c339867f121a20ac48188711202428c1e081dd0cee11aca2e949b0d0a545c84c80b507ee104420c819f00b200bc0b6815d199628b404f800d0426218c31585d70369041e07494b718e604060cd8024813b1d3c22588172b0e101c066809d05621db41a240e9856e0022071c0ed1925025e20894cc804b002415b80092782009400480e9090243e40c284d51d42025c00a8119029d009660b94b7177e009400480e30cb603b461440e388ce01f4617402581c61234600800901da30a432d8025011a181c07a905d13e2067c075c42309424ae40d081bd0265038e0048057177d009600484a501c6466c08787310e661d542a2802521690396211818e80ab17ec02a40e381ca070206cc0930545035e11181aa806b088401a40c3803a352a04dc1dd0361019e1c58066811b0e2c046406d871601b204bc0d90885024e0ee80928123120ca47408988f615c2040c45d07c501be1d7880c80af025c03c405182d62efa020ca97176201045fd40278ce60a4c33f4009a1f6009c08680511892015c68f865b0102002456a8041244a33d2004c089004e0144690810d189219cc02b8d1f001201bc04d88e506b23472044c081004e0144690810d1892015c68f865b000a34140048d23018a344c337848501122b54020808719e9022601380511a42015c68f865b00de23940f84081804e0144693406f804e015c0288d1f0cb600146828009286643740b680c12b160224691809b1a390146028802700ae0434a76806f0bb205043088b0f00821b04912816680df00140048091010201bc013805729da01440868c891626379c00280270ce619fc4818d9b120a20ec4388901214604343dd81cf281e48a42d487708103002400280810123121433781008103009c6f3810d004e014402b94ed00c219fc48088ed21460c542dd8b13039e48a43e194bc80df015c0138051021a32043398ddb0966240c4728009090a19bc02b80271bb600146c987bb29da50cc86e8e4d02da061405d809080a30144004802729c6026c487405181c6009c02b94ed001204340028049286643740b680c1059201bc04d80510ce619fc4818905114620ec04080c31b2a374c23680d71b663a1466b84130e1a099c7fd827f1fe5030e0448d9108da1eeca0e8cd31d0a36bc6c390be8103379c0448dd880df0024a1990dd0592015c071802729da043400280610cfe240c472806f05ca50cc0b6808101d501be004943302da038c013805729da0014061806f01d736446ea958b1ba5038e004802700ae04340028c811b26376c339846d0f7612cc481804928664374451816d0592507466a8e85218236c2048c0910b9d035e1ff837b01ae0e6a062c7bb07fe031206bc7b9102e)))) (q (q (ReplayFast.packedGroup 6 0x940048afd16fa164c0904025805200443358007004a007c87d855b15fa300430384d31c5631cc486882b005a0162014c0070022009400f807715fa0dbc6884027843e19ac9149413244100460128007003e43ec0498011062a19c46d18afd16fa196c2c580090d02240c438921101be3002012d0fb003e366a003c01f004a0034033807918e6001c01481e9004a00340338027003e0b746004029804a0034033801f16f90096003801f00f200a404d80370052024c87d8025035100a600f8029000e01e4362801f005201e455c40378d8a2aaa014c01f003a001c01b8025005100de002800906d229fa012c01f003a00dc32e802510ea3002012c55b0ce60184a838607004a0b0a01bc7590ab6194400f801d000e122c01b80670c0e532c82e819f24ce06f402b403782c22bf2014c16f003e007408a855b0ce6001c245947b1202428c76f8ed30492067c57e8a8d01d62c22003c01f003a01e487d8007001a009c0338c6916ee124c30f803700521e9c6cb810304e900de00f90fb0cb23652003c01f21f6001c04d8d9a804b21e4afd4007803e01e487d8c89006e009432e801f003a43ec0b08af7000a001c8668759006e007c87d8af7049e1ef407a81bd03022bfa003c037004a197487d801f00f2001a01bc01f21f602342ad800916ed009602690fb182e009487d806b00a1009600f8037004901ae00f801d21f657ec851890105fe3654030c8750009013600f807921f653b4003cb131912359c3598006805f48a43e587d10f0a121410f86d90a2e035c0d0864f0216020409186e3298500b618391f50906129c11090b101ae44bc0938531100e097c9a9401f803e52dc01684150c3e077400f838b21f619dc0178197009a05d40bc93a9185d01367dc8fbd24ba10d2017c02d0126007c87d815f10ea164c0d4402d803e52dc00f838b21f600b40178411009a007c9d486070ce200b41618903121a21c4451882b00c1013618a855b001251c421a9021102e0132030c02f005a01840048107166d0186a96848b088a1044233848300c21d6486687b9073209941988333060e03040a8951717e90186a96848b003e43c40878bf4805f00b400f90fb2752379c0b58c16805b09ec00fc02f005a024c87d806100d6007c9ea83c501da036a00fc467012619cc530848d003e07a40a281030cb209d4615402f805a01ac01790fb0c3e01f404b83150ab619dc87d81dd01260e2c04e854b03510276a0786e50ddd025e70c809f177101f6233861f21f619cc53080ef091a07a41878315117a230c0a290a311d21964a8395fb180e0b0c1fa815080d7018487d802d03ba0e2c07181971f8a205c03581bb176501ae3398e4f182d0186016802f83ba50cc049821f0cd60e2c03088f8805b00b4006802f00d601f408f84670ce603bc00f88c3020623a42598027001a09d45cf406b805a0034017807d0c0e19c42088467023e123414d806b0cb22cd203ec097005900be016800d21f600bc5c6807d0146009a017d0fb005a0034017807d965e05ac5c5402f801a43ec5a08673004e1214abe816d171619640c484b2805b00bc03e802d13a221d404e800906de2d8a04ec02f005a01f443a800914ee19cc07788c311d212cc543402d805e19bc242838b005a43ec00883150c0e19c403e841108ce00bc337800b02de0cf406f871c80fb01f4017866f090a0e2c04e802d801200b204ec07d005e027487d8011062a037c05e40e7806604ba06fc485043e044205ed0fb29da19bc005947b1202428c0e7409da1f619bc541800900162c4a03ec02f071621d4337821f001223e4a19806182ca4882028ca83006f21d4004402fa1f60184233803700220c54028802f18460274035947b244a123448187130a1e2eba017c60708ce01f45df802f185101f62698e2b0a06324a028d0fb006e004418a806108ce541c035848d032a2a3a01bc06108ce01f40288651001200dc08f80bd16690146030807d0cd6119c87d83150ce2181c06f800b03b601ac24680511931037e00481d1102e0a0a03ec4672a0e037c2ad800914ee01f454340378012134c01b40dfaa0e119c04e806b28f612344818a77151e2aa44388009045e120c1838759214101861c590fb00c2004418a80df29da51ec48188710266489460b816b0a2a376a008c0110ca2002206fc061071643ec18a860729da037a030d0fb01ce0184912865100122e42030c0e7071643ec03083150c0e0724a3d890310e204cc09a8483244a1d6460b830708de4284117413580122d64a338b2e81cf43ec073865100122d645a08a83165e2da433984b681cf0e2c87d83150c0e072406fc0e728f6240c43881332996037a099c337161d04860028c7318020484688412fa9120a7412d4115800a00245ab836314fd043e338865d044e061c08781630229048633982f0823f2cac0b58b468103020414f411d8dfa0fc2048d41f272a1164048411baa563e5208ccb250a362c2208ac3d71ae1043e57683d71529039e1c580e70f76320a086d5870e9e1eac37387d48213030419a40a3890a028a080c46d04ce0402083c3d7174504061bd83fb0a6503a60bf8fbc81c705d40bc8c1081bf04745f540d9a81a50ca05ac3c5004d027e338898d0cb21eec91f927c812f50dc013406d801a0452013c00d012e009c1a0808b012604f4026cb3702d6) (q (ReplayFast.packedGroup 6 0x2ea206fc00515bd036e0028d1881b3001462940d7800a34ca066c0051a8103160028d38817b001466440bb800a32ba05cc00519b102d60028be2814f001460a40a3800a307a04fc005184d02760028aa0813700146744097800a2f3a049c00519c902460028cee811b0014565408b800a2a2a044c00517e5021e0028d64810b00147024081800a30d203fc0051c1501f60028dce80ef001458c4071800a35b2036c0051b5a2084036959f1a2101b688183631a99017e00288191b5901561b48d4c80a33d5c0ef8fc4809319a485980228087065c12c4003800a000a015c00506ee000a014c0051de5008e0148015802a008c003855d2866081c0fc80770a1200ac3c9805102b500ae284804300a9008e00a80070aba087c33790dd0a1201f40118e5d28de4ccc0268706804701f400a850921ba0064003855d24d6008c0ad87930e0e1d5cabc86af227623c2011c0150a12001c2ae87c10b7a1eac011802b027217e2015c0150a1201f4a3787070f3249ac00c90dd090a19bc15d8e4d0176160a011c01500fa51bc284871f2866061400c804921ba001c2ae820905ee01c403f401d838e144200ac0070aba087c33784852866005410481fb003a39749ff946f26661b6c011401da8660054102820900fa04a440b801d000e03c42ae401d800a16dc0158df8802b50cc003855d002a39749ff86db003a081c0fc8050803b001c2ae8019002a39749ff86db266601f486e866f043e0074026d58901761ec200ec0050252133c126943100d90056a19801d03f20614a3c801921ba121433780070aba087c40b804d011e005405d80b90caa06a4252811300bd007603e8019003901fe86e84850cde087c72680bb264d00760248817003a013203ec00709b61572026c01100d600140268ade80f300141a48de480ef142472e84850cde001c2ae821f28de4ccc011c02328be4eaa036c07f163101ae0028f2280ab1bec383402b8056015403581d709e241ea035c4fd20e901a60028d990f763792028c7c10b7a1eac2fc4043814a1382013c027006f00147954033800a349479a8b10806300141e38d9908263362013c00516222b7c1b08af0803f001457d84111621007617b83ab060100661a08029000a007403b80070aba120410f82d90a2e503c91488a50f9e1f241c484db08be193c29887c1002600642db876500661b8c0558433056a556c15e906f20e241cc29d8ce4803b007c00e82d90011007e16c8010803b001416c8b28801300148944007803a095400280072872029c00394390012007400f8069035d00260028007287211f400e830704ba0024053801f8716014403040078052007c0038027003a095490980051b1a31c40d986750f8a3664452841e800f001400f92991b32001400f8afb1dc200740038027800a007c57d8027005f0014ac04027800a007c57d801d0bae087c6cc827b094a31c41b78d0f060e3e9401783791b1a2294ab9401f804e484c00e80270bae087c263801e805b1dd4252829d08520b5494583550fa20c3419089fe804f0074013825d0061009e021803700d6007425285d728664894013802c80d701ac002801d090a19bc0438ef280d70074242866f010e004201bc037003a045c06c92288087001455b8043000a1214337801d010e2ca2021cb07018a2c8a01bc01d0bae00ba00ec01d287200a200ec005003a00dc061806715e100de13d8005003a00dc0218da71eb2382a021c0050085019e00280a68087010c0538061800a2c8a02cc0051bc9010e00280431b3100de00e8051006e007494c821f00b2010c23e818d06fe0e8421192a9256e2e84a0d827d076d016600294491b31010e0028042806f4f0400e803700a3014402bc005014e2adc4f08b0680a300146c689e118e100de00e803710ea00140be804386d22bea01bc0051b3221d40be402da1ba1214337821f0ac1007613d8037003a00b400284850cde3194aba8d59102e04ea00ec01d006f010c016401d803a0da40168037003901361b58aca806f0b64002836115bd00b60168037008300146c1402d805a00de1c58029903200a2016c01d000a0da4594401d8682007400289d107da37b2014ce5d27fe1b6c337821f286a51bc99987c103a64564012c5751019007e9e08028803b00747b082d921ba51e4a9080fb017202ec0218005003e379200ec01d004a00a640d84ce804b00740d4401f800a121433785d7043e321c00f8655094203ca00ec38b003a4f0400280291bc900769e0801d000a0e2c0128029190d0096012801e805319bc10f8819286a26b49ff946f236614c2012c73708be206481695750d6d007e00280c51b6d00760428011800a37b2006c82500173d640484009843e18d2003c481043e04943bb8307093a44bc86d82ab033a03fc198400580120014045800d0ab6001c33b8607102e411409b80cc8013001c00f80091f7e01e2004c009001a001c87d80e100d900260049225000d002600f801d000e205c00493cf01260452004c55b0ce2001c00f82d9102e002c3a7958709060a8491286070cae007433f80411202240c851887100120424a8b4009803e43ec57b95fb18d1001e00480050116001c252919b00220c1c8818785220a07ac0128785094a48da012c42f0111004623d8423044a03941bf92a903860a02004c007016a001c00f80110052) (ReplayFast.packedGroup 6 0x260178035008201a4008800900fa122402680e12b6222f4455804301fe48c44ca4043802201340708069001201f424495b1117a22ac1bd89a9008500d600883690069010e021810e80d3050402a404d8006001c0268069085a10c4048807f00320db4066407f801201f40268069085a01541bd83f70102529403f40698006001c02683f7001201f4008848900ce015401184670956049c040404d9ce200d409880670046004400280550102086c004807d09124164026866b001201f431888bf08ce0dec2448eab06de033409981a2801300bc001814100d2008c04080550012043c1eb807e801300bc001814100d2008c040805500120014743807f06f25292034c003016603fc0178011091a050402a800901c2298420783151d5203d4040943328f20f0c33780690ca903d620780f4816700bc09680410282015485680e1002202cc460883b10da22fc451840f093e002403f86190a424ed40bc83790f86474c0f9412da15a00240a5812d272e001a0a5c1cd06a2389a096c0e104f604b20a0c067027300ac003412d83ba043c040800900ce01540ba812d026a04e40a081a723b203fa0a0c0091fa504e60338522826b105402a412d80ce01540ee810f001204b407f91bf034e10547e9412d8102019c02a810f23b210540cf806700aa11bc128807e80130024008802f805e00d60018006801312a40018007025a03840338055006a03fc53083150e7a1e140044035806a4762096c003000e10a41b88090824f22fc438936b00fd00d600184a907ee067c01a80e1038e108c0df831500aa03fc23386750e2d00d61ea819f0006001c1fb806700aa119c01a81cd0e7a03fc246949b117a428c1228785024d00d600384a900ce0154233819f062a298430680ff04f602040ba829910d621b443888c1045202cc0638041006a0332093c105008103461b78313026200ca04fc09f0246034404e409f8196031c04f41118626044455d80c7183104662d180028223017c55d40c381860da4072405f8192032c0184043a75242c40888043025a002402f4111805e010e87d8111000603b4abc808b082a09eca388435008504469d48067296e001a07ac9df00fd03aea24802281cf03b49b5806081c7039405381150a36016205ac135024a04a41b2808c80bf017ca5b812480bf09ec05380672af251c408a843501ca016407a83fd00bd02167f38f7703be3f32037d3270d61014e029806f03be07b47eb406f9e9e078c7a1405b809a37840278084809b00ac042800706de0da469a838d1aed001e0038ab9024e20643948aa3094e098402a80e3024e001c55c804d09322c4a026c007157203dca388b0909120134546806f04f62a8a026c0072af22ae2003c127000e02d4003805b151a01340938b250a36209c5844007800e03dc02d8a8d009a0e2c0938023154620648a78118800f016c546804d000e2a8c071c3d7164902d69c98aa280d316fc0cc405b80d22c4c246805b154601beaf38b2480b7121402680691626103c2468467024e2c940bc861906960be405a8af316124a0c1bd8641019d01360938055009a2a34a1680e30cce206423f834b100a1ef417c8b251612278407b81a9024e206402d8530809b038c02a812703ba01345518669272611f4589841b016a2064130834b27fe1ef417c845715e62c94584861913c201bc07b887d10da07cc0fa836102da01cc570823d065614c41da93a10dee10e205ac127034a0be4584404d824e02d402681a5161220648a7404d824e01340278b12809b013459240b581ee02d458489e1164902d605a805481c7049c02a86672bd9036633395ea816b0f6c093406f9da603dc09386691032397402d814b00de17c44064069809e049a026c46b120d00c60188819016900c60188a93284602d2018c04d00620da45ec404da2062f4a018c04f016900b610c809a8053095406c401582ea4f5c00a401f8cca4ff200ec01d0d3610da00ec4770cde2094402873f10061b6c00e821f000e4374026855c803b2094337800321fe49bc9e38495041210da00ac37b02ea518a002c0e3000a03ac07a40058272005400e800508320504016814f004d001600e8139002a007c002802d06d2054200ec01d00ce049a00ec01502720fdc00f800506d205440738028802b04e48568139029a005405380e5006204941fb8103022200743e9806900b20a74000936b010e1f844378493020a4f2c851863d049504460a68015014e0394088815387ae016209cc139029a04e42028067025d03ae045841100ce03aa0a8c4110185053e3a78308829b019c09240e38836105407280670006106c092406d835a203202fc1dd044e50fa02ac05f00562bf40368d9b22060152036c06d1042038a036c0e300da508c57e4005800a0f1a0a4c0050b6905160028262828300148ba413d800a093209dc005080104e600288a4826f00148b14135800a32fa099c00521ed04be0028b06825300145784127800a2ca2092c0051621048e0028b1e824300146ac411f800a363208bc0051b7504560028db68227001464b4111800a37a2087c0051c19042e0028bbc8213001463d4107800a31c2081c005190d03fe0028c9e81f7001455b40f5800a2e3a079c0051bbd03c60028dd681df001468740ed800a2bea075c00516f503960028d9881c700146d640e1800a))) (q (ReplayFast.packedGroup 6 0x260068008800f01340034015806a005483f404f809e3dd203dc07b023a1c6203ec429000501ee390806b0ead01e6253802c80ef1684006d3ed00190136026805a80d701ac38a800880e34ca4317406b8da61b5440c928680bf01ac02f8f4b00863d4202fc033204e011402f400b8f72002a035c05f1e9901a68458033210d0096012907d210e01147ba4025804a41e40208f6a804b009400a8f7080cf40e40228f56807f40b482580432071008e9a192c102b10016002868b007e008a030c01903e9013e7bb804f1ed5017e81880532045008e8138023207501662d192532765015e02c8c8300ae313cacf811280af015c55a83630151016602b8ab502260da464c944118c1015e64c8083022500fe01f8043009e40ba01fd0250062408a011c02520610016822902d009e412a001c0030416399a001c00d0846109c00180a1007e0014011837101c9008e0068423084e000c050802300ae029c26d81530629015e00180a1000a0034211842706e200fe01180bd012e136c18a83d70135000e00684270006001402b80b906de02ec05a8483093a00fa02bc00d0846109c00180230416081402b80e5014e01e4074805880af000c1b88004802b13d400a405389ee0052027c4f3002901362c480148093188400a404589e20052021c4ef0029010627d8014806f182c00a403589fe0052019c4fd002900c627c8014805f04c4024400b81b2002a016c2610015009e3349135007a24da012c4ed0029007618e86cb06860dd444c8897123a23141be401b8b8e305a00cc07b0029005e10780248017000c00540118dba45e2005c067000b001400580d300110016002801105b20022008c011024a005c00c80fb01da0014011808b14c20c54233840f293622f4455800900220014011808b01da24ac1fa87c3132a04ba00cc255002f00440134015803a005407888191ba6005c00c8d90802f007400a80f104c21284253801718fe27846ea85131bb1006600e80150036006428d83d7002e453c6ea4015809e3d8400a40218a5616543c292290b0604ac721401b805a00740108dd90036007441a83e6803700b400e8dd900360082016d3930043002400e8f6101e1005640d8014803b0074017802d004216b46b74021803a00b42d680310f190076010802d005e00cc1b78369003900ce010802f01f1008601884a9005a008400c8049000e266c55883b3017e2c5c18a89e1002d00860178031006600b400384a927920082019c033002e00bc0168369084a35ba019c369080a12240178318806300c4a1a802c8063168c016402f895e00b60018077005a0da4038402da44a0022014c02d212200a484a402d805a1f5c3f1908e805b424c3ec908a80531f74846402580a60512010cb0b15ae0d84574401da79233da00cc0a31032028c00c804f181900660518019080a104400b83db17f10066051801d176a408400c914f03b2128417c8c1d0f8609842328bf92936230441d938d1835006605194351cce0d7400e8bb50cce005c00c8b31034a3f8431791ff004a17a200ec0a31032028c333896f0146199c34a94b70062007407e81111f1900762ca80a28033189460d89e11839005e08b8819002e508c08b4017822e005c0278dae802f2c046de811728820da46a84015827a000c03b4011868200160208011002a03ec04e8125000a005c07b846b091a408425590a507d222fc045812f10e2108c07340178022453c005401584aa027409490fb024a001c245801501be11ac00290c705c6039a00ac31321f60954013400d802a05140058009005200bc00e800d001604c40048029005e019c00e80190e9e120c09d80b50bba09c418380c1002e52140229353232a09bc0a184870cae038c8358371012d00760988033005a019c00e8021006a036c07783fb01de007401880db06f60864062403586da00b603380bb0126032c068801d1ce2025c0a480bd07ee00b200ec825003a02c2017c00b02620024a9980eb0012002c09888170542152a014c0091ec2002c9128067006e205c9f5844f23720904086402182620132005c0150012000c0458021104a002c001808b2392000c06f9533024604bc0768341013a465c046810100c1008600180150116002440b800301d60024010800300c2561c3dc809d024a04bc0148035273e03b2014c48317b60b8cabc810c8043000c030800900421ee400180df013a00140978125091239449cf8123269603b2010c00301be049404e812f004203f404f854301da00a41b5808c8053000c002842f1f210056004802f000600549d480fa802b0104017800900ae00a402f8369008600540848fbf0241010e03381071f7e030a00ac4890e9e120c0348265002a010c085406989121d3c138833301120304169405f8e9e120c03381150206029c07283fd06f6017c043848f002a099419883030c7603743dc88172b0d00561bd83fd08de227c50b801480bf035413880f304ca064a014c009006e00a47df810280530dbc014405785b2489401b403380d600ca026c05f013e035a021cfbf011101067b08008805f00247b08003002200bc00481a503ba489402180410249010e11f8067031607542fb91b88083077409b8491047e04a401a80ed086a0dec2338eab019d00d6289806100ae0c52017c011022a07740978067023e103c1f24011902e) (q (ReplayFast.packedGroup 6 0x5400981dd047e4d3405180cf28fa136c01b80490002012c2f780551f65005600980630c1a069c9a680cf006e1f0c2499289007d004e06d801a801b00c40458033043e00640068f571e9e024c0138038801b00340538000802301840178022800f00640fb4003802a089c01880130006017c04180128007020c295808708b6027c00380110042139c993801f1c363ac400180508023021c015801d002202e2009c04d044e01140518013008e3e32026c0a72206019a01cc019009a3d3200ac0a7018200543a2875501ae029c04485770ae601b200fc083013e008402985630072007a017c19f005d00e670d8019028900160698004805f00e4017406f81a645c2035c0d3018e00ba026c0d3009a00ba034c0d30269006e069801b005d00ae015811a80330064017406781a60a3c017406581a61b14017405d80560c5202dc0d3282d016620e802e80ab00ac64d4053a0be00ba028cacf005d013e1b7802e809704140174047819200ba022c02b01f9010e0698de68083034c69d403f81a630ba01ec0d3191100ee0698054806f034c5fa403581a62efa009c0d300b50036017802b001a004c54440338bf60314024403181420302017c0d3027100a625380dc804f020402f4025813e0302011c06100010086069806e803b027c8bf401781a6336a00ac0892b29003687d802e801700ac87d80ea800b58042e7800b00a9000e02380b68003000400e8003000a00547f081dd015e003400b82e903ba02bc15c857700ca572c825900f1ff641543758f8c801b07740018005002a003401e85da801b00347f0401d800a00547f0801d0002077405782f50019000600a80010289007600a8023028a00540028023015e0bd4035800300ee02c4810807b22e1000e00a8001028a001400a80031fc2027401f8065237a4834006d02103c23f12002c0151fc204c408c8005003a16040a3800d0f461e8437d82f30da64be415c82ed20aa403c7c68ffb00ba0c6c04a400d8232000c006401d802a0464001802500760074006c00d007d007608c803f00b2008408c806500860ae409882f3009e1e1c8169039201e41447d5801d1ff5009608c81548007005400180cb2581005e01b82ef015d000e00a83930006005600a8007002e009400b8077004e00348254027802a005c04680070bf6009c7198070804f014c06c4025809605140288fe0802f005400b8f57000e1c2c029803320f23c9401380070049009e040862e802f005c7bb80df2272019c7b54017a072005c01380452059009e06f9138802f011400a800701d2005c012c145105e01ca00bc015000e18bc7988080802b00540128017004e00a484480411eed00a601a80311ee1009e012801700d23dd200bc097010e44e200ac0e5004e005c00a402781ca005404280288027004c01d802680c302cc066405f800e18ba021c0ad004202aa01cc04900c100de0ff8000804707e40004021800e008c002400f817a001e054800701a60032003c007016a15dc0498036800f001c0548021016a017c1d6800f1d6200cc70d40078152034c01080b5206200ac0038eb7001e017a010c201004100dead78093011a15cc2bb880d00ea147a000c00100420224062400181ce250c8e7803901a600ac0108083000e01948e28001245200dc8178fd7200615e41e58fad1ab500de073802b21f600dc18a403980fa0fc2010c0b50a0e02a405a802b23b2000c06983f300ca471401c809913ee00840038042804302a404880930186456c07080212349010e001820b015202d405f403980ca02a405a802b0006082c06980ab007602e400380be8047022401c4003a20600ac073804323b2023c011809d0006084405080652701008e04380d30152023401180ba811f026c03f8577249a2032021c0e7014a010c2bb91cf1019010e04780a51282010a05dc06f200a0fcc38080ba817f024c809925f239e1b0c818406f801a017a031c02b0ab9003e04380630abe4f7405f8013001e01ba074cf6b006641fa021d0392096010c019902d0a0e3d5a025ce370095037e043807e817f153c49640bba4a601fa025c08d105e012c2ac854d2662195435580bb02ca02d42e040bb8096059449b951c803f027c00f852b010e4c9c0314085813e0f6200bc09f244620bc00b40818bca0382031c08101c2011c26b86ab0d4e111c2e040238a3a4b02002c0050232037c0114005800a02fc006c6fb0019013e0319276803b14ec00e4015809e0054845805320f901ce03986f500660212002c0050175039e05a80bc81cb1bec03b800c818f349c0638c1680130d7c004401f803e0022071d0f500110016002800880b30164004402180420022013c02700110386913800881bf4664004402f805e002206ec1cb001100e601c800881b712bc00440d987ba002206bc35d001103561a5800881a74fdc00440d1935a0022067d5f70011033609f8008819716bc00440c58d220022061ce4900110306a1a8008817f4f1c00440bd9cce002205dc3bf001102e688b8008816b189400440b38c460022054c6290011029e40c80088147208400440a18b36002204fc5950011027634b800881371a4c00440978d1e0022049c68d001102463448008811b1a1c004408b8cd20022044c6670011021e3328008810750a40044081957a002203fc69500110036390806b0e31) (ReplayFast.packedGroup 3 0xf028a43ec000800308fe01e406a8065000200f2001c0010006002401a821f004a022405380d127fe51bc999805b0a62074c8ac880d0aea01fa001c00100060014014803c800b000c20d800700760014000802900ad001e00395e7090e00b2003c0010019000e0018007007611fc005400d80f2015a005c0d500cd001e20d804f0082001628695e68007029c000804302ee1864113806b045621cc4368059002e239c330803d000a16ec02e800307ee01bc0348a231d2a389c071829d0e59000e1138003002202cc0228f92800701240034001800600040a290fb0016004a000c003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37718 : (runProg 6 (evenMask 217) (s37718,get4 s37718 0) p37718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h64 h80 h99 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 (R Z3206 u125 125) 126),(R (R Z7415 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z600,(R Z4355 u56 56),Z600,Z600⟩,⟨Z1418,(R Z5123 u56 56),Z1418,Z1418⟩,⟨(R u60 Z2245 60),Z5802,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z164,Z3488,Z7797,Z164⟩,⟨Z926,Z4739,Z926,Z926⟩,⟨(R u93 Z1534 93),Z5259,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6206,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z299,Z3758,Z299,Z299⟩,⟨(R Z1041 u88 88),Z4839,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u99 Z1845 99),(R Z5427 u56 56),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6539,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z480,(R Z4095 u106 106),Z480,Z480⟩,⟨(R u93 Z1286 93),Z4993,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z5573 u56 56),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u127 Z2831 127),(R (R Z6938 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3300 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4423,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1441,(R Z5153 u56 56),Z1441,Z1441⟩,⟨(R u60 Z2262 60),Z5978,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z185,Z3563,Z185,Z185⟩,⟨Z969,Z4763,Z969,Z969⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5313,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2498 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z340,Z3816,Z340,Z340⟩,⟨Z1114,(R Z4872 u56 56),Z1114,Z1114⟩,⟨Z1861,(R Z5457 u106 106),Z1861,Z1861⟩,⟨(R Z2679 u124 124),Z6618,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z513,(R Z4163 u106 106),Z513,Z513⟩,⟨Z1336,(R Z5037 u106 106),Z1336,Z1336⟩,⟨(R u103 Z2064 103),Z5619,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2890 u88 88),(R (R Z7074 u16 16) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R (R Z7471 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z741,(R Z4498 u56 56),Z741,Z741⟩,⟨(R u29 Z1471 29),(R Z5204 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2304 45),Z6050,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z247,Z3616,Z247,Z247⟩,⟨Z993,Z4787,Z993,Z993⟩,⟨Z1712,(R Z5336 u56 56),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z366,Z3875,Z366,Z366⟩,⟨(R u24 Z1152 24),Z4926,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1943,(R Z5499 u56 56),Z1943,Z1943⟩,⟨Z2764,(R (R Z6749 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z545,Z4214,Z545,Z545⟩,⟨Z1360,Z5073,Z1360,Z1360⟩,⟨(R (R Z2133 u97 97) u106 106),Z5674,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7199 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3424,(R Z7500 u64 64),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4606 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5228 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6126,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z283,Z3691,Z283,Z283⟩,⟨Z1009,(R Z4809 u56 56),Z1009,Z1009⟩,⟨(R u99 Z1799 99),(R Z5378 u56 56),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2556 113),Z6410,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4031,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1203 24),Z4961,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1968,(R Z5535 u106 106),Z1968,Z1968⟩,⟨(R (R Z2810 u39 39) u56 56),Z6812,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z568,Z4294,Z568,Z568⟩,⟨Z1400,Z5096,Z1400,Z1400⟩,⟨(R Z2213 u35 35),(R Z5721 u56 56),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u60 Z3062 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3242 127),(R (R Z7419 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z607,Z4378,Z607,Z607⟩,⟨(R u60 Z1422 60),Z5133,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2249,(R (R Z5839 u56 56) u106 106),Z2249,Z2249⟩⟩,⟨⟨Z172,Z3495,(R Z7807 u64 64),Z172⟩,⟨Z931,Z4745,Z931,Z931⟩,⟨(R u29 Z1554 29),(R Z5264 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,(R Z6230 u64 64),Z2473,Z2473⟩⟩,⟨⟨Z317,Z3762,Z317,Z317⟩,⟨(R u93 Z1076 93),(R Z4845 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1849 99),Z5434,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6546,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z491,(R Z4107 u56 56),Z491,Z491⟩,⟨Z1304,Z5003,Z1304,Z1304⟩,⟨Z2043,Z5589,Z2043,Z2043⟩,⟨Z2868,(R (R Z6943 u16 16) u80 80),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,(R (R Z7448 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),Z4447,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1447,(R Z5161 u56 56),Z1447,Z1447⟩,⟨Z2286,Z6002,Z2286,Z2286⟩⟩,⟨⟨Z189,Z3570,Z189,Z189⟩,⟨Z979,Z4770,Z979,Z979⟩,⟨Z1606,Z5317,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3823,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1139,(R Z4894 u56 56),Z1139,Z1139⟩,⟨Z1870,Z5464,Z1870,Z1870⟩,⟨(R u113 Z2708 113),Z6638,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z521,(R Z4174 u56 56),Z521,Z521⟩,⟨Z1343,(R Z5047 u56 56),Z1343,Z1343⟩,⟨Z2068,(R (R Z5634 u56 56) u106 106),Z2068,Z2068⟩,⟨(R u49 Z2895 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R (R Z7477 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z747 u16 16),Z4518,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1476 29),Z5211,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),Z6074,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z262,Z3632,Z262,Z262⟩,⟨Z997,Z4793,Z997,Z997⟩,⟨Z1735,Z5347,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z383,Z3986,Z383,Z383⟩,⟨Z1167,Z4931,Z1167,Z1167⟩,⟨Z1949,(R Z5514 u106 106),Z1949,Z1949⟩,⟨(R u126 Z2771 126),(R (R Z6782 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z554,(R Z4227 u106 106),Z554,Z554⟩,⟨Z1370,Z5077,Z1370,Z1370⟩,⟨Z2156,(R (R Z5689 u56 56) u106 106),Z2156,Z2156⟩,⟨(R u127 Z3037 127),(R Z7271 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z7591,(R u65 Z126 65)⟩,⟨Z900,(R (R Z4659 u56 56) u106 106),Z900,Z900⟩,⟨(R u29 Z1502 29),Z5236,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6146,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z287,Z3713,Z287,Z287⟩,⟨Z1023,Z4816,Z1023,Z1023⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5398 u106 106),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2575,Z6430,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1209 24),Z4968,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1972,Z5542,Z1972,Z1972⟩,⟨(R u103 Z2816 103),Z6842,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z575,Z4318,Z575,Z575⟩,⟨Z1406,Z5103,Z1406,Z1406⟩,⟨Z2219,Z5738,Z2219,Z2219⟩,⟨(R u60 Z3072 60),(R (R Z7398 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7434 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z614 u80 80),Z4386,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1426 60),(R Z5141 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2254 60),(R (R Z5895 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z176,Z3501,(R Z7841 u64 64),Z176⟩,⟨Z936,Z4752,Z936,Z936⟩,⟨(R u29 Z1565 29),Z5279,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6242,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z329,Z3793,Z329,Z329⟩,⟨Z1091,Z4854,Z1091,Z1091⟩,⟨(R u99 Z1853 99),(R Z5439 u56 56),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2660,Z6562,Z2660,Z2660⟩⟩,⟨⟨Z502,Z4134,Z502,Z502⟩,⟨Z1321,(R Z5008 u56 56),Z1321,Z1321⟩,⟨(R (R Z2055 u39 39) u56 56),Z5598,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2874,(R Z6991 u64 64),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,(R (R Z7462 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z696,(R Z4455 u56 56),Z696,Z696⟩,⟨Z1456,Z5178,Z1456,Z1456⟩,⟨(R Z2293 u124 124),Z6022,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z193,Z3579,Z193,Z193⟩,⟨Z984,Z4774,Z984,Z984⟩,⟨(R Z1654 u88 88),(R Z5323 u56 56),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3856,Z353,Z353⟩,⟨(R Z1143 u88 88),Z4911,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5475,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2731 u125 125),(R Z6670 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z530,Z4195,Z530,Z530⟩,⟨Z1349,Z5060,Z1349,Z1349⟩,⟨Z2072,Z5654,Z2072,Z2072⟩,⟨(R u113 Z2933 113),Z7154,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R (R (R Z7482 u16 16) u64 64) u80 80),Z88⟩,⟨(R (R Z772 u80 80) u111 111),Z4534,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1485 93),Z5216,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6090,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z267,Z3641,Z267,Z267⟩,⟨(R u24 Z1001 24),Z4800,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5359 u56 56),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2532 49),Z6374,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3994,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1193,Z4947,Z1193,Z1193⟩,⟨Z1957,Z5522,Z1957,Z1957⟩,⟨Z2776,(R (R Z6787 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z559,(R Z4238 u56 56),Z559,Z559⟩,⟨Z1383,(R Z5084 u56 56),Z1383,Z1383⟩,⟨Z2160,Z5708,Z2160,Z2160⟩,⟨(R u127 Z3043 127),(R (R Z7294 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3452,Z7706,(R u99 (R u65 Z130 65) 99)⟩,⟨Z906,(R Z4694 u56 56),Z906,Z906⟩,⟨(R u29 Z1508 29),Z5242,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),(R Z6166 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z291,Z3719,Z291,Z291⟩,⟨Z1030,Z4821,Z1030,Z1030⟩,⟨Z1831,Z5418,Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R Z6446 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z465,Z4066,Z465,Z465⟩,⟨(R u24 Z1218 24),Z4974,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1976,(R Z5552 u106 106),Z1976,Z1976⟩,⟨Z2820,(R Z6862 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z585,Z4326,Z585,Z585⟩,⟨Z1410,Z5109,Z1410,Z1410⟩,⟨(R u99 Z2229 99),(R Z5757 u56 56),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7404 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u126 Z3293 126) 127),(R (R Z7439 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z618,Z4403,Z618,Z618⟩,⟨(R u60 Z1431 60),Z5148,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2258 60),Z5966,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z181,Z3546,Z181,Z181⟩,⟨Z959,Z4757,Z959,Z959⟩,⟨(R u93 Z1582 93),(R (R Z5294 u56 56) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6278,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3800,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1106 24),Z4863,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1857,Z5449,Z1857,Z1857⟩,⟨(R Z2675 u124 124),Z6602,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z509 u106 106),Z4143,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1329,(R Z5017 u56 56),Z1329,Z1329⟩,⟨(R u103 Z2060 103),Z5603,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2883,(R (R Z7068 u16 16) u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R Z720 u80 80),(R Z4487 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1464 u124 124),Z5194,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2299 45),Z6038,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3595,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z989,(R Z4780 u56 56),Z989,Z989⟩,⟨(R (R Z1658 u80 80) u88 88),Z5330,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3863,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1147 u88 88),Z4922,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1931,(R Z5489 u106 106),Z1931,Z1931⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z6698 u64 64),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z541,Z4207,Z541,Z541⟩,⟨Z1356,(R Z5066 u106 106),Z1356,Z1356⟩,⟨Z2083,(R Z5659 u56 56),Z2083,Z2083⟩,⟨Z2946,(R (R Z7191 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4555,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),Z5223,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6106,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z276,Z3675,Z276,Z276⟩,⟨Z1005,Z4804,Z1005,Z1005⟩,⟨(R (R Z1763 u97 97) u106 106),Z5368,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2552 113),Z6390,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4013,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1198 u88 88),Z4955,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1963,Z5527,Z1963,Z1963⟩,⟨(R u126 Z2780 126),Z6793,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z563,Z4270,Z563,Z563⟩,⟨Z1391,Z5091,Z1391,Z1391⟩,⟨Z2199,(R Z5713 u56 56),Z2199,Z2199⟩,⟨(R u60 Z3055 60),(R (R Z7302 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨Z158,Z3460,(R Z7747 u64 64),Z158⟩,⟨Z921,Z4735,Z921,Z921⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5251 u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2446,Z6182,Z2446,Z2446⟩⟩,⟨⟨Z295,Z3737,Z295,Z295⟩,⟨(R Z1037 u88 88),(R Z4831 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1835,Z5422,Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z6518,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z475,Z4078,Z475,Z475⟩,⟨Z1254,Z4981,Z1254,Z1254⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z5566 u106 106),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z6886 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z593,(R Z4343 u106 106),Z593,Z593⟩,⟨Z1414,Z5117,Z1414,Z1414⟩,⟨(R Z2238 u111 111),(R Z5779 u56 56),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u126 Z3198 126),(R (R Z7409 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 (R Z3207 u125 125) 126),(R (R Z7416 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z601,Z4369,Z601,Z601⟩,⟨Z1419,Z5127,Z1419,Z1419⟩,⟨Z2246,(R Z5803 u56 56),Z2246,Z2246⟩⟩,⟨⟨Z165,Z3489,Z7798,Z165⟩,⟨Z927,Z4740,Z927,Z927⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5261 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6210,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1042,Z4840,Z1042,Z1042⟩,⟨(R u99 Z1846 99),Z5431,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2614 113),Z6541,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z483,Z4099,Z483,Z483⟩,⟨(R u93 Z1287 93),Z4997,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5577 u56 56),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u103 Z2832 103),(R (R Z6939 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u126 Z3304 126),(R (R Z7445 u16 16) u80 80),(R (R u65 Z34 65) u97 97)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4426,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1442,(R Z5158 u106 106),Z1442,Z1442⟩,⟨Z2273,Z5986,Z2273,Z2273⟩⟩,⟨⟨Z186,Z3564,Z186,Z186⟩,⟨Z970,(R Z4764 u56 56),Z970,Z970⟩,⟨(R u93 Z1593 93),Z5314,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2502 49),(R (R Z6295 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3817,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1127,(R Z4884 u106 106),Z1127,Z1127⟩,⟨Z1862,Z5458,Z1862,Z1862⟩,⟨(R Z2680 u124 124),Z6622,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z516,Z4166,Z516,Z516⟩,⟨Z1337,(R (R Z5038 u56 56) u106 106),Z1337,Z1337⟩,⟨(R u103 Z2065 103),(R Z5621 u56 56),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2891 u88 88),(R (R Z7075 u16 16) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R (R Z7472 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z742,Z4514,Z742,Z742⟩,⟨(R u29 Z1472 29),Z5208,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2306 45),Z6058,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z255,Z3618,Z255,Z255⟩,⟨(R u24 Z994 24),Z4789,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1723,Z5341,Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3881,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1154 24),Z4927,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1946,Z5509,Z1946,Z1946⟩,⟨(R u126 Z2768 126),(R (R Z6764 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z546,Z4215,Z546,Z546⟩,⟨Z1363,Z5074,Z1363,Z1363⟩,⟨Z2138,Z5675,Z2138,Z2138⟩,⟨Z2999,(R (R Z7200 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3427,Z7516,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4607 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5229,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2338 45),Z6130,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z284,Z3707,Z284,Z284⟩,⟨Z1017,Z4813,Z1017,Z1017⟩,⟨(R u99 Z1800 99),(R Z5383 u106 106),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2557 113),Z6418,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4034 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1204 24),(R Z4962 u56 56),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1969,Z5536,Z1969,Z1969⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),Z6833,(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z569,(R Z4298 u56 56),Z569,Z569⟩,⟨Z1401,Z5097,Z1401,Z1401⟩,⟨(R Z2214 u35 35),(R Z5732 u106 106),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u60 Z3066 60),(R Z7376 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3246 127),(R (R Z7420 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z611,Z4379,Z611,Z611⟩,⟨(R u60 Z1423 60),(R Z5134 u56 56),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2250 60),(R (R Z5843 u56 56) u106 106),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z173,Z3496,(R Z7822 u64 64),Z173⟩,⟨Z932,Z4746,Z932,Z932⟩,⟨(R u29 Z1555 29),(R Z5270 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,(R (R Z6234 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z321,Z3763,Z321,Z321⟩,⟨(R u93 Z1077 93),Z4849,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1850 99),(R Z5436 u106 106),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2628,Z6550,Z2628,Z2628⟩⟩,⟨⟨Z496,Z4123,Z496,Z496⟩,⟨Z1307,(R Z5005 u106 106),Z1307,Z1307⟩,⟨Z2045,(R Z5591 u106 106),Z2045,Z2045⟩,⟨Z2869,(R (R Z6944 u16 16) u80 80),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R (R Z7451 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z693 u16 16),Z4451,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1450,(R Z5172 u106 106),Z1450,Z1450⟩,⟨(R (R Z2289 u106 106) u124 124),Z6006,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z190,Z3572,Z190,Z190⟩,⟨Z980,Z4771,Z980,Z980⟩,⟨(R (R Z1629 u16 16) u64 64),Z5318,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6307 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3825,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1140,Z4904,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5466 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2713 113),(R Z6650 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,(R Z4175 u56 56),Z522,Z522⟩,⟨Z1345,Z5057,Z1345,Z1345⟩,⟨Z2069,(R Z5639 u56 56),Z2069,Z2069⟩,⟨(R u113 Z2921 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨(R Z748 u16 16),(R Z4526 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1478 29),Z5212,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z263,Z3633,Z263,Z263⟩,⟨Z998,Z4794,Z998,Z998⟩,⟨Z1736,(R Z5348 u56 56),Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6350,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z386,Z3989,Z386,Z386⟩,⟨Z1186,Z4932,Z1186,Z1186⟩,⟨Z1950,Z5516,Z1950,Z1950⟩,⟨Z2773,(R (R Z6783 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z555,Z4230,Z555,Z555⟩,⟨Z1380,Z5078,Z1380,Z1380⟩,⟨Z2157,Z5693,Z2157,Z2157⟩,⟨(R u127 Z3038 127),(R Z7277 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3433,Z7614,(R u99 (R u65 Z127 65) 99)⟩,⟨Z901,Z4675,Z901,Z901⟩,⟨(R u29 Z1503 29),Z5237,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6154,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z288,Z3715,Z288,Z288⟩,⟨Z1024,Z4817,Z1024,Z1024⟩,⟨Z1818,(R (R Z5399 u56 56) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6434,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,⟨(R u24 Z1212 24),Z4970,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1973,(R Z5544 u106 106),Z1973,Z1973⟩,⟨Z2817,(R Z6847 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z579,Z4319,Z579,Z579⟩,⟨Z1407,Z5104,Z1407,Z1407⟩,⟨(R u99 Z2223 99),(R Z5739 u56 56),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7400 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7436 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z615,(R Z4394 u106 106),Z615,Z615⟩,⟨(R u60 Z1428 60),Z5142,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2255,Z5954,Z2255,Z2255⟩⟩,⟨⟨Z178,Z3505,(R Z7842 u64 64),Z178⟩,⟨Z941,Z4753,Z941,Z941⟩,⟨(R u29 Z1567 29),(R Z5281 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6254,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z330 103),Z3794,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1095,(R Z4855 u56 56),Z1095,Z1095⟩,⟨(R u99 Z1854 99),Z5443,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2661,(R Z6565 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z506,Z4135,Z506,Z506⟩,⟨Z1322,Z5012,Z1322,Z1322⟩,⟨(R u103 Z2057 103),Z5599,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2877,(R Z7021 u64 64),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R (R Z7463 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z714,Z4470,Z714,Z714⟩,⟨(R Z1461 u124 124),(R Z5179 u56 56),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6026 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z194,Z3589,Z194,Z194⟩,⟨Z985,Z4775,Z985,Z985⟩,⟨(R Z1655 u80 80),Z5327,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z354,Z3857,Z354,Z354⟩,⟨(R Z1144 u88 88),Z4912,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5476,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,Z6674,Z2734,Z2734⟩⟩,⟨⟨Z531,Z4198,Z531,Z531⟩,⟨Z1353,Z5062,Z1353,Z1353⟩,⟨Z2075,(R Z5656 u106 106),Z2075,Z2075⟩,⟨(R u113 Z2934 113),(R Z7157 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R (R Z7484 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4535,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1486 93),Z5217,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6094,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z268,Z3671,Z268,Z268⟩,⟨(R u24 Z1002 24),Z4801,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1760 u97 97) u106 106),Z5363,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2549 113),Z6378,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4001,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1195 u88 88),(R Z4948 u56 56),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1960,Z5523,Z1960,Z1960⟩,⟨(R u126 Z2777 126),(R (R Z6788 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z560,(R Z4239 u56 56),Z560,Z560⟩,⟨Z1388,Z5088,Z1388,Z1388⟩,⟨Z2161,(R Z5710 u106 106),Z2161,Z2161⟩,⟨(R u127 Z3044 127),(R (R Z7296 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨Z141,Z3454,Z7718,Z141⟩,⟨Z907,(R Z4695 u56 56),Z907,Z907⟩,⟨(R u93 Z1527 93),(R Z5243 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6170,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z292,Z3724,Z292,Z292⟩,⟨Z1031,(R Z4822 u56 56),Z1031,Z1031⟩,⟨Z1832,Z5419,Z1832,Z1832⟩,⟨(R u49 Z2588 49),Z6494,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z466,Z4071,Z466,Z466⟩,⟨(R u24 Z1222 24),(R Z4975 u56 56),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5553,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u127 (R u103 Z2821 103) 127),Z6863,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R Z588 u16 16),Z4330,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1411,Z5110,Z1411,Z1411⟩,⟨(R u99 Z2230 99),(R Z5768 u106 106),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7405 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u126 Z3294 126) 127),(R (R Z7440 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4405 u56 56),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1432 60),(R Z5150 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2259 60),(R (R Z5970 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z182,Z3547,Z182,Z182⟩,⟨Z960,Z4758,Z960,Z960⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5298,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2491 49),Z6282,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z334,Z3810,Z334,Z334⟩,⟨(R u24 Z1107 24),(R Z4864 u56 56),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1858,(R Z5450 u56 56),Z1858,Z1858⟩,⟨(R Z2676 u124 124),Z6606,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4146,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1330,Z5024,Z1330,Z1330⟩,⟨(R u103 Z2061 103),(R Z5604 u56 56),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2887,(R (R Z7069 u16 16) u80 80),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,(R (R Z7468 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z721 u80 80),Z4491,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1465 u124 124),Z5196,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2300 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z990 24),Z4784,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5331,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6331 u16 16) u80 80),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z360,Z3864,Z360,Z360⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨Z1936,(R (R Z5490 u56 56) u106 106),Z1936,Z1936⟩,⟨(R Z2759 u62 62),(R Z6710 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z542,Z4209,Z542,Z542⟩,⟨Z1357,Z5067,Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z5667,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2962 60),(R (R Z7194 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3388,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4571,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1491 93),Z5224,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z277,Z3679,Z277,Z277⟩,⟨(R u24 Z1006 24),(R Z4806 u106 106),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5369 u56 56),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2553 113),Z6394,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,Z4015,Z406,Z406⟩,⟨(R Z1199 u88 88),Z4956,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1965,(R Z5528 u56 56),Z1965,Z1965⟩,⟨Z2783,Z6795,Z2783,Z2783⟩⟩,⟨⟨Z564,Z4274,Z564,Z564⟩,⟨Z1394,Z5092,Z1394,Z1394⟩,⟨(R Z2210 u35 35),(R Z5718 u106 106),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u60 Z3056 60),(R (R Z7303 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z159,Z3462,Z7748,Z159⟩,⟨Z922,Z4736,Z922,Z922⟩,⟨(R u93 Z1531 93),Z5253,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u64 64),Z6190,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z296,Z3739,Z296,Z296⟩,⟨(R Z1038 u88 88),Z4833,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1836,(R Z5424 u106 106),Z1836,Z1836⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6522,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z476,Z4079,Z476,Z476⟩,⟨(R u29 Z1255 29),Z4986,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2013 103),(R Z5567 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u127 Z2828 127),(R (R Z6902 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z594,Z4346,Z594,Z594⟩,⟨Z1415,Z5118,Z1415,Z1415⟩,⟨Z2242,(R Z5796 u106 106),Z2242,Z2242⟩,⟨(R u126 Z3201 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u126 (R Z3208 u125 125) 126),(R (R Z7417 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z605,Z4370,Z605,Z605⟩,⟨(R u60 Z1420 60),Z5129,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2247,(R Z5807 u56 56),Z2247,Z2247⟩⟩,⟨⟨Z166,Z3491,Z7799,Z166⟩,⟨Z928,Z4741,Z928,Z928⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5262,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6218,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z308,Z3760,Z308,Z308⟩,⟨(R u29 Z1044 29),(R Z4842 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1847 99),Z5432,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6542,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z486,Z4103,Z486,Z486⟩,⟨(R u93 Z1292 93),(R Z4998 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z5587,Z2030,Z2030⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z6941 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z3305 126),(R (R Z7446 u16 16) u80 80),Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4427,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1444,Z5159,Z1444,Z1444⟩,⟨Z2275,Z5990,Z2275,Z2275⟩⟩,⟨⟨Z187,Z3566,Z187,Z187⟩,⟨Z971,Z4768,Z971,Z971⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5315,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3818,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1128,(R (R Z4885 u56 56) u106 106),Z1128,Z1128⟩,⟨Z1863,Z5459,Z1863,Z1863⟩,⟨Z2681,(R Z6626 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,⟨Z1341,Z5042,Z1341,Z1341⟩,⟨(R u103 Z2066 103),(R Z5632 u106 106),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2892 u88 88),(R (R Z7078 u16 16) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R Z745 u16 16),Z4515,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),Z5209,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2307 45),Z6062,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z256,Z3619,Z256,Z256⟩,⟨(R u24 Z995 24),Z4790,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1730,Z5342,Z1730,Z1730⟩,⟨(R u49 Z2526 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3975,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1155 24),Z4928,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1947,Z5510,Z1947,Z1947⟩,⟨(R u126 Z2769 126),(R (R Z6779 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z547,Z4219,Z547,Z547⟩,⟨Z1368,Z5075,Z1368,Z1368⟩,⟨Z2150,(R Z5676 u56 56),Z2150,Z2150⟩,⟨(R u60 Z3009 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3428,(R Z7556 u64 64),(R u99 (R u65 Z118 65) 99)⟩,⟨Z883,(R Z4651 u106 106),Z883,Z883⟩,⟨Z1500,Z5230,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6138,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z285,Z3708,Z285,Z285⟩,⟨Z1018,Z4814,Z1018,Z1018⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5385,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2558 113),Z6422,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4035 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1206 24),Z4966,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1970,Z5537,Z1970,Z1970⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z6840,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z573,Z4314,Z573,Z573⟩,⟨Z1402,(R Z5098 u56 56),Z1402,Z1402⟩,⟨(R u99 Z2217 99),(R Z5733 u106 106),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 Z3067 60),(R Z7382 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7421 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z612 u80 80),Z4381,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1424,Z5138,Z1424,Z1424⟩,⟨(R u60 Z2252 60),(R Z5853 u56 56),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z174,Z3498,(R Z7831 u64 64),Z174⟩,⟨Z933,(R Z4747 u56 56),Z933,Z933⟩,⟨(R u29 Z1556 29),(R Z5273 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2478,(R (R Z6235 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R Z323 u39 39),Z3764,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1082 93),Z4850,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1851 99),Z5437,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u60 Z2648 60),Z6554,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,⟨Z1309,Z5006,Z1309,Z1309⟩,⟨Z2048,Z5593,Z2048,Z2048⟩,⟨Z2871,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R Z694 u16 16),(R Z4453 u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1451,(R Z5173 u106 106),Z1451,Z1451⟩,⟨(R (R Z2291 u106 106) u124 124),Z6014,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z191,Z3574,Z191,Z191⟩,⟨Z982,Z4772,Z982,Z982⟩,⟨Z1639,(R Z5320 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2510 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3830,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1141,Z4906,Z1141,Z1141⟩,⟨(R u109 Z1905 109),(R Z5469 u56 56),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R Z6651 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,Z4190,Z524,Z524⟩,⟨Z1347,Z5058,Z1347,Z1347⟩,⟨Z2070,(R Z5643 u56 56),Z2070,Z2070⟩,⟨(R u113 Z2927 113),Z7100,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R (R Z7479 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z750,(R Z4527 u106 106),Z750,Z750⟩,⟨(R u29 Z1483 29),Z5213,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z6082,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z264,Z3635,Z264,Z264⟩,⟨Z999,(R Z4795 u56 56),Z999,Z999⟩,⟨Z1737,Z5352,Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6358,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z392,Z3990,Z392,Z392⟩,⟨Z1187,(R Z4933 u56 56),Z1187,Z1187⟩,⟨Z1951,(R Z5517 u56 56),Z1951,Z1951⟩,⟨(R u126 Z2774 126),(R (R Z6785 u16 16) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z557,Z4231,Z557,Z557⟩,⟨Z1381,(R Z5081 u106 106),Z1381,Z1381⟩,⟨Z2158,(R Z5694 u56 56),Z2158,Z2158⟩,⟨Z3041,(R Z7282 u64 64),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,(R Z7622 u64 64),(R u65 Z128 65)⟩,⟨Z904,(R Z4679 u56 56),Z904,Z904⟩,⟨(R u29 Z1505 29),Z5238,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6158,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z289,Z3716,Z289,Z289⟩,⟨Z1025,(R Z4819 u106 106),Z1025,Z1025⟩,⟨Z1829,(R Z5404 u56 56),Z1829,Z1829⟩,⟨(R u49 Z2577 49),Z6438,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z459,Z4059,Z459,Z459⟩,⟨(R u24 Z1213 24),(R Z4972 u106 106),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1974,Z5546,Z1974,Z1974⟩,⟨(R u127 Z2818 127),Z6856,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z580,Z4321,Z580,Z580⟩,⟨Z1408,Z5106,Z1408,Z1408⟩,⟨(R u99 Z2224 99),(R Z5743 u56 56),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7437 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z616 u80 80),Z4398,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1429 60),Z5143,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2256 60),Z5958,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z179,Z3506,(R Z7852 u64 64),Z179⟩,⟨Z957,Z4754,Z957,Z957⟩,⟨(R u93 Z1580 93),(R Z5292 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6262,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z331,Z3795,Z331,Z331⟩,⟨(R u24 Z1096 24),Z4859,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1855,Z5445,Z1855,Z1855⟩,⟨Z2667,(R Z6566 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z507 u106 106),Z4138,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1327,(R Z5014 u106 106),Z1327,Z1327⟩,⟨(R u103 Z2058 103),(R Z5601 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2878,(R (R Z7053 u16 16) u80 80),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R (R Z7465 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z715,Z4471,Z715,Z715⟩,⟨(R Z1462 u124 124),(R Z5183 u56 56),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2297 45),Z6030,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z986,(R Z4777 u106 106),Z986,Z986⟩,⟨(R (R Z1656 u80 80) u88 88),Z5328,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R (R Z6323 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3860,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1145 u88 88),(R Z4914 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1924,(R Z5477 u56 56),Z1924,Z1924⟩,⟨(R (R Z2756 u56 56) u62 62),Z6690,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z536,Z4199,Z536,Z536⟩,⟨Z1354,Z5063,Z1354,Z1354⟩,⟨Z2076,Z5657,Z2076,Z2076⟩,⟨(R u113 Z2939 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3382,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4538 u56 56),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1487 93),(R Z5218 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6098 u64 64),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z270,Z3672,Z270,Z270⟩,⟨Z1003,Z4802,Z1003,Z1003⟩,⟨(R Z1761 u97 97),Z5364,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2550 113),Z6382,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4006,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1196 u88 88),Z4952,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1961,(R Z5525 u106 106),Z1961,Z1961⟩,⟨(R u126 Z2778 126),(R (R Z6791 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z561,Z4254,Z561,Z561⟩,⟨Z1389,Z5089,Z1389,Z1389⟩,⟨Z2162,Z5711,Z2162,Z2162⟩,⟨(R Z3049 u124 124),(R (R Z7299 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z148,Z3456,Z7741,Z148⟩,⟨Z908,Z4733,Z908,Z908⟩,⟨(R u93 Z1528 93),Z5247,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z293,Z3733,Z293,Z293⟩,⟨Z1035,Z4826,Z1035,Z1035⟩,⟨Z1833,Z5420,Z1833,Z1833⟩,⟨(R u49 Z2590 49),Z6502,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z471,Z4074,Z471,Z471⟩,⟨(R (R u24 Z1224 24) u56 56),Z4979,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u103 Z2006 103),Z5554,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u127 Z2822 127),(R Z6868 u64 64),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4331,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1412,(R Z5111 u56 56),Z1412,Z1412⟩,⟨Z2231,(R Z5769 u106 106),Z2231,Z2231⟩,⟨(R u126 Z3195 126),(R (R Z7406 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3298 127),(R (R Z7441 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4406 u56 56),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1433 60),Z5151,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2260,(R (R Z5971 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z183,Z3550,Z183,Z183⟩,⟨Z967,Z4759,Z967,Z967⟩,⟨(R u93 Z1590 93),(R Z5299 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),(R Z6290 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3811,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1108 24),(R Z4869 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1859,Z5454,Z1859,Z1859⟩,⟨Z2677,Z6610,Z2677,Z2677⟩⟩,⟨⟨(R Z511 u106 106),Z4147,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1333,(R Z5025 u56 56),Z1333,Z1333⟩,⟨(R u103 Z2062 103),(R Z5610 u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2888 u88 88),(R (R Z7071 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,(R (R Z7469 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z722,Z4495,Z722,Z722⟩,⟨(R u29 Z1468 29),Z5197,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),(R (R Z6043 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z991,Z4785,Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5334,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R (R Z6334 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u24 Z363 24),Z3866,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1149 24),Z4924,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1937,Z5494,Z1937,Z1937⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z6716 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z543,Z4210,Z543,Z543⟩,⟨Z1358,Z5068,Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R Z5668 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2979 126),(R (R Z7195 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,Z7490,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4595 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z5225,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6114,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z281,Z3689,Z281,Z281⟩,⟨(R u24 Z1007 24),Z4807,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5375 u106 106),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2554 113),(R Z6398 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4023 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1200,Z4957,Z1200,Z1200⟩,⟨Z1966,Z5532,Z1966,Z1966⟩,⟨Z2787,Z6800,Z2787,Z2787⟩⟩,⟨⟨Z565,Z4278,Z565,Z565⟩,⟨Z1395,Z5093,Z1395,Z1395⟩,⟨(R Z2211 u35 35),Z5719,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u60 Z3060 60),(R (R Z7304 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z162,Z3463,(R Z7753 u64 64),Z162⟩,⟨Z923,Z4737,Z923,Z923⟩,⟨(R u93 Z1532 93),(R Z5254 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2457 u16 16),Z6194,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z297,Z3741,Z297,Z297⟩,⟨Z1039,(R Z4834 u56 56),Z1039,Z1039⟩,⟨Z1837,Z5425,Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z6530 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,⟨Z1278,(R Z4987 u56 56),Z1278,Z1278⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5568 u56 56) u106 106),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2829 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z595,Z4351,Z595,Z595⟩,⟨Z1416,Z5121,Z1416,Z1416⟩,⟨Z2243,(R Z5797 u106 106),Z2243,Z2243⟩,⟨(R u126 Z3202 126),(R (R Z7412 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R Z3209 u125 125) 126),(R (R Z7418 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z606,Z4374,Z606,Z606⟩,⟨Z1421,(R Z5131 u106 106),Z1421,Z1421⟩,⟨(R u60 Z2248 60),(R Z5838 u106 106),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z167,Z3493,(R Z7802 u64 64),Z167⟩,⟨Z930,(R Z4744 u106 106),Z930,Z930⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨Z2472,Z6226,Z2472,Z2472⟩⟩,⟨⟨Z314,Z3761,Z314,Z314⟩,⟨(R u93 Z1070 93),Z4844,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1848 99),Z5433,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2616 113),Z6543,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,(R Z4106 u56 56),Z488,Z488⟩,⟨(R u93 Z1293 93),Z5002,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z5588,Z2041,Z2041⟩,⟨Z2867,(R (R Z6942 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z3306 126),(R (R Z7447 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z671,(R Z4443 u106 106),Z671,Z671⟩,⟨Z1445,Z5160,Z1445,Z1445⟩,⟨Z2277,Z5998,Z2277,Z2277⟩⟩,⟨⟨Z188,Z3569,Z188,Z188⟩,⟨Z972,Z4769,Z972,Z972⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5316,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2506 113),(R (R Z6299 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3821,Z343,Z343⟩,⟨Z1131,(R Z4890 u56 56),Z1131,Z1131⟩,⟨Z1864,(R Z5460 u56 56),Z1864,Z1864⟩,⟨(R u49 Z2682 49),Z6630,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,Z4171,Z519,Z519⟩,⟨Z1342,(R Z5043 u56 56),Z1342,Z1342⟩,⟨Z2067,(R Z5633 u106 106),Z2067,Z2067⟩,⟨Z2893,(R (R Z7079 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3355,(R (R Z7475 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z746 u16 16),Z4517,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1475 29),Z5210,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),Z6070,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z261,Z3620,Z261,Z261⟩,⟨(R u24 Z996 24),(R Z4792 u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1734,(R Z5345 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2527 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z380,Z3979,Z380,Z380⟩,⟨(R u24 Z1158 24),(R Z4930 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1948,Z5512,Z1948,Z1948⟩,⟨Z2770,(R (R Z6780 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z548,(R Z4226 u106 106),Z548,Z548⟩,⟨Z1369,Z5076,Z1369,Z1369⟩,⟨Z2151,(R Z5688 u106 106),Z2151,Z2151⟩,⟨(R Z3025 u63 63),Z7241,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3430,Z7582,(R u65 Z125 65)⟩,⟨Z894,(R Z4655 u106 106),Z894,Z894⟩,⟨(R u29 Z1501 29),(R Z5231 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6142,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z286,Z3710,Z286,Z286⟩,⟨Z1019,Z4815,Z1019,Z1019⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5386 u56 56),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2574,Z6426,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z4050,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1207 24),Z4967,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1971,(R Z5538 u56 56),Z1971,Z1971⟩,⟨(R u127 Z2815 127),Z6841,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z574,Z4317,Z574,Z574⟩,⟨Z1404,Z5102,Z1404,Z1404⟩,⟨Z2218,(R (R Z5734 u56 56) u106 106),Z2218,Z2218⟩,⟨(R u60 Z3068 60),(R Z7387 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3259 u125 125) 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z613 u80 80),Z4382,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1425,Z5139,Z1425,Z1425⟩,⟨Z2253,Z5879,Z2253,Z2253⟩⟩,⟨⟨Z175,Z3500,(R Z7832 u64 64),Z175⟩,⟨Z934,Z4751,Z934,Z934⟩,⟨(R u29 Z1564 29),(R Z5278 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u111 111),Z6238,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z328,Z3765,Z328,Z328⟩,⟨(R u93 Z1083 93),(R Z4852 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1852 99),Z5438,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2651 u56 56),Z6558,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,⟨Z1310,Z5007,Z1310,Z1310⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5594 u56 56),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2872,Z6951,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,(R (R Z7461 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z695 u16 16),(R Z4454 u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1453,(R (R Z5174 u56 56) u106 106),Z1453,Z1453⟩,⟨(R (R Z2292 u106 106) u124 124),Z6018,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z192,Z3575,Z192,Z192⟩,⟨Z983,Z4773,Z983,Z983⟩,⟨(R (R Z1653 u80 80) u88 88),Z5322,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z347,Z3854,Z347,Z347⟩,⟨(R Z1142 u88 88),Z4910,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5474 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6658,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z525,Z4194,Z525,Z525⟩,⟨Z1348,Z5059,Z1348,Z1348⟩,⟨Z2071,Z5653,Z2071,Z2071⟩,⟨(R u113 Z2928 113),Z7129,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z87,Z3373,(R (R Z7481 u16 16) u80 80),Z87⟩,⟨(R Z771 u80 80),Z4531,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5215 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6086,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z265,Z3639,Z265,Z265⟩,⟨(R u24 Z1000 24),Z4799,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1757,Z5358,Z1757,Z1757⟩,⟨(R u49 Z2531 49),Z6362,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3991,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1190,Z4937,Z1190,Z1190⟩,⟨Z1956,Z5521,Z1956,Z1956⟩,⟨(R u126 Z2775 126),(R (R Z6786 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z558,Z4235,Z558,Z558⟩,⟨Z1382,Z5083,Z1382,Z1382⟩,⟨Z2159,(R Z5698 u56 56),Z2159,Z2159⟩,⟨(R u127 Z3042 127),(R (R Z7293 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3451,Z7691,(R u99 (R u65 Z129 65) 99)⟩,⟨Z905,(R Z4693 u56 56),Z905,Z905⟩,⟨(R u29 Z1506 29),(R Z5240 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6162,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z290,Z3718,Z290,Z290⟩,⟨Z1029,Z4820,Z1029,Z1029⟩,⟨Z1830,(R Z5408 u56 56),Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6442,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z460,Z4062,Z460,Z460⟩,⟨(R u24 Z1215 24),Z4973,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1975,(R Z5547 u56 56),Z1975,Z1975⟩,⟨(R u103 Z2819 103),Z6857,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z581,Z4322,Z581,Z581⟩,⟨Z1409,(R Z5108 u106 106),Z1409,Z1409⟩,⟨Z2225,(R Z5754 u106 106),Z2225,Z2225⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7403 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u126 Z3292 126) 127),(R (R Z7438 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z617 u80 80),Z4402,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1430,(R Z5144 u56 56),Z1430,Z1430⟩,⟨Z2257,Z5962,Z2257,Z2257⟩⟩,⟨⟨Z180,Z3545,Z180,Z180⟩,⟨Z958,Z4755,Z958,Z958⟩,⟨(R u93 Z1581 93),(R Z5293 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6270,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z332,Z3799,Z332,Z332⟩,⟨(R u24 Z1098 24),(R Z4861 u106 106),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1856,(R Z5447 u106 106),Z1856,Z1856⟩,⟨Z2673,(R Z6567 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z508 u106 106),Z4139,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1328,Z5016,Z1328,Z1328⟩,⟨(R u103 Z2059 103),Z5602,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2880,(R Z7067 u64 64),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R (R Z7466 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z719 u80 80),Z4474,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1463 u124 124),Z5193,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2298 45),Z6034,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z988,Z4779,Z988,Z988⟩,⟨(R (R Z1657 u80 80) u88 88),Z5329,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z357,Z3861,Z357,Z357⟩,⟨Z1146,(R Z4917 u56 56),Z1146,Z1146⟩,⟨Z1925,(R Z5488 u106 106),Z1925,Z1925⟩,⟨(R Z2757 u56 56),Z6694,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z539,Z4203,Z539,Z539⟩,⟨Z1355,Z5064,Z1355,Z1355⟩,⟨Z2082,Z5658,Z2082,Z2082⟩,⟨(R Z2942 u125 125),(R (R Z7188 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3384,(R (R Z7486 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4539 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z5222,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6102,Z2329,Z2329⟩⟩,⟨⟨Z275,Z3674,Z275,Z275⟩,⟨Z1004,Z4803,Z1004,Z1004⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5366 u106 106),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4007,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1197 u88 88),Z4953,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1962,Z5526,Z1962,Z1962⟩,⟨Z2779,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z562,Z4258,Z562,Z562⟩,⟨Z1390,Z5090,Z1390,Z1390⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨(R u60 Z3054 60),(R (R Z7300 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z150,Z3458,Z7742,Z150⟩,⟨Z920,Z4734,Z920,Z920⟩,⟨(R u93 Z1529 93),Z5249,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6178,Z2435,Z2435⟩⟩,⟨⟨Z294,Z3735,Z294,Z294⟩,⟨(R Z1036 u88 88),Z4827,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,Z5421,Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6506,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z472,Z4075,Z472,Z472⟩,⟨(R (R u24 Z1226 24) u56 56),Z4980,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z5555 u56 56),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u103 Z2823 103),(R Z6873 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z591 u16 16),Z4334,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1413,Z5116,Z1413,Z1413⟩,⟨(R u99 Z2235 99),(R (R Z5770 u56 56) u106 106),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3196 126),(R (R Z7408 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3299 127),(R (R Z7442 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4407 u56 56),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,Z5152,Z1440,Z1440⟩,⟨(R u60 Z2261 60),Z5974,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z184,Z3555,Z184,Z184⟩,⟨Z968,(R Z4761 u106 106),Z968,Z968⟩,⟨(R u93 Z1591 93),(R Z5303 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R Z6291 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3813,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1111 24),Z4871,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1860,Z5455,Z1860,Z1860⟩,⟨(R Z2678 u124 124),Z6614,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,⟨Z1335,(R Z5036 u106 106),Z1335,Z1335⟩,⟨(R u103 Z2063 103),(R Z5613 u56 56),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2889 u88 88),(R (R Z7072 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R (R Z7470 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z724,(R Z4497 u56 56),Z724,Z724⟩,⟨(R u29 Z1469 29),(R Z5201 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z6046,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z244,Z3615,Z244,Z244⟩,⟨Z992,Z4786,Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5335,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3868,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1151 24),Z4925,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1940,(R Z5495 u56 56),Z1940,Z1940⟩,⟨(R u126 Z2762 126),(R (R Z6733 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z544,Z4211,Z544,Z544⟩,⟨Z1359,(R Z5069 u56 56),Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R Z5673 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2990 126),(R (R Z7197 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3422,Z7495,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4603,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z5226,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6118,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z282,Z3690,Z282,Z282⟩,⟨(R u24 Z1008 24),Z4808,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5377,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2555 113),Z6406,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4027,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1202 24),Z4960,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1967,Z5533,Z1967,Z1967⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),Z6807,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z567,(R Z4286 u106 106),Z567,Z567⟩,⟨Z1396,(R Z5095 u106 106),Z1396,Z1396⟩,⟨Z2212,Z5720,Z2212,Z2212⟩,⟨(R u60 Z3061 60),(R (R Z7305 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z163,Z3467,(R Z7758 u64 64),Z163⟩,⟨Z924,Z4738,Z924,Z924⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5258,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6202,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z298,Z3756,Z298,Z298⟩,⟨(R Z1040 u88 88),Z4838,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,Z5426,Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6538,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z478,Z4087,Z478,Z478⟩,⟨(R u93 Z1281 93),Z4991,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5572,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z6935 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z599,(R Z4354 u56 56),Z599,Z599⟩,⟨(R u60 Z1417 60),Z5122,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2244,(R (R Z5798 u56 56) u106 106),Z2244,Z2244⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7413 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37718 ok37718)
