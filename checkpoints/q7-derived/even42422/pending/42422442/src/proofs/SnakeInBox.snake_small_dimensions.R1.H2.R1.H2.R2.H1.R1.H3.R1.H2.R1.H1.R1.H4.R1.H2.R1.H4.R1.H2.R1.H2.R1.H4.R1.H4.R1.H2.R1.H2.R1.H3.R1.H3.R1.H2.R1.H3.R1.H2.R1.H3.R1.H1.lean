import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s32320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 991297) (lf 9076590809066900946982) (lf 57349)) (node (lf 15637733513) (lf 1008906383028650038) (lf 15637733513) (lf 15637733513)) (node (lf 581699) (lf 8265060175009817395246) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130534362313244752) (lf 843877) (lf 843877))) (node (node (lf 4899020805) (lf 3506477) (lf 129756331606096) (lf 4899020805)) (node (lf 91277957943850287122169870) (lf 116561319788628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 9150666024534118629430) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 129751499767816) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10035389090457605750796) (lf 3473751) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987297813) (lf 1116998268757737488) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523123217) (lf 117656066375758) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449731119) (lf 91268994875406) (lf 7449731119) (lf 7449731119))) (node (node (lf 120958896734348) (lf 13086867472) (lf 120958896734348) (lf 120958896734348)) (node (lf 16711622839) (lf 8855401012569777553438) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 1130511268542185492) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641205973) (lf 7305649325995941199894) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1335443) (lf 3219847) (lf 9002839867066505691184) (lf 1335443)) (node (lf 1044936280432214152) (lf 954868679756505152) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 125908377215173) (lf 7084369478396991160372) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 5239505895649074839560) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3408183) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 123158389555296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 918839885421969472) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016101) (lf 6789077436038792790028) (lf 16712016101) (lf 16712016101))) (node (node (lf 3556941829) (lf 3162467) (lf 3556941829) (lf 3556941829)) (node (lf 9002857885867424759972) (lf 1080987063388209168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178579145) (lf 1080981566635507798) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856716849) (lf 108861181181966) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1843393) (lf 864780749256523806) (lf 1843393) (lf 1843393)) (node (lf 2056381) (lf 8264961094718503436332) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 1130538756467507222) (lf 680011) (lf 680011)) (node (lf 136905775538391) (lf 7674674279463350894614) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 135251742343216) (lf 11074084997)) (node (lf 26941055082509) (lf 963880277192015939) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 1008905279020580916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645))) (node (node (lf 17043571204107) (lf 3522881) (lf 17043571204107) (lf 17043571204107)) (node (lf 11216124826914795126800) (lf 86869740339216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724033677) (lf 8855446067257749012544) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478797) (lf 107761535320076) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47830836371475) (lf 3195253) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730988573316399126) (lf 8264952079822667284510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 1130512367248523272) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 82473304375316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12148056197) (lf 864785697394393132) (lf 12148056197) (lf 12148056197)) (node (lf 1581245) (lf 8265096202707324796972) (lf 1581245) (lf 1581245)) (node (lf 6510321741) (lf 1130512369932877872) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393785) (lf 6494001601647080685604) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 8707800059272789360708) (lf 4764917767)) (node (lf 6936768500368374268044) (lf 1080976068271767619) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 864791192335286326) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 8707655911099364409352) (lf 7449927719) (lf 7449927719))) (node (node (lf 86871016292486) (lf 3457357) (lf 86871016292486) (lf 86871016292486)) (node (lf 3557187603) (lf 954862082686615568) (lf 3557187603) (lf 3557187603)) (node (lf 43435743043599) (lf 1117002667073142856) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057627309) (lf 6789077437138304417806) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3825393685) (lf 3441023) (lf 3825393685) (lf 3825393685)) (node (lf 9076653869361651826838) (lf 8855301933377975222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1130534357749841932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 9002893894868871446548) (lf 16309182643) (lf 16309182643))) (node (node (lf 15503581351) (lf 95668451377198) (lf 15503581351) (lf 15503581351)) (node (lf 12953575599) (lf 8264961095818015064110) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 16845930564) (lf 6376054863) (lf 6376054863)) (node (lf 136905708339384) (lf 107763145932836) (lf 136905708339384) (lf 136905708339384))))) (node (node (node (node (lf 1106053) (lf 8389599345) (lf 114360350015526) (lf 1106053)) (node (lf 12416491657) (lf 1080971125167358006) (lf 12416491657) (lf 12416491657)) (node (lf 1630403) (lf 1116988373153202222) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 16846258284) (lf 942187) (lf 942187))) (node (node (lf 13490004101) (lf 3457327) (lf 8781695128555888640080) (lf 13490004101)) (node (lf 131403519221931) (lf 117656066375747) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044945627757707400) (lf 900825483825446976) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282196226605860044872) (lf 8707908112678497615880) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 1008916274136809488) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 131949717749838) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796782) (lf 96766553096206) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399830) (lf 123158389325840) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16711688377) (lf 1008893186271871006) (lf 16711688377) (lf 16711688377)) (node (lf 999917328870719638) (lf 1130538756333289492) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1117027414004498612) (lf 6494001593950499291158) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 872488965) (lf 3449251) (lf 8560172052492199690288) (lf 872488965)) (node (lf 3154468875) (lf 1008911880586788928) (lf 3154468875) (lf 3154468875)) (node (lf 117111747289221) (lf 7379562419573154644020) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 7674476113383164837896) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652990688889487364) (lf 3391803) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 131952335093872) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 1080969471202017344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016073) (lf 6125057699778824273932) (lf 16712016073) (lf 16712016073))) (node (node (lf 117110136283283) (lf 3211625) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 136347764326416) (lf 1499191) (lf 1499191)) (node (lf 131955422757064) (lf 1117015861212676192) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584194641) (lf 8781587005880947834894) (lf 7584194641) (lf 7584194641))) (node (node (lf 417827) (lf 86866653634590) (lf 417827) (lf 417827)) (node (lf 1466539) (lf 864785691690139692) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1130504672680280102) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 9076626829067826954262) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 107764488110136) (lf 11074183301)) (node (lf 90671650296583557193433100) (lf 1080973869248479299) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127007083520135) (lf 963869284625989684) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 8707529810309797806088) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3227973) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783085) (lf 1080958476085461008) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793800333) (lf 1080969472007602240) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 9076734909961325903884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 7527091324072197799966) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544200348022960848916) (lf 1130534357481406472) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1085498367919587536) (lf 90169885884436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 125906229502117) (lf 1080958479508570156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 8855446056262632734764) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1130533260654116912) (lf 8389369933) (lf 8389369933)) (node (lf 8121131113) (lf 91270471270436) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 134153572876356) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 117653516173379) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 8265060179407863906358) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 101164197019656) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3408207) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 864791188308672528) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 112158508171340) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855504637150434525356) (lf 8559964868217642598414) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 153933104447496) (lf 13087244323) (lf 153933104447496) (lf 153933104447496)) (node (lf 3825655861) (lf 8265042151815214858270) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 1130500273023090702) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329415253) (lf 114359142055956) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100617059360903) (lf 918833290969448500) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 7379562416274619760686) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1130537660042870852) (lf 6375989279) (lf 6375989279)) (node (lf 8389566573) (lf 8560181053094384680996) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1597573) (lf 8389533761) (lf 130853024677926) (lf 1597573)) (node (lf 15637881009) (lf 107214598537270) (lf 15637881009) (lf 15637881009)) (node (lf 46734412161093) (lf 8265105211006091182126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1130533264412213352) (lf 1990885) (lf 1990885))) (node (node (lf 80396297311661228071944203) (lf 3211569) (lf 134155988795496) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 1080987068958376032) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231115) (lf 8855337980866691924032) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 6124958620587021942796) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 131948912164880) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 1008922873085821012) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 9076590795872761413646) (lf 1974385) (lf 1974385))) (node (node (lf 12819095703) (lf 136350381572112) (lf 12819095703) (lf 12819095703)) (node (lf 516147) (lf 7084333445201925619756) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 1130511268676403222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 6789194535126662774806) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 8560181059691454447664) (lf 1409392645)) (node (lf 15772000427) (lf 1080969471201927232) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 8855301945472603127860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 6124958618387998687240) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472331) (lf 3522875) (lf 13758472331) (lf 13758472331)) (node (lf 35737416622097) (lf 774706000279355408) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724082885) (lf 8265096213702441074752) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087049461892) (lf 3342697) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508503) (lf 8264916051025648255006) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 137999849668635) (lf 5839167571) (lf 5839167571)) (node (lf 7584161841) (lf 129751902421006) (lf 7584161841) (lf 7584161841))) (node (node (lf 1466531) (lf 1080950779504255006) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 9150449846254446313516) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 16845684774) (lf 1827019) (lf 1827019)) (node (lf 1117028513516142774) (lf 114359276273686) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 1006706695) (lf 3391763) (lf 8781587028970692018232) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 1117002671837872200) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 1080962874937835572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 82472499068936) (lf 15369543845) (lf 15369543845))) (node (node (lf 81604190059559036492267526) (lf 3211591) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 132504104607919) (lf 864786790262095888) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707800064226900869260) (lf 963880277192065096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630988) (lf 8707908114877520871436) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118209782145159) (lf 3391869) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 9150404802561591132190) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 1130494775330652172) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367650955440) (lf 9002803822876323872788) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 56628540203047) (lf 810743601377476654) (lf 56628540203047) (lf 56628540203047)) (node (lf 532543) (lf 1116987273910353964) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 1130511270958104632) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554793) (lf 96768029491236) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 114362497499206) (lf 13355835527)) (node (lf 26941189349391) (lf 10939760718) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147973) (lf 100063880265782) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 108860778528776) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 3178833) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308920467) (lf 100063880069136) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644899552838074382) (lf 963882478765523020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 6493992582353198022670) (lf 1957999) (lf 1957999))) (node (node (lf 253979) (lf 95668450738192) (lf 253979) (lf 253979)) (node (lf 4362543157) (lf 1008893184392675358) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248672278) (lf 16845488142) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867061) (lf 134150351650836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11879637157) (lf 1008913530995081268) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 8265006131814288850990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 16845946950) (lf 14967038111) (lf 14967038111)) (node (lf 909375) (lf 127554355527716) (lf 909375) (lf 909375))))) (node (node (node (node (lf 1597575) (lf 8120967233) (lf 101166881374256) (lf 1597575)) (node (lf 1044936280432230564) (lf 918839882200670272) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926681115943859833552900) (lf 1008901982364893230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1130537662727225452) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3424565) (lf 135255768875116) (lf 11476787339)) (node (lf 131404458746023) (lf 1117015865977405536) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 7896125303430559924288) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 8781289767206029213708) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161436819) (lf 3473761) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025301) (lf 1117009263874179088) (lf 134702591025301) (lf 134702591025301)) (node (lf 101553901350691461298487368) (lf 8855446079352376918102) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211049) (lf 8707691943194918322190) (lf 7584211049) (lf 7584211049))) (node (node (lf 999903581552427150) (lf 774708756708950046) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11584834534455200006170) (lf 8855220876281263800364) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761883) (lf 1130531059885998102) (lf 761883) (lf 761883)) (node (lf 7986896951) (lf 8707655918795945803798) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630683653) (lf 3391755) (lf 8781587024572645507120) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 105561438314560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834058006599) (lf 8265042163909842763828) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 7674485120582419595272) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3408193) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446957) (lf 900806791724777488) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 8265105220901695832128) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 96766418878476) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838659603) (lf 3244397) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407855654) (lf 8855220868584682405918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 1130485978969063432) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107217) (lf 8707908115977032499214) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10773348927598900822020) (lf 107212987924510) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389107757) (lf 8265060173910305767468) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 1130537658029604902) (lf 2056395) (lf 2056395)) (node (lf 1112522164304265398) (lf 130851950936086) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3522841) (lf 134152767569976) (lf 1543626759)) (node (lf 130304007577741) (lf 963882476215304259) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 7896071254737473241142) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 91268592222216) (lf 7986815079) (lf 7986815079))) (node (node (lf 81605370723245044522893318) (lf 3457353) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16174817457) (lf 1080959575597105168) (lf 16174817457) (lf 16174817457)) (node (lf 44535523139655) (lf 963880279742267464) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873069) (lf 81373390077966) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870385950048390) (lf 3506557) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 864777995108745246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 1130512367516958732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 7305793440084505690132) (lf 16443662547) (lf 16443662547))) (node (node (lf 10847144912192639614982) (lf 1008901984982138926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228243487) (lf 7379517380278345973806) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 1130534360702631992) (lf 6510338135) (lf 6510338135)) (node (lf 136905708437736) (lf 9076590807967389319204) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 130855172161606) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 1008922871206674499) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 963870384137617462) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 8707800026287440527368) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398541) (lf 3424597) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864371) (lf 954868679756480528) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843434573) (lf 1080976069077368908) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960527) (lf 8560027918612425900046) (lf 7449960527) (lf 7449960527))) (node (node (lf 1548437) (lf 105557613084688) (lf 1548437) (lf 1548437)) (node (lf 12416639157) (lf 8265096195010743402526) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 1130538755930636302) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389300) (lf 9076897043945958047764) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12416589991) (lf 107214464319540) (lf 12416589991) (lf 12416589991)) (node (lf 12953526449) (lf 900815588220796974) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 1130537660177088582) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1024097) (lf 7231916401692590342182) (lf 1024097) (lf 1024097)))))) (node (node (node (node (node (lf 155653) (lf 925793) (lf 107763280150566) (lf 155653)) (node (lf 12416589989) (lf 1008906378532118582) (lf 12416589989) (lf 12416589989)) (node (lf 614467) (lf 918829989817319470) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1130537660848177232) (lf 876647) (lf 876647))) (node (node (lf 4899086345) (lf 3522861) (lf 130855843250256) (lf 4899086345)) (node (lf 91277957943850287122137102) (lf 1008923970718318659) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249747652) (lf 1080963974449463350) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282196226605860044900) (lf 130851011411976) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10035389090457605750792) (lf 3490135) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93089501971846011145191444) (lf 105561438289936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192783) (lf 1080987063388209230) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090799) (lf 6789194530728616263694) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302559) (lf 117653516083216) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 963857189998084126) (lf 12953526453) (lf 12953526453)) (node (lf 135804653068439) (lf 1130512368053829652) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905641205941) (lf 90170020102166) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1597587) (lf 3293443) (lf 9076626843361478115376) (lf 1597587)) (node (lf 1400875) (lf 963875884313002048) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 8264961099116549947444) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 6051162634893771505672) (lf 1925283) (lf 1925283))) (node (node (lf 24740152582155) (lf 3424567) (lf 24740152582155) (lf 24740152582155)) (node (lf 8781505959783715651726) (lf 1117024657037197347) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 954868679756595264) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 7674521151578461880332) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5704687637) (lf 3195235) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424759956) (lf 1117015860944044048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353741) (lf 1117010363654537302) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194665) (lf 8560181040999756775438) (lf 7584194665) (lf 7584194665))) (node (node (lf 15033958558) (lf 864777994370547742) (lf 15033958558) (lf 15033958558)) (node (lf 1564851) (lf 819749698503360556) (lf 1564851) (lf 1564851)) (node (lf 614427) (lf 1130500274499485732) (lf 614427) (lf 614427)) (node (lf 136905775538359) (lf 101165136543766) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 8707908134668730171440) (lf 13221568645)) (node (lf 59926672416805) (lf 963880284506996808) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821735768159698950) (lf 98964368638004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 7305577260705321746440) (lf 15638241477) (lf 15638241477))) (node (node (lf 25839664226315) (lf 3547567) (lf 25839664226315) (lf 25839664226315)) (node (lf 11216124835161333678096) (lf 783720896249823248) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130306960662733) (lf 9150593972437638709312) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478765) (lf 8707745985290935238668) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47832447049751) (lf 3277173) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 9150395795362336374814) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 16845438984) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057856689) (lf 8707538824106122330132) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15369412773) (lf 918841537910636588) (lf 15369412773) (lf 15369412773)) (node (lf 12685058221) (lf 954857687324721196) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 1130517867491098672) (lf 8389402717) (lf 8389402717)) (node (lf 8121147497) (lf 6789149506826970382372) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 127556503011396) (lf 4765048839)) (node (lf 8707709976289488486564) (lf 1080976073842098252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 900819986267308086) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 9002803816279254106120) (lf 7986798663) (lf 7986798663))) (node (node (lf 95667109314694) (lf 3490125) (lf 95667109314694) (lf 95667109314694)) (node (lf 7717953587) (lf 1008905279020367888) (lf 7717953587) (lf 7717953587)) (node (lf 61028197556239) (lf 1008918473160114252) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307497500845) (lf 7305586271203111387150) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825393673) (lf 3473791) (lf 3825393673) (lf 3825393673)) (node (lf 9076653868811560468630) (lf 9150449838557864919070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 1130537656284774412) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9224480056519836713138) (lf 7674737328758622568468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282290311) (lf 107214061666350) (lf 12282290311) (lf 12282290311)) (node (lf 12953575583) (lf 8855256906177794457646) (lf 12953575583) (lf 12953575583)) (node (lf 778327) (lf 1130531062973005892) (lf 778327) (lf 778327)) (node (lf 136905574121656) (lf 8560172045895129923620) (lf 136905574121656) (lf 136905574121656))))) (node (node (node (node (lf 1138821) (lf 8389599329) (lf 8781587019075087368230) (lf 1138821)) (node (lf 15637880997) (lf 1116992774085738550) (lf 15637880997) (lf 15637880997)) (node (lf 1663171) (lf 95665833754670) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 16846274670) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109960357789828) (lf 3506479) (lf 8781713142954398154832) (lf 109960357789828)) (node (lf 97318524477583) (lf 1080987063388209187) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249747592) (lf 7822320312737077985344) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196226605860028488) (lf 8781695088973470040072) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5570207763) (lf 3440987) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025331) (lf 109959484866576) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535388905489) (lf 136347764326478) (lf 44535388905489) (lf 44535388905489)) (node (lf 131957436268718) (lf 8560081961807954444302) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10551960982613777399822) (lf 131952334995472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1116998273120780468) (lf 9150666011339979096094) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108007568553951382) (lf 1130494776001740822) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117027414004367540) (lf 7305658333195195957270) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 8707746005082144538672) (lf 1409359877)) (node (lf 7181033515) (lf 1008911876090257472) (lf 7181033515) (lf 7181033515)) (node (lf 125908377182341) (lf 864790089736650804) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069))) (node (node (lf 9887797105876965343236) (lf 3440955) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622125) (lf 131954482577520) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344237589254090412032012) (lf 1116998268757852224) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 6493992581253686394892) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12147925125) (lf 3228009) (lf 12147925125) (lf 12147925125)) (node (lf 31339772796967) (lf 6420241643651337650206) (lf 31339772796967) (lf 31339772796967)) (node (lf 131956429430988) (lf 1117024657305698416) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584194609) (lf 9002947934765865107470) (lf 7584194609) (lf 7584194609))) (node (node (lf 1351843) (lf 1008895937332641822) (lf 1351843) (lf 1351843)) (node (lf 2056371) (lf 7896071249239915102252) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1130511269750145062) (lf 1810635) (lf 1810635)) (node (lf 135805995245751) (lf 107762206408726) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221666949) (lf 3490065) (lf 8707746009480191049784) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 1080973874818842696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575462789314) (lf 8855446060660679245876) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 6124994647185017716744) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3293509) (lf 43432789811215) (lf 43432789811215)) (node (lf 132503030849709) (lf 1116987273641295888) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886822541) (lf 1116998269026631744) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 127552744914956) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985488007) (lf 3187075) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 819741998834958366) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879316) (lf 1130538755527983112) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1085498367919587504) (lf 6789194534027151147028) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8412526040113556504708) (lf 1080971124496269356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 9150593961442522431532) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1130534360165761072) (lf 15101305045) (lf 15101305045)) (node (lf 8121131065) (lf 6789194542823244169252) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 135253084520516) (lf 13355786375)) (node (lf 8707709976289488437388) (lf 123151745400899) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101532530700077023240) (lf 918834387863830582) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577798375) (lf 8707691939896383438856) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 3440975) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308936883) (lf 900819985864507408) (lf 16308936883) (lf 16308936883)) (node (lf 100949364581849158054887438) (lf 8265096220299510841420) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1080994218401956012) (lf 8781325797102559870990) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 153935386165268) (lf 89620801110032) (lf 153935386165268) (lf 153935386165268)) (node (lf 66524279136309) (lf 900806795214782494) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426780905495) (lf 1130504671069667342) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 127553281785876) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 127005875364007) (lf 954862087988478004) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 7527136368864564609070) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 1130538759554515012) (lf 778271) (lf 778271)) (node (lf 8389566557) (lf 8707755005684329529380) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 1138823) (lf 8389402689) (lf 135251071254566) (lf 1138823)) (node (lf 15637815433) (lf 900825489529700416) (lf 15637815433) (lf 15637815433)) (node (lf 55531042086981) (lf 963865986091106350) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 1130534363923857512) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3244337) (lf 135255500439656) (lf 9597722763)) (node (lf 131403384971431) (lf 1117015860944044067) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181279307) (lf 9150485886046581620800) (lf 7181279307) (lf 7181279307)) (node (lf 136904835915977) (lf 6493893502061884063756) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161191059) (lf 3375457) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 136347495546896) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750363153) (lf 9150666041026793046100) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 7674674275065304383502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14966579351) (lf 10939760656) (lf 14966579351) (lf 14966579351)) (node (lf 516139) (lf 7527055302971760164908) (lf 516139) (lf 516139)) (node (lf 778333) (lf 1130512368188047382) (lf 778333) (lf 778333)) (node (lf 8121147479) (lf 7674638250666331865110) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 114361021104176) (lf 2483134469)) (node (lf 11745452171) (lf 1116998271643877440) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 9150449850652492824628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 6493893499862860808200) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3277117) (lf 112711552835723) (lf 112711552835723)) (node (lf 62126769446959) (lf 783713199668314128) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306155323595) (lf 8855392024062220468288) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 91268860657676) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3506539) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 774706005648179230) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430150867) (lf 138001057775643) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 130851414065166) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1351717) (lf 1116982328389730334) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 864785694777147436) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 1130531060959739942) (lf 2056415) (lf 2056415)) (node (lf 1117028513516011702) (lf 9076734915458884042774) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 1543577607) (lf 3375385) (lf 127555697705016) (lf 1543577607)) (node (lf 130303739125925) (lf 109962102538312) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575395639430) (lf 1116991671956865076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 8707538817509052563464) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81605370651179753903570950) (lf 3227975) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12953460909) (lf 95662746484752) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132620) (lf 1008916274136858696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630956) (lf 8781695091172493295628) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 819742003734659206) (lf 3416479) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968418967) (lf 819742001921966110) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 1130500272888872972) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085497268139327664) (lf 7674674278363839266836) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10846928735012479320070) (lf 819750800632234030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228309039) (lf 8264952088618760306734) (lf 4228309039) (lf 4228309039)) (node (lf 1810645) (lf 1130512370469748792) (lf 1810645) (lf 1810645)) (node (lf 136905775554745) (lf 8560081973902582349860) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 8707800060372300988486) (lf 11208417415)) (node (lf 26941189316623) (lf 8322138179) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 8265096208204882935862) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 9002902895471056437256) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 3244369) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929043885775664726162) (lf 900825483422728208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 7231862345302922264590) (lf 7584211023) (lf 7584211023))) (node (node (lf 221203) (lf 98966985670672) (lf 221203) (lf 221203)) (node (lf 8120639541) (lf 1080950779504345118) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419007622332438) (lf 1130531059349127182) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66528305913909) (lf 135249863294996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416508069) (lf 1080962877555081268) (lf 12416508069) (lf 12416508069)) (node (lf 12953575609) (lf 8855301942174068244526) (lf 12953575609) (lf 12953575609)) (node (lf 123160269340830) (lf 1130531063107223622) (lf 123160269340830) (lf 123160269340830)) (node (lf 1720439936224313406) (lf 129753378816036) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 8560118009296671146032) (lf 1204363)) (node (lf 1044931881714614408) (lf 105564055650368) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111747322053) (lf 9150666020136072118318) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1130537662861443182) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3506485) (lf 135256305746036) (lf 13624270987)) (node (lf 131403384938639) (lf 123153624596515) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 8265060184905422045248) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388489) (lf 9002650696090946486284) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 945853788350218387) (lf 3490145) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 103915996881045) (lf 116556554731536) (lf 103915996881045) (lf 103915996881045)) (node (lf 101553901283135817486237712) (lf 9150593984532266614870) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 9002839848374808018958) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1581215) (lf 783715955963707422) (lf 1581215) (lf 1581215)) (node (lf 1564861) (lf 783720901484331052) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 1130533258909286422) (lf 778323) (lf 778323)) (node (lf 7986798647) (lf 9002803823975835500566) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630814725) (lf 3490059) (lf 127555160834096) (lf 4630814725)) (node (lf 1417261) (lf 107215269625920) (lf 1417261) (lf 1417261)) (node (lf 56630687899719) (lf 900818889842688052) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564517) (lf 78074452492296) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758734477) (lf 3440961) (lf 13758734477) (lf 13758734477)) (node (lf 62125695672337) (lf 86866653331472) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886871693) (lf 8855401031261475225664) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 7674674273965792755724) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 3309933) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 9150368773764572102686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 8781695092272004923406) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12148121765) (lf 783720904101576748) (lf 12148121765) (lf 12148121765)) (node (lf 11658900736126696718380) (lf 918828890305691692) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1126021967398977738) (lf 1130538757541249062) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2039929) (lf 134150485868566) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 135252279214136) (lf 2617368583)) (node (lf 130304812884133) (lf 1008918477656555596) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 6789194527430081380360) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 3375437) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080969475564880044) (lf 1116988373152940048) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 61028331806791) (lf 9150593976835685220424) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307900154029) (lf 9002677718788222386190) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419851398) (lf 3359103) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925158) (lf 7822284265248361283614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 1130517865075179532) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 7674728321559367811092) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120685952352403462) (lf 1008913530592428078) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 516143) (lf 7527091332868290822190) (lf 516143) (lf 516143)) (node (lf 6510338127) (lf 1130537659237564472) (lf 6510338127) (lf 6510338127)) (node (lf 1121531563521933496) (lf 7305739405685070168100) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1122313) (lf 3375405) (lf 134153707094086) (lf 1122313)) (node (lf 61027123585063) (lf 1008922877850550356) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035269) (lf 8855446061760190873654) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 8781587002582412951560) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398537) (lf 3359063) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412517) (lf 963875879145439248) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523155985) (lf 1117004866096398412) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960495) (lf 6494001589552452780046) (lf 7449960495) (lf 7449960495))) (node (node (lf 1810581) (lf 107215269134352) (lf 1810581) (lf 1810581)) (node (lf 136901614297269) (lf 9150539910550412492830) (lf 136901614297269) (lf 136901614297269)) (node (lf 118211661586583) (lf 1130485979774369812) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434528969722038816768052) (lf 6125057705276382412822) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11879637129) (lf 864791194952532022) (lf 11879637129) (lf 11879637129)) (node (lf 869299194305118384) (lf 8265042160611307880494) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321425) (lf 1130538759688732742) (lf 15101321425) (lf 15101321425)) (node (lf 1024065) (lf 7674638259462424887334) (lf 1024065) (lf 1024065)))))) (node (node (node (node (node (lf 155659) (lf 925761) (lf 8707745999584586399782) (lf 155659)) (node (lf 11879620745) (lf 1008913531129298998) (lf 11879620745) (lf 11879620745)) (node (lf 680003) (lf 1008901980485697582) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1130538760359821392) (lf 942183) (lf 942183))) (node (node (lf 9740205138888510980100) (lf 3359023) (lf 135253889826896) (lf 9740205138888510980100)) (node (lf 91277957943849737030778894) (lf 1117010366271782998) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 936859236700815496) (lf 1116992771468492854) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282160193960349040712) (lf 134149546344456) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10035389090457605734408) (lf 3539287) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93091568025198314593337380) (lf 109956397858832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412305) (lf 1117015860944044110) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192058031) (lf 7231916388498450808846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10551816850382935736334) (lf 123156241842192) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 136902151184565) (lf 8855446048566051340318) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116066455) (lf 16845537300) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641074869) (lf 8560027923010472411158) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 7305793455477668479024) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 963875879145463872) (lf 3154485291) (lf 3154485291)) (node (lf 125907571875973) (lf 9150404814656219037748) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 6493884492663606050824) (lf 1990851) (lf 1990851))) (node (node (lf 24740152582149) (lf 3506487) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959783715618958) (lf 1117024659922944112) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162573) (lf 963875879145553984) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712081641) (lf 82472767504396) (lf 16712081641) (lf 16712081641))) (node (node (lf 12147925139) (lf 3342691) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 123153624596496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353737) (lf 9150666047623862812768) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 9076689875064563744782) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 303139) (lf 900806791725080606) (lf 303139) (lf 303139)) (node (lf 1564843) (lf 7379562415175108132908) (lf 1564843) (lf 1564843)) (node (lf 12765570287955020955674) (lf 1130533259848810532) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 136905775440087) (lf 8560117995003019984918) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 11074117765) (lf 3375377) (lf 8781695110963702595632) (lf 11074117765)) (node (lf 59926672416781) (lf 1008916274136809539) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023060679) (lf 8265096207105371308084) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 7674512142180183867400) (lf 15638241445) (lf 15638241445))) (node (node (lf 43431850270731) (lf 3178821) (lf 43431850270731) (lf 43431850270731)) (node (lf 11216124835161333661712) (lf 864785690750451728) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130306155323533) (lf 1008911877969543232) (lf 130306155323533) (lf 130306155323533)) (node (lf 59930564993069) (lf 108861046964236) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615985488019) (lf 3252619) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 810734802667208734) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045637) (lf 1130531058946473992) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507057660081) (lf 6125057704176870785044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15369281669) (lf 1008900885470511148) (lf 15369281669) (lf 15369281669)) (node (lf 1548469) (lf 8265105209906579554348) (lf 1548469) (lf 1548469)) (node (lf 6241820749) (lf 16845766704) (lf 6241820749) (lf 6241820749)) (node (lf 8121147449) (lf 7231871364596804927524) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 129755526299716) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 1117004868713644108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 7305739390291907379208) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988618) (lf 3539277) (lf 95668115988618) (lf 95668115988618)) (node (lf 7717969971) (lf 1116991671687872528) (lf 7717969971) (lf 7717969971)) (node (lf 61028197523471) (lf 1080976068271784012) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218402152652) (lf 7674521152677973508110) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3825377289) (lf 3506559) (lf 3825377289) (lf 3825377289)) (node (lf 1515577) (lf 864777998195752990) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1130538755796418572) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 108861583835156) (lf 2007157) (lf 2007157))) (node (node (lf 15503646887) (lf 819754099167117364) (lf 15503646887) (lf 15503646887)) (node (lf 12819292335) (lf 9150404811357684154414) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 1130533261996294212) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 8707745998485074772004) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204357) (lf 8389599297) (lf 127554489745446) (lf 1204357)) (node (lf 15637717129) (lf 1116999922186387510) (lf 15637717129) (lf 15637717129)) (node (lf 1728707) (lf 8265096203806836424750) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 16846323828) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3522863) (lf 129757942218856) (lf 1138699)) (node (lf 105015240155279) (lf 1080987066810892384) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249731208) (lf 7896107289032050409536) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136905372803303) (lf 8781713103371979554824) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 82814444134824463330082835) (lf 3473755) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 112158508154896) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 8855446078252865290324) (lf 53331750395921) (lf 53331750395921)) (node (lf 131957436235950) (lf 8707655914397899292686) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86441664369572064459407374) (lf 131948912074768) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499763) (lf 1080950780309930014) (lf 499763) (lf 499763)) (node (lf 1108003719927611542) (lf 1130500273559961622) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1103514964915290292) (lf 91269531746326) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7674737344151785357360) (lf 2483101701)) (node (lf 11745468587) (lf 1008913531800387648) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 7822284277342989189172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 9076428662987640897544) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189365777) (lf 136350381604984) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114947084) (lf 105561438404672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295408773) (lf 3260777) (lf 14295408773) (lf 14295408773)) (node (lf 31339772698647) (lf 7084324430306089467934) (lf 31339772698647) (lf 31339772698647)) (node (lf 131956429430984) (lf 137998104748044) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722499121) (lf 9076734911060837531662) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1368227) (lf 1008893184392585246) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 8265006130714777223212) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 1130512369261789222) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 108861718052886) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 108863999754296) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 1117002666804314147) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 963880284776317062) (lf 9150593965840568942644) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 7305586267904576503816) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3342661) (lf 43433863553039) (lf 43433863553039)) (node (lf 12953460911) (lf 94566321848336) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898132676) (lf 9150503904843137646664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 129751768203276) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118208171532423) (lf 3219847) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 8264961087021922041886) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 1130485979237498892) (lf 134704470319301) (lf 134704470319301)) (node (lf 8892402629997261095088) (lf 7674638249566820237332) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1368103) (lf 1116987276527599660) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 1008900882853265452) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130537658700693552) (lf 15101305037) (lf 15101305037)) (node (lf 66528306077753) (lf 7231916400593078714404) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 8707908145663846449220) (lf 10134610055)) (node (lf 1433647) (lf 131948912164931) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077006856) (lf 1008906378532208694) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3457359) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 1008906378532012048) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 954875279510765644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 9076473702282449567758) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 153935386165256) (lf 86865915133968) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362543159) (lf 8265060166213724373022) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248672326) (lf 1130511268139532302) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 64329148440629) (lf 129752305074196) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 127005338427527) (lf 1008905283517022260) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362592305) (lf 864786791201767470) (lf 4362592305) (lf 4362592305)) (node (lf 15101321431) (lf 1130517868967493702) (lf 15101321431) (lf 15101321431)) (node (lf 14020088509751603462204) (lf 8781541981979301953572) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1204359) (lf 8121098337) (lf 7231952435987167510576) (lf 1204359)) (node (lf 15637880969) (lf 900825483422752832) (lf 15637880969) (lf 15637880969)) (node (lf 97926681079912863791333380) (lf 8855446057362144362542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1130538761970434152) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3375413) (lf 130857722298476) (lf 11476770955)) (node (lf 131403384971407) (lf 1117015863829921888) (lf 131403384971407) (lf 131403384971407)) (node (lf 5167996939) (lf 900825486912454720) (lf 5167996939) (lf 5167996939)) (node (lf 16712016103) (lf 7674485122781442850828) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 8322138128) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843385361) (lf 1080980467123880020) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211053) (lf 101164599672846) (lf 7584211053) (lf 7584211053))) (node (node (lf 12819095695) (lf 8322048016) (lf 12819095695) (lf 12819095695)) (node (lf 417835) (lf 783720898397323308) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1130517865746268182) (lf 761939) (lf 761939)) (node (lf 8121147447) (lf 96767089967126) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 8560226095687728234544) (lf 4630618117)) (node (lf 15772016811) (lf 105561438289955) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 864790092823658548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 6789041405042750504968) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988677) (lf 3350935) (lf 11610988677) (lf 11610988677)) (node (lf 62125695688721) (lf 819741997224149008) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912724082829) (lf 9150539929242110165056) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 6789194529629104635916) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080563219) (lf 3178861) (lf 2080563219) (lf 2080563219)) (node (lf 65424633159703) (lf 7084333437505344225310) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 2056219) (lf 16309199059) (lf 16309199059)) (node (lf 7583965233) (lf 134149948997646) (lf 7583965233) (lf 7583965233))) (node (node (lf 10773348927599370608674) (lf 89620801880094) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4094074925) (lf 8265042159511796252716) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1130533259983028262) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 127553416003606) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 129754720993336) (lf 2617319431)) (node (lf 130303739125901) (lf 109964250021960) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 90169080578056) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723237347941498886) (lf 3293511) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686381) (lf 954858784151683088) (lf 16174686381) (lf 16174686381)) (node (lf 8707854107422429315212) (lf 1080973869248528456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 8781713105571002810380) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963857191810515078) (lf 3441021) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802505322647) (lf 7379562407478526738462) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330671253) (lf 1130504670935449612) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 101165002326036) (lf 7986913395) (lf 7986913395))) (node (node (lf 10847144912193109418018) (lf 864786796906020910) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228309023) (lf 810743598760230958) (lf 4228309023) (lf 4228309023)) (node (lf 1810637) (lf 16845832248) (lf 1810637) (lf 1810637)) (node (lf 136905775456441) (lf 8781442902787499622436) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13355901063) (lf 3227943) (lf 127556637229126) (lf 13355901063)) (node (lf 61026184060967) (lf 13087244366) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 8265105215404137693238) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 9076689871766028861448) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 3375445) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 918839882200645648) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 9150593979034708475980) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 7305649321597894688782) (lf 7584210991) (lf 7584210991))) (node (node (lf 221195) (lf 100066497314832) (lf 221195) (lf 221195)) (node (lf 8120705081) (lf 1116979577060179998) (lf 8120705081) (lf 8120705081)) (node (lf 12618104422856248573974) (lf 1130534357884059662) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329300533) (lf 9003056024455457079316) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11208532105) (lf 1116991674574110772) (lf 11208532105) (lf 11208532105)) (node (lf 12953575601) (lf 9150449847353957941294) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 1130533262130511942) (lf 1843297) (lf 1843297)) (node (lf 1024121) (lf 135250937036836) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 8707691961886615994416) (lf 1335435)) (node (lf 1044936279761125512) (lf 105558351306816) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125907840344261) (lf 1080959576402952238) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1130538762373087342) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3522869) (lf 8781713156148537688168) (lf 13624500363)) (node (lf 7010555477762724118670) (lf 123156242071648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 8855355995265201438784) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145189) (lf 9076437672385918910476) (lf 16175145189) (lf 16175145189))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 1008923970718318608) (lf 134702322458773) (lf 134702322458773)) (node (lf 101553901350691461298454544) (lf 1008923972597448790) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913457) (lf 107761669537806) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1843359) (lf 810737553727979550) (lf 1843359) (lf 1843359)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1130534358420930582) (lf 778315) (lf 778315)) (node (lf 7986667575) (lf 9076590800270807924758) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 129754184122416) (lf 9463472261)) (node (lf 26941055131685) (lf 918844280247222339) (lf 26941055131685) (lf 26941055131685)) (node (lf 47833655336967) (lf 8265060178308352278580) (lf 47833655336967) (lf 47833655336967)) (node (lf 6778560549) (lf 9002650693891923230728) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891447050372) (lf 3473729) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446929) (lf 1008893184392282128) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510062301381) (lf 9150548936441364922432) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 101164465455116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5838725143) (lf 3285391) (lf 5838725143) (lf 5838725143)) (node (lf 93696104703966975552176150) (lf 783713204902936606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309182611) (lf 1130500272620437512) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074417) (lf 8781713106670514438158) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11611185285) (lf 810742501865848876) (lf 11611185285) (lf 11611185285)) (node (lf 12953559221) (lf 1008900880974069804) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 1130504673351368752) (lf 1810525) (lf 1810525)) (node (lf 8121147509) (lf 135249997512726) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 108864805060676) (lf 4764852231)) (node (lf 130303739076749) (lf 1008918473160097859) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 8855301946572114755638) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 7674638242969750470664) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 3391821) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 95665833492496) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 1008916276016054344) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823949) (lf 6124994650483552600078) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 7896071241543333707806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 16845471756) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 107762072190996) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282355879) (lf 1080971124630487086) (lf 12282355879) (lf 12282355879)) (node (lf 516127) (lf 819750794927980590) (lf 516127) (lf 516127)) (node (lf 794719) (lf 1130538758749208632) (lf 794719) (lf 794719)) (node (lf 136905708437688) (lf 101166076067876) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4899020807) (lf 3391789) (lf 135253218738246) (lf 4899020807)) (node (lf 61026049777679) (lf 1117009266760155220) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 9150593966940080570422) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 9076734907762302648328) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035244958226898321416) (lf 3408215) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339638464533) (lf 1008911876090232848) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 116556554731598) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 7305658328797149446158) (lf 7449927759) (lf 7449927759))) (node (node (lf 1548429) (lf 112155286855696) (lf 1548429) (lf 1548429)) (node (lf 12953526455) (lf 954849990743326750) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164759) (lf 1130494775867523092) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641320661) (lf 6493992586751244533782) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12416508041) (lf 900827140072210486) (lf 12416508041) (lf 12416508041)) (node (lf 1597507) (lf 8855337970971087274030) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 16846028880) (lf 15101305041) (lf 15101305041)) (node (lf 991345) (lf 96768163708966) (lf 991345) (lf 991345)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 794689) (lf 108862791794726) (lf 77978150488493595035746308)) (node (lf 15637815461) (lf 1080963977066709046) (lf 15637815461) (lf 15637815461)) (node (lf 1614019) (lf 1080959575597367342) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 16846225512) (lf 843843) (lf 843843))) (node (node (lf 13490004103) (lf 3408175) (lf 8707908152260916215888) (lf 13490004103)) (node (lf 97318524510351) (lf 117658683932758) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 7527172407557188288576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757368004680) (lf 135249057988616) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 963880277192015888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434513) (lf 123153624596558) (lf 62127843434513) (lf 62127843434513)) (node (lf 131957436268774) (lf 7674638246268285353998) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10551960965571011592206) (lf 123151745310736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16711622837) (lf 9150593953745941037086) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 1130534358286712852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117027414004498644) (lf 9002749780780306956310) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1089541) (lf 3350935) (lf 107763951239216) (lf 1089541)) (node (lf 3020251147) (lf 1008911876090232867) (lf 3020251147) (lf 3020251147)) (node (lf 125908377247941) (lf 819754096549871668) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 3359035) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 1117024662070427760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 1008911876090347584) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 8559964867118130970636) (lf 16175145161) (lf 16175145161))) (node (node (lf 14295408787) (lf 3178857) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424645268) (lf 131949717749776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 1080987064193646688) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695729) (lf 114358739402766) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 319523) (lf 918821190502998046) (lf 319523) (lf 319523)) (node (lf 2056383) (lf 7527136367765052981292) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1130500274633703462) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 8707691947592964833302) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13221601413) (lf 3440913) (lf 8781713125362212110384) (lf 13221601413)) (node (lf 59926403915789) (lf 1008916280780783688) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 8265105214304626065460) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 81372987424776) (lf 16443613413) (lf 16443613413))) (node (node (lf 43431850270727) (lf 3195205) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879702701) (lf 1008900880973791248) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 9150666030031676768320) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 114358605185036) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118208171532435) (lf 3342711) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 7084369466302363254814) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 1130533257969762312) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 7305649324896429572116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99517413499013) (lf 1008913530458210348) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548461) (lf 963864886579478572) (lf 1548461) (lf 1548461)) (node (lf 8389369941) (lf 1130531061630828592) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295481) (lf 7305658340891777351716) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 130855037943876) (lf 10134560903)) (node (lf 8707709976289488486540) (lf 1117004870861127756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 900819989354315830) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 7674674271766769500168) (lf 6912794663) (lf 6912794663))) (node (node (lf 95668115988614) (lf 3359055) (lf 95668115988614) (lf 95668115988614)) (node (lf 12282405043) (lf 98964368424976) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 1117004865827618892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152620) (lf 82472901722126) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1261038683465875464) (lf 3539327) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 35737953558581) (lf 7896107270340352737310) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 1130494775464869902) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306159701) (lf 9002902902068126203924) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15503515783) (lf 864790095440904244) (lf 15503515783) (lf 15503515783)) (node (lf 12819292319) (lf 819750798014988334) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 1130534361507938372) (lf 778319) (lf 778319)) (node (lf 2056427) (lf 108862657576996) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335429) (lf 8389533793) (lf 129753513033766) (lf 1335429)) (node (lf 12416589961) (lf 100066497888310) (lf 12416589961) (lf 12416589961)) (node (lf 1613893) (lf 954858786836348974) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 16846340214) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3178801) (lf 130857453863016) (lf 1006739467)) (node (lf 131404458762415) (lf 1080987063388209219) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 6051171644292049518604) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3539291) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 123151745400848) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418129) (lf 9150593983432754987092) (lf 62127843418129) (lf 62127843418129)) (node (lf 131407344877742) (lf 8781442890692871716878) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671546511) (lf 131954482479120) (lf 10671546511) (lf 10671546511)) (node (lf 499755) (lf 1116979577328959518) (lf 499755) (lf 499755)) (node (lf 1108007568553853078) (lf 1130504671606538262) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117027413064843444) (lf 9076545764274534137878) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 108863462883376) (lf 4630585349)) (node (lf 11611234443) (lf 1080969474624847936) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 8265006135112823734324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 6051171642093026263048) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988683) (lf 3506491) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688749) (lf 136352529088632) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939107644646129676) (lf 7896161332227578953792) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164705535279146) (lf 7305649320498383061004) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14295670933) (lf 3309929) (lf 14295670933) (lf 14295670933)) (node (lf 65424767508519) (lf 774706002561171486) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 137998641618964) (lf 1728595) (lf 1728595)) (node (lf 7584161873) (lf 127552879132686) (lf 7584161873) (lf 7584161873))) (node (node (lf 1400995) (lf 1008913529518686238) (lf 1400995) (lf 1400995)) (node (lf 1126004373065187498) (lf 8855301941074556616748) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827027) (lf 1130517866820010022) (lf 1827027) (lf 1827027)) (node (lf 1117028513516142806) (lf 9076689879462610255894) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 1105927) (lf 3358995) (lf 114361557975096) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1117002669690388552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035937878814244998) (lf 1008905280899776564) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 7674521149379438624776) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3162439) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686383) (lf 819750793317302288) (lf 16174686383) (lf 16174686383)) (node (lf 8117504253868195217548) (lf 918844283468480584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 135249326424076) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 8855256897381701435422) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 1130493675819008012) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919390896) (lf 96766955749396) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 30239724199943) (lf 94568939749420) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592287) (lf 1080958476891324460) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 1130538758212337712) (lf 1843421) (lf 1843421)) (node (lf 8121032761) (lf 7305703376888051138596) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 8781713136357328388164) (lf 11208351879)) (node (lf 26941189349415) (lf 136350381572174) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614661) (lf 1080963973643878454) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 8707745983091911983112) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 3539279) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308953267) (lf 1116992771199516688) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929432590) (lf 8265105227498765598796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994217999302828) (lf 6125057700878335901710) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 153935386148872) (lf 94568939094032) (lf 153935386148872) (lf 153935386148872)) (node (lf 8120639543) (lf 918821193724297246) (lf 8120639543) (lf 8120639543)) (node (lf 12617996332616565440534) (lf 1130512367651176462) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867093) (lf 130851816718356) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8486322024707295297670) (lf 1008905279020490804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 7896071250339426730030) (lf 4362543153) (lf 4362543153)) (node (lf 15101321375) (lf 13288128539) (lf 15101321375) (lf 15101321375)) (node (lf 974959) (lf 114360215797796) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1335431) (lf 8121098305) (lf 7674674293757002055728) (lf 1335431)) (node (lf 828759099600830600) (lf 900827140743299136) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115941660810297348) (lf 9150593962542034059310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1130534364192292972) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3391797) (lf 134156257230956) (lf 13624254603)) (node (lf 105015105872015) (lf 1117015860944044099) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 918839882334961728) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 78074720927756) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 1008922871206674448) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192721) (lf 1117009264142909524) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946225) (lf 8560117990604973473806) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14966579343) (lf 13087244304) (lf 14966579343) (lf 14966579343)) (node (lf 352283) (lf 8264925065921484406828) (lf 352283) (lf 352283)) (node (lf 761931) (lf 16845553686) (lf 761931) (lf 761931)) (node (lf 66528440148023) (lf 8560081966206000955414) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 2483200005) (lf 3358987) (lf 8707800048277673082928) (lf 2483200005)) (node (lf 15771984011) (lf 105564056027200) (lf 15771984011) (lf 15771984011)) (node (lf 1630279) (lf 900818886755680308) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 7231763262812585050120) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472325) (lf 3375425) (lf 13758472325) (lf 13758472325)) (node (lf 35737416605713) (lf 864777994168942608) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871749) (lf 954868682440998976) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 7674638245168773726220) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691175955) (lf 3195245) (lf 3691175955) (lf 3691175955)) (node (lf 93694038668630720082395158) (lf 8264925058224903012382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 1130480481410842632) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 135249460641806) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10773348923200854310916) (lf 86869740642334) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389107765) (lf 900814491796176940) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403)) (node (lf 1117028512710705334) (lf 129752439291926) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 130854232637496) (lf 4764803079)) (node (lf 130304007577765) (lf 112155421147203) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 864791189248278582) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 7305658325498614562824) (lf 7449944167) (lf 7449944167))) (node (node (lf 81605370723245044590043142) (lf 3342663) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 132504104607917) (lf 1008901980485435408) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898083468) (lf 109959484915784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 6493920524759159963662) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963870386419851410) (lf 3473789) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968320663) (lf 7527136360068471586846) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 1130511268005314572) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 8707691946493453205524) (lf 16577896691) (lf 16577896691))) (node (node (lf 10847144907794593103878) (lf 900827139535339566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 516151) (lf 7084369475098456277038) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1130531062167699512) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 9002803831672416895012) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 129755660517446) (lf 13356032135)) (node (lf 61026184060943) (lf 963886874261880899) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614601) (lf 8855401025763917086774) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 114358336749576) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 3391829) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579237) (lf 105558351282192) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 1008918475039309900) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856700463) (lf 90169483231246) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1220749) (lf 105564055535632) (lf 1220749) (lf 1220749)) (node (lf 106115288719541) (lf 86869740732446) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 1130537656418992142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 9076843000750429503508) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15637733541) (lf 98966986260532) (lf 15637733541) (lf 15637733541)) (node (lf 12953559225) (lf 864786794288775214) (lf 12953559225) (lf 12953559225)) (node (lf 6510321745) (lf 1130534361642156102) (lf 6510321745) (lf 6510321745)) (node (lf 1024113) (lf 6789194543922755797030) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 1597579) (lf 3195139) (lf 8781478938181588418608) (lf 1597579)) (node (lf 1044936280432230536) (lf 954868685058244672) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 112713432342661) (lf 1116988373421981742) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1130538762775740532) (lf 1990891) (lf 1990891))) (node (node (lf 909820592747806859) (lf 3359031) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8781505959783715651750) (lf 123153624596547) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 9150503900445091135552) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 81373255860236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3556941843) (lf 3539297) (lf 3556941843) (lf 3556941843)) (node (lf 6936804533563976614036) (lf 117656066375696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 9150666042126304673878) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584210993) (lf 8707745986390446866446) (lf 7584210993) (lf 7584210993))) (node (node (lf 15101075615) (lf 819744752982736926) (lf 15101075615) (lf 15101075615)) (node (lf 1548459) (lf 810742499248603180) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 1130537656955863062) (lf 778267) (lf 778267)) (node (lf 113038991888536552793096246) (lf 7231952421693516349462) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 130853695766576) (lf 10000343173)) (node (lf 26941055131661) (lf 109956397858883) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217785703672605851654) (lf 918833288352202804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 9076437670186895654920) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3506497) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678124) (lf 1116979577059786768) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306155323589) (lf 963875881695756352) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 8707691942095406694412) (lf 1941613) (lf 1941613))) (node (node (lf 5838921751) (lf 3482023) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 7822230222052832739358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929188018558074372242) (lf 1130511267736879112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507191877809) (lf 7674521155976508391444) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15369347237) (lf 819749701120606252) (lf 15369347237) (lf 15369347237)) (node (lf 12953559213) (lf 94566322126892) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 1130511270421233712) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393833) (lf 8707908120375079010326) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 114362363281476) (lf 2617434119)) (node (lf 130304812884109) (lf 1008918479804039244) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535120453641) (lf 9150449851752004452406) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 96766150443016) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 3440973) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 864790088797028368) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 1080973870054113352) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 6493929531958414721038) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675913) (lf 3408255) (lf 1543675913) (lf 1543675913)) (node (lf 9076626847213796245654) (lf 8265006123018195828766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 1130533258238197772) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 8560172037099036901396) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745419399) (lf 1116988376039227438) (lf 11745419399) (lf 11745419399)) (node (lf 12953575607) (lf 7896026214343152943150) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 1130512371275055172) (lf 6510338079) (lf 6510338079)) (node (lf 1121531563521933496) (lf 7305793448880598712356) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1140924421) (lf 3457325) (lf 127557308317776) (lf 1140924421)) (node (lf 91276186993368266130636814) (lf 116559172304980) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 1008906380411404342) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 10035389073414974177288) (lf 3424599) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325255864357) (lf 1080969471201902608) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434569) (lf 1008923970718318670) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 7674593210272011567118) (lf 7449927727) (lf 7449927727))) (node (node (lf 1810573) (lf 112163272884240) (lf 1810573) (lf 1810573)) (node (lf 136902151184567) (lf 8265105202209998159902) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068487) (lf 1130504671472320532) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 6789140491931134230550) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15637880999) (lf 963877534855512118) (lf 15637880999) (lf 15637880999)) (node (lf 565315) (lf 900815591307804718) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 1130533262801600592) (lf 123709958095056) (lf 123709958095056)) (node (lf 991329) (lf 8560081975002093977638) (lf 991329) (lf 991329)))))))
set_option maxRecDepth 524288 in
private def p32320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x253449b46d5848a18d425386d4a403115404551ef834e47ba8ffc18f02a9229e4ae88a70731476e33691daa39b069c8e651fd8eae1eba8fdc65f09ca10fa4a3c32d239d113e204866d08f2113a3cfc79f128e21e22b1c7a906bd157e2af85a90ac547e601f808aa3ef0efc13051f58f521632219c407086547ce06a884311a547c62da85b10b0d47be0eb82c3111f223c43851ed873e0a728f5c03d011543fe87f80dea3d30cb40ec51e3880e011c8f14311869e055a184c31106120eba8bbc1a722ed1b5635686d4a3cf063c07051e588020cd433191cf238f471c46a51e3899610c2264c4c9097216ea8edc64323b515e62bc85baa3c3063c81b51df84da038a4a3c8b5128d248e4a689230c1547760d3805522ef19948bb46e98d621ba28edc4710d5547661ff802f082d475e2b2832902b147563ab87b0a3a708d41d751d1834e199419a81d8a39f069c33381d8907320e404851cd84e6075a8e5c8d5238e075a8e4c7230d0524c64988878a38f244443b51c58b6213328e1c259099602f28e0c62d0d0d46fe33887b9237b187c38751bb8d0e10fc8dcd15f124d163e13a81d68b1b16342d7858ea1eb01dc87a51b78a66162a8dac7570c9a18a2490c40712411e3e19a878e926322d449886828cc7198c2b584409067244441943618cee01ac228435f86be0e8c1b05153834a454a3c7c1a70f1d46ce0d3832f03b2459434451b181a246be43a8843928a210a8d6c00d0012054a3dac00902a91e3e32e805f03b11e2e3ab87d30f69112e204844a864f01c42274325864e0e74192415b88f6190c355415782b600540ab46ef8f1e18443c546eb8dde183c37551ab92ae21fe49f887ea3531dc43b98cb69107230c44151a78cb61a1a8d2c2250501468e32881caa343153c2dd519f8eae1e228cec7570c9a1e228cdc349068a0eba8ccc3e506b1465e0878154a323141c8c851958f9e3cba8c9c8dd12a623a28c8c0cd0dee3ca28c7c8b5126146360878130a31704bc19151898d621bb281bc09301bd1ede04980bc8f671ecc30c87b6a06b40dc81c87132069461e0d681ef8cf207ba8a2c3e12289461620385cb0b9a10d28c1c96711630e6446188b0a3030cec4b088a39292228a8bfc6190f1945f629a8762928325344a0517b812603828bcc1af045e00928bbc32f03b145d600b8628a2e7199c21fc401087d45c684d87cd20b545be2008063088145b64368943927a250a3e0c7c120a545ae0d686750c5145a638588309d673acc07c900895c345a4573876f15c145a63b887731635224e4a28892a2cf1a140eb91658e16249a447c94b111d23c68af88f0a25f00548975163845a0a7247cc94911f1458631487e50eba16ea20ac3ff0829457e4a588ce836f06940db515d80ce022a8adc6690d5545563f29154a2b30ffc31884630829455e41f886aa2ab1d642dd515385fa18cc01b81b8a2a312442e084aaa29f1434080514d8ba2106c267514b82e20f5409d8188a29305c41ec80cf0315451e35185210ea5451611682c90545450e2f28171027a061c8a0c571227f20a442f513d8fee1fd46924b858fee2e12002c00519821fdc6624005900a1fec6934003800a000c25180aa9043012c217481f800e208440f513b8d6e1272229c07508a544e648b885592922152229c4090b0a19dc22951378c8610b289ac71d0cae1a222a9c54d0aa616ea899c6790fc144c632b87190d1144be00d80e0a25b173c0d1512b85de0eba894c2e706b544960c7912501bd449e0258130a24b006c0aa51239296249a890c40703560134012511f8a6616ea88ec57b0b75446e6ba85baa23311bc88251178ca2013421848cb9222232a88ac18f02a6006c06f4869929a21a2889c18f01c9444623a910f8cda4412886c111075d43e6024831d026121be0c790f8904f209c437510b81360382884c5bb07420602226c4090899441e8708488a20b102422751038ce619ec14f50f5881243d2880c8030ff22f3a87fc01b02b943ae1f083fa90b743ac42d50fd89d243ee4158860a1f3038400d8152a1ef1ac438350f58cf6113a879c1ad03dd43c63b88789204143be08a8152a1db043c0a948e791ce43ae4ae8912a1d304b40938024a1cf08b415150e58ba2156a871c67721c310242294939881219ec2294903835a19ec0f7483f928a20fa47dc95d11cd22764a28938905f20bc44e48c7929a231a476c95d11f520ae41588ec90fb254c43e48ff923a240a414c82911fd437e16683faa1bb0efc86050db8d52123286cc38921af1aa43f0509f918e253449449358c16427c49a50d58d621b9a4aac89912922552869c82911460cea868c22d053d433e33586aaa19b08b437181bf04c5432e30c861f0e0d4326306860f0e0d431e33887b0a18b0d8c1d482a6a18706bc0d883aea18308b413350bf90e2252c46250bd879642ba425c82b10920402416c82d109542ee0dd83c304c142e618388b9112f254c44b50b7881610342dd50b58a6215c2859c2e7216308b41e183aea15f0b7c19d49218c9a10ca386c8670e17252c43840e78e16185c38640e581ca004c07348c1905e2302446c82f1119207640e89210c1542b614090ab92c6222649f8888910b257444250a98a6615724a8c95312a1429e03280e0a14b22dc851c95d10b5218e48e886292b725744ad50a18786098a84fc94b1241) (ReplayFast.packedGroup 6 0x335416c8c8902ee0dc475691731f852d9e5b3813f02ee3ab48b98f451f853ab67ed81611e8d3aa60768ea91d5e3f347564f7b841e3fbc7c08f851ef63dfc26e924922e6457c493836f0e5e180246bc32d11ad48e602191e58c8610c27a2c1611e89235e7e782730e6a0fbc8f246898cba199c7f440d79fde1a2406b8ef68d1301a44a5820111ad035e7f780d71dea085446b40d79fde02ac34488d704263f440798f8300b23f747f384dd1f92199c48480d710ee235409e84428d131a248e5c04324713df602e8f7d1ef5459e3158430a18b1ccc21f91b90c013fb67bd805b1f023df68a88f7c9f9b0cb48b9494d8b5e17fa345c66b0fa247f2344c94d00d625247f084631fe1180634586010d113f1626f84dd1fd93be62ab89209deb01ac22649478f8e251a779c06b12913bbe24c809e9d570f94862460787520d8a06ac82310ed02ae033915d001a05641948155030602ac4a4803d1fde084c10080d50c0e137477b46079dea3abc7e78fc701e63bca06ac0ab0402084c8ae8067001a056419480d5129200fc01e8fef0c0e45cc9288eee8c0f3bd475780ed0c0d035603380ab1292457401e8043001a3fbc0aa815903060ca475580670426080406a850109ba3abc7e38fcf1de7023c02d827323953aae77a84571de5035606a80f301da3aaa06ac0d508ae3f347e2866701ad02ae8ae803d0086009c00680671fde05641949167249e02ac77c8ef51d1e3bcc32d91b5118a231c3858929239e488c777873303f63bc2055d24f1fde019c8ae8043007a00340ac832922ce02ac26e917324a32c14754c0f301da3aac0fd8ea88157009c7f48eaf1fbe03b404784a3236a232441f80aaa49f019c226524da13e488a922d1652445459e22691671fd2118c7ef4feb8d0a488c3168fdf23c63faa921c65b087d485e02d9216a45f19740eb52238c621a128d7c7bf0d05147632d8733087e23c428e40d780b609cc0eb91af01ad45ce8b9920fa38e473a8f2c2c3111e074a8e5c0d1235e074a06acef51d5e023c7e38fcf04e6016c30380d5021e210c0ac88750652074a8dac4a322b146ce3f187570fc1459e22e84571fc5456e9228ef71fa23f248a8c66704e621e643c9172a24b18bc3e6868aa22b192421846079f9e3bd47e38f471d5e069c139805b0062023c06a8841108621d40e981d70652181c0ac8107103d4336924866704e621e285ed0cb0f5d2576864915a92a719a487b48d79fce11747f8487991ae21e40eb494d9fce115c7f0494b8cf611424a4c66d08a1251e32e91b2928b19748b3493f8cba483a49ec65d244524ce32f91ca924b01b488a491d80da4492437c06d10dd246e3f385ba9223101c921490f80e648ba36ac7170da9243620391b49217018c8f246638802198a484c063128d1f063df87c0920f13dc8a8418582e206120c5c171031506d60d281b4837306940dc441987fe1062479c367217906360b8818c831305c40c4418782e2061a0edc1a703b5074e0d381d28883100422041d7834e075a0eac1a703a9230e16390cc8887100422148659186219242cc8c310b12136461884c9037247440d48e3923a246a45ac91d11c5215e48e8856904b22d441248239222208a46ac91111a9238649f88e091b324fc46c4849927e212244cc949113122a64a988a89077254c41d483792a620da41cc953107123764a988dc91572574455410d92ba0432048c95d0121227e4ae889e877724f41dd48b3928a23ca41ec94d1079001e4a580068d5f24cc357460b924a182a2d2c90f0b4922be48585a4915b24342d248ab920e1692454c9090b490eee45983ba873322bc1cc485191560e62427c8ad073120ee4548398821b213c086483790a20432048c8370121206e41d8090800f206c00348239046001a412c825000d492e30f86e6a493199c03184dd087d491e339844aa3f701748fd51cf80c6473a1b0c40906c10c9e2048326a34706ac8d1517d8fca45f28b9c06322e544ee205913aa29317a48a44821880e208289bc407226d1d8e3f28762847306bc11c449d881612720e5c1ab039510be203842e886b101c21a46bd8fce1af2228c40908a10bce0d882f28a7f103429f4431880e10c2216c4070859480e33b9202920701dc4815117880e445a922c05d00c63bba921c4c1086149061d483a506b548fe0a7923d83ba0392910c5330b0d09ae388870683b319740d3922103b10996132839f04d548ee2399104a47301ac045523780d6441212fc25f075d48d63399104a4671ac437252318306068a891c3550322054a438c65b10e2448c8d351e38c92478a859c3e5216548be087922ea3af063c06f4879916a21e2467c3e9034521c60d3840110e2233c0ec91d7088148be1ab8158a45b00fc8ae522b80ca022a914c00b01c5459e0d382750e3a459a913c7570f7148963c887daa4471f1c8bb9221a2ca1a1a90fd1b90d094876246910491ef254c47b51a1822616ea2aac5552341105e1ff8416a437069c0ec51e9834e19748f451cb834e47ec13e91caa43303a404241ef80e606b41ab81ee8b1f069c2c752178cba473290ac0970b75484e03890e0a42318c432b871d0d09483e3988688a41b03d4042520b8c5e1f248d352098d6616ea8c7c077127120d641a918f0d09481e8c78834a40b18b439386848af315fc2bc5203881201d42c28450926f)) (q (ReplayFast.packedGroup 6 0xa8a959c5c124f94ac60c08ef909a14abe05b818084a316d42d8858a849b09441c7824ca55b0b3c95646e98e721ba2732c45708ca3992956c1dd0541152e298854aa557459c2dd524f8b92493c94152a98c9e072a152c6a50fc10a8615283a505414a9e9518216a54b07741af52a38c8a072a950c701050149561119254a15b1c0485687f2a53f14ec08d529d8b52162a901d20312960d6a94dc5b9075d4a660508248a52f0a0444684eca52b044c949c75d0a7d4a4611e8302a51f01cc876528d8ebe4912945d28705014a2641d88a1066d4a1e431888a92ab2554182528583ba0a7a941c6cf0b921fb2940c395047a0c1293fc6a5044149f624884aca4f707a48cc52798dbe1b643145277886e161a93ac2e7064549ce2d884d2a4e3078c1ac526f9146217a936c64d086149ae29b811aa4d306ec19052678a661622932c7f90fea336a931c49109d9498603a90eca4bf43ec27651838f3a0b7c8c1525d8ce21eba92dc677089515a606785e90e0213b447488ef105622a44328963031a15a43f94d1f8f2a1e7468f525992aa0c1a92bc3a504c5460e8c187f2a4ab073414f488d911a23ba47fc8ff12c9494e33b923692b322d44ac5251893a16ea927c95711c212b28a7d11704ca012c88a4f8b83ba0a7272bc0750899393605380c9055a062c8a78e4b90922182029c0531c9a018c0308e4a9c9b014c72b805f1c99014e029805500ae3e2a90cc06f243149360879120a493199c0eb524582220bca90fc7bb0c013bce0378ef2a1ff063c03690fea4330a6c071484f8502222442751fb80e248d28f9c18f02b930de2a38c36960f15941948b06a3d3229c43d824ea2a319448a8415b8e76056a8f3c75b05e5477e023842ea3af1cc491151bb8b0243828dac6331f8d45a6328804d0869459e04b913a8a071c44281515b822614fa7c0c6330cae1c747c08fc6a2b300a40289218a2a3013421950cd8052195c07b871b106b20d40424fc98cae1c6c26d8fc8a18b01b48f350bf8c8611ec4884ef980963be2488c0471221163e330858e9fd70bfc7f550bd80ea443a7f6c63d08293f4e3368fd29fab198401480e91fa93fae31d81b89fd3125c35e4fdd85ce0d727edc06d11653f6603691d69faf063c036917a9fab09f4042916903ad3f4e23a83269f9f48a40454fcd8e6611743424fc9a43e10fa7e3c033048206da7e2c03905fa06e27e1c05f065a486a7e0c7310d0523e647c88ae9f0b169c2c54f8190d224a4342451d89ba14727bfc04101153df61d28266889f01ac2274f7b803604c277bc4770115135e450833a89a313442d584d691a7199c031827509b621e2459c66700c61c2c8ef81d68a37196c22e843f11a6457c45989270a353bce14d867521e5235e92688d69d530f9c1ae4c638f7214f43af811a8157196c4948927118e457c8ac84fb087d000e77b80030402000c0fe80aa84ab095435a8c6292730f7c1fd472580ba47ec13b91f2815724e40558ef300ba3fbc26e84550e4a3aa27a4c2e7063d24e649c8fe69e8f08d43144f4587d648c2779c1fb00053abe2ab84349d533f447548ff09d5b196c31891ba9d53196c8624cd38c2e1b9249cc00300d224e2668c6b918c7025411c4b058ce242f2464c559026120fe25091588e4b3fc43e78fdc8d1317342ff40d780ce465a069c67321c100c602f91e8800702ac22a800308f2084c7e48fef1dee3f440188fe68007000c7f840598b96156a018c05b2199000e77b8fef0156000c22a803100b202ac22a8fef1fa2034c90b403188aa11cc0188fc880b33f1c26e915a806319747e88fe1242e1ccc92240039fe23bdc00180ab1fde3f2410780d71fba016422a832d00623f8206bc20f08aa11cc7ee805923d2034e43b88d524923f9a001cef71f0602ac069848301a6000c0558ff11f92021c04484551fde1a247f384dd249245cc8af8329124e056400d91c31fe618b4392868481a7000c10780ab010e022422a84731fba3fbc7f88fc900b619747f0863100620ca41b781590d0e006c087892901a63d24463803922b1034e24f84a1017a09647f940318c621f3c0ec400381563fbc00184551fce3f24758805b011e03b426e924922e6234c194884302ae060c06940038156021c7f784731fc2000c087815906523f247588ff100b6197446b90bf2435000e1ff8fc91e923ac47f881a700b600c4076808f11ae23144648007107e000a055cef71fde035c0558069129607ec7f384dd160a3f42094c12902352d9e31787cd0d0d235e01a91b48a071f3c30040ab9dee140c06b80ab1fde2d9c46b4c378c72105a46bc21511ae13747be8c371f822c160798b04986f01748a88fcd1f95235e10a8ef31f023f1c7e78fdb00b203cc46b4b678426140a583d21b238e1102575c13f08812ae6385921a8a073bdc77a80d701563fbc2818ab909ba3f9a55ccab900b2086458280f31fa63f3c7e0865b126645cc924890b1faa0ca48af8fd9124e19c43c58fd70c5e1cbc342451b8a361a1424f916695733e0426e8fec8a073bd406b80ab1fde083c7bd805916ce13747e28fe91f8e3f6c32e91e9065a1c2c493850301da141c7f58eae8a072c1c575813d06be2ae433883e706b2066417785ef0f5e2c243dd85030c012d9e10780d701563fbc5828ea919a204fc09e8c6316ce0f9c1ac819905ce17bc61b8cd30a2e) (ReplayFast.packedGroup 6 0x1ec041821b0d4e3372a04c2e703ca492418f877f0256049493c917904c5501e85d83a9063d501605d93eea6ef174c9bb54038bd6452aa00c0cd27ff140408153fd819a0a0a9fdc13f0f3a0cf28b6c0cb0bd24c923bdd16d0ef54d9e60c8b8926ce31fa9fcc6f525154fde5989387172d4f169e28248a7eb19c43dc53f389e64c929f8c7910de21fca9f7c1bb27db0b5413253eb900234a29f4c0a1014e06042ea8cf6a7cf1b8413253e583820c7a9f1c1dd06b54f861e79378a7bf1aa43f153dd8b5216d426a53db8d4a1d2a9ecc1b1274949ce2d39272a7af0e8c18f53d58fce08c41d741c9878607243c18320a70f17ac9c35299878a21f441d934f05ba4a6467953d38d92089412553d181764e7a94cc31f0baa06cc94c81809097212c43053cfa79e10e42d08576a79f140421c84e8a79b1a9416a81bb04314f2e1ec818aa793033465350b185d242c29d6c0dd275925664ac9374a78f04ac95753c583660c7a9e1c0c907b24daa9e0d03700121eda9dfc41b25714ef680e87e920414aae0bf80bb25554eee092812b00494ee620d84d0a3170f148c553758b921b3c9ba53b78a624c829dac6b104c54ece0dd8324a76310749be53af87520e7c7a353ad81b600929d5cc75027a2d32548c2eb0ec52a365468a910c514ea63648bb8a74f4df49ce8434a74b0ba401253a1a2920f649454881855a08941dc85c90d9e029c9a78881116a4e829d1c5c712a21fb29d0d27d194d4e7e2ea8180a73b4df4004804321c2122a9cdc04709193d1e8618f47075d4e6615882b7172d4e5e0388488a72b49bc19e53938d4e1d2a9c8c6a70ea54e3e0dd821aa71b1a8c3a8538b85d60eba9c4c4070812120a9c3c0c903154e160a18184a7074e0c60280cb166d4e0e06480cd16e14e0685283f0a6ff011c21a475d8eba18a29bec48d090601ac870537b883613329bcc0cb0bd2062a9afc5d126bd4dde0978180a6eb029c93ec4fb24f94d3e367934ea6e7029c080537184623fa29b7c70d24354db635382cf0e994dae2f2818aa6d30f1c05d8266a6cf032409d8184a6cb0f9c1d74ebf82fe3afa9b1c86526414d860a185e503114d7e1e1812f017606029acc12f26b14d760e18220a6b708cc7c553598836157a9abc62926a207ac1ad53558fce4d4e35a83aea6a31e8c3d38628a69f029c127534d859e1d4a9a5c8b511014d260d982dd06414cfe998933ea68f0a0444288b6a68b1a8c3f04ea985ce3aa29a1c1bb04414d061e182cb039208b4131533f859e1d2a998c7030e0a18a2958c5d5256139361ec8e4c8157115c05550cd88d24332996c2cf26593f2622e8fc88a3b03cc28e52f78cba4bda940c3b525013f3632d8fcc9fab016c7ea4ead88b23ab2976c78525d94ca62e99330a6270b2c99452cd8bb242d2959c62f26252b261588ac8a50713dc95952698bca4b32924c3c324d147fe03691fea387011c8e151cd80b64732086c173021920de0b98836903705d440d409182ea024241cc175107146ee0319248986f00e461b51718ce646ea82cc3b92505198e0308662898f45c43df87c720b10c3e32584c682230c3c0884eaf8c9a3aba91cc47f2471252e03b894aa34701348d1533da22e478c130533b825a0602976c2e7025e4bb299cc1dd23314cde3d187a725954cd62e685230bfd4cce1d982b707e14cc609787850ab94cbe11683c704c2098c05a80af004a4cb60ef8219042e1cdc03282a0a6574ca431487e505d642c2994c1e10e0a4342993cd5d0b7545068a08188a64b062c7258102a647179409e81889f170f947c55321892217142d2531f874a0e6c16a86e104cd4c760379186a63717d40d153198de21d3a972c31f024a45e2195c32b04fd131e022825d03950e4625b84c70b750cfe32392e4867b0cfc1c8833ca62f17a487e8186822304448f3522f80aa48ba757c04b1d5d2d4609e813f16a14c5635892eaa62719643df86869f93018c7e4531180124412987c32d03b14c3625f86e49fdb18f47f6530b8ce21c3a43cc06310f124ce0318932a61300ec31e81b6a60f01bc8bd5175803245d243cc66710f13f1631e8fc495d71c2c8af8aeb239d4c163188414a60709b438752e388de4b8a980c46f107b12fc88b40a9907a02a297fc43709114bf638681b69fdb00ec7f688cd104e06da97dc0550109235e23188d6a5f317ac0c552f78c5a1a1297ad2f515fa200459152f5900e1ffc58052f38ff6302a978c7fb16294b5e56087fb156d147622e851ca36b46d496b82c0a5df0fbc50b52e18c92010c23e92e0a2af11cc8fd4ac395862b2456282af15fd2b2615582b315912b0e5618ad905722b42056d15701594bb61bd8322a56f012495b52eb8ce61c1a374c6490dd14ba630f86ec8e4b023c07584e50e491ba625f86e8a5cf015c22052e58d6245aa971c64925c312fc21852df8c2e1bb296ec7fb18a54b6e39d8528906b015c393862d08c2196c41a52d9894e119c20a493b979e1fec5d748cb9276232c20a52d790d2224296ad20701094b4e13a866100aa0b0444781d6a5a31a9c24352cf88e611c410d52cd827a061a965c6d70dba18a2964c40d08121622963c6490c8e1562962c5f10f52053c2c552c38d461e94222870503c219f2960c8a311754afe3f386b70b754af60d781ad05394aee0a3814d00494ae6299855aa56f0c7495452b58466))) (q (q (ReplayFast.packedGroup 6 0xd06050819b166217ac06489c5138e0aa407c86a5068217549658181256e44cc10c434197722ef43809262867f4e8c0cd83db036a4fdc4308849166203244e38283068203f408082d900f6020c2798bb50d4e510c10f87510efe0cfa1a0d3a3078a066c1ed81b527ee217c4518861111221744a888dd166203245e682830d7e1d9415483fb07be2e84a21813b0f0a1a945e085c70fda0e3c1c68f0d0baa4a2c0c092b70432073414287ef06814a2e4e2877f138e4b2c26290d38ea219c43f04f0d8d7e514c5dc4283878a434c050819b036a4ac414180a725162db42ea8181256e03949c182d91e1a091c778528b85b24e8c06490d30506089495883c507b602840da928b270e2184444827f05020734378874f09e64d9c42493e902064adca05536781920f6c112938710c2222413f81cd0eca515ca1985d5108a060495b821700f6040a945c0c9044a0f6c352874b270e1bc49454283a5624e8c1ed81b5288606d41e2819b27ee218c4b2886111122cc406482d9166217ac1fd83df17421a943a586f10fe60a0c072832f1e054ac69d1819b07b606d415482ad16624fdc2f5944310c61a944b2874b0de21fcc3c887e0a1a70b649d183c503360fec1d183df282a0f6c9e08b8918fe4d9c69492b10276217c3ca836f071a434a9e0c1b528860ee495887f5170d4ac60da876527820f6ca218225055a0f140649433108a21ec080824909e606cc3a9831f0d4e05dc95853c1a88608941569457171231fc69480c906de3ad49e08f02a8af46ac3fa8cf4a82b0f6c0da945728b2089435287530e9613cc3789383282951661ed8b3101924e1c4308849020213cca1c545787b606d415686a516621d4c3a580c9270e17ac27986f110c22ef4424882b09da03fc24880831772451c5da53a39832515c35f81b5172e0ee41e2819b05b22cdc3b283fb07be4b945f08785280630349d1885ca8af06d41e2819b28ae51640509377181a171c5cb80a7180202841dc8b370eca3014072938328b6091c3f6894f214651761ee9378a8b717540c092b705b23bc2a2cc2d928ae06d45cb8765078a0fec0cd83df166e4b945f0940310ba21844a8884920b230048a38bfb01064e0c07e5457836a2e5c1dc8765078a0aa41fd819b07be2cdc9728be128061e14352885d10c230343a989511092171c27990590fda4e0c600824501fe451c0418bfa916b22d4256545585620ab45d65453a4fa2ef2a28c1cd06b5435632590d4a89f34a43fe8d26a89b01b40a9544b8fe61c045de54498be20662a23c3d3114d511635187e2a8872f343fa8bcaa5430f6c06692a09a4b34941ed86f5050146ae1dc905923564d3aa20c5f1029e066237bc6f7274150fe33c87b0a87b2f343fb8bc8a8770ad41568bc8a8731a943a9432b90ba218441d8889065550dea0c8c18a86b336c3fa8cdca867428c9c354318f2e50be29891418bca4502a16c22d058e098aa0ac101282a0a02a15c315030150a61ea9324a82742949c3540980ca01a414e518781d2396a80ec3c305a60e0c1fd81bb07060b4c1e1901ca157495c1fd501f87c20b241fd41c78786071c3014fcb8c3618843834cc18cd61f7244ed0ab10bd06d60da8cc1281106d60da8cc1203e461c7e5889c998322741f9889d19823f2e1d283a307863f2a548c5390f421dfc5484fcb83763f2a660c3f5113b504c0da9429145228b4660889d28260012a14c2c71981227611683c303762274131542798fa1e4c63a542582ee0982a09ccc105920f0c1c183faa81f0b9c1ac52e58fea305a855c85502d933060da90ab1982407c8c3c387198542ae1c18cc09f333e6c3f48f989cc7428ca014e619cc61fa47304cc1a81e06d41e192e5145a28a4a0981bb19820b9c0f1831f0256461a660d2e5034606d49728bf118b60f4ca0794130376073480f9425044219bc879806f00e606642f88ca719721e7485582b519821a946615413836a4b94a138c5b03460b9c1ac8a29145a504aa13c1b525ca2fc4a0781bb042e068ca12d407036a28a4516918700ca021c03580670332323c2f88ca71972033421c813f1dc5461e0dd83c3230d4b96a0783c307f5461e8c390bb07524b92749ce331d2603dc78354239c6638940768e5ca843019c0a9541f9e0624947c8540783760f0c01f803d280d50761d785b9013d506e00580dea8331fdc60a54178fee31eaa0ac82d11150c3618683ae99871fd466150ab8e02179c9fe90ab0fe5504e0a581450786504c8bc8025075e02bc2dc818f013d504e1e181c702560c7aa07c2d328130b540025187816a461a9a0c083191d407e0da8cc50706407a997c03d04c149c60f5829ea30f0f0c0bb80af274a0c7a80fc1bb036a331416983c307f640761d183a51f970c7c0bb90ba92873ae472f80e91e11227630286d9265521b6110821900d2461a0dac3eb03691b4e0a592708caf227c42941b5800a0f0c0da822d05961fec54e8aa10c0a06ec13186d926560e8c4008d29070e4cbc092831e8c0b1b7c9a04603816a09820dac711078608ec17a87fb153a2a8460c82b1281e06ec16a83870d4a4f341108069036a0db4a048c7e836b1eec7e5901b0c6606d4435886d10d222744a189290d06180c30286550cb2195c369877921e6408c80f901d20421e8c19f53fd8e024ff2a08c7a9029e0d72a07c7fb27d5503609d833aa817) (ReplayFast.packedGroup 6 0x1bb2095c9591d6e0e1c0954959870604aa175d3ab027e04ec5bf41ed823a06020cbc5330327106c872412b81fa4d540cb8193153a2a840d18a2d0255064e3fd81ec8257256417382eb07ca0f14191812b024a05ec0bb8d0d2672063c0c98f8b075a42da686c025275a08cca0e4a2d85ce0f141f2919923a63ada4acc3e5035a4af40c7940e83db4d540cb80fd0346330c17382eb145228b41e283e52332474c191812b024a4eb40f642eb829649ea0f6d35b0049065e0cb9355000906d632386e6832f4ef49aa80fd036a07b416e83a905d62f3463f8cc507960adc0d1836d1a0e4ccc45b88bd113e21240cb829d039a4fec19b8d1d026651220cbc1b5179a03f405f819725ca0ba41d581b1093e4ac469293ac85d707b49aa89591a1a3adc07e82eb279203f417581b1278e4cc2686c95926aa068c0f682e9075206c49de80fd0ff60a8c51693ad025607041924959a6aa3adc07e81ed26aa0bac3c193c503da1d9407e83a926aa068c9de81b505461fec17481b1175a28b465393ad2562326c4ac905883db4ef49aa83c501fa06d40f68a9d15422f3463f8cc507960ecc15b81a306da36f499983af117222ec111887d10aa343475a93e9023a04ac09293ad1e0603a40b753d380e60a820f6d35503da3ada9e4c613278907b60f6838ca78f1a643f141eda6aa03f43c1877f03da4f169e084c326614f063fd8a2883db4d540d180fd078a4ef48cc81b503da130e3fd8a2c83db4e8c3bf8783078a18a4346874b0ea21bb426284c32562060409293ad256a0a840f68024a77b4d5446780fca74706bc0d6829ea60f0a8c983829ea73301948bd538b8c961b9a9c1c1e105414d5e3ce87f2a3a70b9c3c1877f26ad46663f391d285230a448cc53738a66174420d8558a6cf185c373536582960514012535581fa0ef4875534987aa4de29a0c7e52715447e2e8911e9d6f330c9a04e93a8463a4c07480f11d6d4b960d48cf6a56317541e293c681fb4ac40cd80fd25ca4d069f58cc4a5cb4ac40cd8cc301fb0e1c07e52b181fa0e0c0d152998a7616ea945c3c502564f928c5c33102d144ce354808aa15b217c42a816a9e1b1d9408e854a94bf0f9ca084a5b94b6297c0124d25a16e175452f4d038f0a462a416c7850683174c1a046f78eca1f8a07ec0fd000a03f44168cc527d603f44168d0307b606d443d86f7044a341c06685e7215a1e441524d1987b6033438085e709f6124494b482d81fa20b4661c7fb198534361e280a102ee4f12416c1b501fa21ec68186f7000a08943fd83db2792329c2f392a1215a222c3c8882d1a1a50049a28c8e9a1b4d149a04d039a063062369c3e70da5340e07e87fb17e12f061739364970b093c9c3487ba73251545f846f7975a1b0e3fd8bcc87eb089437b41a989f64dca07ec0fd033606d4a1e81a918322e24195cd27055a08941ed80c9065506a60cd80fd170a0f1407e81a90d860f6c0da943d044a0ab41dc817107ea4e1c42e887d10764d249e943f5844a0ab49c3886111120fd2361c0fd28310d0609790a8835303f40cd81a9067f2e145c441a9836a03f4a1e9437055a08941ed80c9067e06a4693832ba7f24e1a0d4c0c907b606d4a1e8225055a05c43b283c5077206a4173938710ba218447b888904fe07341ad87f725321fd408e812f1a4a34343d485c70a9634620d4d43d077203241ed8225055a05c49c3941710ba218409d832b1076222416e81a905ca09fc19983410c8e4d543734341855a08941ed828104fe19841a089251e321b241fad2a11a050d067d38fa90d921b34361913d0fa22a3c49187bb1f4a24a4341433f81920f6c11282ad270e21844448281067e1bd4693433f87b60f7c9c380c9044a0ab40b883b9282e04ec19583f5283d093e431839881fb093c07e83c503360cfc35f8bc1166e2e24156822507720b641fd83a3064206cc125834110f533ae378875097830cfc35f824f01fa0f1467582d907f60e8c1e4832103662f04112938710ba218443e888904960ee49508d0699d7093c07e82ad17833064972838d8d4a1f8a19fc24f01fa0f140cd838d067e2cdc5c4822507b60b641fd93bd07be2d341b78b870d4a1f6c3c8938316e22ed62f390ac867f0f140cd80fd049e0e3419f822507b6032416c938710c2212444482810de21d2c3a786a50d4e13cc081808328690cfe1e280fd183217ac1ee82d907f60f7c19f92e4849b029c367824c90ff217c42a8166871b0aa415683fb18322cdc1e483df25ca17ac19fcbe10d4a1f6c8a5874b0f22218c378828392ca1fca127c1b5172e066c59883d927ee218c4b285eb01fa510c35287db0f22512a07ec2830d7e4e8c0cd833f055a089407e8b890772093c4a78341910a4a845b8424f8eca1fb42e387f516f21e145c340fd878a4e8c0da82830d7e0cfc11282ad07b61d9406480fd0142029c9bb82d9270e21744308951111209fc0e6824f0baa060495b812b0432085c353808b00ca3c22127cceb19ee171c1dc87ec81fb032411282ad07b6093c9c382d910ba218443e88491112093407e827f03660734a05424f8772093c43d887f2146255c0c585930fd90cfe9d183c503360f6c14186bf036a1d945e68b3101924fdc2f5885d10c22544444882b067e02849bb8bc10b8e1fb41c787f517961dfc1a0827f0502073437882d90d4a087c3a8807b27e5)) (q (ReplayFast.packedGroup 6 0x3d475e48359be235746a18e09106a381aa78c0f91c5553be33091eea9db190c21954eb8b8616fc65b54e98f2a1e7465e54e787be0f8448154e59c4e396c07c8e66a5d3184497454e38baa1332a6cc1ab29b15386218800f0c5125c6a708971055625baa70c2b7056226ea094c2e90251537e30a86230dd94b7e30692dea9bb170c2e08b0ca9b74b1c37654d9835a085aa6bd07120fe118473b54d58c9210b29bfc64926fd534e42d8188a9a3063c08d54c98c9a1e1a595cb2b2991533e2e185c116dd53361e293a5a1864e941d754cb81de03cc73b54c9965a2cd41568ab6a02309dc1399010a98f09f481f4b2ba98e2cac1588ab0a98f0aac15b8ab2a98b3ae41238fd0906b00a407a8834a987170c2e085bf19d9530680c8e5f02ca3d3aa5fcf951cbe057c7a754bd8bb215b2a5dc36f15d1493e36783b9249d4ef63be93bca9730f6499154aba9560662a5bc32b05be1b3445042818eca0a02a5ac2df0d9952ce09e889ca8770f04a1d46ff87aa1bfaa43c64f0f1131166229487189d31163b88c44a32b465478a54b18c5200440e5541b80ca506c0455241870207749208f8aa95f192c0e554ada346072c32584cca95752841d754a986d23b82a53c32d1dc9529679d87231e793ce638c87151e7151c6a388c4e8c0706f430154a38ba6156aa50c353294123ce1e588f2a86b002ca1a50b780160024070475da16e1d742dd54a1822a527e3af82f2a93b0b7c937c3d524dd0be62f380cd05f1526e323878ca7a30f1c9e8540b8276502a99dc5d3078e02d499d535787ae4d5aa35c0c926494e1e1ed9386a8c743eca3054518be246da622c76f188921fe1eb85eb027621fc0c4543d87be518aa0fc3b1060d506617682e0a82f2f4c1b38be0a827504c1f8540d808e1eda92cd25905ed4f163c887d8a6730eb42dd4f7b8f423dea8f4c7a10a72161a8dec7650fb146ae3d087a524f1458697291ea9ef71e949654f1b84de0cda78bc53b02360eac2dd4ebf8cee4582693c8ed0add3056020915c8def089437b91aa9517048c2a54a2d8c1a51aa43ed4030f2a1bfe42f88a306551bee42e86cd844a0ed441d433f8dc24da2195c2df06d2503217cc70128c10bde1db87ec849f0b7c12742e38c3246f2170c38126710a0608e83068497225c183424980163dea095c6950fc10296a4d8005078203f419f8a2d28a60e2405282d307f6512c1e4812b1832313c6938c7f01920ad409d8369283d04ae0b880fd28324f14a0b80c9270e0edc16f813b06d2217442f883b11460cdc137941e814b0f045169453067e50f4052832b183102963fb824902561bac1e08a2d28a650641ed943d044a0ee407e93c5182a0e2419f817119e6029405391ab1d7e0be48f442498baa1fdc05241b590ba218441d888905ba514413f40a5867e0f045169453283203241ed943d044a0ee407e93c5182a0e243dd817115162a3c9c3885d10c221f441d888905ba0b7c17182e1050209fca0b86ff0df607341ef835906b61ea448e81b504920bdc05080a50146092c0c086cd232e182c0278824836b0b8c16e83b91ad60ebc78b8f1904961ad417d81b51e353c5e36687e9103a3c6c493868b0d063c5aa4dc19b000952668649232a75345543c646cb825633dc5e686cb1a4d04ae09586c7275104ae0958bc8a92f07cc13040b9837a02e2a4ac1bf04c923ce1b388f2a91b174426a948d09a5524e0df8218a9230984358864b0dc9523e04d849c81c7006c00a80e2a91b106c296548b86d20cea443c281252e221c2cf883aa913183c3c454878ee63442a42c75b0f1102e605c8260a9071d8429d82f2a9030bbc1ad547f85be0c12a3ec7fb171151ee16381dd07ca43423b1c53d0ec546061eb93570f3a04fc8c052278fc2489c3f15133a266085aa3cc7e505e20ebaa3bc61d0c461c1aa3ad46119fd51ce1df9452a6af178c9ab547186ce31faa37c6a9221d51b60d581ad043151ae307870ea8d306fc3c654678f521f82a32d3c11539518e1bf83faa8c3124427d84eca8bf06f405c8264a8b70b4ca2cc3bf2895035620080d4a8af141c2735427a146509aa2ac5212721514e1f082cd289f0e241fd544b87be50ee1be83fa982b0aeca1d8c14a88719b43145441808a085aa1ac00901c550ce1f3944090a3226442840d580c603548dd541587ba17ac16683e103ba0df4a0a886312ca0fec1ce839f06b64fc414f5427916e4ccaa11c6a9043d50561be82cd07ba17ac93d8189017e04cc9fdd3fb1f15504637886bf0e95502e1ea889f21460cdc0c281cd017e0a72a00c0cb24d14fee1d49338a7f30f2c999423d847a229a124c39505ee09229fbc1dd24824a940c78f8a86a30d4414e53f385de45f63be917ca77314849dc52c1832616d48a648f3a58223ca9f5c6410f194b0696083f0a7d31e043f1536187aa4d829f2c60d0f1149be0a185e5067649bc0c450eb85a243aa9e4c89910bd4f1e3208788a78b1fdc62553bd8f0218a29d5c40d080e15629add4270f2a1e7468d51879d6a461c78153558cea1c1a243d17b00e2019424352f99e4e3b1c0748e7686470c8c0248320a5cb004c00480bca1bf0f8486f52bd8bd60f740c4527b87ba4be2686d1ad22b904ae3678cf281fb04ac68680fd059e00128e9c445091544f611980b11ddd34961e583f09a1b04ac16680fc945b44f4a2749598c8e) (q (ReplayFast.packedGroup 6 0x382caa68bd90e3a18b44984bd980c624246c6858f1b3920fe3dd8fc084d7140c02e8209040a07d41359555058620fc6f84acf84ea2f7a48ec36d198d23263e787c31bb920fe22e8db11b8a3754707954d00c61f1c8bb862d0e4e24c2161cdf108b23782135c05d00d611547bf41d58fce554a0e9c05d08aa305202ec20d00ba07540e98df283ab017410692050e1608246eb81f51b6608146e381d51b32457c03186672376473c465858f239a09b4194883f0aca46fc70941d380ba0834902870b0412375c0fa8db3040a371c0ea8d990fca09ac6b9827300b647340e991770caa0ca448e8e1484d708340fa8205041201746e392050e16375c6d981d51b32114c56741d58fce017c7e1832d0b1e19540e993031c250176902870b041208143f38dc500ba0b0c32e8d9700be3f0c3c781d70b1e37646ee826d261501760fa8205041237141358929118e017432a865d03aa555202ec205240a371438587e500ba0b0c90b81d7243609b4194883f119219dc48ec5850f7123268af870b0b1e486c19481d704da485c2dc87e50b6616b42db88c90f7219c4492911a9193159422089251add20fe1948209107e24946b5483fa40a1c2c8bb89251af10b0e0fa8db083ab07d420480410fce1f942d685b7035644943148dab0c9e070c6dc8c37119235f202ec1f5040a48146e2870b0fca0b0c02e86770b0a1ee41948db1242e0754136891d1ae1017602e80631be101760fa8209058600041028dc504d624a446383ad074e20fc14f8671224a36ac9828671224a36ac6d6805d1ace019c3f387e50356063c8bd80e10e0e354400f9331094e192c6da483f9b5a01748898d66858707d41028209240a371438582c3107e2f646d6805d1acd2f6690b80631add20fe1d583a7107d0b0e1618acf87560e9c0fa8209107f0d6c43742c3907e07d41028209240a3714135892b11261c2c02083ad074e0a7456782c3242e35e41978d6a858736a46b382c31b5e11dc8ae42c38e6603cc1b682c2959f073c5ec483f87560e9c0fa820906b6000410292051b8a1c2c3f383ad107e0a745678bd9242e09d4aa98d7497b31f9c6b382772aa636da567c1d517b2359c23b8daf01e62b3a41fc40907560e9c0fa820906b608149028dc504d624a4463870b0fce0eb43f281ab2aa20754492829f0ce647ec8ab862908ee36ac3258daf107e36d2aa9c6730e1d554613683ab074e07d4104835b1249481610292051b89553e38d8dc10ce6372a902c1f50412249c13585029193043c46451258fce1f940d584070ca218a2281c20d1c0d09ae02087e70b721f942d985ad035609ac20485030ca23afc31486550ce63754902912525c71f1c70751258c0244d43998e1725c63802281c7e70a0636a46e8865d2422488c6ec871125d5140e20487e70b721f942d985ad0356140c75f86290caa19cc8928de71bd61f1c89a51258c62484434387c71c39234e70b92111bc9140e325864f0a0619746da8db90e4e4492281d20516ce3862135c7e711a6553caaa850304da554caab8dab2aa2488c338826aaaaf555c8eb8ddeaaaf1f9403191bb10ee2354465856523ae1cc430089470f7649746f55553aaaa475c6e84503aaaa140c6e895532445555632d865d1b59140e3f395550ce2140c3845555aaaa475c6f555558f8e1804aa9c71101cd55466d68dab1b761f1ca9e554f8fce1f940d584070ca218a432a86712a9e36a46dd92050f8e36d430092e10e6636baaa7cdf100c63754902954d1c1e1ccc4a348d39be2382c32d91350e3a4844342862d11a61f3c6e848d39b62234caa6ce0925c237f243cc27510f1378e6f98de308b635126f4c6310c5e37a2aa5d1510a3e45a2aa4c667239a551e3869308aa8b090c0db554384863ac2aa0c64d2a3154fe1c290eaaa7b18c422c91a6aa771c4424f852319861b42a9cc65d0d0d54de030856b088554d63e8919eaa6717ac1ed91490e02218c141435187520d421fac0cf07e954c609d914b06d242b22bfc57f24b5223e03182750b1e223c15f552f892e134aa96c70d121148363d48152a2df00a490648cb8cce45ba36ac4a7006a232c36a552b82c63ec2a94d0770fd241eaa93c45b1fc154962da85ab0ab1548e2f69266aa43172c4a68558aa3f17442ac50ab877e42aaa8ece810fd23a128e2c5cd238a17faa8dc5cf030154662e590a8a4134b1c37287e72411545e336844a8d271a4c2414e91819e497a718ce9101ea38c2661c7f919854f361c393cca6b31e149ac451d80ba14729c2c3d527094bb61e292ec8ec70bc43b1517180ea45c2438c06310e1460e1eb91828ad30f742b4520380ea480a5ebc3d717ad54563d48586aa270e9c2dd54c79cda118c73f4f01a0223c0479982751e11404680894c71ff954461cd835caa1f193421a550d879e4c8aa85c073232d4f2e06493ca9c533a4c07780eb01e638a2710c0fb01f23882a84c07508a1541e33d8628aa0b5414819494392865406a808e3b01ea3a5a9bfc4cb26fd08de11b86bca997532ca8280fb1c755416a658f26aa0753cca7ace6d29ea39faa80c0eb01de38aaa7fc0a7249d53f600d800d017953de0d594f6a6ef0f149bb41298a6e04a2a7dc08302d953e6233905ea9df09d4a7754f3a9e6418c22d9074a9ef06bc13154f588b239c2a79c46108ce417275ed165245d2e4e1588b929abb) (ReplayFast.packedGroup 6 0x116c4388879127a0eac1d3835b082a1a9c528879513f9105620a8795155e1fdc553441587560e9c1ad841490f30eb41d38dcf1b76251c4ff86a71f960a7c70e827510f21bcc4ee49479b76373c1d683a70d4a1aa47e5829f1c3a09d44eb487184f2116c438893d8d4a1aa452589338fee2952438c27908b61f943d787b10aca0ca46d88443a41e232a13cc7e51b56199c13c8deb08861ebc3d88565065209ac8e791c725cd110e6df83a1074e1aa41fd826b25dd09e613c8daa80c7014c6ea805d03563514103864504ae3504031912510e1018e69d866700c634f41d683a707561a54348866b0cd20d6c6a5829f1a9245dc197827510ee2f8c56788d50aca1bcc221487184ae350469d87e70fca18a44388d4b04d6199c03187e512661ebc58387b0926734f41d083a70d520fec97748719a7609e61d383ab0f220cbc1ad8279082b1f14506427994221a943fb8a0884af1f9c3f284092885014e13d825700ba19fc10f8dd500a604cc4388bd90802196c02b846104f200bc318953d1d5a24a4493892f118e1c2c8af91d9082a11042e28531092217840ba88af105224f42b8417582e605d469881a7104509e623080570cb636ac4a38deb126609e4300493388c2015c32d89270e16457c0eb921b088209b41948565237e379c49990ff1ad9251e8ee9165128d2f6612b8bd91bc1251e32e894704f3470438882791bc92f664388dd500a618c42338bd9182a231c49486872a7255542298dba982b37543e38631005e119c20a849f23b215040298dd510e22f643f381ab0092043c09881c303761bb460a8df502ee074c6ac4c158fce16e42d985ad08123afc7074bd988ce18c432c8687124e1c2c49ed1dd1b6121c63e78dd484af375413d893d04ae1f3470642579baa095c13d893d00a61f1c0878db117b221c45fec62f1c1921c62309539125e20cc438915900da35c249ec7c70aae24f25eccdd504f61f1c2dc85b30b5a16dc0bb9326927b19443f2878d11930c743e3c1651b09095e02e82571a8244943398d490b6619440d584070b5a1f9c2dc8ebf0fde352a12bd12500ba19fc10f8dd517b21f1c4648dad1bea015412b827925be1d142658ded1ab211a407b87cf00524b5430048c98f8e375402e867f043e2f648928651081e101c3f385b90b660e9c2d683ab03563afc1ad8e0904ae09e498092df05b2132c46487e10bfe24f45fe8e0e927b24f46a880f725e92ff602a832f128e020c57747c79baa017433f821f17b237c489285b30ca206ac20385ad0fce16e475f862d0caa383c6d887c7126247725ecc71104f22f625efc1651b052f6620786e70e263822575c6f317f927fe52a87f514a1014e0298dd48587197402a8aeb124d074e014862d25b1014e0e9820704f6164402987ef058524f66d78dab1b5a4c046da42c380a6074c13d82c3127a27fc02a894708d2058c6ce873f1b2924f64ff8279127a18b4521c1631b3524f63e386590d06249c385893d23ba2f646db493d8586015449e49ff8f8e19643888279148636d46c58db70c5a2f64343892722be198c4ff4bd988c227fe4ff8dac94871c4413c87c70cb201548bb870b124e058c6ce8d9b238211844ff8d9284f31f9c13c49ff8fce4baa373cdf11bc2382c339912484f701746a1427984ae4e2a029c1d3040e0eac1d3835900ba014c6a182c304f219dc13d427980aa10243f387e503564494314862b0c9e09e42c889ff0dce1ee24ffcda11c3e1f3498746e780aa1f942d985b70b161ec43dd930f1b2d16460b18d9884f3381c2338de080a7074c10383ab074e0d6402e8279224a09ac02941d988c2119c6ef405380a61f942c886e71a8a34ec6a58d3f065a1ec431887bb03b11b9e0b185918fca36646d08d931b2255543dc87b10aca1eec22091b92a7909e602e82791a760b0e0b18d8a84f3017413c86711a9609ee0b18da084f3017402981d3040e0eac1d383590cfa09e41968d9684f316cc2db85890caa486c38589270c1a081c02e87e70f661eec161827b04f20b1c16786e702c635146a48d470c5a1c4c34142c380ba364c0b18d4084f31ecc3dd865524361c2c49382070552017413d82790e220b0c02e8601148509ee3dd8d391b323674230913084f3164413c81631a9109e613e827904f627fa521c1631a8927fe37a8bb518dd16465f187f717cd0b0e70384611a85074e1d583a706b201741d685b30b6e06ac10f864503a60b0c32a86950d2219a4336829f0b2227fc6ee8dbb1b9e368470e832d04ea2f943fa8be693ff014c1d383ab06b227fc52183ad074e0a7c6e08dad1bee0cbc13a8ace94870eb41d3829f1486362c6db83310ad62b3c37a8c76948745dc197887711aa290c6ce8acf04ea3632567cbe50f262f7a521c32f0ad654dc63b86f31c1527fe1d683a7053e0eac1ac8dbd1b52363c6e98dd9066a15ac5674503865e1f1462f87fb19090b0e0d583ab074e0d6402e821f0c8a074c3f387e5224a18a420483ab074e0d6413582c30d5237546d884090b6616dc2c88d97065a27fc50687931c1d0b0e2d985b7081216441d583a706b227f4521879d1bba36ec1968da084d7350c6f8845b1bc1074e3f387e50b6619ac3dc92c90c5101760fa82050412017422a850303a609ac92983ab074e0d643f285b30b6e55542c482c30f661ee43dd86711baa37c422e8db11b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc973843f010a02ac02980911b7a35fc07a81771aa9024601581f303e207dc6e2816301ea024469781771a59024624885e10b8a1d944578829244a42d2029c4610cb6015c8af843f09224b9c2f085650b8a18bc200805301221f340b18d35115e20a46e290b50eaa03d40778491115622a446d891311d212b42fc94610d7e1c9c37886ad103a2a8c5498a4d0a4a1d32048cd331bba4c84331885902d5014e3f2805280c718bc230865b0fca2314463915f12524b9c95991a716ce15946ee87bb00a719e43d7402b9b6209ec2218053005621cc463817504de110c015870b124e04342308053040605d4048894710ee20cc02a916f0cba1f9c6f486850e22018c9598d6305863862031c44300561c2c493810d08c219743428711234e1eec02a8053040605d40488945128e21dc419916f11aa232c2b2806305ca1ecc338837911a60c3c6b042e58fce42646b282c384ba4e2a031c7e70e0e018c70e409188c236fc04882e482eb110c086846100561c2c4938053040605d416182e5a4163732161c0530406110c015887710661c2c493810d08c205d446a88cb0aca01548b789470b7216cc2d685b705860b94704830f264d0b963dd9125086e110c029820b06f206ec4ee87b30c5e1efc33e8fcd21321ba470242c388862ff48d341758fca0c5ca438dc50f7624fa086c02b0e16249c221865d00a6080c3f281750586103c0868317290e37143dd8dfd0dce11a489a410da24a194420381ab17fa04320bac1750587371432e8de108ce488c90889470e22382c6f893151c1109be3f283170c9e1e342a08de103ab18c423391d882eb13cc3f281d50c5a05d418b94871b8a1eec398860108aa20f470441d58cba1f940ea8317290e20fc6e241d585860754137846f1b810b0e9808df084df075422a846f128e37d20eac651075a0e842d685b722a224442ae826710f1043608684690d0a1cccaa7410d8fce16e42d985ad1b8637b47018ebf0ce6381470087bf0e3a1a0a015c0550886014c101802b08ce118408641758c5a18bc70c8e03260237e2086cdc50b1e1b9a015c44300a6080c3f28dc500560c5ca4387bb0122043449f4091805e0c52015c05500a6080c221802b1b8a163c90b865d24360ca4917826d082a04340488e1b1aee07546fc89250586367a086c05500a6080c221802b1b8a24bc419916f124e163c90b922f04da379c6b68d57012604343c78d9100da07544598dde821b379c3f3930b1bd5024602a80530406110c0158dc5082a24bc419916f1252231c4968de9245e09bc90b865d24360f4c0d3836507fe00bc98291d9186e150c97d817505620ab4048892305ca1d543b4876d021a125440f8137106e135a086c6af07760e62048c0530406110c0158dc5082a24bc419802f25f603ec49488c700aa37a48ec85430a8a30dc98283ff0f9245bc4a0922f04de163c90b865d2436069c1b2860909261a1c35786c1114a1de416f833b0f1e05ac4298091021a207a19dc443245e014c1018dc504de0d9432e805524360f4c4978833005e4bec16f82b101f60ffc8b789290b1e485c0d3833b026e0b0c40f883911d213ac685838919591abe42b881b02d604dc40f4687892622d435744159bd2197434287fd0d0d0c5631887e5062e193c3c694870a821eec20b909f2a7100ae02982031b8a0154221865d00a6082c2c78835082a380439980fb10620c5c18a8e1b1b0e18bc0158685240e4bea418c0550b1e485c6ba8651080e197490d83290fce16e42d985ad035624f470e8ebf1bee20c48b78d61061e385c97b892722be232c09f8d9d00da21c2418c8311066457c49788cb0c0215943dd87b2927b01542c792171aea44943f287910f1e19f46ce807110e235848b78833125e4acc3008e1b0f76521a438c055061e024c70b912125ee043c4978d87106600ac0424415906a110c90b9125245e09b432e80552436014c3f28671127a275c8b7841510e2251c95989dd13fe0c3c6ad89fd1ac527fe3f28dff1c3227f6399921f290d277632887e7062e06ec70c8d6309961bb2438c44300a6197402a921b242e20d48928671127a48bc13689d7082a249c8af8870882b01548b783291af238146b2873301f602140158d89062a0c3c84c92f7124e457c4658565027e10546d049d78cba1f94418883322be24bc46580e70e22180434287bb0f2e18bc4eb8e1e927b44943388673242e1f946b78dfb1bda1e3c39980fb1b2624f4419892f256618046fc87bb13af0c5ca43493d80da01548b780851ab200ac049924d1b0520d602a858f0886485c892922f04da24f4497883322de382c3398671106a35bc6fd8d590f1e024c7ec8d92906b449422180550b1e24f44938e0b0ce219cc917826d00a6082c02e80e70e72485c70788351ae21e3c0498fdb1b2d24f602a858f224a110c029820b127a19c4705493d928e01542c791250ca21f9c4eb8673127a426439c930c93af449433e93011c2d251e39392f6927b4494917826d0cfa039c38887c30c0121e618a91a290e31e7446545038fce0eb41d3867323f60a74387444380a6082c703441580da043c8f940638fca1ebc3d885650652110a029c05300c6381a13cd12f23fd018e6ea820700c61a5433583ab074e0d6c1d083fb1c1e140c6d840638356191412b820700c6375402e87e70fca44943148df104f2) (ReplayFast.packedGroup 6 0x163e31086130dca186c383858e8c1300b430481a1142d18de2f685868c1300b43fd8a548b8b10242038525090516463c687e28b1f26e45558a750de6032ca5244d7954e1b1c53344938926298c36789ca89271b1c36489c283b3076481744438bda1622205c7f914750c5e1f09162858b101c2068058858717b42ff426f8ad63a92135c70d22a500b60168455062d015e1208ecc805b101c20482c329e6110c135861b0032102c312840d09ae1c443a087470e761a94304802d0cbe082c0fb85c507de09bc22d80572006419c333827523de03d40778ec11e3a1fbc835817f0f5e45ec2f885ba84df1c4420480190022101c82e900720ee41e402a863504ea19842c786ad23de21cc43a80f501de24dc4498ec51e420afc11d87b722f6066ca9d402d8886101c20482c329e6135c3a386090d4a1d043888493005a16440ff85c507de198c31b845b0c7a41dc0dc824310d6224c162826f07fa03f231bc40708120b0ca79859103fe1714331844309ae1d1c30483ef005a1d0438890650c6e090c0dc886b1126020c1624591858600b42218407081253cc26b87470c121cec3a0868708b6015c80190650b22419a343c409080e4174803907720f2015412195470b1d198e17a8443080e102416194f309ae1a943a0836505fe198c22d826e8cc7184c31284070f1241a232fc2c30812101ca938fe68c130b0c2048407204e116c81745c585861024203904d08b641222c8c63704864bf42c745459d061f443f78e868587110c24984550586149a1fec7ff0ff22aba161c4d70e22184c2048625080e10342c88e710a8a1d0439d8e811d06197c35685c505861e1c09790e48587101c7368e810c6a127c1fe82c32a3a3a14557896915021b443b389348b8b184c3128789058654747428aaf15021dcc4fc459189ae1a942a2c409080e53d22a1c6210c36184c3128503151a1fdc550450390061fe455544d7892611542968442892b02944c44259898a096405e4493880e102413584430777102c20683ba8887102420384431cda39c422b8e7688871024203844308be119482e44438812101c82f845b20e1105616c944e877717f41ccc5fb0b750cee3868fea862f0064008808a862b0ef4a9f42e58812101c29286a709050b0e2e893aa84f7262407e89f084df184c31287890812413483d95290f962aba0f3c5212711079601e939a83b341042b58f9483ab010c49041d38ab649b42ae41c18c6e55120bacd150ff632ca086c7f919c103562398ef480a343d402840ab8cea1c3a048c9970d8e25fa042c7010dea335202ec1d91a82116469f4053834e0352028c7e70ce6140c39f8706805700ac028845521ea05d2028c053005607cc0fb827b03ce02ac6e98df3062a0144325864f038a070c6fa8df905ca074c3008929118e075461b8541231a360a028c2c303ce00ac0fb8053015637cc31881f11b8207cc6e9827b005e043402e81e504de070418b833b1bee4844494892f118e20cc982808502c6127c02780511b2602448f08d6e86771f9c3f2916b1b82374c1d083a707f60fbc4bd43179bea1f9c2dc87e50b5a356426a86d5048a129c6fb89c322d509be02e81e50156014c6fa81e7005607dc6f9863103e237043f387e50356072ca5880450cea356436a8df683cb00ac0f88053015607cc6e9827b075a0e84137826680bb00ac0fb8053015637cc0f98dd304f6079c01781f100ba1f9c0f28929118e075498281630a82127c0b28d930dda360c9a181bd2319079618a81e500a602ac6f6802b03e237040fb8df303e6374c0f3860124220b946fb81bb0e72435218ac053015600ac0f88dc103ee37cc3f387110e3a4d546fb42e58fca1eec3e694871bf10b0e055805304f600ac0f88dc101ea35640f98dd304df05dc5ef40ab835600ac05581c3038a193c325867b03ce043413d81f303e207dc2d685b70586371c6de8dcd1b920b9413781d285cb1f9c38887130e0e372a161c1ab005602ac0e181c50c9e192c33d81e7021a09ec0f987e705ca0c5c1618314862f00ac0fb81f304f606ac055864f021a07140e182e50b22375a18acdd51486074c0b18d9e83a71f343008929118e30dc0e981631af605dc6a642e58b5a16dc137c55904dd0b0e38887270e3a1c1c70b426f9baa46343e341e79bc20436029802b035604320f2c02b03ee01740ba867b224a13cc33d8077243905d60298df0821b19446f880ab8fce1f94204950681230eb41d387b70545014e02e80531a85018e3808bee80a7014c01581f71c0d014e01581f10fce1f9432d846100a6101c328912522d619e4031809125c61f9c8e086010e2202ac08691351c024c3470b410d8fce37249868dc281571ccc38d8dca8123018c0158053224a19e40f381e508c2196c493915f25ce15940488159021e1f1a048cd970cc6383a031c02b03e63752029c4610cb6015c01581f303e2014c0488dbd1ba2376c03181c10376475c0178929125e231c4199305010a127c07a80ef1aaa1edc6b5409180a6378470688c900c7193c3f294870f1a1eec2a0953d213e0752029c4610cb6015c01581f303e2014c6e88b67124e457c973843f0aca37443f3816502c636046c8890f00e6043c8cb815923fe4fdc0f28d6d0e1e13946f34053805607cc03184610cb6015c0f881f7005e07549828c370a86482c493892f22be)) (q (ReplayFast.packedGroup 6 0x27e43c8838106bd27e64d083dd144617944bb861d002e00743f987f7145e27e40708a1b21c2032c77184db1dc927e62f285251436284c06593ce93e31e744c74819833a1fec170c021002e05540d889f7103228dc4da8993150e0ec41e7950d214622dc1f882b113c20b8450789898f3a26224f3c805155127763fb8a2e93871fec4f3492593ba003c010854102621854313878d033a270c4928a370eee3dc24f1c6a90fbd24963fd89b513260f3c1b8861d002e17ac4028aa913c6283c4928133027a2a1c3d491f5119244124f1c13b280621fc42f80831146294c4c787911191277609189c39386279a4edc5cb0bfd275e4eb89db1ec611947ac49db88b6117c7ad49d79c86390422b8e449397147c2ff49c7a84e4de24e1c7fb13ed26e6041816e935f27344de8771139d265e40387fb153920664fb8371146d204e4098a37101628ca409c81310322ab24c7c2df291526261b3949c930319b490945118a26144427e8b1092ff3a4c7148e211c7203d474a497b96461e54576496992d2393c7d081651e7d25a64b48e4502c63d4a4b4c16102be399a4a3c0fd1611251615193a3106125063d492408f2f050c1b5879707aa42ba49fc5c7115124f62f08501087213ba49cc49109f62124470882b01fe12ac274807b081e4bfa49bcc83126e1fec62e4937926a068463d49358ff2320a499c53b028e162a497c13d1f2924b62ef93ca924b0f3c8568188921f506c77343319d22452212dc13d285d094e129825b075d0cb6198832d20010cbe7ce832f1f1123c605289848a33117428c88f12485242e11690d10736098a46ac0710899234e35886730c51232e8aa85530f19232635187d8916b1a943a848b38196124427d9316915f17b491048798bbe534c2fc48718d66025c24e401180225382435c01127b1216600893a490a30044a66483f80224eea41cc011277920de0089364906b00447bd4833802246aa418c011275920760088f46903700449d747cd80224caa3e3c011266d1efe00892788f6b0044998478f80224cfa3c4c01126a11e1e00892ba8ef30044965476d802243a23b4c01122f11d9e008916a8c53004431440258022009211ec3bd04791c9688286170939137e26f8f3309ba41e226fc4db09be3c8238dc06b247518be32c862f235d1c36021842e8dd31f9c31f86e48d5b00ac3568da31aa6091c6e446e7811600fc0c046d580d647aa356c02b0daa1ab46d246d5848609046af46d180560eb41d0826123c6198a356c2451a9d02160428aeb17f112e6075840a894b18343d744a38a661562250c1810ab61574023864d097210c2205c2412369024600687b4805b00b40488ec709423b02048c4a5094e417a016d0811d9a128c832401181220044016840a8a071ea4261402d81220044016850287fb0f7c356437786ee44a20f3c3e105924342016c0910022079c16b83bf07fa1b441c4944f07c600b43c887f913c626e4a998a748da351cc0f346c985b2512a356c3771fb918861ee93228c370b641c4927e805b00b428193450d590ff604883fd0021184e0b883dd1709150e16c875083cf150c016809100221ab430d86c90c42184c0f386ed05b21d2a364c09100221b242a186a307f9150e04885428d9300b404886ad0021198e1d686628c37186c04880108c37102c310861b0e1e0f04a2983fc8d8304c40c046afa702543226bc3bd09ad1ab63fc8a548d0f0f04a29440b900e102a342c5db0bf1199e372942c8cc700ac131405d80ba378a330c02b075a0e8416482628cbf032ca304625a10a41c4804890b1f610c5e16483168b8b05947a044c387024a92204c3bd08111256353808a8827048ca98440d90b617e2204c38507f5101e1ea887c84f70f64a35423da7ae0fea0e5cfb91f2a3eb477387251d49008ea86813d2159007e1558019844a033c9d040118022130c5504011892a184c00883c1033609ec17a8407138e072c16c80190046007c1b4944b1409007e16c82f51542171430986251e96007c8788a9880470f0424a89c713120ab487589da803326bc0b88aa1076e0bd42e2861300460064312836507120df454c8789140a054c3b882df07aa04ec1838f9b1f0e08f444a4407892a0b5c13d82f503360fac3098625080e174c206801f0f124eaa00fc19b135e26241e08019003e0e24a29943d13b6037c50290ed019204eca54440784760bd44d7898915421c442e286130812008c00c80110c4a101c00f8a7b0f1a04c43bb93d11ea23d9c7b08a5b0822104c52386a71eea196c342892b11260afc13680c901be3b6a304c8510605171608e827b0246103453d458f8bd205c429893632a191036203840d2945135e1bb8938892715ac7dd43bb8d461d4a172c3872765024630482e501210b1616490dc812300b41628933058a02443fb87fd0d522aba162c02d0122292c55587f50d522a9a048c6210c36184c20484070c12120c28f85c5058a26044c783bb0e0e1b9404886f31c2d0b1620384090c12120c2e2851f005a188430d86130032004400f83bb07420eb401587070dca0b1413180bd033a038426b84930b1d135e0158da51c22385c6af8f811b910b1620384090c121224107819d0c1217143108613080e1024241851f07761b9401583ad07420eac00c8625003e0384704858f092609a40bb82c5063e1e343f187f509ad) (ReplayFast.packedGroup 6 0x4f024c9c3e30fea28ca4c2c9850ff627040ce822513424e1c43088892542286a4c2c7fb13a925de4c989850ff625da4c2c9930ff206844c249b3833a2a724d7c99313c24e1c4da49ab85be20ea197c807065d267e0df942c933b20e44cdc5d30eda42a24ccc7510d621d4a4cbc0dd01b6009441b941893231a94167898b843e010410c497585da4a7a4b9c55721f1056e334815a92df1a849f4496b8b9212442d24933812e12d489d49258a664b12479c2cb21810566006800902b11b567aa815f1cd1094e0158252802f0f5400b43f588ee1b521a8c3a306a10abe15783f48587172c16148f18be224ca438c3bf203d0dde1ef83768947172c25146418c8254d2366c3a50d9912ee25d88708cc70e8433148b18db64dc23e6c6050f9915a60b8856890fb0ec4479481b87724d3a409c3db27f91e5e1ed8bb48e130f7ca1d432b87aa0caa366c3ad10351a1629b855a8c4f08b419f4481855a1202312c9e713b902b601980ad036d18761b382df283d182e2ef8e4c8ba30c641c544958e721d141504481925a032442544798eea1dac30541b1836206ac1e1831e87e74a742ff43e390021fec55643918bbe452a196c2ab07e1005e0a19430801f005c007801112ee0e441c3832c8723005c0088977065a25dc134880713090cb6400899084ef09f413b8ffa802f003c0088017065a28dc1c382690ff228a2197c7f9146d0cb60078017070e09a44cb41cb83962ab440b8aa8839720344088aa482bb121410a848281bf0f14a8d4017802e004451987f5146d005e4008016803b14143424017801e0d9400889cd002e26cc1e79333116e26cc1e790a326f229ba00bc19d10262a52007c92528da004406f800f1466284c35387fd145d003e06f892529b251b400881ad001e0db41ba8a4f0d4e11e42408991154a00740e5801702ba3fea0e5d02d02bb141c5374017a2e6141c819400fa9b251b4008800f002e022c353801d2031037ea6c800f002e480200ec01d139225bc15c898a803b25dc51782bb138100464b8801107060072010c02101be0cbc7c840df866a0cb47fb4021a0460cb47ce401da9b2004450481ab140a0e6c0d8831f0c4e0f7c30e87b102ba0f841f18623035a003c00b8021003a054c0d0817701be022c22a86a708f2120438488f10c4a072c3ff84df02762dd20aec011140a0f841ef89bf13a60e0c504815d055a25d20aed4d9001e005c24a89d30c4618743848a070dea40fa008ca0507c605741f0899b133200444ce83df0042005c0a98391055a25aa1c8c3e307be267c1b481ad07e63fdc30e946d1f22408419a90230fa247520aec011140a0f840ae8391137505764b88021140a0f7c00b83e302a60f8400e80df0792187431387b102ba26fc50589e512ea0ab4064837307e63c0a0aec1ad0ba2032436682ad02ba26f2366cefb1e220cd476f45d182e226444b9896f0f2a52da1c8c3df07c2274c4e8817107c6005c010815302760e44268c85d25790e461ef83e113a60da416f83b50792225c41d928107e63e420aec87d1399004650283e107be0f8c1e48011139e27dc4da8a0f13c208941da817105be20ec42e9387132500463fc801104d228141f083df07c60f244e289ab140227644f682df02e21b3442e940280231d9450283e107be0f8c1e489af13d60044a6f815d155a27dc4da8a0f13c20b7c0b886cd11421ffc3cb89fd07222a1a0aec01107be0f841f187f5116205c44ff89eb0c4e18743d88765079206b400b802113ea277c16f86cd10ba1fe44fe839102ba2a140a1879d270a3e3c1398f9c872317441d38533094617b41c84011802227cc3fb87fd155900461f183df07c20f2400884d113d21fe44fe49ff94161dc44f249e98c461874291870f0e9d22c64d987711339134655688b10a461ffc4fe4011941a13444f587650c46187430a86270022128c4f489f7136a283c4f08a87076a05c42f5822523061c0453849e98c4e18743d889e90d9e42644ff8a0b0f3a2a12506c9eb0b962832268c9eb0eca288c290841b142e13442da81770ac1288e5118525141b27f43fc8a0c9447189c30e87b1116227a4367909913fe282c3ce8a850ff20b0c4fe49ff8ee21e544f249e993fe27a2458caad13ee26d450789e1076a05c42f582df0f2a0894458896726321fca50bc52126f528160d08a05142e287e3fc87f51529285e50281a114232ab43ff8a9c941b1ffc5564a05871228141d083fa94130e0ca364a058782430a4ffc77114c927ae4f58aad13ee1dcc53f49eb93fe27ac3b789f493ff1dc43bb8a7c93e727cc5528771155127f654a89ed0ee22a724fdc38927bd279e3fd89e693bb277451b49f98dca53da4e4c2b7057a27224e1c79d24dd09a60d0826892e30e24492c1ad001e005c0d5913328d90b86292938c84d306744fe892504d21fec53f426985c217b489689fd13f217fc29985ed0c46187430a81ad035e005c0d5801d138627ec2ad817702f2038488284550a3e11dc372849d04d216ec1d39477054e25c416d8d3d1aa635a46d38fd51b9527f617085ed124a28dc50f85cb0bfe06744fc89dd13f7187400b8525220927e62f680170042499c90688ae9387187400b91189033064c0bb914c85c3067417089c3033a0b84010801702aa06b440c89a1144604f41ee92bd10c2217c431882b114620a44b289f113f6))) (q (q (ReplayFast.packedGroup 6 0x26b68a480cf0e02497a4d4c7f916391bfe37f914a934f4d14351875323661d443388622934b049c0c949a385ae50f24cac64d085926363d483fc930f1a6c3a9498389fa17e24bec7a50f4206b24bcc2330f1125b61b883cf138d23e62f8826903311b1e118822f24a1169635187e10f0e451a200c0b1016e00921ffc3ff0ff210022bbc5d3215110062bb83ff033626dc1ee84008aef1b1c1ff440192da26521ffc40107fd15261ef840488070b6426b43ff8aee2a7c1ff8577153e1fdc54743ff8aee2a0c1ff8549033626b42f5840314060f7c2028a9706e61692202c3c10829100e0b88577080a100c8a5836f06d2217454b89ef127e20b453c45498aee260a1ffc57712f215dc4c689ad07fe29e44be854887ff15dc1ff898d135a174c95c85770ba6261c1e0818107ba23e42bb8987277e130452280831362140453543ff8aee261c2bb811d131a26b42f5854914f204bc4f7953114060f741ff88f994ba26f453543ff87ba15dc1ff88f906fe412420d8a6b148a14044ee48f98aee2a7c3fa8a968a9317ac0b88577153e101420185c711f20ffc20285c70a9125e651587fb153d25b6539850513c910064d1840112da04f44bc440193462694200897983361fe44db44019346100420285d90ade20a448b8979100e28e42e185f90a0a28724d2c401080a17642b7890510ca4af24d1c5770bc626344df89ac931b15dc54f85770336260e3fd8a2a92fb048c2d24979900e25e24b6c7f90d8f201c51c45a593de15dc07e89868aef16942bb84050802068451285e3033a268c1ee86c68b4b15dc2d281a1142a25f450c896d0a1625e24b6c1a10aee25e40d08577033a268c4b68a1c92fb15dc0d085ed12fa4cd4518497d834215dc4bc8a1d139e23bc432945d138125b61ee89dc915717b48db41438bca050a2bbc19d131a27642bb897d12da4cd42f688ab130515de4ec85a5080a100420189a7147a269451f9335079e17ac9bc80cb0bda218442f8a41105620a409e84f10fde15da4d3c9d90b4a020c4d4850113c2269c29189b09353276452b89a9266a17b44558a6893630ffc20089ec931b20144c685a5149226c42808a6c936326341e88a6d13ba06744d8490191b224024f6ce7720e2472c82f49eb889611343068009086127a621884a293cf01d488249d993b206742d289e7134a28fc1e889bd819613ec4de49e78a160f443fd89e5936e277453949e1879e27724efc677064d277606589bc93b31fec4ca49cb827e21f22d2c5a5139606744db49d58422083c24649cb8ff6272a4e9c2e714bd27462d785b11031273e2f3840108061bcca2b49cb834216944e0c19d134526f620084030bd243f40c546c7827a4c8c42f88290add16964de85a509e6147c29285eb13821fec36349c18fee29822d2c9c5137a05c420284030bd6169409e89c114ee24fc42e927b1306032c53449c1938a169409e85eb07ba26f40b884050b9617fc53485af0b62273c4b589cb130516962f589bd07ba16942e485bd0bfe16bc2d889c1034220643fd8a18939f206452c49c1937a17ac1ee85a50b8e06844e049c58bda06aa2d2c171080a100c2d28865031126f64de8a890bda27140d549cd8bd61fca4e2c401080613cc53989950bd2032c27488ef10ca49ea4dec13d0bca1014200840307ba4c8c430885f105620a42bb87ef14e6271427848ab8bca543442f882913791b1e0b883ff080a100c2e488ab11b612a436381a11461272e4329378939317344e549c5819626524e0c7fb1441050e0a1856f120a21949b049bf937a24144328620937b1014200813d0add26ee2f89266936b26d406680c916e526d660380cb167126ce75b88071d6e1fe43ff8cca935f1db40cc49a1961a13dc58a499d81fa2c92176d377025e0b9c1e2837925160c7c0158bc1012a0bb43c4812885db0b9c1bc928b0da60092022c22d073a0bb413188f3008a00924cdc4b12342449a4cbc2d5037621b24c9c3bf082925c635185210919251e248818b10ba218446e8849105612ac07f845b09d124361b4836d1865234e6228c4d1a1e1ddc694483f858e3e2a41cc4bf29a920de11282ad1a3120d6156822526ea4d2c40d4833928e30e2418c233013d1dee40187f719b90c06180877b0371003e007899c8f9b003c4cd47c7801e265a3dfc00f11a5095e00782568ebb003c3ae47b5801e20fa3c7c00f10711e2600788368f0f003c41a4779801e20ca3b6c00f106118a600787cc8c4b003c3e34623801e1efa30ac00f0f690f8e007878e865f003c3c44269801e1e1a0e5c00f0ef106c6007876c835f003c48641ad801e18a2012c00f0049017e02f91d080331c0400c41ab8b9e17fa007c625001e06ac4b8832e8357003c0e540118bda4382007c1a1001e09a41f1400f8022189400781ad279a06ac1c183e2835706bc312800f217605dc0d840118c4a003c00886250c4618541e380bb13f10046312800f035e004485d81aa930b3bc47f68f048397287c50841ab84d2072a008c625035e06ac8fb801087c7264c1f18a36815b023c05649778bda4cd2312c977059e1894166897792ee0b4c4c286248397072c5178a37101228ca4c2c2d512ed0cbe197946492ef25dc4c281a105b202943fc8803155126164bb82a9130a27844e7822513c20cbc4d989af10c222249508a70930b25dc154832f130a) (ReplayFast.packedGroup 6 0x479c94d4a639476038c5314a778c3218343c64a75a8de1f62539d2bf116129c6299878f12fa109ca8f4a6f8ed23bba536c14d028e1da453540b5816a09a2535c147078e09a409880af030216ac04f4a69845a0b1c3014a67a1ea47ec8684a5f8be2036c52f876c94cb28ec531d2290261298600d8a5f8a76494252ec0b5037a0992301c3c70c0528be0578a2e94b701ac77b4a5985422fb252bc99f0c29295611682cb04c1294e282850d192d2946282850d19cd293e3fc8b64949b1ddc3b78b429497292c5c788151719292e407880b171529263fc88031719291e3fc87ff165129163fc87ff171d23463b483ae8883248c468844094871fe44018b269483201c3fc8b02947f01c40124a3d9dae3b7c0af8e32947700540048130947318543a74a37814e212a519c51f08361212518c0cb0bd251743799462945f02d401249a58a6e26920b5c12302d528aea748c5894430f949424a1f8cf21ee250ccd1f18ed284ea34886c941b23749ba49c78c461d2a427c6112495093e1dc8225049d168e2d1884e87db0b54a49433d9352071c509833d07da0aa44e38d210a46068465f82b7178e1b84a1c88011a45271e15e82bb056a32fc5e38c130ffa51cc69143ed9352284c19e83ed144232fc5068d2107a2271c5c188011a463404065937910c2428c42488b708f2336435182e9178e25b49998c4906ca0db43f191b30fc231e43c1862507c528365098a21100a32fa1f6ca13182626a41f683cd14322e0c0648a0d270e200443090a31a46212444488b71a0254cc95084790f220e3c66c83f10d460d943f04a0d942628341f64a1994260fb419e81c70bde4cd4506c8051a410fb65098c13067a071c4d48cbf141a2e0c064938710c221241f685231a02006423c8bc719b21b8416b939087db284c65f8a0d1706304c4d4938710c22124064833d038e348468080e501ce11e48c8851f19b10cf650981c7135233c45108cbf14320af415b83ef05620fb46908bc718262004691819d170617ac68080cb28ba218442f882b1146518437887ef28f631e409d833d131e07349e68c489433284c4d48a21197e33c40e389c717060f3c50f8c13100a20046908d231a0217ac27d80cb28ba212c9928861014e020c4158bc719b251841658a18945323742554a1f9426271c5c189a9143e33c2512c2cf1331288e8c9927c909713ec065884a944306840e34a1fa70e218441582f91a012876041850101fd286e3f2912a94331bc41704a1785aa451a23cc08327fd0ffe1ff8478904b0ffc412400787fe001a491c3ff1245208e1ff8822903f0ffc40f4a15845e1e22509c7fb00c5273e16b89ce94230efc16b944a93470efc4d14a0f8b8e1ddc17b4a0d833e071a505c5250775018e0e381a100c5282693d8a079c9603fa425c84b24f5018e4e381c713522d744fc80630a46281c1748bab07ba17ac1dc8ca526f22174431895112ca28243fa8cbd266a16bc2d88819195e171c50586f10fe61e4446487650fda1afc167914694170b3c1704a0993520f749bc886312ca2184415884910ba032c1748bab077217ac29181710b9e32340418501264a03fc154823f0142090441d8fef05ba1fd465e86a5116a1d4c37887050fe613b40e58791091e45f48a884ce940f071c4fc80630a4626a44e38b5d17de329499a8947175628161568018928f1b8405d927280c727e44d489c716ba071c64c85c900c60f742f587f5197a251c65280cb26f2217443088dd10564dd4a308bab0de20b2c45a49478bd60f7464c81710b9e13cc2928c8d194a020c065849126f24c944a3885d10c20aa405080a711ba22a44158bab0a5e13a41e3822d11e6098435f86d90e8217ec01584a90b76116424e809b1e5d018e64c89a9138e2d745f780c9194a45242f488611056018ca304a03890619dc9be49f98fee32ea4e3c19d038d25c620d8970838f071c68e89c70ff632e2313c6e101764ee2174c2cb0c4d071e3fc89f8824b0b2c11683c707d218149a081c70c2a0a8c4a2812521620ba42db94d0940302ec9f349ff81424dda4fec0a1081e12aa4fcc9c7100e32fa4fbc2090ca527d615883cd044a4d1c99949f38c4650b24e3c19b138d27be16b8408938f271c0d149ed827621e24f0c7810efa18524e7c6e1228d271e4d489cf13c2347405283c105ae271c608862719de0b5c5bf83dd0bd603f462387f510e2346c1b2943d18ea0baca0182df10c2217c41588a306560cdc3f781cd062e02fca3a49c785ae03f462383b716fe0f741e09387138e1fd468d49c796fe05c4a1e8c7502ae0bac1b482df137e271a4f0c9d913c20f04a2989dc93c3273c3fc82d707822774a1e815718f227841b2836907f631244f2c3a5047b06ec85d8177047927865c183c105ae50f463c813b1352304c064838901ca3b824e7c9cf1a3a0f043fa8d1b28a62f144d48b7f18220ab400c8cfe939f273c4ecc8030ff234824e7c9cf05520b443fc8b83178e304c00c8d00939f0f044e7836521d60f044ec89dd8ffe1fe469149d9a87a1fe40ab89a917062f1c6098c7901920ab409d80e51dbd273e1e089a90ffe1fe46918b83178e50f463c81570276273ca298c12939f0ab44e3c3891f210ff61fe950b06ed27063118044937f217442f883b11463c6a4dec6a5132e1f824d4cb1f0ff62bec0d089a9163d26de27b89b18922)) (q (ReplayFast.packedGroup 6 0xfec7f783a517f2098404580a102ee01ac40a80c116ea0afc44885f910d2246498488d908d931d62fa852718e931ee1ee887898f302145eb8c09149630b4206880f9016203a63ac08516ba2f5ca824c6f8ffe30e2604c19b03211ec63d8858c94c7298c60480cb1675316640189b4988f176c9314bdd8d3a06b232fcb5d03220efca2586f1010a06440cd8a45185a294432f4bdb8ce627ba32fc5df0bf2103448990a311f6452c5ed865f17b931162798a45185a177c20685f91226428c8a5945d17b930e63fc8cfa986f1fe46854c3384624ed25edc5df17b530b62e185c10ffe33ea60dd13929f52f6e496914b17b5205649680c9140d03067838ffb1f263d3413d902d018200dc084c10900a5202e4058815183927064e0880b102a3452407cc1f101e306a360c58d0b0e46b429986c09383345c4078d1283d307a44e083ae984b0f84164822d077e0bcc86581e7260e525a3b3c22d03be267c51794790ecd308618b81df0165305603690ee93830bbc0f589c08ee71dcc5be4a518ffe2942608d3dd2a3d2ff6789901701de399a5fcc1bd265d1ec629c87b0953b14cc5f18a9d01152f8e021803f0ab52a76033806b24cd07be0f7858892eb16a42d38a9d24a616220a4c14912e9191610f8645042d2f7e0df821a97b313041324bd78a1a144c3ff8ccc942703245094bc78036003407188f8978317d43bd8bc0978b39dc76380f520652f063fc8cde8a2f141428b8bb58ff234225d5c7e5152a198a5c2c483170a122a327c7e10c9e1f8a5c2c0432a1d2e0e40187f91a292dfe0378065043d2a363068cd28e3b40d438b90870e3a422a38bc7170e4e4222509c0cb181527962dd89bd8d661b924d3d0f50b0d257e0328fce810b06441df9453032202144d1895f070a26f24afc191010a066c4f289cf0d460b5c4d183bf17060fec4d3934523660e941d383c909e61e443bc82670e9602840bf817714261bc48b392b90a6616ec20785d712be170c2e094cf187e1bfc635495f92be2dec3fc8be70dfe2f524afc40d0ff21fcc5b78b7712be237448349ef8ea2266438749e58322021416b8a8d070a27944f74a8d8322021416b819b077e17d45c190eb07f603941d2833f0a4e2a3499d8b7f011601ac0338b190ef21632546c5f50322021416b83bf17060fec1d2833f0a4e43ac3528b19151a1d444cc87790e1e45fc3ed4b83871206425bfc5d30a66149c4bf81770ab649b48544b7b8ff22cf2206c5df081a24b22c8d1b30b212dd63fc8bfe96cf1fe460748b19e9e40640b08f94810b06445b3808516ba0644a3980e711620efca1e838921b24f7c354886d0c9f193c4be4b7395f602ca042c5f50a5a14440424b6783220efca298a8383222d7454185f50a56066c07380e516cd2d7616981908c0708c4012849b013d02160cd83bf05a6514c07380e50bea02140418b73077e50f41c483fb074a180c8ae808b00d22dd480b8f1316ba41425bac803136a24dca538efe96e7397471c8b5d1cf50216073877b010a26d47944b67a0663c9c8418b5d8e3e26d253ecf691cee057c7d84a13877e50f486c93df0d52284a53cc97d0fc1192e133864b04c129d68aa93ea94e7286c54a4a6d8b6e520c1d7409f804a28bc04f4a6b92fa527c9ea4191832229021f6c69d07d9298e06680c916e906460c885f51365274e16a93928323274c58f8a6b0321274e0c885f514c6274a535c6e12809298e0d18a750f4a29ca4e9c5f50346064458f82e912ab4f4405d86e10be20b54a2f931f14c629b40cc419183224c6a48fc95505ed12863fc8ca083232c7c48f83c70be22c7c53585330ba64cec4e98a750ef206444be89bb04624afc48d8a7902ee12842ad86a308de1d22535c80714a60f1c2f88b1f29861a9454687f90bba32b465085f9122623ec17c8bf7045a0fa45348a6b028e51e453e83e294d708b42f889af0eda29aa5a1c7f918692a3636f860f0c1a0b544cf8a8c93a7174c29986df0f0215742ac81770842445c9f6491f93a604941c389bc905f048c2fc8303105e247a58fc8070ff2200c6644ae1963e2b845ac4b1f8196033459a4b1d8906010c2454b1985aa50e2583c6770cd6122a57dc5330b0e01d48db4ae181922fb254cd45114e31e9453846458c8a1aaa288c5050a22145c66a4a6f95c22a6458c40b394de02cc0124aeb95a2452457b4ae586ea52ea567c06d21d92abe7648e7d01d23cb2553c90304392a9635b948e921b2a9c4868aa518bd29365268b7a955b0af41588c1a954f24345534aab83760b548504aa99816032c59e4aa786ea0dc46124aa586e63082551caa31866332c3bb8cb4954746a461a876f1859274e1bd89d2954314ec9554a9f878e0ebc9ea822d0e1d2a762d48f8495332ca43bb8ae4952f2adc55f880d158124361b7890c952b1b8c36d81ac94df29bc0124a8f8b8616fc58d4a738be217542998a7514e629c2546c70f0e951eb63d687ab22e92a2624c81b0950f08b41638260950b18cc7e44a838a2e14142868ce495031f6418c87e0861b00ac1864a7f87a20f6c5eb40b5815e02d2360c5a90a761b0253ec6df0ef2162c29c86230f1a1a343ec49af87d226ba53dc5390b1529e61e382d504cd06461e38147029a06440c7826929421da4057941c94eb14cc962933b0be20f1c8db88f10b0e05340c8818f04d21da453a80af013e) (q (ReplayFast.packedGroup 6 0x64420285118ff2200c67c419183222f943ff8c39080b144420288070da110162fa84050a220012220c2cf27b510160c882cf032214442ee84050b8211042fc45038de21c0c61044418ff2201c6568491146a1774520805d184a029c2fa89b30aca244c48a895b11f6237448392830c6a1afc36285030d4a31843a5875307ae1bc429387f30e2e139c22a879b0f32031c2204c25900e1fe45d94c218fe61e3c9e24c098f224362288c19b080905ae1b4816a8a07053c28144058bea068c2888a4903220f84288840514892fe63fc8ac0949f0ef41c190de8a2317d428881a293430b3c38293828a23144434381908a2309dc0c88be503220b444d083c121d61c242ef87f90ffe32148a5886110560e0c28887ef149e342a4f6c7f90ffe2f424d0c5f50346290c0c889ed0ff226824f6c5c113da2f961f0840496e71fe45734b5d8ff22bc2588c3c1287927b63ff83dd282a27b45774a4f81961c5a4dbc1dd04391a3e382868e8c0f07743038f8a927300ac0f4484b900e293a40ac5df0825182e471888a8b3f0b7c2cf944684ef1ffc3fc88031a55064613b81910ff2300a0c8c277032214263fc88031839064613b81910a12066c5bd45098ff209dc40a8be707ae2b7402e8b9b014e17742e0860b280604ec430850916ea1a8c60580cb127120560c882770c160f043fc8add00ba2e6c053819b287a2dec154884b1815182e13b85998ffe205213bc2770b8617042cc8191298630b441683c10336200c61f94cf19f20174a6e8bbb270e217458882d9287a31aa288cc530dfe321213bc2770ff214445b7819b032114463fc827700ba2eec58682ad003233a20dac3df044a0ab41ed8171270e032443081b511120ed413f8c3f06ef07341bb4277832209dc02e88030ff2290c5e7860b03362922284c50910f109de02e89b70bba1fe40c885f503362d740728b730a221a9416c83890e1209dc29390d927be21b495b85f91e123c5476c8913055a058485192bd15812f5e2e992b884ef09dc3a945118ff214440648b91906e2dda5b9cbbf13622cca5aec50d13412ce628484f719ad26de0c8819b0ffe1fe44db4b1187b652d24dbc5dd1a1626dc5c74ad383362dba407c7a906fe4d1213bd2df13dd09d640782771e0e09d477f46bb8d7612720f7c1ef0b0d1a3e34787508d771aec1d7480fa072402c1398f28813f1da404f467d8cfa203a32fc2d50cbd1c5e27b8c4686371cb438b430d86360c324f8c3d713e1001658f80049593017419e4a9188e6472a41fc22d107d232e32688ca8c530b3c31449f1827e27c24a2c3e912892a0e1e683cf1671294e27b8a4a8da3294c3684a6b8ff23252533c7f918c129463d48a6a8323201c0c88a4b8ff232b20c8c4a1032229043fc89c197ee20dc5d949858ff22fda46cc7f9196d23461ed87010fe6139c3c8927690e31a9410c46f596221bd4569480f901e2fcc15d8b90901f0ad41568bae90172e440538bea8dc71bd465446d195ea13dc57b449b95221e0c0d64237893608da33ec2bd15920adc5cc41b184323dfc10f405d8362017452341b1836251cc0c841e9845a07a2330c82d148d06c602e81b1148d14463fc8add1582033c58a41b1832201740d88c0921b21e443fc8add158254cc58a41b1832206c42fa82d7077e10541c486a5074a1f8419f87790a4e2c62243c4c7212111b656d80cf16250b26021843484a7527c46841b180ba290a0c3ca2f02ee4a7a059c7a50cf9021688b933d04c5017602e80b305d206441df80b310e20f8402e8085181202e418b80bf14a2291461685df0bf2244c851927a81734c4c11681f303be2954a168a2f28f2188a02ec05d032202cc43883e1059208b404283bf289602e41c1818703624f4405d9369150e00ac129910d184906c61df822d07c229b42f8818f0eda51e42c590c7287e079a0c3c3bf059208b405c88c307c2451418b8c210cea07cca3c8c33035901762fa852b032202cc0c3805d03360f8411683bf225e06c48cc83af0056198437486e5150e192424341b190e20e0c1df82c92896309202ec191077e02cc1f082c9045a0174a048bf9011501760598191030e0b241f08a67077e512c4388383045a30248978c25075e198436886e900ba2f020c3c3bf059221c48a283170cea07cc6198706821b1ffc08640c19e1203c472f40b38182064416985110cbe302407283bf289602149e880bb01660e947778a4b1382202c0d88087128502ce06093d1023a02ec0c882d30a22197c60480e508aa0efca25849f010a08ec2fa83fb06ca0e0c52585df01ce31644e0880b11b24dcc99d841b024e16c48f380b3291a094c22380870dc612248cf81ff0b1a04cc0c3885f10aa059c4c2846d101d270628289198ffe30da46cd3d111b21b8c40593732676049c8cf8b72901727042df8c7b081a04ec4058be491b302ec29682648cbf1b84a2a45118182144460480e503220b4c1df833f017628041d283fb0a5b08244a14511981206441df82d32896030404280e70a2217d429680e5017625fc5258c591a1a3ca47838ee50e3e04ec49b40c183220efc5ae944b1812197c04280c115061a9c6228750902b1fe460f446d9c6203d413a8e98818330240728c090322197c04285f518f2291461683bf16ba512c5eb8c751a1a149c03d85df0e220efc1f5823b0ea219fc10a820d0402) (ReplayFast.packedGroup 6 0x1fe43ff8d1680bb2e7c43c873d10f21e1c330819100ba10342fb882d13da27fc2404787832201743c38a8f148e0e1452387f900ba177c58a8acd2292006485182a9122616944c144fd89fa2c2a3c3c191081a170c2df89790c162f0a206c5df2796428c4898861111203241ec8b67003a103427987ff186e0e143fc8bbf19ae1d0c35193450de21e1c3a44743855a469239ec05d1486440450285608d1b1a3439e87431fd206b2481c879028a240a5eac74f0ea21a340e549038ff201745608b3316ee182e1ed87010c1507be48181ee96cf144c2064a2b819e032458a498d812600924c3c6990fb125e62e185bf19f908de11b81ac90f325e43fc887890b7216ca004879973e05142cc850916f621e4609862110be20a41de8a2b070a0ef44fe8b671a060e8c20a4879931a0f7456e8bd5105a261c43c498d826604ec4c68be697ab14146054b9f828a4c6a515c6c917cd216e42d801c930f170c2df8c0e930b2b845684145833605124bcc7f917a905160a28915900e26123b0c61927c90bce3b082f291ff123c88f48f78ff225e2445c8030ff2314210cc219131652ba3cbc7f918750516403814503362d0a371c7f9173d1a6e34d93b08d8b14844c3460b855a08942ed80cd0a0a469494b888b0b2e238c00e42ed8e021b8a0f6c6c51455052e22987e0828b066c40381251482182c19e8a4b0ff20f6c2fa89b3163e1c04066814526be0bb46128c61044a0ab43cb41458a0a17742ea83c529d632dc2fc88ff12262454630895b11f623dc1bd87f3127a1e4464a8ea90d46052c0a28c3f080207b2305ca410bea26cc02e882d184a53ac11282ad14964a84305801c988b1e4c3ce8aee987f23fc2a58c610eca0dec3ed4c3994061f62329c1c30ca5260e4c18b0a8f2f1e743cb4c338a2617e2186c785061926fe3d193f291cf0074473893c85cb1e1409782e4924704749e8427182e204ec4df818504e609c494446af879e1aba37ec2df28062ce442e460985be0f4c30446f98df21bf44914c2da98e39da610c04b08612f969ce950e9777415c7b781651d0523fe4fe88ff26ad2ed633881ac93fb178c4fe4b918b8244125a4d2b70ab5195e4f8813f0cad2ce61da8897252220ea30ed403279218724d8c5eb13612b0e42985951a4d2ad694391a495170dc485c84f68c0f0f9430349ad8bce26b21d9c3b32291223635081bf0441204e17c888d1025294e1f281dd07020cbca4040b38d4a110431181e1016528d62e5855c932326449b04a158d321b7c3a949dda16e48aa368c6d108952766a6a91370ea5270616f89c29357124406684fb0bc24a5a4cbc2ab003123b69c7838a8e2f51e44a246d191aa17063398571a1ea0a82288c3b713550f0e1e18716860318ec18044a1827e04f45a441b5a9fa4b940aa4125824a144409281b50b8612844038ca0894306d42e181250b2a530c5698191024a33c409e83dd22821e4c3ce8cfb18d64bb440385c1194106d63fc8807024a06442508c6f19e217040cd8315070a2dbc2b88c03161a04f41ee89a325da2eec67681b50f2250ba2e0c19b024a30fc0c88cf107822dbc310885f114627c43648c6a8ae315c431087f909e6218c635896526ae1bc416c88b489ef0dc41d883f087674294196c3b3079a0cb2092c807024a2c7c0cd812509ed15c609e8c7a89ef064427b89d88ac3200c5da44f7949204f42e08803176a13dc63d450d8f6a0602191c13f027a2d1a092c5c10322049419186d1033617744e08a35148214342fc8913122a23b446e8997078a17043fc8c61027e1e74966857111b216842978785025e15824e0c1910da2066c2ee89c113ba0cf24fec13f0f3a42d24eec5c11686290428685f91226227c3fc89f118c1270609283230da2066c4cbc1e914821fe44e08a4a8da30494191931b03220cf43688907062a1fe416c89fd167a2fe45c88b328da30644368490787821b22368c33d078217742e087f90d92277448985f90a1a2b0457386d115e11e2638091808caf195c0b546d18f3a1bfa191c1910bea26cc0cd890686431ddc5454045859601120e3c6bf05ed04960c881c7142a066c51a85dd0b821fe41908c35024a290428685f91226245447688f7064631843ce813f216a23643528387132e1e143ed4323878e4bb43c488d886431fe42e08a410a1a17e448988fb06460b2c19043238ff2170428685f91226227c4f88c6111f60114190cbf705f2292a022c3e7078e08b4022430d87860f9c1bd82e724ea0c8c19093d503920c3419786d0946b1fe465f4a15838e17d40cd89b2838f06442ee85c10bea241c3fc81c7142a212c09e83dd14a621e250ac9a305ae17044fe8bf90a1a17e4489901d13b927f62e0813d07ba188443c886309e6143459c896516ba1a8c675935693bb428c44f862116a627c45a2499190c625949ab49078bba29144ee8907123125e63ff8c52920f170427b85f91226428ca008a468f8f0acc1588b268cfb19f45614799827e04f455a45618ba606044fe85608f130b9c1bc81bb063e3c34924471783762a1a368ca151d5107a61c082cf03ba26443e38f8b12f24fea057ca690f8e20fa022c04514361b7c311861524e10116165822d07ce0f1c4798663015e07a41d7829d01ba01121aec26704ca0ea411781bd0f120d72362d4e90f26317a202c79316a1064640384050942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x514c28483d914860ab4496886111120324112827f039a08ec2ef81250baa09ec240807b010602845e081810d52087495b89fa821b09dc00ec191081204340c88295024604942df85f51366290416b85050bb6007448989172146215417482cf0d4a30941da8287228e14842f986d70ea2266c1e682df06d20e440b5882f02de212c099813f036601ec1f4833d04360a6ca2442878246290414389b901060d941b48169079a04cc0ee93fb08932dfc0d8440d878e23ca0c8c2d70d0e0642168c0cb140e4d220c8c2d705a20434206819b0e12291440a85f6821b0b5c2fa85d3021a29044d981250a5a0a1c2898083059e064419e931b0be22a7473b8d43223e125c25a8a99031e250a0c8c10d05ae04942fa89b3081214b41438a410106176421c8191109607a41e68369027e1124561816c879b201c5334191827a144c42d80cb0872165c98b410d85ae0f04a2982d70b2a0cf41e682d10336064429985dd07820f841fd8365148a1c242fb83910dfe04ec42f879110aa0434290841b0d4e269440c848d28420942086d4fb0219165616b83c128a61652224cc1b089116562ca83c105ae0b441f083fb06ca066c5228919027a0494282885b2802032c2cb885f262e215421b843902da043403d852108364b422cac2d7079b0f04a298a4686ef517466b42d785ae24541bb859505620f3416b85f51366049427b88bd117e212447185a308120a542df801c8b2b166456482d706ee04942ca94eb0812033432f870111ce0a1a2cac59905ae04943708ac906ee17d41e380bb27a2189c0d1811d08120a1c066808308721c04473893d0b2a23ac4778855114620a4426816f13e252f423c836514ce1e44154931f06b90d9e1b389348b330b5c48a82d70b3230922d1c52d050e144c0418103019a10222ccc37705ae182c204452d8d4614844b8841b134a120c0358401229a2a2496042d7824a0ddc1e082d70b46166416c86c9082a0e240cd83c916f614b42d28b7501061fe45f383690b87500c09d889c8a5b2dec19e932310be228c3fc89f117cd0b5e1e0837705ae0cfc0cd83a50a5a0fea2d1c3c106ee0b64364819b0b860e242d18a5306d217e419e85a50ff22ccc4bc8bb70276217c42a94fa8bf30e242b2813f02ae039477080cd01922cba2d1c3c106ee1b242e184150792066c1da87f90bf21e1c5bb82df0a0a1c042d145f9844a0ab41da861300320b7c63845c3833627b452285f702e20f6449682df0df511262ec8c3286ef29040cd8b6717f22b6442f90a310aa244c0928a471482170c279837708920cf44078b5d06d204ec40a816d170601ec4b84449948e1a8c2ea8a41078217742b285f9023a048c0c08b83016e02c44d2841b004a4df422486928bf32904a9886c916b9170e2ee85f90b2e170c4d68b1497071fe458d43778ff20dda5b3c7f915b92d0e16c93da95b32fe43fc927b145728ac56e4acd925a03241ec8ab4910f019c0aa452d81ca0b5c09280bb0a5a28021d9c3b315b5168e0668225055a168c4434a8f8596434249ac3b11a49200e401893494d71fe461383911689294e3fc8ba28c9f1c0c32749d993b2417a527c39d2a21292e3fc8b44947310849be4a05900e2d0a0e5c1cb24e527fe2d084e68d3320045c7468d8d321a32198c5e9066108f61c1823c9337184452943218b8e0c82179c87917a5046608c82f293070f1c9e881810ba645a413048d18bce2342417c5bf105d1d9e14c8766897b12f44cd40b9878e02e211ec2d3047925e6566945d177d015e02b94c5048a550a02bcff300ae40f2481d00320c600c47d548d98fce125c2bc486b8cee484a37ac6f50e021bcc56c469b8c1a1a6a428c6cd0d791ed62008180802f005c57447838d424d723bfc06d27a51a5e96f8748871b21ac08d4295900e236206ed18b02dd008606e82f5004217d452781a2850f201c53540dd824a0bd4010838d01ba036c34b83e9078a1754958819b0f6a1db4435818f0302046c2db853d10a20a541438b1f17aa1314220438d871a0bd4010819b059e2c7a204c80714950e3634b83870d2e0bd401083e908120e343c1877f10b3185415189a10d9910261f48409163d18a61168aab0db218a23ffc45f20e91ec602e87d88e7b3a1c728856b1ce10306a6580c12a090a561f480db01ba0a5442c46c585420a7433486cc8d2f0bd401085f5149e26ca2f9c5210d1e072c3628a38846b08d415145619f6215ac83844fda5622142201c37927f50ef6835856b1f550e160f08697043d0dde27e8b1483931ec42c441c3a362076a0a2c2331ddd0176308860d0f7100865cf805d10f2051401081c309ae0aa409285650392100c5248a4307b24c8c06491010e7a2184112879111120ddc13f41c3973e00840a2887900ba15842b281250baa03942fa85f3070a0ef416c86a5082a0e9c3f091bf10da1d443a581c30dae12cc3ae86791e011e1e3fc8b528ac315940ab85608e7b04f41ec825b22822e0c2ca935916ce2f022b0ca491486032409e856101ce03943808eea8b8b059472843fd8b8a3942010cb9f077a008436482768043017443c8145173e29141ec932310c222242b281570f6617dc13b83d9148e03241c1901d05b227b411282ad04fe073401041c985ce0e140e483df077a4f449ea832f07f91986354822080bb0cf402e89028bef1ffc3fc8c84881b) (ReplayFast.packedGroup 6 0xdc459843db87a20f6c48b4b89948e0ac44914a8b8eca2a2a5c3c62713712e0e3fd888a96f71fec6844b7988ba39fa3ffc4690ffd2c9e80390130ad63e32590c7fb1719205e40b8b8b10222e3a404cb6110122d8a40bc817101a2e32489cb21193a06844894b218ff633e257fcb21164e2bfa5bac5330a7604c2593c7fb164d2bfe0d08afe969f12fc31f49ad8ff626e244ec3870fc10ed64d683b503422eba1dac7fb179d06262f583dd113a0622011c3710246008a166c2cd05b206841da4b098c1a4d9a55ac3d901922ad49e14ac7958e3d0c7d381651ca52b1e5638f5702be39aa563c16302c23922515c7f712590ff61fe8fa2898f131c2df4a17827a04fc5a749c38a461d4a4bdc795158d186e30d892c90e317ac209461b942e066c5258aed14562dd458485d306d204ec1db82df07aa17ac95e86ff1386217442f897b067a225c4518337039a186c08e90a90eca0c140d982d9071221c230dc2df02760da495e885d112e21fc181807b0366186a5bac369076e0b7c0918777060e398c44a4a178fee2c824d1c36905be1ddc92c47f98176268c07e8a2314921b845ba8acd02460f1c9e882e9122e068c4b480cd07b61c045328a170ff129961f39433178e29925bac9a30dc225a49dc82e9122e033452483c727a2068c08e83db0e0224943fcc3e7148a020c2808063087224f43fc88eb11de1e4442a884d02de11e41b282a906b92dce17c896896e325e41b488e696db0ad413d48d3a54225a2390c6430c921d4a18dc31b0e3a1c84399909c88ff11fc0218432803b00744694833803a20ca28cc01d0a3125ee00e897a85d7007417546cb803a1b2a5b4c01d282d147600e851c9537007454d4aed803a2bb256bc01d15ad2d9e00e8b96966f007459b4b5f803a3062590c01d16412a4e00e8a9296bb00746944b4d803a33da57ec01d15f92d0e00e8ce29683007467a4b3f803a2f82598c01d18452c9600e8c68964700746324b1f803a316a58bc01d18f92c3e00e8c7e9613007458b4ae3803a2de256cc01d18e52b3600e8cb0959300746064ac7803a343a561c01d1a212af600e8cb89553007468e4a89803a2da2539c01d16d929ae00e8b4c94cf00745a04a53803a2d7a526c01d170d292e00e8abc944f00745134a49803a3312523c01d1935291600e8c8e948700745ce4a41803a30f2515c01d15c5288e00e8c2e940f00746264a05803a313a4ffc01d158d27e600e8ba093db00745e649d7803a2cc24e7c01d1779271e00e8bb8937300745d649ad803a2f224cec01d1795266e00e8d0692f300746364969803a329a49cc01d161d24d600e8b22925b00745924923803a300248cc01d1809245e00e8bf0922b007460b4913803a33ca47bc01d16e1239e00e8c4091c7007468248bf803a2e22445c01d19b9220600e8cda90f700745844879803a2fea42dc3810fc1212e4258c310ff63142425c01d0342312a41bc387268520560329396815f0b1c05782ef28f60f1c40342ef858e02bca3d83e5262607ac30a877305de2a7a407c8010ff633822e2c7f5192507ae36f9494815f20fc04983c7015e203c4cf81ea815f20540578381078e0b1c41f81dd045a45ec038806d00ca508c042852928b605dca5f89690e6a20bc4eb883702c2171241bce65209120be66f87fb19212056a2d85178a2e144e3fa8512901f1b7c0f54807845a52448604803a0e2395c7d847f98bc21fcc4b08963105220ac4ff856c8507218c2f582828f8f03dc72847c18e621cac38f906320ca419c31fc63f24651e5e5b287f716c11e1e4fc8cbe8ee71f943f381ac8edf0e6c7be46fb94460be2371c06b08a11b5e225925b0cda1f82361c01d19ee341c41b8c188d2700743fd8b248cdf0074a3e4627803a1b0a263c4c7167e1dbc5a244c78ee21dca243c4870eca1f0426390928c2700745d68cc5193622045f8460b8982477a2fccc2d0bf241fc23290628bf311a4a7c45f79cb6405c07b8eb48beb03c478142ab855617ce00e887a8ae30c9c2b845df97fa03cc07d8e348557007457e8ac705562b5a2eec3c70ed228bc13045db803a51c22ecc01d15ae2af4a998b0e8b7f29345c745a58f8e2b722d1c79318a516665858b1516362c34208843920b9165e16394228b2b1f2484945178a2e1fec3fb8cc68a2f34ac4028cca8a271ff44008cc8849b4dd49a5824c8a13172442e886112a220ac17b941128c1141600e899c81fb007407e448185aa271a204c2ad174d0f3600e935a876b0074a1b40a5803a02921c8c7a927c50bb6881832685af1db414e429585da0a52140c1530391036e06d913c832f065c140937283d708b41f28a1b0c2a0b2c11683e514362a3c0f589390c46098a14acbf30de62fb2143c3c7145e4302010cac100422cf20c8ca131455049611683bf14e60b12086caa9004303340648b76803b043400e802114090436010810d003a222a086c021021a066c0c8410d821a007409288f703060a1c37189a31592273c535813d0f2e217c0418855124605a2143c01d11ee0a1c3438878850f08ec00e810d11ee0ab4112892d07b2032456688610de2222413f8277839a0b641c486a504322d0a0c8c01d149504365b9801d821a007458f416b8cde0d7a086c01d024a066c52485df021a44049e8945b023a54c4401410d803a290c28b801d021a0e240cd8a490782)) (q (ReplayFast.packedGroup 6 0x2dac2f583eb100a20bc38382e9199e335c9f080cb10c220aca3087ef0dfe0bbc0bf472f8a461b8458c47078ff62c2a35bc19d1705165635b87bd0b291ade84887c321351a2634487bd0f923dda344cf750f863de233cc7dd14ea1f821bbc3771615176e2ed880f1925176e0d088808b5b321c64693b71911160e2d4894c87e717b41f94581960e4e72264c32f10b510965f2937c87ef0e043f142358702055a0fccafb246905fe0bf8c5503422c8a0bfc7fb18cd05160fe85db03fe0d2c039867921e607e42c1848b091a16042bd81450b5a16e41d687e70ee6192420e84250cc605fc876815329fa44220bfc147128a1d4c3834145828a07fc0fe85830916176c2c0868903fe07f42c1848b0bb60fdc1a5807302a644bc87681450b0219e40f981f921e605fc00d85cf2a364a641cd823482ff05fca7e817d253212eca1643f7833a05161a581ff03fa160c24585db0af6160424680730cf243cc35b841f09920fdc0a382690eda05121fbc34b00e643b42ea818107ee068a35bc1ff03fa160c24585db069601cc33c81f921e61cbc0cd848b0af616040c788b912fe1a4e3498afc846b127435b8234917307940bf921504d11cbe1a5807321de054c89781a307ee539c1c183af0c3608b4a7e897e8b0707f40ff88b90b051ca62189541085d160e87a85828e3b1fec0134583869601cc2ed81cd02660d94394871d0f22160c0d58a89164617ac9ca914a8e530d2c0cd819d0e5119e60fe85db03fe0d2c03981cd23a619ec33c86750ffe1c742f885870b521cbc45e85a90bfe21ea45ec5a90be217fc05283f90ea11cbe2f885ff0e5329143fd8805004d1c76099836502a6045c2c385d70bda2a2459183dd2296217c451833705be20ca18dc71d06361cbc3949042917343d43ff45dba31e07fc45c81fd0916176c38888ef117a176c45c81ff03fa122c0cf8939900a24c63fb8c9491df029443d45db83fe07f424588b9069624c401388ef0712176a498c34b033a055a477d265004d22f61a58156917307fc0fe87fe90fb248432681af0aa6125c218479b926200c232fc7bb0cbd1d8e8be81ac8eb71fd43fe80268e2f033c49c42af859a0abc49c45bf80e2034a209c01d0e2e16fa00ec01d15461d8c3ad87770bd61e6c2098c848f371d6c3bb8aa310fa307c1b883cf0f36428c45b933317a20ba4177487d879e0ac427b88b721461e6e9bc8d0a8ec71fec68b475ba5ba2a8c00ec1a100391c5e0cf801c8cbf1fd448a45db8ff62912282ccc3004d140e07e87fb15f911e64bd8ad8879726e4400899c86d70a9459b80cd11ed0b5e4eb82ad166d075e0eb82ad13f2290c1b5899c83af2cfc48a836b05e506363b7829c82e73f5c1fe414d96e2031c0668b68813b02741d740c792d2033448b40c596ea16ea013cbc1031a0ea45878a9b149222fc1e5836d125a141450283b105be272c554899b0bb609b41f482d7017e031c0629449026605340a3828713da0adc9fc887d116e22e43cd82cf113e0cdc0e681d7053a21dc1118233107623e40b9802710450a1e165822d064228bc1e38287053a2a1c39c81f512fd0b5e524836d125a141450283b11336179c4d982df07960b5c4f682b727f222dc45e82cf0d4a256c424847911164b0c32f87510de2140c3f98ac30f22048c54587d88cbf13cc2908101014e2d3216bc3e9059608b498982d70de21c5c22042d793660b2c2f8892d0d4a0b5c17485270cbe28544cc897c8cbf222c1f493130d4a0b2c4cd85e7125a2d342939461163228543a888ef0c461dcc54f884d14d21d6c3b18a1d0eda26bc050915d12fd0b5e352822d05960fa44cd85e70cbe2d34a30882b12c629a43f987910fc223c405c82d68bb7266c2f38a49125a141450283b1161e0db41e58b5f0bb60ac4066870107e222dc45e88fb1092518423c8bbe93970b7c1b683a90f3a20048c089cb16ba1bc415482b1056e2d7c4f683e908824c4c1168716978306340cd88be977f222c32f8b4c931f23ec17c4961833629aa452c19b13ad1e560cd8a66880f029c0cd8a72831b0ea40c69230854b03240658918831b2c3c49680fd140a101c5ae8687161e04ec1ea892d01fa281416f83692806217c45183370bd61bfc3c8840716ba0a942f58b5f161e04ec1ea838916ba1e544c788a51146218c4b0818d04fa1fca30ec5eb0dfe1e448de861c96f3217442f88a3066e495441d48a787aa05c4453822328150ea60528afe85230ea414848f38fea26722dec7f511c50c8616590e6800b174c5668a4915fa03f45118777024616f41908b1f05be0edc1b483070baa291c4d186cf13720f1c44a88fb0d7e00140bf88f316f10c8657e8a49000a26cc1908abd0b524b14896432181fa288c2e98acd0baa291c19088f5214623ec3108a5303d22de65b9891693eb179c4b444ab892213ec25545db93da2d7c4968a490bb6266c066870113e917062e092368fff535c3ff8b791ce12ef668f8c80969704f409f8b4a894b1844252481d8ee620722d1c5a318912ee63fa8a068e2f0fa41e38a690e2e188a5d3cb85119127a65d389e897432bfc4028ba0973f2bfc5cf880516012eb63fa8ca0974f128c025951897471c8c38c8e8c97431fdc58145c5901e171464a4b9f8ffa2bfa5cec69117b92bbe7d6904d02c639c2572cae516020db45774b97915e52849334b8b86da) (ReplayFast.packedGroup 6 0x13d627a80188a2b145400c446588ca0062231c463003101f603e801888c3118400c445f88be006222ec45d0031116e22d801888b3116400c445788ae006221ec43d003110ee21d801888d311a400c46818d0200622fbc6910bed194632890748ef70b3c42c47678cba1e6a363c3ad0d8d1d761568ab487230f941c8412587c2049234dc5210d351d3e2f68b968e370e1c3c146fd8e762d3a31fc7370c7d07ae16a81ea88ff190c23f43d387aa1bf2138c3d304e10d761f3835c8e2f0f1c3b346dd876e247a36ac7730eb91b0e3fa8caa8d7720043fd8cfa803f1a4c00f86b790021fec60f469390021a363fd8d0a803f20043fd8701171e007c5e8467b9dea545c246459d8ff63482277c643184106462e585ed115614cca8c86770ab64414004887c8043064401044eb89de167427545ad8b5a413a334c7a114f519467da856b21250bf617e884a8c3708b41df83e1075d17de0f086950cd2079c28b45f58b9a0994aa584d28bbf177c2fa87151e723a240748ed08beb3a2c79d80e91da5177e5d187190e463cf40748ed48bb31aec2dd45c58702519a0b9c4890662147c75740838106006203bc93d00310136328804d21ea05cc2378185230a17fc008c67b00ee00420f8c5df17fa17d472d417382e6171405090f508de07cc33d871b03e2413c2fb85d91cb517de07d901882e743d4237867b0e3607c406081730b8b43d423781f30cf61c6c0f8807712fe0ea487085f70b5a171407c80fb0cf61c6c71545f7a47e21ba1d4c3a90bed166e2cd94c087530ea4a72459b8c3603ec07a8ec682e707cc33d871b02ee166c0b945d9a1ea11bc0f9867b0e3607c42ef8e2702ee3f5c2ec465f948e0adc4e3461ba9e22f122fcc7fb19d1176e15b8b9288db298c2368abe87fb17642cd83fc8bb31b541fe45c59cbe058c7ca45adaa5639da246c5f9091a00622cdc16102c6391a21cc439003115d60f486c28ae7197c5af454993262ee2286c6a3174d1416167868e89871d6c224cb1706d2281a208c4111652200458144118fea1fec58043a981f603d475d43338e221412198c48b0ffe006218ac72108650b4ea818018859b02940c242af81fa0612142c41100310616349818514560ea20c2c907030908f62ba859b0ae5061649681850eb61fec3fb893515fa0ea40cd83150bb21d6c49a8185125a1fec57e819b14962bb43fb83a928060f1420a83a5047a27fc1dc885d07ae05c418a8ad7044a20ec43088890fde0ccc38b8284830b061434941c7813628fa0c2c1850752241c30d4185830a1ff449a4185830a0b4c588861a830b061430d83c113fe50f41d4819b055e292a0c2c5490c3503261e2850c803300640d0888b019249920bfc5d525524adc95740c98032066c0bf88330782061444583b715120b6434380c910f10616477817f83420062059cb09109e1ee200cc019148a06740c2833d003232242f38a4515e602cc5aa81c707ba217c43188a312ca0b343c895330fe6096c5f486f10de6322c64885230b8a4cd42d785b1265230a44f8817f0c4a1e8c3d394e30e9e1d2421386cd0d190b3600c8af31912071c431896516aa0f740c2833d027a032c2f382cd0fe626443c9817f0bb60cc477384c301c90cc600c833112623242198c019148a2bcc0c28c8916aa032c19880b30a460dde13c8f26866300645aa83dd15e632240e3886312ca179c16687f3030a0cf41988567086e1e4c2ed8861111221740658171148a02cc279850709b232444548c95127e1fac6459335128e2e9413c874309be3cd44f08be8866300640c2833d16aa2bcc64481c70bce0b3442f882910c220ac09e80cb09e216842b742cd80322d545228af3030a0cf409e8c89019602cc37987ef1922148c16684db06623bb446a8fae8663395c13c8f24859b3cb413c8fb2830b00640598939030a32420e3c01928ba2d520c2c01912ee2912059c18500320b3464380b31912124400c8af309f62fa438083310d6d02ce166818500322bcc1bb8c91190e173c64485e709f612442248ba5078e0674165822d192a2d5404285c902e25174065885d10c221944a888a9105614bca3084e90de210dc2e280b30bda16b464593290ab230a43b286a50a1102ce0c28377003232440ce8b5502e2321c64a85c905960f1c11680851912179c2e780b30b5a322c994855b0ab230a40bb8765038e4302224c019059a32245798c8708922d54a2e885d11ba4dd464a4449833a0612166c1a1030b0064522818510f20f841e0837707520b343fa84150bb50b3600c8a45030a0b341e083770891061600c8a4506ee0ea416c8377030a0ea2224d44b004d061600c8a4503362a2441983c111160edc93280c990f6032441983d900322914a1e817f05be04ec1b4818504e2217c4518337039a0e2435284491e050dde1bb877a8d6f06745aa4377834200640ce8b5515e6321c5188c8885df4554a4d40b3a3d202ca00cc7fb101e0ddc85188b70d6e2dac58582ef176e0adc1e8933306ca1b745ff801919ad1b761bb886110921adc5b5880519be1a945c18b0b05de2edc15b82cf19ae032c0d48ccf0a46270c45a86dd236618521bbc6b706ee2daa177c80507d60bbc3fd882f0b8a30ec16a81bb070e1a949e6822100d2501c04547078dc2270a177c3b10e0e0f4435b87fb16d60dc41778bff0562504a177c6b70ff6))) (q (q (ReplayFast.packedGroup 6 0x1484279868707c20aa41e083fb030a0f2c1be875a850f273c14389c6879729345a088e3050f124412541c5855251620bdc19b001f1bc42908525030a13cc007817b038a291c4b48491050e0a4e0f489b2850f294c125c5e70196497ca2e41c5830a0adc057862682f714940c2817b05621fec5af417b8a4a0614290800f1712149448b89690e761bc40c283db05f2179c41589630fe61e4442d89b2801f14943888027001e1fec58f400f8e22149429081850e72247c496802702f6003c0d182a90556198c5c482ab030a0f1c16f83690de21fec00281812302028419e824b0be2048c95585331599003e29281a307d205ec29285210e22009c48f8185125a0b7c1b487390de20aa4143800b14ba197c1eb9181067a17c400781cd2432512409983d2801f149415485210e06002c24e808900121c1448f8711004e1cec4c5821b07160714007897d0fb20a4c9d4428785be0da4378828723020cf2143c18507d20b7c1b48711004e0aa41e588f92892004c00d823302660a1c14e865f039a0f5c1e9c337114223743fd896926ea26e21e5c5f1154a21bc3b68f1705271fec002417b8a4a14843888027123e24b416f83690e761ce437882a90b3e1c0c1e583e902ee05ec0bc90c123020cf42f8829307a6297c35689ac87a72dd42f883e911f2006c4188233049216e41d794ab0b0e479c237855885274304005803f0092127410d829314da1fec2dd86ad13710f2e08e82df030a0da43888027076e0f2c1e3942d03660c0c44a90a3280619bc52943cb86d20f2c52989b902e20f4a1e5c2b7079618744eb459f8e22009c0c28b890556047449682df06d20edc37882a9078e05dc13282670366088c181889511f61fec4b480c7122e167ca30424b8ff617241db8969122e0be437d88e90fd2092a496c711122a009a48fc525055d24563fd8a22822f045ca10490b87ca08b4a0448ef8bda545245ec083087239c245cc8b501e615862b09084916b3cdc773856b1e4122a658387d524260cc2445c17707f922063fa8c6090fb3f4c39d82a090f7459490b4879850a39b20c6c495045a063242ccf271e421174797484f9e3a3c8422c8f2e90673b2c417cec108b23b123dec1ff105d025e04b87bc905f082c48541438a62050a407c75f0f5d200e849845920d51ffe5568bf5056a331a0e3c5cb0a66499c0e385ba8fd71fdc48945738ae624523e1c79317791ef625a849c8f3f17b488f479b8b06110a19ac05f066a1e7a3c3c4fb09f22bfa3c1c00908651cde3fb8b528b4329343fa88be89cf317409d8b6086f73e8c826856b20b5008e3fd8805059a17bc5c6859d09ce008c2d08d148047145ca86885f105220143fd83d104b627f401187911906212c1bd90d68b430b342fd85ef0a2e1fec402859d171a54342738d091742032c42f88a310c220ac2d885af0bc6206499489131096518417c89f112da1bc460e8c8328f60ed2273c7fb100a0b342f78b8d2a1a217c4148861105604f468485e3087208f42b787ef0b42139c35ac50115fd16763c388050b39124e249907a8ad307f40ff833089e306840c244e187fa3abc24644d981da03dc71744d18fc61f843008750895f0b84a228a0b0d6218049a244a98eb62932206c40d16b60684571440d8ff62df21bbc70112d100b60c285d70bde17b455b8af7135200b4208837715f2138456f8ba10a5a10e409e862110c2217c41588a3105227c411e856f15d21e442d089bf0fde13c40678ad10ace3ee472b90788357147c8a6402d805a01645d0402d95ea06142f689a915ee17bc55b84af06ee2be426c8ba11606138456f83b7081a13cc27a86a30c4221744a8802d0eca06ac3f6402d89c22b7c0c285ed13520ddc57c85ef156e188442f88a313e22ba435185b30b4e16bc2ac8a35288a2324210802d02f20cbc8cd86b50e9110362578ba11606138456f8af506ee2be426c818515ee12442f689a90bde2adc2b48ad1027a103425484d0881b1afc367840d158913861bb8af90b5e4ca2254c95111ba169c2d784a905ee103c3b2855889b3172458144af96021fd45814059882202840c28af715ea12442f689a90bde2adc2d7837715f22c0c2e484d90a4a1a8c0bb862100b2217420788dd095e06ae35f81ab0e9113660c285ed135217bc55b813d15ea2bdc21c84f50bf6200a1bbc541030a17b44d48af90a6217bc55b817115ee175c09e8b030bf6188442e885f127e20a42b784e109b20ddc7d841ab830a17b44d486f10bde2adc1ee85d7082206ac3c887f312ca218c31041ab830a17b44d486f10bde2adc4c88ae915ee26fc581856715a206aca9945678e061c1430a878f130d06ae0c285ef156e05c42f689a915ee175c3788ad101ca2bac067886110ca20ac0d58af5238a106c92384391e4106ae248896b0ace13c2016c185035617b44d486f1033a2adc4c88ae90bae0f74310886312ca1fcc3c98b010f222184415886502e205dc016873710b500b60c285ed13521e4c5808b030f222bdc2eb927315ea12444b58567005a139c75788c909e906ae0d58184835f01640d78a348c031d5c5da41af8ce206ba249c49321351156021842f03a7172c0e941918bda064493343bd877a417220bc455082d10fe22a843e88d71154300401988d60062040c0810031119e23380188a17142c00c45018a02006227fc4ff0031) (ReplayFast.packedGroup 6 0xbec44f884d110606a4082881b017e01ec11183930fb2086c7c58791039a0ce458f410b8a4214940c280011e8a1fec388802713da15d445f409385b21c2416c800f0a4a0614049819b01ca0dac78440938002003c29285210125038e06588e281270f840cd83c1082a12a40c2875b133a238c51b8b4080031a9c0078525030a1484279871105aa00041df809307c218a44c980af004e079c0cd86f10e721c0c1628663133e50b41f190eb0e2e05dc30d820907960c5c60a94850ebe39847cc815f0d11024e000819b00020b5438480010a4a003c2908185123e0b541b586a701ca0efc2798093082a0e241e48f0316e2179c07193250f2a0da453540e39e0601ec0b18165043e3b7c9478ed681271c4401384a90ae617ac9e588610b7a20ac3ad82f91681000635383c70002024c0968a69045a0fa43b6931328f212043118a56812700041e385250e220a1c01382d50d4e068c07194350216019428180250ed2024c130802b041226cc3f0819504a5042e000943501c6149400782d5078e1c4414380270d4e061429089b3037a051c58f8a4712d2289c48b89f5037e4e3c10d81070b92124417c8d19039e074451181b311d220ac1c78395072e08a41158897115a0c14181810b07fe048441241bd8a4a1c44143871c828f0b54353806f263a00943b4809304c2001e0f987e0800314943888287004e0b54353800f030a14840008007028e06f410d81cd0ff606fe52389691026245a0dec287078e0004292800f0d4e14840c280070e22009c281814705aa068c53f81bd037e099c39c87fb12d2031c48b87011e1d099e0c2874b0de21dbc1338223045e23e419e87fb148e25a44d58916837f041c0c281770ff62c7c4b480c7122e288c16f8a3d0f1202d419e41478a4a0b541168147119e0a720a6cebd08d5051e29288cf0171001e0c28711004e140c08382d5043e08840039187061e1d2c3818716820f2e2c58f83691445001e0c287fb163e031c51183691e05000629289b30e2214940c2800f0d4e0b5414380270a0611f423b8001010e02241e387bb23661f843f18007037e07d42c885410186068c083874b061e3ae40a3846b1252231c1498f05029a4052149c631006a105a0a3d01b029a3c2a083c601237e180c0a389ba818712541f1400785aa21b44d089f28003021c044823b03fa08241c58fd10bba1eec0d2810700023ffc78590312052016c984803b10ce001c38580c323750006319846b1252249c434870b22be4c240db8f05204a3fe4000865b087e03348dd4287878e0a1c29080af145a1494149838113650a4e09682870e720b54353800f0a4a0f9c4d981c50fc20cbc9ea835302ee22c2143c2d50d4e14943a586d90dbe0a4a096c5250345003e29282a9001e04b4353874b050e1b6436f8a11052713244d94287825a1494149828703450a4e1438293055508c647989ec838b099c1188381065e0d72096c5250e22009c3fd812c831714dc2ae412d8a4a1c44013800f030a1484279812d057e062c4bc8b250922071459f81e729fe27e20e2c525031625e4096819b14d617a40c280cb055e2cc42908b25057e1c4401382a927961a9c284418b825a066c29282af0e22009c00781850a42062c4738a4114ce032c2f4934910ba218446e882b26ea518452181e70e020bca0c5c2bf025a066c2928711004e003c2908185055213cc1db82df06d2062c0e283d307c20f5453988a50922101c92743d582e204ec9a483d516f10f4e16b934904e221744918a0d16cd0716096852506d20b7c3888027076e14940c2819b001e079c1b580e50d4e274c36f86d9038a0e2453c82eb02ae3b820e2c57304e207120f3c3c107c2079c05c90de83171484292836905be1c4401383b7057e04b40cd82af001e0aa45a188f7031624642e483e1114e253c17b90590d7e274c4e742bf825a0f040cd8525055e1c4401383d3057e239c47b818b12321dc41f0841511c50f4e3b285250e22009c598877113f62c5a15fc765025a0afc29282af0e22009c3fa89fb140d0afe3b2812d0336149438880270ee20afc19e83d313f629321e9c36913810afe2928711004e1dac3ba87710eca04b40cd82af0a42061427989fb082615dc08e8a4d02e22a4c1b482df0bce0f5c1e587010df2452c448885d16720afa096c525055e1c44013800f0a4206145238969144e2c7c0028a230d4e0f4c25687650eee1dd43b58acd0bce167c19e90a9025a049c29982af14460aa43a587d90f221bfc52987790f4a1e8415592c70d9a25122cfc2df06d246043c489f10df2228444888dd26ea0afa256c525055e149458f8a2305be1c4401383b70a4206141b48a4712d212442e486a7001e0aa4279874b0d7e1b743f681b3129e255c47d88e105f24dd42568917137202841e38a548957103c05084aa87a71494199418b92f2239c5b8817b85be0edc138400f801e1bc42908525030a13cc0bd818b050e1d6c1e5428785521c220e2c2d7038a12a20c5c4f30a4a14840c286f102f60f4c1b580e5001e1cec39c82a90e222c440138389055e0f041fd818b14ce23dc5398a6b05ae0edc2f3946106d242ac4748f190366225c3f4947e83170f2437881850bd6062c430882b0b3e0a1c156892328c224622cfc389030a0aa43b780a102ee282403d821f0cea43cc03983fc87a705ec00786f10a4a)) (q (ReplayFast.packedGroup 6 0x184a06ec5d30a5a020c0b381331532514446c89ba818f031c08140b7827e1cdc50b406f834206fc037819b01ba055c07a80b702ee148207ac06f033603740ab81490342020c2ba80fb206603d47514149834201bc03d819b0266058c175837d037e222c6ae901881bb0f040d080dc824b07c41d48b7f22f502de0d0857501050296038910a80df068407e81bf0106152c052807b03360df403780b7024a48f410b821f00924a8a092c37d037e020c03d859f2982054407a8125206e1edc0ee9440824b166c00086cb0dd63b3205bc07b014a152c04181a1037e03f4037819b015e0392037c37d033601bc05d80e5070a0492037c5d50782066c1be84170292060420080b700de4a9c5bf441786fa169402491a3254652bc5bf84168b4b0df491e82168a97068404182cd05b200042a540a5834206fc05285628b3f020c0df85210aeb0004166456380f6024c2a5886f0a4205dc5e280fb81ee03ec75c452180f629f407d94be814b0684166819b014a44bc0d080fd00f60f0429080830d4e1754198848d00e2106c89387b4814b06840df854b014a14862908082814b0684052454b80f60302295d4fd02a5024e049852a8a930e04168450981064c92278c53b088513562d282b1057a3072268c8051941131e35d8bad193d1126834907b08b242420b5c3f102d61aaa00eca6f003a131a1f8c3c9219d0f6e88282d287af2c343fd84f115e90ec635282cf0a460b464cc84d0855f2b2c2788801158906f60af8ea4820b0684071c2d90e120abc04985eb030a0b640b88711004e0f74082885d01c60cfc11183a5037a14444c9823c837b1c442a4802681c706142f583dd020a21740008083055e024c27980e3139e290c4fc82d106d221fc050811d07824e7a082d379229625e2071c711004e0ee4000818501060f7415785eb02e213cc1e080e31076041499280cb12f20b7c47341058e22009c156810507c210545dc82df0479041659f82df05e5038e0c28711004e0f0444b800101060abc0c184f3020a08fc071945306d62822071c23f177206f4940877101c62822082c001030a020c1ee8711004e17ac16c818309e64c94065836b07c21fd408283fa84e30b7c1b4827086ef1124531430d901a2b72183c70d13ed075e773847d1c7505ee2b981d7055a290c0bd89f885571cec3a0906e847b1d6c58b41e9848a388a0f1c13d0311071689f823c829f0b1c3de400f8336003a06ec6c90599003e4d9819b059a07a40074045a3d61b9a007c00f170e06141ed8045055e053c99988b7110a0aac3fd857516bd011600789b9059a29240c283810d4a07a42f98917008a1bdc5234045859a07a41ed81e9122e03744928abd0bc601143c883b11112258c1bb87f2808b1a9442d400f830a0b3400786e1078e02ec16a81eb0389003e02280dd061a0b34049838105aa078c007814f202d003e28484fb001d0bde48c84fb1245078e16682b10ff60f5a0a7c37109a901161668045122e0f6c52487f9148e172406e830d1446249419e85e312d2024c17c870111d220ac4a889630fe61e441c086a516321f6c35f876505ed0376166819b000b0abc0028a05055e2454002c2af034603741f38307136600141c081e907e20cf40a794330f52158c5e38a65286a293c0f1898d03010fc618380dd1366068c52481e9122e2b343bb85c7024606142a588f5110a23ec1d88b73148d0ec60f48917030a1fe44dc82ab044a234a183c30702460dc43fd81a301ba0abc0c289b303d21a941c083d707b60ac41d8862705aa3d2c0bb81eb0b210ec60c282b106e20ec41f888b7110a15d611292a113350f5e0f48b5e860f1fec56140dd8e22009c3fd8711004e0edc1578107034606145668b1f0eee0f5c32b82df02460cf4183889512d2221447d80dd122e031c38082f90e86291c4aa89b881bb1c440138777020e0edc0918b1f05be0c1c44d8857112a256c2e389a30d7e26cc4fa83d7030a1a9416784410ea61bc400087f301060372293c55122b5027604e85d88a131fec5a645038962012c2aa94ec89ab1fec50244098bb61022264d065211a116483b44ad8a2a142c48944818736495a086c7f5021911f6048915c889304344068ae0887f41a483d845b1d09105e8bd910b09a90cd6332833488271cac57f44078e3e53ba1ffd05f1cee116c83843c98d3a0b340d083c887a7091c7124147828e40ba1e4c69d0d42145a1cbc57924b50e563ff8b0115b60acc57f416d827e05b21c9c7e10b0a0ff21c7c46906490d7661085550c1a0ce6115801322090c967b5815f1f690c5e741908308d2119422f908f20ce476c83c430f87621aba181c3031d010c167d68fb108be3942181c45f20ed0bfe4028b2085f7183434f8a38858b0b4c88a82bfa11a41dc2308e8085273a04143d06508ce423204ec09d0b75099e740906508b641da129c46520c909363e18a188457183c213849c84530de4106832483cf173c15741d1887208f20b6c08302d9073e000938c839b187c92293d4837f0b6405241bd86e611220d4c50109d506562588554828f397c22d9026825b40ec8138459205d042e1cd91ec820b0e2447140938002149a007c7fb1335000629280931366149415785250a42061400080930d4e003c279810b1372291c4b486131446292412680a726ea124416781b3249e236c472876505fe) (q (ReplayFast.packedGroup 6 0x3a9c160808f005202a4448417b88d6249c495870b112648bc1608f8882df00140b786a90a4a147c0bd4185902a45ea0bdc00500b20b1c10d802b17be29a41e3819d0b9e05dc2fd90c1100e2a3437282a10d6644bc2dd813116ea153c90980dc82df02bc1638a6900b20f1c116817704c24304015883d041603740b6852901b62dd4368416d800a17ec0bb818d0da221bc4ef816396ea162a0a8c177075210420a4c177218104ce2568ba082574dfc8b4942c82433eac7dd85471e81030e22c8fac80b30b1c0028063018602bc1e3819d02420164a168209041a04ac08bc06b01a501660028121018602bc08b8063078e08b40ce823b0b9e1ac40998a87017605dc9cc863f053a0e8ca4c8495134217fc2c1811b145e000c043844b000a0cf42c18455029206bc42c812d00b2276483895492011016607980590ff616620a4c8b503b219442b088b90a3a1e647d64133800a048403180c3015e0674104820d02663bd40954133800a0834104812100c6030c057819d010e034c095c1110fc246cc9fa4121800a29a403180c3067a02bc08b83c7045a0674150829f00ca48ac9cc80e122160e9ca8d82610c96430412481ab0412083409085fb0ea21b94546861f24261ee4913890d06f50486002939900ca0384124922b221606ac2e785550b76154409084830a4a2a349138111921a0442090c065067a296c870886b0caa2a343ef84870e2224345a88fa51f3e3a8446b8fa08187001405781170b9e17b4061803f16ea162452d85fe81870b1c00283c72a3606742e7939927a217b40578117045a0a8414e916707460e9c0c385bb0a7200140358087018608243cd942d092a14a2061c00505421e6c29492db07da030a08bc005078e08b40ce8157022e508416385ed021e44bca8d82a1053a0e9c955411f800a17b427883fd24ce04c2088c33d02ae1ecc1bd4107988a1e647d440fd858e087a07dc58d15de0cf439e845b077903d617f879681bb122416940c7853e16fc14e40af818e037411683e5078e286c05782c7118602ec86086db152a0cbc09540e3a20e114416940dd8702031a06dc0050b9e12cc1cc40c780c602bc1748516812728cc002406f800a17b40e3406383420012029c3c90d55009e3d19480801f10e47d64005830a036c007800501c612a2002c0f507ba4de442f88a310c220ac42e88dd112e032c2f48171059a1c4401380e3001e001406e83e104da024c07e82d907d601bc2618bb9018e018c1db875b162e267416f887f02761bfc288937507aa047c0908123066e089c5a086f108f2014c0cb81a881eb266c2de80e3800a1a1c06ec005033603742d082cd000a0b6458880f501fa0374002879506d20b3407182d9033603941b583891e0503d600280dd12c1038e06e8093000a066c16b40dd812603f4166871101b6009c06e817b01260b3400280e301fa0b64352838913de1d4c3a8867504310376166871101b6009c0c180e5054a001407180fd05b23c1c06e80f5167e246417b82f32692140442e914712a21afc2968a0f159103d6166800505b2038c783809307b217ac9e58861111203d44e795331812140207ac09301fa0b340028225234a09fc378827681bb036c2b983d9059a1c440138171012603f411e85eb04622ee412793ca8127024c06dc2cd120e001205ac0010775024e16680b5000a0b641df8415074a0cfca2986a50712024c86989ee818f0b34388802701fa2ee42618565079a12a4a4e823c816b02d41668711004e001407e800f17720edc26182d927a22804174833f023a06cc2b98223047a18240b884a8816b08f43ad8005059a1c4401380fd001e2ee416f806f098608ec1f58a4d11c62d041ee85eb0276500c06584fb1166217c1e594291146223c19b400f833600160d182cd000a003c199409d94061f82002c2cd0e22068c007802701fa027458f8969000a288a04ec1a3059a1c44007871c800b1fec166819b013a22dc06380db0126236c16f86a50652041c0028a4726ea26e406e8565016a245c17c80fb11d50376166833d19d6460206dc2cd05520b3c16a83670c25031e04e8853108a0b340cd80050ba61a9419481070a5a020c28087fb02da0cf42f8853301ba2a7408e90a927a2058c09982a9059e031a05ac3e9078e4c4c05a8177024e073408881eb14a21d8a05ac5d30a6617c436382cf0ab602d44c1911700560974955936c813b227c47d82cd033600142e98329020e27c419e85f10a6603ec46f87fb01b6291c2e482f926ea245c4dc822d05960fa41e380f500560274088855b0956260a088c6a502224a343ec40f5878e509407a40db859a066c002889f13e20cf429985f10ba61a94194852d0106140454e814902a20ba406d81630266086c0ef87cc82c714cc01591a3223e2d24a9241518a6623ec4ad81ef122e086c468802b11fd052642388bb059a0aa41678367018d03ee166819b000a0cf429985f1076e174c3528329113203ec08e855d0ab61d94a3f81b301ea14b42148a9d02660b3c0f7821d0fa623c457d80250802126488441338442086c3e989a681eb0b340cd80050ba614cc2ae877d0f02156c2f886a5012602d407a83e9059e18543bd874d281a536c3599108816b174c29985f1078e0b54363818104c602d43bc91b681f72154166819b000a0cf406e816f0ac60b3c16a80f58ff6) (ReplayFast.packedGroup 6 0x66e4ed8004832f22ac00240df81be00120c6c8af0009062e2518004830f54840024185aa9600120bdd51b000905be99a800482db461400241638bda00120a8c5cb000905362f78004829306740024133833e0012095c5230009049628f8004823f17fc002411b8bfa001208cc5fb000904462e78004820f173400240fda04e119c72f40fb85860012071c66d0ae102e631b8004813f1f9c4ac406f96c61fd45b2404d800a4cd429181ca800f001403781df03ba0674003809f01720f1c06d943f01c643b429c81e123aa0b1c534844301f61774098804d094503ee002806f03ba001c04f80b9078e036ca1f87e50c3e17b417485cf14c1038e00287e50c3e17b417483c70b9e546c5308a2e81b71a943bc87a101b502e6002809f0bda001c174806f03be077453483c7033a02e4a8d8a2f0a76161c071800503c20b1c3118663255643d4292936c81c700141e3951b145e17b42e7861f0fca298205cc0050bda43b40b1409f800a001c03781e1058e077403183c7033a027c05c8a5503ee07cc0fa8157067a489c486810702220494000894a817300140378007033a07740ab82e903c2077c1638063078e08b451780fb111602e41c581ff05320b8404280e281f707740ab81e103ea50b4311853d05e205dc08d40db933e0f8a04fc00505d207840ef82c703ba29a41e3822d0f661ee435287e50ebe463c1d7829908820b8435f808b0589001e002806f03c207741e385cf000e027c06d87b900ba187c07d86d5150e00442fd81f703ea0cc207dc06f03c2077404f80070f72187c02e80af078e02ec07d81f50ccd03ee00281df145e06740ee815703c20f1c2e7888b03e607fc3e9942d01c64dfc093818a81b700140ce806f03ba027c0ab800703c2077c06d8a2f02ee318a06dc5b90b6a01bc16383c7045a2a1c860864b03ee07d435986e5096e036c246409f800e01bc0f080af03be0b1c53483c7045a1e8404f80fd01f60464860864b152a26f208cc00514d201bc0ef8007013e03f407d848f0f220b1c0ee8063078e08b40ce80a10176031c2798933097650b40fb81f3260e0e8c0c390ed0b0a53045dd80dd081e03d438f8913126e212c19586ff1142164c51440fd83c2077c16383c700561dcc54386631756192437483ab030e161406e40fb800a17b41e385cf0b764a645ba8a2f2a35027e00285ed03c2077c1638a69078e08b40ce85cf03ea2a1ca1685dd0a7643dc25d9513260d001e002806f03c202bc0ef82c703ba29a41e3819d0b9e027c2f680fb000e07f410081f50fbe50b42ee86470a761dcc4f240fb800a17b42e793d1175643b45ba82510b75001e057809f018e14a4002806f03be173c35480fb000e28bc07e81272571001e1e38007150d03f600286a901ba17b403781df03ba0f1c0ce85cf145e14ec2c590ed0fb20e4c0f9942d09760bba07dc0050bda01bc0ee83c7033a11bc457812b0d81031e4e28004813f0014063809f033a01bc0ee8157015e07840ef82c7078e08b408f888d02321dcc07d80db26d103ee1fe80fd244e1aa407d411f818e02bc03781e103ba08049134119800a06740ee815703be0b1c1e3822d023202ec543918f03ee0cc208cc3fd01fa123486d80fb929203ea07ec0851d5e278a063c005013e01bc1e385cf03fa07cc0ff8a87285a02ec0638569091a0044904812a818f031c9bf918f01b9031e00280bb0b9e17ec904409f80de077405781df14d20f1c11685b50b6e04641d78297013e14dc29e80c703e607fca16949b0fb1031e00285b50b5e173c33c40af80c6145a037c0af00c601bc1c5805901fa031c3538516818f02bc031806f0716016448680c701fa0b1c1e385f70c8a05443a08148818f0014057806300de0e2c02c80fd058e06742e783fd02ae17b42fb85ff0c8a1cec43782a080df001406385ed00de016405783c70b9e17fc08f886f058e0014057819d078e016403780c70b9e17b42ff811f235a04cc11682a1053a0e9c0a693d101fa165c96d414d878e05dc5ba90c101b6201a08fc0050bda08b433483fd02ee053416382610c96430415080490f7e047a0a6ca8707fa012407e8fd3023d04ce00282cb0a4a04cc43790b707fa05b408f4133800a14941658977045a1254150826325b6193a063c005033a02bc031806f00b20cf4063813f027a0c8c3fd8b52818f055c72880fd0b2e1a94054c083174101be00287bb00b202bc03183c7033a09b4163806f2a364f4405480c704360974099852502de0cf40ab80f5027a52fc7288fb7064a3e34395814c82df001401583c70b9e17eca8d816f2a9611bc85487d3115d05be002819d01ba061422382a1154228ba099c005058e086c12e802b17be17ec1e3822d010a037429486d107c6110429c92aa818f1aa43528528815300149e882c7033a173c054848d21b61a942ff85ed174204cc0ab85211ced02a600293d1078e546c163822d033a021409586a90916086c12e943905860cf40ab80c714fa52fc1d180a924d628bc03880c081531e6457f872d0e663efa037c2c7078e08b40b7817704c2082c0028059091a0cc4163822d078e06740bb8261005629a405780a9159e44bc098897300de21ac3ec40a9800a123419882c7078e430411682610b9e1eec0ce823b04da25fc15093150e221cbc04291690bfe0b0c8b8833d0f3239440bd8f971dd2))))) (q (q (q (ReplayFast.packedGroup 6 0xcf497884f303520aac99485f909e6142c35182fb03de26243fd8371061e31c4154854885570aac3fd8cfc855713cc310885f105204f41e885e30a62096c2b78791086e143428585f8849f0aac3c382ef00c62dec12742ef85561e1c2878b151022018c12742ab92260f5c28387f719d10a4e0b7814d0d4a00140728859050f00843fd8ae100590a1629a8757038d017e32c868322ca017a0ccc14d033109f63fb8cac84cf084c10089dd0541095e50b8c7702762e02129c1650b3909063fd8ac0842f04f45bb87fb16b1081e0a4815683df1fec6214165827a03d20afc2db0cfa03f205bc13d016d056e041841081d3104428083ba81a30b9c4a59203281d02b69238750805f1eac5ce4029805e00a4056845f210100be0178029060641ca056c02f00520c0c73c4029805e0afc01782670052056c84a80ad02560fc43f79098815b00bc7408029217e445c27791e5226e020c056874707e208440c68ac7173e04cc04840ad80ae099417b40299d0200a4321866b0ee61f5408c805520aa05947b640299d0200bc08c80d11eda42fc7668029213202b488b91371fe615040af87bb0fae425c3aa8300815b046c85f8ecd1c1241dc84c849f025612c42dd80ad031a14dc19e84390ad63edc8ff8f3101d22bfc3fb8b14815b03447b690bf1d9a53b400580ad067a16348628f3101d203bc0afc16520a903be1c48ba0815b53b4006800b22a23fcc85f8ecd20ee42642b2856b0a7e3edc3ac90c5212e1f7479882110c7603a402b80ac81a3382408c80558a0613ba017c055081e0a4c02a866d064e545c0b1815f05de046c7048f311d02545c0b18565217a43d4336802f01de403c7db903d040e1d1c7f980530a5218f43dd80d103de15e484c805f066a21cc3aa8869212e06e417a8a7482bf04440af807d21ea0154120873b0e8e0f5c43e8285042e19b41938f312a2e43d42998252842f015433683271e62443c004951702c642f487a858b07ae0a14207825303a6062c320831d0632085a129d01115a9090614b951682bf01f40e5951680fb018c5d0405580fa4234832805500fa057ca8b910f001253b40f784b101f503460b18669092e1a840d6405580fa057c06890f5033e41b4802866d221e0c9c78f805504a6418202ac0550a521c443a382ab205603bc969840704760fbc972904b1d86082c1208fe4833f27ac0b1835d0346002c00491050e4a18342168553033d057e7088de50c86095a068c07d1cde3a24321866d01a24c4421840d1820e190c6a39517221e058c004843303de12c408f407d80fa3a02040c57f010219dc92d835d220a00240d14081820e12c41cb407d850e020c03e808108d2420406881631c1243d4807827d06ba068c7b6800b0012057c392811b223a3eda1aec35d104109f60b1856508d242047048083020e12c409585bb0af22bfc2bd90990d023edc19a815f0eaa3db477c909681a3252c807865d1cae27ac46a92471f6e130479890951d9a09f404780d087831134225860d0f050a1e33f828687771a4c3618cac84e709cc19fc80320f909ce19f9093008641f4045922b08ba019c0348f37210a16347de901325c242641dd820f041241047fa8727242e09cc43984b910d23b3c0e0803702ee3dca1ddd05b02c23dcc77c87db21361f2484c833d0fd210e468541db87121f820e1cfb108ba3ed2055d3fb261602aa094c15702520e2a055d3fb01560d7a09bc2f323ca0cc209ad0f714b103460688135026e070a068c1a71046207c43b884103b604ec06843b187820ec41dd43cb828e42f4a5f43c187820ec482143c187621c7c84e43bf8e3e423a1ddc7310e32411a1d8c7150e561c8c82243a988c20ea47f343ab9c5639542058e7e8753102c76242e18e561c7c13390f705c10e9638f82e08747139460342e1a0f20b8483343998fea2d4a1c9c72108610e163fe8caa86d712344f5833086d32fb45f78beb092213d421c85e109d10c361868ad086cf40ec72f8461205d0cfe743909308c241f219bc67d05b604b216bc2d7209903f607e903a86673eb47d584591f690cae762845d1d950bde04182ae8433022c033821885e70bcc07d89ea85e744dc216870d085e1834988833085e3140427a83d685df044408f42eb82c6054454e42e9887241c216fc3ff05be39b422b8e7085c3116c74142df87fe117c232905c85670af41598ab285af414c22c904885a754b40dc42cd936a2bfa162c1ad0c2a2142131c7cf0c6a098a152c2a512250b0e2d5811e854b1fdc26842999eca3d7422c8f6a852f058c08f427f9122224c434892b052e070401b8f5f04fe3d6214bcfe31fbe09fe32d868284ef3eb40b08f6484c71c8c3b342618f4a25f424d865284bb13fc35a424f849e0f5c4898507192d093e1278aff09f22bda127c50f09f632a211ec81710122d92118c163020e047a113ce9b1e5603dc71e42258e561322111c22320be417422e90628447088c838845920fd088e22b846320e900161d880048443548c00242198f3600120fac4af000907ce2218004835706ac00241d383a600120f8c455000907be3cf800483c323bc0024011802200120b9c173000906460c88004839b17d400241cb92ee00120e3ca35000906fe4e4800483671c1c00241af8e5e00120d4c5830009068e394800483431d3c002419f93d200120cec3f30009) (ReplayFast.packedGroup 6 0x2b444d88af683b70bac38641cf80c6076c0e78ab683b7076c1678e5e83b7090415b81db03cb1fec59941db87de39a415480631a8604ac000822d000e0f1c859808515560e1c3a088ed21ea03720e7c063025600045ab81cf0552076c1168007078e2d9404287f510f22d8c172840c83b704ac5ab8b59023604646a18001165a029c71592e522f638ec5c88e710872139419e8e8312661cec2dd80dd0a66182a0e7c12b16ae000472f874505962d9401486cf165906f624682f3066103065d082530106394413c80c0835f058c19e419da1ea395c7418e551cb239fc7288e870c66017e38c805e82db05b43c6416f8c32279c334416d8c1a441451d93d0821342f4334844a81f7007c0f640b582c60a02030d12d052d005e57282af152e005c58983b31601005e18694b9214622dc196801715f101365b1875d17e9001695e8b448007000c00282d906fe02d4a22864703e900160018005009a0e04a22404d8002066c296800325da03ec19e82fb029a175c00186a300020e043f082d10f22280c15482cf05aa06f403084e108e60132030c791029a175c229804d809a0a1c79384df03dd0136378804d00c204240a28b5916ae2cb441a8b34828b0f74141862082132d94656953317ed013637883d10ff61fcc4b2896710c6230431084f71689001600186a300020e04a2287e128ce1e9c002814d02de1092002c6a30702519c3f087a723665114000912d0212047c34d81af000a189402685b30b220b443a4817702fa3344173831f075e08141aa83fc82131a8c000912d052e1092051c163274d023600890e100ea0d8a030c11100c600b408f4037a25a047a001c06300060004088811f005a06a40a48297067a1fec1e88af115821e741b6825b066a4ca458d40038002031c01b800300c2017405182cf02de05342d886a300020184501841f0836041c13680b505a206cc2658387295a023407cc14501f23b1c0798e9681f303ac07c8f26811b073c351800114061eec388912f10d63bcc4549127214e02340848eb302da46ec385892708d63b2c07c907e82db3b1407c907082133f4475c8f4f006640bc7ca81091ff905168198eb901da3c22051c6a30002000c01b8061140601740d480a3028a1a3c9ce93290869051605186a30002000c01b8061140601740d482cb028a489c3c587730f724e74974816d086a1d242ae828f05120c220a2c7050d2d028e001803700c2017416786a3000202d44cc80070dd90186351800111921f8403080a3273a0514a878a250f1d051619e8001028a132c16781cf033a16fc2b081d901f2072e767826f1d8906764bf847311720762051c0010a0901863518001091a4df4107868e806f000c351800110de00dc0ab814d02de066c03088c913421092030c05d042e280a01bc86f0d46000414b803708a62c74241816d059e1c8201bc001052e06a435187e1119202e42228061091a028c01b8647028b0b3c05a40a383b644b201bc001028a03ec0e583e9006e1e3416780890c3e02d414e8269045e1bb2030c00111921a8c07d81cb0c9a0b24a8781e5059e25fa01bc49b06260c2c8cc40038d46000400180611192089c32683970662028c01b8217039603ec44e878d05aa0b8c9748748806f00041138061119219340de819d006d06f607294350379085e0ac8157037b05b40a6811e806f1a8c000800300c2089c1cb8331014623243268037273a108c30c889d0f19028e351800117b6073a01bc00100c22324113864d02da047c0a6833d0d46000c1cb82d904060e1c05180371fde136410b89710f1a0b8c3a4937f1d61028e73f907f01e23cba01bc33d0d4600040018061044e0e5c19888c90c9a1eec388863308d624a410b89710f1a186417190e10e92013c51d937f00024be403f8869034a00dc0de8139036e028c40f42179d5e29f403f821709f6128203fce5101e23b9a01bc07f006e391a1cbc8c90c9a00040d48473008602e40b6833d023e05340ab80e51172083c0ec422780061a8c0008483044e19cc4ea81ce844f1a8c000800313aa27ba030c0610002031a030c6a3000201745018061029a05bc0cd82c90b0210d2030d1bf039e000435187490a86280c02e80030fa6055c0728397041e0cc458387b921c2187c0098015009e470c113806112e20e1c101912714fa0f3426c8e8e879b18ec7998e3b1d2e4334797406185aa1bb2001c6a30f76000438887e12366044414b811f244e01748df8a1f029a2c1c33b82d10a861d240ab80e5040a000c16a92df093e0e5c79383cd1e2a01847918efd0c661d9a030c06109be146479743cd9dc63bac7748a851db90e5e1ac8020837b3a7c0de8e2a866b1fec4e08ae684cb099419a437796c60ac459d435d95d21fec57843598ff62b821a2c6a506610cd602b82ae861f1fec5c7422197ae088491680dc860713ec2084301955e03b407b8e3e85ef1ecc33887af0ebe0d62178c2f103dd0bbe1bb822683df13cc088829700c60cf42f184f30222093c0f78c9715ee142c1dd86a30292047c0d48cad16b216cc2e4862107ba217442f886312a2228c414896505de4ca417d8c2b13e20edc62b82f70fe61bc43a486bf0fda1d943f187d90aba0d141a4832f02f24d4a17bc50b0d461e4442d42ef827a328c298825b0ade1e4421b850c83df1a4c0a481ef05571fec5bb41ef849e)) (q (ReplayFast.packedGroup 6 0x1ce0108041001a0174036877f00e60384897944d01322882039c05d00420104006806d0efe002c095800105422e4406e874103ee02141cd83e5090214ac0bd406d80021cec38289e701b901760068041004204ac0008119023601b402e80730e761ce438280dd220a112c87a80510026042c89d817b0b764b9429c80070c0a0b12039c05d008201b41fe800d0042000403982a0810b0c8415192b5073e02f40bd405d808201b41fe800b001a0084000805d01560214039d0f500e502ae020800d00ba04ac1fe800b073605ec3db917b00e20084006804101ba1d040a7408582560a7c547839f0f6e05ea02ec00123f60172036c2cf0041002e01082cf0082002c1fe90b7001200340108001172201b4039c1ff01b9002e85b8009001600340208021012246b41f2811b00e60774036407382c604ac00087470e7e037487a87250af64ce4153406d80022e44150805d8e760372006c05d0096003202ec12b000201b44f5833d00824794218864d003a1f8c02e87d8808f0084728813d039d007620888bd07750036095800100da27ac19e80410042011c85b809102f60e741cd800d0856007439e815b22fa1dea00ec2850ef50036023811100160024064800d025600040368119085a00743079293093a4422036c12b000201b40d180470256000403681a3216e002c0888119222e0104010826d0e2205ec06f83a1033e01cc21691370c1e12742dd801d0afa0b3c1b3950107560ea4192401d808200040959137132a1f642ca815b003a3a12039c5330aee06440c691ad03c24672036c119022200040959117004205e477c84ef104230841a08533024e183404285bb074e0eb403691b70b1243d44ef8051054d01b61d683a70082008400080ab00da01cc153873f053902ae8828153031a0d3c4db40858c1a16e4115833923e2004c11992670342448c1d7404180820004010812b25b6099a020c085004200044ee82cf0b8204ac38880410086076c218808b067a193425281df00ce124c13981d9164e22d4328887b0c5d010604280210002277416785c10256213c09680ab067a010404581df00ce125405a890b27f64584104883301d6099205ac7b3067e19441de840501850106000808501560cf401082cf13ba1704096884f007a0104048883301d6099439c8495255a07f43d98ae506f502ae0108001059e27742e0812d109e2684055808b23d6003441980b501d6077441f82af092a091426440ab80020bac0b182cf0b82268409581df00ce125415081c90b1a1c0c05584030f5a1bbc1834085804200044ee82cf0b8204ac3dd86a5010a041410b81d702c606ec04581df00ce1254150810b12ea16342c4870301b609848b08b75030106ee010800113ba0b3c3dd86a5010a04142e0821703ae25040b191e9037609b40958711001200f4020803f235a20cc4ba80eb07ae01141cd839f0ef60a8c315873909920914253827f0581075e0108001059e27742e081bb04da1c4419e813d001e022c8f5804101223a947c184b91f69003e02780671f56003c7d68ead1f69041600086a502564b84386804303b610c422086110f0204142b341bb82560004096804303b6022c19e8067125d021600086a50042277416785c102560214096870d0086076c218808b067a1e0403381d9020b1f8c02ec38100b902160008021010a04140f28b2c820b4b5c082812b00024584352802113ba0b3c2e089a109e60adc5ab8b650922029ca7f88330eca010c0ed84310fc61f6430883810f7104165ac8abb056e2cba042c111045a001c1e3838703762aac9968044804304ac00080e5022204140eb82a90042018c59583c703d60114004806b03de1a9410b92e1010a10c43a586b90c1a1c3a0f7c1d7020a018c0f7837703ea0ac44068b3c83eb000409581eb0222075c082806316560f1c022806900d6008415480e516b22cd47908f0108721cec19e81db109d07ae010800103de020c0728e3a804307bc010806306b1075e0318001025604140f58b3516ae07bc57081d7010613cc081898f108907ae0fa81ea844f200423641f58ff600820f5c1ef0256075c0828001010613cc081884511f61fec5b782f91679075e0828b590556041608283dd03de000404180e509e617ac0f58227045e282428480a103ae07d487a824117da32b41dd86a5279a30ac1db82710b8a315a120c2b125e508be1178ae0844f03940f781eb0bd604141ee8001010613cc113827b0a122614117c7fb1425089e1138ba905622e52113c2b7055a2fb20ebc00103de020c072833d027a075a0f5c0010256020c27983dd22da07ac15882270ff6300a113c001010613cc1ee916d03d60adc158937910c220ac0658a09014217ac24884e9086e10e419e81f50ff62e6a0fac2a9022204ac00083c702f6453ca80884f008a0bac3a093ef147507ae08283dd02564de4430882b0002020c27980cb141202848b688650bd605c408881f5078e05ec08c81eb136212445fb836909d225ac21b852f0b1248b471d41eb89e604ac082800101060f748b680cb141207d49bc8861105602845f587012a66131c125807709d61e44352848f067a10dc0c68a8103d64ea43ec41f5901626c420441ef83de07d40318ab683eb09040f7c12b07ae04140fa81ee842f1a9442741f582560f5c27987fb15ba26c458a41ef89e6) (ReplayFast.packedGroup 6 0xf7c1fd839d149e02e4079920320f900361b7833d02661f140068399027a3ef206cc37306de0dd43e287cf06ca22043fa8b03186a02e404180d90d22424a06cc0f301b20d7c894950907ce11f473a40d981e6252c83e40b58a261fd41b98375016a30d205cc6a7212502d6000816303ce047a01dc06308fa003c1e48201041a085419e80b502ca0ca40b5835f1f5a3eac7d18f831f1a1f4401d91cf06763eea05ac33d001e080410682150426055c05a8fad1f563e547c18f8d08ae10ec01d863d1f6202e4439886903823f1c9848fb71d4a08ec2629160817346ec8e6826d121d02d619e8323009e3f4480c902f204e3ff431e837100760b4a057cfad1ca2116c7d5408f832a12f2036ce830e2639fa034c06906621f8400080ae80d3037419880b90b6e47c408c811b000201a4036805b0fb101b61c1851680d302e42db91f10662046406e811b0002232c3ec80ae80b70e1c46540339c0e350c2308df08063041c77c806d0a2e1f8c1c0815704a6365a007c33d01ba052423e803305320ccc007816105ae0df41c480b4801f088c06e814908fa0ccc019829900620aa4000813d009e003c11e404f827a04fc5a38257057a1e62007c0dd0f760e0416b87e102c20ccc0078357036100ce018822300020cf406e922d066604f40a491f900ca213c154806302ee20cc0758aff0f322adc15982b912162ac2018c223025a0374031833d00b6081406e91f900d248b410782d7020a013c019803112061164803404f9f5a11647d540338e16249c06e820f05ae48b408291f9002600fc0008033105e0964264862d009e196c3e791c8809f03748fc806920ba098c803403390ee03748fc8065109e01a4027808f006641748038035034e04e44114033811e21d4421887310d2116421c90031fc2069c3198033103e06dc0a0823b01b209b419b410581ba47e4032884f00d2013c7f8907520c63ed480681a50c7a00ec484887310ee231c4349309037208ec17a8a3b0a82106424f9161027220cc047882280b70cf406e812d041e08140fd82d7021e041423e915d031e0564427832900b63d7422c8f6480b7044c82e8fe7200e3f1432e805b26dd044e22c865b087a3f84801826b2435043e06e90751fe2418c7b5900d1f8a05844338fb50e1645748e7832902b10416082845904ed04167d581611eb903ce19e8439004103c6078824307a503c60f48fd081b72d8c0f18cbc813f02ec04f40c98ac222d426e907d018b1e4c23640c3901a1a62055caaf06023a740788e2c814b3a1c22d907c813f041c0d68a952a5d0016002880118690016624813d03061eec04f85a3000a051442f86f11052150c35381d10041027e3dd8c530ffa212a04dc48505bd011e0318041898e010400182a48083026c1eb82a50082031c19e4041810615940208e770a020082020c6a5013e05440238040813f1c3411183610dc6227453b87d88137000415280010136244c3fb8ad28137026c000809f0a5217ac1ee83d70002244c67486f326f2218c4b28c090fe5027e00087ea8137000448987fd0fee33ea04cc6a90661025e1b7891c812b2dd40f9406d896216ec0ca929480a719b4029402f8c3e5222010c0210f76018c1dd40218002044408f81af0042000c0008565005e000401081a900924ca42b28111023e16cc001806d2a2e491c226925b033e1d2400487d9128e52bc2ab8073aa2e3bd492d92471cae29f41c7819c80db01242b280010222000c03680470d4a0daa023c0010352000c0f88be324723abc023839280db018c00080490292000c3888427085201444ee808b22ba1a941498859009e0e041078b4b1f2a3ec47d68fb501e6146a028c001068901262b2800300820f04352800100060cc402183151242011e10787e28083000c000802f8cf61a9411140218d1a018c655400d8266055a005c52900030524031802100020104006800b005e011c16786a501ba43d43688111043e086c0b18387005601240624047805e003402080470d4a0372023c02f0042000487a8051014a1254220402f8042000402390f5005e014405282cf054101765c787fb16c501460958001246a004c89d4047805e16d4005800d0082000406e8747028e05dc00e8411067a54040f9809b218900be08d8001001a010402880dd0e8e04ac96d80470016008400e833d02c607cc05c891b021e1dfc017815280a3011c010811100a204642dd4051800243d41d383ad00a20b3c14f4047808e002c0068041004204ac000817700ba01b487a8071092a00a420884c70776020c43c840d01963a5c2538e3680db000406e8741003a0cf434883c90a720b1202ec00b02ee0034020812b0002017406e92db0e821d1c0a38411003a540419e80e10d220f2429c823680bb002c0bb8021025600048889235059e4414089874b172242dc0708131046642ec96f404780ba01b4299833d0082000400e841100ea020c023406d82320544005800d0082008409580010ab205dc09785bb000e104404f84c7010600a469f84a71a6d017600681510082002c02e8559000204648aa812f0ec24f1c1ed405d800214cc19e844d0039002e005800d00820084095800100ba01b403987470596037487a8e5700ea15ec88281630c2e044404c87b7012e02f42dd8095074e0a9a04cc11102f644241cd839f291e0a9a042c1112211))) (q (q (ReplayFast.packedGroup 6 0x16bc001805f01ae221c35483810326528c00d811508421f843c88355065e01a403080f480d305ec9ea80bc80c316c41cf83c70dd61af4378814480bf046404c405b80561f8a02cc47b226d015e16581b2809f044413c809102aa465c1a5829d0036060411680bc808b203c92e87e5153e4ba2021c303098d00f6236810d10022adc06789848063018c0a4803d006200ac001803384a63ec2018c031029200ac01e800306ca093c1988ba104a600cc03f80f700e245ec752403d82920182018c38100f600ac0018365018e00c41c480330056000c1278fb0806706fc0a6818901e900c60158003067a052405b402b809e00ac01883310446083c0218389070248ac045885900ce00cc19e803f027e00f40798753072641c41ae84cb01da0caa01ec04f005600c419882230086022c0338389006600fc1c0803d03360534129403f83863eb201ec043086624843d84033809e00ac01883310446010c10c403180c60e1c015804f0062037400584bf09820004022800723460afc2588111006604645d0805b010639fc72a8e2b2a3a1c8c1238bce806305244ee804f005601141078389070e07f40a48209021600f4970942d007e010c0458067000204440c081191df202543ec8031001500fe2609160807b01140fe820f0216013c0158389070e0e040a48001001e088401e808b00ce28ec19981f30b5203d402c8181027645840348936807b00fc01e817a808b01140a480e4808b0004015804f008a0374019800b097e130415f811900ae0fe416d8387011e4f42022c045041e07f40368f00808b0e24022405786ce250c20940458002013c0228209041e01cc970800b0982017c02b867d173240ec391903c80e70e1c015804f001e04b44278337044201cc075883323d605dc03382990b1a1f4c22480550a8e048c9e887c110950116022806d8002039a02fc4bf17b10116015804f000214a406e8001097e130403980830bbe38ec74183a31ce100ae027802b008a0e24036805e80e72bfc4028ad080bf00044a58e571dea491c92d87bb1742020c7368e7f1cb23a0c7288e870c62017a036c02b0712011446a8001009e1eec548806d0982491c92d8ba101060674101894280db002c022c06d0056013c022848d0102496c08387bb023e1f640a68ef900e6080c1c480c0810300ac225861924b6491c0278045091a1eec5ea87d904063be4039406d809e06f4022cef50057058c015804500da01ac0d491eb23f20212036c02b009e06f40158230808b058c161802b800214a4083838102c605240158533008a065c57d815324c21a1426084b10109011601580010a521f4c538818b0fce0202015c38900020e1c015820f008a1f4c3d291051742015451d80831a86391c74280810a8e39b2022c04f02c600ac107814902de0e1c1c487d901c6011451d923500da0e041c38389015202bc402808880db00040548afe808b00042948107008a131425a802927522e8402a90c9010601b47238123109501160008529020e43d40c0839b073e1e3430690c9064e0a9a015c14902c60004294810707020e1c027802b24a648dc68687d904a218349d4402b800214a40838045005603840c080ef07424f441c4804f01c602040af40e1809e13041fa80fc808b05240008529020e0e1c022402b829200042948107070e0aa40158045947609240bc9105008a03843d28b9101c500ae1548389000214a408390f5070e013c9e8867d01de05ec1fa84b5043600ac0bf85790fb103be87a839b073e0bb408540e3a1ea00041c4804f01c6057c16d81850435038e02787d9000214a40b1816f070e05b2044cadf01122ada057c80515d102a60418e870fde3a0a044c87115f101560ba880501c5013e057804f0712058c02a8149006d01563eb82150712082c1e486a504221a543b9808301520154044800a81c71fdc65b40898292022202ac163122201542bb9137107212c40e680290e5603c449d40af8d4a03ba054c2111cbd02261c486a507020d940448aff010624dc2e180f4809f08443528381071208543ea833d2a2e038c054815703b21cac38f8735009e00a42b08fb90dfa02ba054c7d5042a0e043528389067a545c0718695042205340548109049e14a473b4109820e047c72f872b05c212fc01440e395fe020c103873c8113084410a83890e22058c044811312a60e94336810901c62a5433e41138e5600a2044c1630faa051c85e910f0b1600241e5838716e901a60b1806901121f643d283890e22044c4ee925303fa04b44278ba101ea089406582bd056a04d2089c71101fa03745d087310e561c7c0418029262a3a2a044c7110112432c86483870f190226083811f07621314259864727520c6406f406983161f5c3e982eb01fa01a439883be80d3058c0fc8068804b02240438024821f095412f410581ce432c1f286c481b31fec4008c8481a3008465440b98b0a0c4204bc09719020dd462e40b58af2438a006d4b324d1001600280630169001600280630a2500163e787cb001a1f143dd83650f6600141ba83730fea30d405c82e7160632fc34586a701e6020c06c83e70da6034473991f9045103665b2813d038a1882002c00d0f761ecc00082d902660dcc26b87f5000a2d1205cc00120fe4244010875723fa497433b908f09b641d2006c0d90f8a1f3c1b282d9001a) (ReplayFast.packedGroup 6 0x46400a8163078219ea004c0030a2e046400d80130006002410789d5059e0b549bf800d06f21bbc0a680e50232104400f8aa305dd00360a680e50232004c0018163067a1ecc00b80fb01550026353811902c6169c4cc8751001a0cc4246801101a616fc3398721259e4dfc004870f0146015c085942b295d003608c86a70ea20d940b1833d029a01ec08b815d08224dfc07c80bf006200bc006830e8063058c19e814d001a030c037402f82c6053406d401b803604942d385b109a602ec26680030a2e004c0018163067a05343538753059e1d2417186f1299249742ca8411003e00760268bb08037004c00181190a2e1a9c3a982cf0e92083c19886730e1e183c05140138026006c08c80230d4e083c3a9801b0026008c04386a70232058c0a685a70b5e4b1c00e80d70326058c0a680d7041e169c3a8802f03020f1c8c4402f829a058c0ab8343068e16cc0be8061009e043a00ec01b0026021c2d8801d134a10040d5401d8046008400180430026008c00d81190006058c19e820f010e1a9c0b1875101a615843d983490ce2007200dc1190026058c77a80158006058c19e80e905d20eea009c1190036123400180150836145c0b18331089a004c92388d5091a02b43a480e90822470c97c40158006145c00d848d037a10841988011006200540018163007a16fc33980d3005e0b3c38187530c0e23b4376402f8042058c19e814d13de1c3c16a92e526ee00bc2ca846d006604f402e403d804205343a882cf01ca00f479987ef1e6d00ce0218ee48063006c00181630b6616c42d385af0f660d2408c8331091a02d492d867710d6004c20d91fd0f5e071c30f802302f2466c00e92ad0ea20b5411c401d82c61ebc17180452699006e08c8163003a260400d80238006145a00ec00302c605342d385af003a1ecc252868b069a15640118b05219e0844150841b049e40cc7938275072a20044c2402382c60074353925b00371a9c00d401d802a000c0b1814d003a04a41c581ff0062008c34886a70896006a011c00323b6008a018c0030b4e16bc2ac85d10ab5008e0b1833d0ac201e4127840126ed00760b1833d00060054011803100a6084430389d1049e007479340318ac2026c127841b0ad21cf44ae831701063aac37a402382c60534010869104221a9c303844b019100760a680c52109005608c8163029a024413c801502ae0d1c1a1834f004600741a5800301364794321814d04221a9c12781051e4e0a8416687fd08d900760a6816302ae0d1c1a1834f002a0074011c1630cda023200ec0930037000c0b1801d067900560a6816302ae0d3c1a183470006006c00a808d06f21d8200dc163029a000c2d781c7232e01d419880010a2d005608c83308007058c0a68015046a000c00a811900610056001801b02c6005477a80d508ee027200ac003002a006c0a587e307fa155c08c848c8007005400d81630b62169c2d7866d089e545c23890e1000611d42ac80750fae222c2d6914d049d005600d81630046012400a866d089e1f5c23890e100ea00ca00ac01b0092008c0b18119002216cc2d885a7007e02d42298a030fa6005403583fd12e6087201fc7e102c6053411a8119007d01260b1802580561b5a011c01b02c6008ca8b805a8047006c011814d02c60cf40248119004a19b44c0847121c201d4025817700aa094c090404b8b62169c267824f25f22e82019c163067a012408c85b10b4e222c2d684cf049d009600d8119029a1f8c3ec80b900a1008e08c81631dea113c06a8c38803704640118163067a0534019804900961a2c198801b03aa00ea00dc03300961d5c01181630d162e14241864d163a0cc400d85af00b205dc058878d010e0e34012405980961e440b1833d0036008c0a6804900aa2e8407a82530a623ec475280ed2285012e0b1833d003600cc011814d0092158401f87d70096222c0e58ba104a61f1a025c01b02c60cf401f8023029a012423f86a9007500fe01887e08067006c02886a90046058c19e804902c6008c00d814d00b6094c182847f0075008e00d8163029a16bc08c80330056008c0c381c700a2012c8f2817712de01645d082531f620c1475289dd01da3b9a011c163067a006c08c80330f0200fc345856105e201645d0825d0a2a008c654405980560a4a01fc16300360464019802b029a169c2d78331044600fc5f184310526094a019c14d02c6006c08c85b10b5e000c40c824f0065014601887e280370464028805f02c6053435480910906016400d950e80b3014402f8163029a1aa41fb81568037058c0a6805900a2017c3548483083a221c08a801b02ae000c13c838102c6053406b80670fc246cc1aa87a7065e1e349e8814d0b660f1406f8f4909fa20749bf82050d7219f418d82cd1e110166028805f02c605340ab809100d2026409280592a1e1f641a787e280d3014402f8119090901860b1814d0369017e0b1814d012211f402f81190135017ea76892100b501460a6816302ae02444df805f08fa018402881190056026c1988137084e155c660809e80a304640a6816302ae017c23e8051012201844df809b066204dc213855702c6053423e802b02ae1f740bc80c10cd60d4c1aa881d05b5018601585af2652074c9e8811906624a8c3528ba1010639dc7238e691caa145417e405f829a058c0ab8091067a)) (q (ReplayFast.packedGroup 6 0xb2003c063001a000c2f081490126018400280470922025c03f8861105613b4044885d11ba21940b8896b00d614bc29880012652001c3fb8012800b0524004801d0006002c21c80030aca0074012800500c60004004802b209a0fbc8178107012a050c0288df10bca008c279807900c22184790882b01ca44bc145828d09d2009c24780148013000c2b2801d004a018c00484390022052400786f320f1005629f8044801f018c3788003003a002400780928023018c004801d000600443788149009a003e030800f00d900460028063000200b40018565003a009400484391bde14c42f090790fde1fc42b688fd120a24fc43284e326d6010a007d0fb00ed00160018565003a00940838023000a016c0078781096224442ab854d00d1001634a81070046001424b84b3096a12c43c78c10800b007435087730cfe000c0418107004613cc022852f000a1e4400884390bc20064480856c8023018c006c009001720140084009995a1fdc0684005820e007401586a10ee6011400480030aca020c2a08025093e1f743c2806f001a00147388e691cda026c7238029087a00e431a8419118a2334385882722ee3f1472c81f71ca9002600e86a10a6a06b40018565004a041c01184bf0d622a540048005003a00ac3ee80830a8900260838023097e1314001801d0aca020c2a08025093e018c3e8855f0012007c21f8e711c5639b431c843b087a00d40458419065207744628ab91cb100260838023097e000c2b2801d004a00ec8fc808b07ce005a002c1490075000e0018005014605240198063012617a4005801d0106021c040801507ba002200ac03f00361fdc5d9400b80c6024c03a8046800b2014001c063002a0044001801d0106052404983cf00120154032801b0081000e0318015002200140a48002800b01840214003802a027c031833d0126000c0058031008e025c93d886110be428c4248855116e012415483ef007a014c09d804b000a01ec02c802102cd012e03280070081001604f80630006002c19e803d0d5220b41c3889d0e364f7c330831d0009012604983cf00ae13dc050805d00920f0c0464031812e005404f8063067a015408881490046024c038807d001649ec43090a3109222dc02b806709ee028403d804901be0e1c354803d27be05cc18e8aa6802b018c0688015012e011c018804b1362010e0a48092806300540238097013e018c01680d10292000c049800b00c201b442e886111ba21240358043000e00c402c80a1078500c603d86a9058e20da00ac09f00c60cf4068801d0062017c0a48063005a010c1dc80990106179c049817100c20f74036809100e6217442f823f0142215441d82dd002a013c0478511013a037c08e816880bf006c018c01d0106018c06880310096022402f8f3312be3a0a051c06304f900463fd8010813f018c04240418ff6010204ecc350fee012204dc0a520d5020602587f717ed014640287fb00a101563fd8080807b1aa42e24037807a01940094021878a0474050817a80130024010400180020152001c003006d00ee000803a8133000412e40978002093a04ac00105fd024e00080f481231424010407780ee0082047c00109cd0236000893a81170004059408381060082044c0010529021e5b68020810b000428b40818002135203fd401004101f60008a8280f34f84010407594620082039ca09004101c600082cc80df000c465406da8ba0082035d375004101a6001910880cf040c0104065856e0082030c0cb0041017e066802080bb029c010405981fe008202bc1010041014e000893680a30004641404f80023172026c00116c1012e0008bf2809300044254045800616ea021c001175d01060008bce807f0aec010403d857a0082019c507004100c600080e6805f000460e402d80023322011c003023d006e05d801a8043000403e401f800219f416d8146803b000c0df401b8786001a00bc06500ce066200ac3810721004e00083b480230084684400d8eb2149a004c50122d9000600181110002047a002c3fd08a646b421a80dc8007018c00a800d0046008400280cb00220f74004800302c60cf40a6813d2646218c4b2801302ae1ecc5728c451f510056006802300420014065802d0006053411340058006001420840138bae4ab49f88012800b0034002927b10c6259442f882910c220ac011802100020f74004800302c60cf40a685d7002a26443f994610f22005c02081ed128e004c00e4017804200043fd80d90d76004c4a386b7132e2f4200ac13d00021bc43f7870103a21a9c3a882cf0d6e2fd2002c023004200040088009100200140168f130a021a9c8ca40118012058c0a680e504f2005c00892a5003500460a680e5003e0a6c00480110029007e00b800902c6053413c835f002b006c0018163067a00543ce80d903d9005600680bf24f6218c4b2814d01ca0b3c00083dd02c6273437887510d4e260400a401b802e058c0a68279017e00340048003067a49ec43189650036285c12680971f51006e00683dd0006058c40281ed070a1bcc4e6401782c6053413c80e50012000c3d980170022145a00bc14d01ca058c3d983e505360bda009c1dd059e0f940b1814d254a0d6c13c8350801b00344008003029a01ba008c163029a0b3c9568a2104f20a42006c003029a0172004c0130012) (q (ReplayFast.packedGroup 1 0x2014031800d000a011c04b80030292024c03080790b1e26c443090a3000200bc42488b70092012c1728036800f018c0068005008e0524049800700ea) (ReplayFast.packedGroup 0 0x31808500021fec0034001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32320 : (runProg 6 (evenMask 217) (s32320,get4 s32320 0) p32320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h126 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u63 Z3271 63) 64),Z7576,(R u1 Z3 1)⟩,⟨(R u84 Z1025 84),Z4494,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6616,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u12 Z156 12),Z3533,(R (R Z7798 u44 44) u108 108),(R u12 Z156 12)⟩,⟨Z1172,(R Z4668 u126 126),Z1172,Z1172⟩,⟨Z1863,Z5702,Z1863,Z1863⟩,⟨Z2645,(R (R Z6864 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R Z377 u16 16),Z3721,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1327,(R Z4856 u72 72),Z1327,Z1327⟩,⟨Z2037,(R (R Z5826 u103 103) u126 126),Z2037,Z2037⟩,⟨(R u63 Z2807 63),(R (R Z7100 u44 44) u108 108),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4020 u72 72) u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u84 Z1448 84),Z5299,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2233,Z6196,Z2233,Z2233⟩,⟨Z2986,Z7311,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,Z7640,(R u65 Z31 65)⟩,⟨(R u84 Z1041 84),Z4527,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1752,Z5587,Z1752,Z1752⟩,⟨(R u113 Z2516 113),Z6713,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3574,Z247,Z247⟩,⟨Z1197,(R Z4704 u126 126),Z1197,Z1197⟩,⟨Z1936,(R Z5723 u126 126),Z1936,Z1936⟩,⟨(R u84 Z2669 84),Z6921,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u12 Z473 12),Z3765,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1355,(R Z4894 u72 72),Z1355,Z1355⟩,⟨Z2068,(R Z5858 u126 126),Z2068,Z2068⟩,⟨Z2850,(R (R Z7138 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4210,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1488 93),Z5449,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z6288,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3028,Z7345,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R (R Z7671 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1107,Z4567,Z1107,Z1107⟩,⟨Z1789,(R Z5627 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z6754,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z302,Z3619,Z302,Z302⟩,⟨(R Z1224 u20 20),(R (R Z4782 u72 72) u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1963,Z5743,Z1963,Z1963⟩,⟨Z2742,(R (R Z6994 u44 44) u108 108),Z2742,Z2742⟩⟩,⟨⟨Z525,Z3843,Z525,Z525⟩,⟨Z1386,Z5242,Z1386,Z1386⟩,⟨Z2136,Z5996,Z2136,Z2136⟩,⟨Z2878,(R (R Z7181 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u84 Z923 84),Z4326,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5489,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2331 45),Z6460,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3056,Z7489,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,Z7743,(R u1 Z103 1)⟩,⟨Z1142,Z4607,Z1142,Z1142⟩,⟨Z1828,(R Z5661 u126 126),Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6824,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3675,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1260 29),(R Z4831 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1990,(R Z5786 u126 126),Z1990,Z1990⟩,⟨Z2776,Z7057,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z568 12),Z3883,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1411,Z5264,Z1411,Z1411⟩,⟨Z2187,Z6088,Z2187,Z2187⟩,⟨(R u113 Z2939 113),Z7254,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4414 u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1581 93),Z5527,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),(R (R Z6544 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7524 u44 44) u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3275 64),(R (R Z7605 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z1029 84),Z4500,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5563 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2499 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3540,Z7804,(R u84 Z183 84)⟩,⟨Z1178,(R Z4687 u126 126),Z1178,Z1178⟩,⟨(R Z1868 u108 108),(R Z5709 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2653 u20 20),Z6869,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u1 Z408 1),Z3735,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,(R Z4863 u72 72),Z1336,Z1336⟩,⟨Z2041,(R (R Z5833 u103 103) u126 126),Z2041,Z2041⟩,⟨(R Z2835 u127 127),(R (R Z7111 u44 44) u108 108),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4032 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u84 Z1457 84),(R Z5305 u126 126),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2237 u108 108),Z6228,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2994 u126 126),Z7320,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,Z7646,(R u1 Z36 1)⟩,⟨(R u29 Z1056 29),Z4534,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1756,Z5598,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6723,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3591,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1201,(R Z4714 u126 126),Z1201,Z1201⟩,⟨Z1945,(R Z5728 u103 103),Z1945,Z1945⟩,⟨(R u84 Z2674 84),Z6946,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z495,Z3794,Z495,Z495⟩,⟨Z1360,(R (R Z4901 u72 72) u126 126),Z1360,Z1360⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5866 u126 126),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u64 Z2854 64),Z7148,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4223 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5456 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6408,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,Z7351,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,(R (R Z7690 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z1116,Z4575,Z1116,Z1116⟩,⟨Z1801,(R Z5641 u126 126),Z1801,Z1801⟩,⟨(R u113 Z2554 113),Z6759,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3635,Z308,Z308⟩,⟨Z1229,(R Z4809 u72 72),Z1229,Z1229⟩,⟨Z1968,(R Z5748 u126 126),Z1968,Z1968⟩,⟨Z2749,Z7014,Z2749,Z2749⟩⟩,⟨⟨Z554,Z3861,Z554,Z554⟩,⟨Z1393,Z5249,Z1393,Z1393⟩,⟨(R Z2158 u44 44),Z6016,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2887 u128 128),(R (R Z7208 u44 44) u108 108),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z927,Z4354,Z927,Z927⟩,⟨Z1553,Z5499,Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z6476,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3063 64),(R (R Z7494 u44 44) u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R (R Z7751 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1146,(R Z4627 u103 103),Z1146,Z1146⟩,⟨Z1837,Z5675,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3682,Z354,Z354⟩,⟨(R u93 Z1286 93),(R Z4838 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1999,(R (R Z5794 u103 103) u126 126),Z1999,Z1999⟩,⟨Z2783,Z7062,Z2783,Z2783⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z3966 u126 126),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u12 Z1416 12),Z5272,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2205,Z6124,Z2205,Z2205⟩,⟨Z2952,(R (R Z7265 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z979,Z4434,Z979,Z979⟩,⟨(R u93 Z1593 93),Z5532,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2397 45),Z6560,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3169 64),Z7533,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3279 64),(R (R Z7614 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z1033 84),(R Z4508 u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1723,Z5572,Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z6656,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z218,Z3546,(R (R Z7820 u44 44) u108 108),Z218⟩,⟨Z1186,Z4696,Z1186,Z1186⟩,⟨(R u45 Z1873 45),Z5713,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2661 84),Z6888,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R (R Z4879 u72 72) u103 103),Z1345,Z1345⟩,⟨Z2047,(R Z5845 u126 126),Z2047,Z2047⟩,⟨Z2840,Z7116,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z756 80),(R Z4038 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1473 29),Z5420,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨Z2999,Z7332,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,Z7654,(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z4539,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,Z5604,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6735,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3596,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1209,(R Z4769 u72 72),Z1209,Z1209⟩,⟨Z1951,Z5733,Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3800,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z5902,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2858 64),(R (R Z7153 u44 44) u108 108),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4239,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),Z5461,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u127 127),(R (R Z7370 u44 44) u108 108),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3403,Z7708,(R u1 Z89 1)⟩,⟨Z1121,Z4580,Z1121,Z1121⟩,⟨Z1815,(R Z5648 u126 126),Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z321,Z3644,Z321,Z321⟩,⟨Z1236,(R Z4815 u72 72),Z1236,Z1236⟩,⟨Z1973,(R Z5762 u103 103),Z1973,Z1973⟩,⟨Z2755,Z7022,Z2755,Z2755⟩⟩,⟨⟨Z558,Z3874,Z558,Z558⟩,⟨Z1400,Z5255,Z1400,Z1400⟩,⟨Z2172,Z6052,Z2172,Z2172⟩,⟨(R Z2891 u128 128),Z7235,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z954,Z4370,Z954,Z954⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5506 u126 126),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2360 109),Z6496,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3080,(R (R Z7505 u44 44) u108 108),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R (R Z7769 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1151,(R (R Z4642 u103 103) u126 126),Z1151,Z1151⟩,⟨Z1847,(R (R Z5685 u103 103) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z3689,Z360,Z360⟩,⟨(R u93 Z1299 93),(R (R Z4847 u72 72) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2003,(R Z5805 u126 126),Z2003,Z2003⟩,⟨Z2787,Z7083,Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z3994 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u12 Z1425 12),(R Z5287 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2212 u44 44),(R (R Z6144 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2959,(R (R Z7275 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u84 Z1016 84),Z4452,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1627 u16 16),Z5537,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),(R (R Z6576 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R (R Z7546 u44 44) u108 108),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3283 64),(R (R Z7636 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z1037 84),Z4519,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1737,(R Z5579 u126 126),Z1737,Z1737⟩,⟨(R u113 Z2512 113),Z6680,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3566,(R (R Z7825 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1192,Z4700,Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z5719,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2665,Z6897,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z452 65),Z3761,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,(R Z4886 u72 72),Z1349,Z1349⟩,⟨Z2051,Z5853,Z2051,Z2051⟩,⟨(R u64 Z2845 64),Z7123,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z776 u77 77),Z4194,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5427,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2301 45),Z6272,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 Z3012 63),Z7338,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3363,Z7663,(R u1 Z44 1)⟩,⟨Z1091,(R Z4547 u126 126),Z1091,Z1091⟩,⟨Z1770,Z5612,Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z6740,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3615,Z292,Z292⟩,⟨Z1216,(R Z4774 u72 72),Z1216,Z1216⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨(R u113 Z2720 113),(R (R Z6975 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z516 12),Z3813,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1382,Z5231,Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z5968,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2869,Z7158,Z2869,Z2869⟩⟩,⟨⟨(R Z907 u20 20),(R Z4248 u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1509 29),Z5476,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z6440,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3051 u127 127),(R (R Z7379 u44 44) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3439,(R (R Z7715 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z1137,Z4599,Z1137,Z1137⟩,⟨Z1821,Z5657,Z1821,Z1821⟩,⟨(R u49 Z2577 49),(R (R Z6811 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z326,Z3656,Z326,Z326⟩,⟨(R u84 Z1245 84),(R Z4822 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1978,(R Z5777 u126 126),Z1978,Z1978⟩,⟨Z2764,(R (R Z7046 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R Z562 u76 76),Z3878,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1407,(R Z5260 u103 103),Z1407,Z1407⟩,⟨(R Z2183 u108 108),Z6068,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2927 113),Z7248,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z960 u20 20),Z4402,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1567 29),Z5522,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6520,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7510,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3506,(R (R Z7778 u44 44) u108 108),Z139⟩,⟨Z1161,Z4655,Z1161,Z1161⟩,⟨Z1854,(R Z5696 u126 126),Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z6858,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z369,Z3710,Z369,Z369⟩,⟨Z1311,(R Z4852 u72 72),Z1311,Z1311⟩,⟨Z2033,(R Z5812 u126 126),Z2033,Z2033⟩,⟨(R u63 Z2801 63),Z7089,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4007 u72 72),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u84 Z1441 84),Z5293,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2229,Z6164,Z2229,Z2229⟩,⟨Z2968,Z7290,Z2968,Z2968⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4464 u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u80 Z1649 80),(R Z5543 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6592,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7568,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u63 Z3272 63) 64),(R (R Z7590 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u84 Z1026 84),Z4495,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5557 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z6620,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3534,(R (R Z7799 u44 44) u108 108),(R u12 Z159 12)⟩,⟨Z1173,Z4675,Z1173,Z1173⟩,⟨(R Z1865 u108 108),(R Z5703 u126 126),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2650 u20 20),(R (R Z6865 u44 44) u108 108),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z378 u16 16),Z3722,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1328,(R (R Z4857 u72 72) u126 126),Z1328,Z1328⟩,⟨Z2038,(R Z5828 u103 103),Z2038,Z2038⟩,⟨Z2817,Z7107,Z2817,Z2817⟩⟩,⟨⟨Z724,(R Z4027 u72 72),Z724,Z724⟩,⟨(R u84 Z1450 84),(R Z5301 u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2234,Z6200,Z2234,Z2234⟩,⟨Z2987,(R (R Z7313 u44 44) u108 108),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,Z7641,(R u65 Z32 65)⟩,⟨Z1042,Z4530,Z1042,Z1042⟩,⟨Z1753,Z5593,Z1753,Z1753⟩,⟨(R u113 Z2517 113),Z6717,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z250,Z3575,Z250,Z250⟩,⟨Z1198,Z4709,Z1198,Z1198⟩,⟨Z1937,(R Z5725 u103 103),Z1937,Z1937⟩,⟨Z2671,Z6924,Z2671,Z2671⟩⟩,⟨⟨(R u12 Z475 12),Z3767,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1356,(R Z4895 u72 72),Z1356,Z1356⟩,⟨Z2070,(R Z5860 u126 126),Z2070,Z2070⟩,⟨(R u64 Z2851 64),Z7139,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4211,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1489 93),(R Z5452 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2310 45),Z6356,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3029,(R (R Z7346 u44 44) u108 108),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,Z7673,(R u65 Z65 65)⟩,⟨Z1108,Z4568,Z1108,Z1108⟩,⟨Z1791,(R (R Z5630 u103 103) u126 126),Z1791,Z1791⟩,⟨(R u113 Z2551 113),Z6755,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z303,Z3620,Z303,Z303⟩,⟨(R Z1226 u20 20),(R Z4799 u72 72),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1964,Z5744,Z1964,Z1964⟩,⟨Z2743,Z6996,Z2743,Z2743⟩⟩,⟨⟨Z531,Z3847,Z531,Z531⟩,⟨Z1389,Z5244,Z1389,Z1389⟩,⟨Z2144,(R (R Z6004 u44 44) u108 108),Z2144,Z2144⟩,⟨Z2879,Z7183,Z2879,Z2879⟩⟩,⟨⟨(R u84 Z924 84),Z4336,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1531 93),(R Z5492 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6464,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3057 64),Z7490,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R (R Z7748 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1143,Z4608,Z1143,Z1143⟩,⟨Z1830,(R Z5664 u103 103),Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z6826,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3677,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1261 29),(R Z4833 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1993,(R Z5791 u103 103),Z1993,Z1993⟩,⟨Z2779,Z7059,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z573 12),Z3884,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1412,Z5265,Z1412,Z1412⟩,⟨(R Z2188 u108 108),Z6092,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2942,Z7257,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z970 84),(R Z4416 u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1582 93),Z5528,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6548,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7525,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3276 64),Z7608,(R u65 Z20 65)⟩,⟨(R u84 Z1030 84),Z4502,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5564 u103 103) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6640 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3542,Z7808,(R (R Z189 u72 72) u76 76)⟩,⟨Z1180,Z4693,Z1180,Z1180⟩,⟨(R Z1869 u108 108),Z5710,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2654 u20 20),Z6870,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u1 Z415 1),Z3737,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1337,(R (R Z4866 u72 72) u126 126),Z1337,Z1337⟩,⟨Z2043,(R (R Z5835 u103 103) u126 126),Z2043,Z2043⟩,⟨(R (R Z2837 u103 103) u127 127),Z7112,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4034 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1462 u76 76),Z5307,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2238 u108 108),Z6244,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2995 u126 126),Z7323,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,Z7647,(R u1 Z37 1)⟩,⟨(R u29 Z1057 29),Z4535,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1758,(R Z5600 u103 103),Z1758,Z1758⟩,⟨Z2522,(R (R Z6724 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨(R Z269 u14 14),Z3593,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1203,(R Z4716 u126 126),Z1203,Z1203⟩,⟨Z1946,(R Z5729 u103 103),Z1946,Z1946⟩,⟨Z2675,Z6947,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z502 78),Z3795,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1362,Z5208,Z1362,Z1362⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5869 u126 126),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2855 64),Z7149,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4234,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),Z5458,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6412,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3041,(R (R Z7355 u44 44) u108 108),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,Z7692,(R u65 Z70 65)⟩,⟨Z1117,Z4576,Z1117,Z1117⟩,⟨(R Z1812 u103 103),Z5643,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),Z6766,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3639,Z309,Z309⟩,⟨Z1231,(R Z4810 u72 72),Z1231,Z1231⟩,⟨Z1969,(R Z5750 u126 126),Z1969,Z1969⟩,⟨Z2750,(R (R Z7016 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,⟨Z1394,(R Z5250 u103 103),Z1394,Z1394⟩,⟨(R Z2159 u44 44),Z6024,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2888 u128 128),Z7227,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z934,Z4356,Z934,Z934⟩,⟨(R u29 Z1554 29),Z5500,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6480,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3065 64),Z7501,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R (R Z7752 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1147,(R Z4631 u103 103),Z1147,Z1147⟩,⟨(R Z1843 u44 44),(R Z5678 u126 126),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2603 113),Z6834,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z3683,Z356,Z356⟩,⟨(R u93 Z1287 93),(R Z4839 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2000,Z5797,Z2000,Z2000⟩,⟨(R Z2784 u126 126),Z7064,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z3982 u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1417,(R Z5275 u126 126),Z1417,Z1417⟩,⟨Z2209,Z6128,Z2209,Z2209⟩,⟨Z2953,(R (R Z7272 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨Z980,Z4442,Z980,Z980⟩,⟨Z1606,Z5533,Z1606,Z1606⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6564,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u64 Z3170 64),Z7534,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3280 64),(R (R Z7616 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z1034 84),Z4514,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1729,(R Z5575 u126 126),Z1729,Z1729⟩,⟨(R u113 Z2509 113),Z6660,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3547,(R (R Z7821 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1187,Z4697,Z1187,Z1187⟩,⟨(R u45 Z1879 45),Z5714,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2662,Z6889,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1346,(R (R Z4880 u72 72) u103 103),Z1346,Z1346⟩,⟨Z2048,Z5847,Z2048,Z2048⟩,⟨Z2841,Z7120,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4042 u72 72) u126 126),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1474 29),Z5422,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6260,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 Z3005 63),Z7335,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R (R Z7660 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4542,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,Z5605,Z1762,Z1762⟩,⟨(R u49 Z2526 49),Z6736,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3602,Z283,Z283⟩,⟨Z1210,(R Z4770 u72 72),Z1210,Z1210⟩,⟨Z1953,Z5734,Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R (R Z6964 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z3808,Z512,Z512⟩,⟨Z1375,(R Z5220 u126 126),Z1375,Z1375⟩,⟨(R u109 Z2110 109),Z5910,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2859,(R (R Z7154 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z883,Z4242,Z883,Z883⟩,⟨(R u29 Z1502 29),(R Z5462 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6428,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3048 u127 127),Z7375,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3432,(R (R Z7712 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1128,(R Z4582 u126 126),Z1128,Z1128⟩,⟨(R Z1817 u103 103),(R Z5650 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,Z6774,Z2574,Z2574⟩⟩,⟨⟨Z322,Z3645,Z322,Z322⟩,⟨(R u84 Z1238 84),(R (R Z4818 u72 72) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1974,(R Z5763 u103 103),Z1974,Z1974⟩,⟨Z2756,Z7023,Z2756,Z2756⟩⟩,⟨⟨(R Z559 u76 76),Z3875,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1402,(R Z5256 u126 126),Z1402,Z1402⟩,⟨Z2179,Z6056,Z2179,Z2179⟩,⟨(R Z2892 u128 128),Z7240,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z957 u20 20),Z4374,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1564 29),Z5516,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6500,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3082,Z7506,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,Z7771,(R u65 Z128 65)⟩,⟨Z1154,(R (R Z4643 u103 103) u126 126),Z1154,Z1154⟩,⟨Z1848,Z5688,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6853,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,Z3691,Z363,Z363⟩,⟨Z1304,(R Z4849 u72 72),Z1304,Z1304⟩,⟨Z2030,Z5807,Z2030,Z2030⟩,⟨(R u63 Z2795 63),Z7085,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z3998 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u12 Z1429 12),(R Z5288 u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2213 u44 44),Z6148,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2962,(R (R Z7276 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u84 Z1017 84),Z4454,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u80 Z1638 80),Z5538,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6580,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7547 u44 44) u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,Z7637,(R u65 Z28 65)⟩,⟨(R u84 Z1038 84),(R Z4522 u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1749,Z5581,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z6692,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3569,(R (R Z7830 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1193,(R Z4701 u126 126),Z1193,Z1193⟩,⟨(R u109 Z1917 109),Z5720,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2666,Z6898,Z2666,Z2666⟩⟩,⟨⟨(R Z455 u77 77),Z3762,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1350,(R (R Z4887 u72 72) u126 126),Z1350,Z1350⟩,⟨Z2053,Z5854,Z2053,Z2053⟩,⟨Z2846,Z7125,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4198,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1484 93),(R Z5429 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6276,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u63 Z3017 63),Z7340,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3368,(R (R Z7667 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1095,(R Z4548 u126 126),Z1095,Z1095⟩,⟨Z1773,(R Z5615 u126 126),Z1773,Z1773⟩,⟨(R u49 Z2531 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3616,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1217,(R (R Z4776 u72 72) u103 103),Z1217,Z1217⟩,⟨Z1960,Z5739,Z1960,Z1960⟩,⟨(R u113 Z2726 113),Z6984,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3816,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1383,Z5232,Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z5980,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2872,Z7159,Z2872,Z2872⟩⟩,⟨⟨(R u84 Z920 84),Z4314,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1526 u14 14),(R Z5479 u126 126),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6444,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3052,(R (R Z7380 u44 44) u108 108),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R (R Z7716 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1139,Z4602,Z1139,Z1139⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6818,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z3671,Z340,Z340⟩,⟨(R Z1251 u72 72),(R Z4823 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1983,Z5780,Z1983,Z1983⟩,⟨Z2770,Z7050,Z2770,Z2770⟩⟩,⟨⟨(R Z563 u76 76),Z3880,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1408,Z5261,Z1408,Z1408⟩,⟨(R Z2184 u108 108),Z6072,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2928 113),Z7249,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z962,Z4404,Z962,Z962⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5523,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2384 45),Z6524,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3100 u128 128),Z7513,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3527,(R (R Z7779 u44 44) u108 108),Z141⟩,⟨Z1166,Z4656,Z1166,Z1166⟩,⟨Z1856,Z5698,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6859,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z372,Z3716,Z372,Z372⟩,⟨Z1316,(R Z4853 u72 72),Z1316,Z1316⟩,⟨Z2034,(R Z5814 u126 126),Z2034,Z2034⟩,⟨(R u63 Z2802 63),Z7095,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4008 u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1443,Z5295,Z1443,Z1443⟩,⟨Z2230,Z6172,Z2230,Z2230⟩,⟨Z2970,Z7307,Z2970,Z2970⟩⟩,⟨⟨(R u84 Z1021 84),Z4470,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1654 u128 128),Z5546,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u80 Z2470 80),Z6596,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7570,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u63 Z3273 63) 64),Z7592,(R u1 Z12 1)⟩,⟨(R u84 Z1027 84),Z4496,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z6624,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3536,(R (R Z7801 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z1174,Z4682,Z1174,Z1174⟩,⟨(R Z1866 u108 108),(R Z5705 u126 126),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2651 u20 20),(R (R Z6866 u44 44) u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z379 u16 16),Z3724,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1329,(R (R Z4860 u72 72) u103 103),Z1329,Z1329⟩,⟨Z2039,(R Z5829 u103 103),Z2039,Z2039⟩,⟨Z2820,Z7108,Z2820,Z2820⟩⟩,⟨⟨(R Z745 u16 16),(R Z4030 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1452,Z5303,Z1452,Z1452⟩,⟨Z2235,(R (R Z6208 u44 44) u108 108),Z2235,Z2235⟩,⟨Z2988,Z7314,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,Z7643,(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z4531,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1754,Z5595,Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z6719,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z259,Z3578,Z259,Z259⟩,⟨Z1199,Z4710,Z1199,Z1199⟩,⟨Z1940,(R Z5726 u103 103),Z1940,Z1940⟩,⟨(R u84 Z2672 84),(R (R Z6925 u44 44) u108 108),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u78 Z491 78),Z3774,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1357,(R (R Z4896 u72 72) u126 126),Z1357,Z1357⟩,⟨Z2073,Z5863,Z2073,Z2073⟩,⟨Z2852,Z7143,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4215,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),Z5454,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6384,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3033,Z7347,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3392,Z7674,(R u65 Z67 65)⟩,⟨Z1111,Z4571,Z1111,Z1111⟩,⟨Z1799,Z5633,Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z6756,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z304,Z3632,Z304,Z304⟩,⟨(R Z1227 u20 20),(R Z4802 u72 72),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1966,(R Z5745 u126 126),Z1966,Z1966⟩,⟨Z2744,(R (R Z7002 u44 44) u108 108),Z2744,Z2744⟩⟩,⟨⟨Z550,Z3854,Z550,Z550⟩,⟨Z1390,(R Z5245 u126 126),Z1390,Z1390⟩,⟨Z2153,Z6008,Z2153,Z2153⟩,⟨Z2882,Z7202,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z925 84),Z4350,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5494,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2334 45),(R (R Z6468 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3059 64),Z7491,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R (R Z7749 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1144,Z4610,Z1144,Z1144⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z6830,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3679,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1267 29),(R Z4835 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1996,(R Z5792 u103 103),Z1996,Z1996⟩,⟨(R Z2781 u126 126),Z7060,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u12 Z579 12),Z3885,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1413,(R Z5266 u126 126),Z1413,Z1413⟩,⟨Z2189,Z6096,Z2189,Z2189⟩,⟨Z2946,(R (R Z7258 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z971 84),Z4422,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1590 93),Z5529,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z6552,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7526,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3277 64),(R (R Z7612 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z1031 84),Z4504,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5567,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3543,(R (R Z7818 u44 44) u108 108),Z194⟩,⟨Z1182,Z4694,Z1182,Z1182⟩,⟨(R Z1870 u108 108),Z5711,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2659,Z6874,Z2659,Z2659⟩⟩,⟨⟨Z429,Z3738,Z429,Z429⟩,⟨Z1341,(R (R Z4874 u72 72) u126 126),Z1341,Z1341⟩,⟨Z2045,Z5843,Z2045,Z2045⟩,⟨(R (R Z2838 u103 103) u127 127),Z7113,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z750,(R Z4035 u72 72),Z750,Z750⟩,⟨(R u29 Z1469 29),(R Z5308 u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2239 u108 108),Z6248,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2997 u126 126),(R (R Z7325 u44 44) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,Z7652,(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,Z5601,Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z6729,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3594,Z270,Z270⟩,⟨Z1204,(R Z4722 u126 126),Z1204,Z1204⟩,⟨Z1948,(R (R Z5730 u103 103) u126 126),Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z6948,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3797,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨(R (R Z2081 u72 72) u103 103),Z5878,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2856,Z7150,Z2856,Z2856⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4235,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z5459,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6416,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R (R Z7363 u44 44) u108 108),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R (R Z7698 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1118,Z4577,Z1118,Z1118⟩,⟨(R Z1813 u103 103),Z5644,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),Z6770,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3641,Z310,Z310⟩,⟨(R u84 Z1232 84),(R (R Z4811 u72 72) u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1971,Z5758,Z1971,Z1971⟩,⟨Z2752,(R (R Z7017 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,⟨Z1395,Z5253,Z1395,Z1395⟩,⟨Z2170,Z6040,Z2170,Z2170⟩,⟨Z2889,Z7230,Z2889,Z2889⟩⟩,⟨⟨Z936,Z4358,Z936,Z936⟩,⟨(R u29 Z1555 29),(R Z5501 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6484,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3067,Z7502,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,Z7754,(R u65 Z125 65)⟩,⟨Z1148,(R Z4635 u103 103),Z1148,Z1148⟩,⟨(R Z1844 u44 44),(R Z5682 u103 103),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2604 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3684,Z357,Z357⟩,⟨(R u93 Z1292 93),(R Z4844 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,(R Z5800 u126 126),Z2001,Z2001⟩,⟨(R Z2785 u126 126),Z7066,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z3983 u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u12 Z1419 12),Z5280,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2210 u44 44),Z6132,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2956,(R (R Z7273 u44 44) u108 108),Z2956,Z2956⟩⟩,⟨⟨Z981,Z4450,Z981,Z981⟩,⟨(R u64 Z1615 64),(R Z5534 u103 103),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u109 Z2409 109),Z6572,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3183 u61 61),Z7535,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3281 64),Z7633,(R u65 Z25 65)⟩,⟨(R u84 Z1035 84),Z4515,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1735,Z5577,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6668,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3563,(R (R Z7823 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1190,Z4698,Z1190,Z1190⟩,⟨(R u45 Z1880 45),(R Z5715 u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u84 Z2663 84),Z6893,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,(R (R (R Z4881 u72 72) u103 103) u126 126),Z1347,Z1347⟩,⟨Z2049,(R Z5848 u126 126),Z2049,Z2049⟩,⟨(R u64 Z2842 64),(R (R Z7121 u44 44) u108 108),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4043 u72 72) u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1477 29),(R Z5423 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6264,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 Z3006 63),(R (R Z7336 u44 44) u108 108),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,Z7661,(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R Z4545 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,(R Z5606 u126 126),Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z6737,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3613,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1211,(R Z4772 u72 72),Z1211,Z1211⟩,⟨Z1954,Z5735,Z1954,Z1954⟩,⟨(R u113 Z2714 113),Z6971,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3810,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨(R u109 Z2115 109),(R (R Z5926 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2860 64),(R (R Z7155 u44 44) u108 108),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4246 u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1505 29),Z5468,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6432,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,(R (R Z7377 u44 44) u108 108),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R (R Z7713 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1131,(R Z4584 u126 126),Z1131,Z1131⟩,⟨Z1818,Z5653,Z1818,Z1818⟩,⟨Z2575,(R (R Z6799 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z323,Z3649,Z323,Z323⟩,⟨(R u84 Z1240 84),(R Z4819 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1975,(R Z5764 u103 103),Z1975,Z1975⟩,⟨Z2757,Z7027,Z2757,Z2757⟩⟩,⟨⟨(R Z560 u76 76),Z3876,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1405,Z5258,Z1405,Z1405⟩,⟨Z2180,Z6060,Z2180,Z2180⟩,⟨(R u49 Z2895 49),(R (R Z7241 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z958 u20 20),Z4378,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1565 29),(R Z5519 u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6508 u44 44) u108 108),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3087,Z7508,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3501,(R (R Z7776 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1155,(R (R Z4644 u103 103) u126 126),Z1155,Z1155⟩,⟨Z1850,Z5693,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6854,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,Z3707,Z365,Z365⟩,⟨Z1307,(R Z4850 u72 72),Z1307,Z1307⟩,⟨Z2031,Z5808,Z2031,Z2031⟩,⟨(R u63 Z2796 63),Z7086,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4002 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u12 Z1432 12),(R Z5289 u103 103),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2214 u44 44),Z6156,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2964,Z7280,Z2964,Z2964⟩⟩,⟨⟨(R u84 Z1018 84),Z4458,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u80 Z1640 80),Z5539,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2435,Z6584,Z2435,Z2435⟩,⟨(R u64 (R u63 Z3265 63) 64),(R (R Z7550 u44 44) u108 108),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3318,Z7638,(R u65 Z29 65)⟩,⟨(R u84 Z1039 84),(R Z4523 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1750,(R Z5582 u126 126),Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z6696,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3570,Z7833,(R u65 Z239 65)⟩,⟨Z1195,(R Z4702 u126 126),Z1195,Z1195⟩,⟨(R Z1920 u103 103),Z5721,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2667 84),Z6899,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨Z1353,(R Z4889 u72 72),Z1353,Z1353⟩,⟨Z2055,(R Z5855 u126 126),Z2055,Z2055⟩,⟨Z2847,(R (R Z7130 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4202,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6280,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u63 Z3018 63),Z7341,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R (R Z7668 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1096,Z4555,Z1096,Z1096⟩,⟨Z1774,Z5620,Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z6745,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3617,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1221,(R Z4779 u72 72),Z1221,Z1221⟩,⟨Z1961,Z5740,Z1961,Z1961⟩,⟨Z2731,(R (R Z6985 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z519 12),Z3823,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1384,(R Z5233 u126 126),Z1384,Z1384⟩,⟨(R u109 Z2128 109),Z5984,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2873,Z7163,Z2873,Z2873⟩⟩,⟨⟨(R u84 Z921 84),Z4318,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1527 93),(R Z5483 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z6452,Z2329,Z2329⟩,⟨(R u64 Z3053 64),(R (R Z7381 u44 44) u108 108),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R (R Z7734 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1140,Z4603,Z1140,Z1140⟩,⟨Z1824,Z5659,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z6821,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z3672,Z343,Z343⟩,⟨Z1254,(R (R Z4824 u72 72) u126 126),Z1254,Z1254⟩,⟨Z1984,(R Z5781 u126 126),Z1984,Z1984⟩,⟨Z2772,Z7055,Z2772,Z2772⟩⟩,⟨⟨Z564,Z3881,Z564,Z564⟩,⟨Z1409,Z5262,Z1409,Z1409⟩,⟨(R Z2185 u108 108),(R (R Z6076 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z967 84),Z4408,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5524 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6528,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7515 u44 44) u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3528,(R (R Z7780 u44 44) u108 108),(R u12 Z150 12)⟩,⟨Z1167,Z4662,Z1167,Z1167⟩,⟨Z1857,Z5699,Z1857,Z1857⟩,⟨Z2626,Z6861,Z2626,Z2626⟩⟩,⟨⟨(R Z374 u16 16),Z3718,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1321,(R Z4854 u72 72),Z1321,Z1321⟩,⟨Z2035,(R (R Z5821 u103 103) u126 126),Z2035,Z2035⟩,⟨(R u63 Z2804 63),Z7098,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4015 u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u84 Z1444 84),(R Z5296 u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2231,Z6184,Z2231,Z2231⟩,⟨Z2975,Z7308,Z2975,Z2975⟩⟩,⟨⟨(R u84 Z1023 84),Z4476,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1659,Z5547,Z1659,Z1659⟩,⟨(R u80 Z2476 80),(R (R Z6604 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R (R Z7571 u44 44) u108 108),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u63 Z3274 63) 64),(R (R Z7598 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z1028 84),Z4498,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5562 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z6632 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3538,Z7803,(R u84 Z177 84)⟩,⟨Z1177,(R Z4686 u126 126),Z1177,Z1177⟩,⟨Z1867,Z5708,Z1867,Z1867⟩,⟨(R Z2652 u20 20),(R (R Z6867 u44 44) u108 108),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z406,Z3733,Z406,Z406⟩,⟨Z1330,(R Z4862 u72 72),Z1330,Z1330⟩,⟨Z2040,(R (R Z5830 u103 103) u126 126),Z2040,Z2040⟩,⟨(R (R Z2834 u103 103) u127 127),Z7110,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4031 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u84 Z1454 84),Z5304,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2236 u108 108),Z6220,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2993 u126 126),Z7317,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3328,(R (R Z7645 u44 44) u108 108),Z35⟩,⟨(R u29 Z1050 29),Z4533,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1755,(R Z5596 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6720,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z263,Z3589,Z263,Z263⟩,⟨Z1200,Z4712,Z1200,Z1200⟩,⟨Z1943,(R Z5727 u103 103),Z1943,Z1943⟩,⟨(R u84 Z2673 84),Z6926,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u78 Z492 78),Z3793,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1359,(R (R Z4899 u72 72) u126 126),Z1359,Z1359⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5864 u126 126),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2853,(R (R Z7145 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4219,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1492 93),Z5455,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6404,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,Z7348,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3394,Z7678,(R u65 Z68 65)⟩,⟨Z1114,Z4572,Z1114,Z1114⟩,⟨Z1800,Z5638,Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z307,Z3633,Z307,Z307⟩,⟨(R u84 Z1228 84),(R Z4808 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1967,Z5747,Z1967,Z1967⟩,⟨Z2748,(R (R Z7009 u44 44) u108 108),Z2748,Z2748⟩⟩,⟨⟨Z551,Z3857,Z551,Z551⟩,⟨Z1392,Z5247,Z1392,Z1392⟩,⟨Z2156,Z6012,Z2156,Z2156⟩,⟨Z2885,Z7206,Z2885,Z2885⟩⟩,⟨⟨Z926,Z4352,Z926,Z926⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5497 u126 126),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2335 45),Z6472,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3061,Z7492,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R (R Z7750 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1145,Z4612,Z1145,Z1145⟩,⟨Z1834,(R Z5670 u126 126),Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z6831,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3680,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z4836 u72 72) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1998,(R Z5793 u103 103),Z1998,Z1998⟩,⟨(R Z2782 u126 126),(R (R Z7061 u44 44) u108 108),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3886,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1414,Z5271,Z1414,Z1414⟩,⟨Z2203,Z6120,Z2203,Z2203⟩,⟨Z2949,Z7262,Z2949,Z2949⟩⟩,⟨⟨(R u84 Z972 84),Z4426,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1591 93),(R Z5530 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6556,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7532 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3278 64),(R (R Z7613 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z1032 84),(R Z4506 u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1712,(R Z5570 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3545,(R (R Z7819 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1183,Z4695,Z1183,Z1183⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨Z2660,Z6887,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3741,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z4878 u72 72) u103 103),Z1343,Z1343⟩,⟨Z2046,Z5844,Z2046,Z2046⟩,⟨(R (R Z2839 u103 103) u127 127),Z7114,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4036 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1470 29),(R Z5310 u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2240 u108 108),Z6252,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2998 u126 126),Z7330,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R (R Z7653 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4538,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,Z5603,Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z6734,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3595,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1205,(R Z4724 u126 126),Z1205,Z1205⟩,⟨Z1949,Z5732,Z1949,Z1949⟩,⟨(R Z2705 u61 61),Z6950,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u78 Z504 78),Z3799,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1369,(R Z5214 u103 103),Z1369,Z1369⟩,⟨Z2083,Z5886,Z2083,Z2083⟩,⟨(R u64 Z2857 64),(R (R Z7152 u44 44) u108 108),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4236,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5460,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2318 109),Z6420,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3046 u127 127),Z7368,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3401,(R (R Z7705 u44 44) u108 108),Z88⟩,⟨Z1119,Z4578,Z1119,Z1119⟩,⟨(R Z1814 u103 103),(R Z5645 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),Z6771,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3642,Z320,Z320⟩,⟨(R u84 Z1234 84),(R Z4814 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1972,(R Z5759 u126 126),Z1972,Z1972⟩,⟨Z2754,(R (R Z7020 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z557,Z3873,Z557,Z557⟩,⟨Z1396,Z5254,Z1396,Z1396⟩,⟨Z2171,Z6048,Z2171,Z2171⟩,⟨(R Z2890 u128 128),(R (R Z7231 u44 44) u108 108),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z953,(R Z4362 u126 126),Z953,Z953⟩,⟨(R u29 Z1556 29),(R Z5504 u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6488,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3070 64),Z7503,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,Z7759,(R u65 Z126 65)⟩,⟨Z1149,(R Z4638 u103 103),Z1149,Z1149⟩,⟨Z1845,(R Z5683 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6843,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,Z3688,Z359,Z359⟩,⟨(R u93 Z1293 93),(R Z4846 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2002,Z5802,Z2002,Z2002⟩,⟨(R Z2786 u126 126),Z7082,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z3990 u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u12 Z1423 12),(R Z5283 u126 126),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2211 u44 44),Z6136,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2958,(R (R Z7274 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨Z988,Z4451,Z988,Z988⟩,⟨(R u64 Z1624 64),Z5536,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2412 109),(R (R Z6573 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R (R Z7539 u44 44) u108 108),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3282 64),Z7635,(R u65 Z26 65)⟩,⟨(R u84 Z1036 84),Z4516,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1736,Z5578,Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6676,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3564,(R (R Z7824 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1191,Z4699,Z1191,Z1191⟩,⟨(R u109 Z1905 109),(R Z5717 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2664 84),(R (R Z6894 u44 44) u108 108),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R Z4884 u72 72),Z1348,Z1348⟩,⟨Z2050,(R Z5850 u126 126),Z2050,Z2050⟩,⟨Z2844,Z7122,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4044 u72 72) u126 126),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1480 29),Z5426,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2299 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3009,Z7337,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3361,Z7662,(R u1 Z43 1)⟩,⟨(R u93 Z1088 93),(R Z4546 u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1765,(R Z5609 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z6738,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3614,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1215,(R Z4773 u72 72),Z1215,Z1215⟩,⟨Z1956,(R Z5736 u126 126),Z1956,Z1956⟩,⟨(R u113 Z2719 113),Z6974,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3811,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1381,Z5230,Z1381,Z1381⟩,⟨(R u109 Z2116 109),Z5956,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,(R (R Z7156 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R Z906 u20 20),(R Z4247 u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1507 29),(R Z5471 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),Z6436,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3050 u127 127),(R (R Z7378 u44 44) u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,(R (R Z7714 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1134,(R Z4591 u103 103),Z1134,Z1134⟩,⟨Z1819,(R Z5655 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6809,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z325,Z3651,Z325,Z325⟩,⟨Z1242,(R Z4821 u72 72),Z1242,Z1242⟩,⟨Z1976,(R (R Z5766 u103 103) u126 126),Z1976,Z1976⟩,⟨Z2763,Z7041,Z2763,Z2763⟩⟩,⟨⟨(R Z561 u76 76),Z3877,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1406,Z5259,Z1406,Z1406⟩,⟨Z2182,Z6064,Z2182,Z2182⟩,⟨(R u113 Z2921 113),Z7243,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z959 u20 20),Z4384,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5521,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2382,Z6512,Z2382,Z2382⟩,⟨Z3093,Z7509,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R (R Z7777 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1158,Z4651,Z1158,Z1158⟩,⟨Z1851,Z5694,Z1851,Z1851⟩,⟨(R u113 Z2615 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z3708,Z366,Z366⟩,⟨Z1309,(R (R Z4851 u72 72) u103 103),Z1309,Z1309⟩,⟨Z2032,(R Z5809 u126 126),Z2032,Z2032⟩,⟨Z2797,(R (R Z7088 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4006 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1440,(R (R Z5290 u103 103) u126 126),Z1440,Z1440⟩,⟨Z2215,Z6160,Z2215,Z2215⟩,⟨Z2965,Z7281,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4462 u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u80 Z1644 80),(R Z5540 u126 126),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u64 Z2449 64),Z6588,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7567,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3319,Z7639,(R u65 Z30 65)⟩,⟨(R u84 Z1040 84),Z4526,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1751,(R Z5584 u126 126),Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z6704,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3572,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1196,(R Z4703 u126 126),Z1196,Z1196⟩,⟨Z1924,Z5722,Z1924,Z1924⟩,⟨Z2668,(R (R Z6910 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u12 Z462 12),Z3764,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1354,(R (R Z4892 u72 72) u126 126),Z1354,Z1354⟩,⟨Z2067,Z5857,Z2067,Z2067⟩,⟨(R u64 Z2849 64),Z7132,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4206,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1486 93),(R Z5441 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z6284,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3023,Z7343,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R (R Z7669 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1098,(R Z4559 u103 103),Z1098,Z1098⟩,⟨Z1788,(R Z5623 u126 126),Z1788,Z1788⟩,⟨(R u113 Z2549 113),Z6746,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3618,Z300,Z300⟩,⟨(R Z1223 u20 20),(R Z4781 u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1962,(R Z5741 u126 126),Z1962,Z1962⟩,⟨Z2734,Z6987,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z522 12),Z3830,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1385,Z5240,Z1385,Z1385⟩,⟨Z2133,Z5992,Z2133,Z2133⟩,⟨Z2876,Z7180,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z922 84),Z4322,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1528 93),(R (R Z5486 u103 103) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z6456,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3054,Z7383,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R (R Z7741 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1141,Z4604,Z1141,Z1141⟩,⟨Z1825,Z5660,Z1825,Z1825⟩,⟨(R u49 Z2587 49),(R (R Z6822 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3674,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1255 29),(R Z4827 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,(R Z5784 u126 126),Z1987,Z1987⟩,⟨Z2773,Z7056,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z567 12),Z3882,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1410,Z5263,Z1410,Z1410⟩,⟨(R Z2186 u108 108),Z6084,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2934 113),Z7251,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z968 84),Z4410,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1580 93),Z5526,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z6536,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3102 u108 108),Z7522,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3531,(R (R Z7797 u44 44) u108 108),(R u12 Z152 12)⟩,⟨Z1169,(R Z4666 u126 126),Z1169,Z1169⟩,⟨Z1860,(R Z5700 u126 126),Z1860,Z1860⟩,⟨Z2628,(R (R Z6863 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R Z375 u16 16),Z3719,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1322,(R Z4855 u72 72),Z1322,Z1322⟩,⟨Z2036,(R Z5823 u103 103),Z2036,Z2036⟩,⟨(R u63 Z2805 63),Z7099,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4016 u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1446,Z5298,Z1446,Z1446⟩,⟨Z2232,Z6192,Z2232,Z2232⟩,⟨Z2976,Z7309,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z1024 84),Z4492,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5549 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6612,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7572,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32320 ok32320)
