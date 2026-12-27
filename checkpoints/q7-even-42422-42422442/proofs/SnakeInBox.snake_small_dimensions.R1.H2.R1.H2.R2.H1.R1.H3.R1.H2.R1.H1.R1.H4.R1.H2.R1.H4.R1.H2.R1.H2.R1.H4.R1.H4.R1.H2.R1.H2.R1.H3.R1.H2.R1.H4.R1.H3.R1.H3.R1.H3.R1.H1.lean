import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s34430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 1153055655092715542) (lf 57349)) (node (lf 127005338443943) (lf 98965710815284) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 123156577386574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726061) (lf 1130533258238197772) (lf 15906726061) (lf 15906726061))) (node (node (lf 145140366778372) (lf 123154966773795) (lf 145140366778372) (lf 145140366778372)) (node (lf 3154436111) (lf 1144000075715035164) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412365) (lf 8265006131814288850990) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329169461) (lf 891802896575283236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667176464522) (lf 900815587817930787) (lf 95667176464522) (lf 95667176464522)) (node (lf 31339772796951) (lf 9298167905236374257692) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827027) (lf 9298023804341949300790) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 1130537660848177232) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1515657) (lf 783712106733486108) (lf 1515657) (lf 1515657)) (node (lf 9224227824150015983770) (lf 1144024264971190302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 9371954907919625748556) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 9076536751577721241612) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3252619) (lf 8781587017975575740452) (lf 1335435)) (node (lf 128105521160359) (lf 918839886764146752) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436416009) (lf 7527082324569524437036) (lf 5436416009) (lf 5436416009)) (node (lf 69826438324303) (lf 891797947900542990) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1006739467) (lf 1008895937198424092) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 7527046286976412385308) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167571) (lf 1135002771931168814) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 1130512369261789222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3422724115) (lf 1008905283517022260) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 810742494416699422) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 9371954895824997842998) (lf 8389369941) (lf 8389369941)) (node (lf 1157564759124213952) (lf 1071986464089030764) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8117414155484147122316) (lf 100065222246430) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 1135024762163740702) (lf 12685058221) (lf 12685058221)) (node (lf 2007269) (lf 129752774959212) (lf 2007269) (lf 2007269)) (node (lf 3375413) (lf 9003056020057410568204) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3473791) (lf 9003056034351061729318) (lf 1155205)) (node (lf 11611234443) (lf 963882480107700300) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 900814489111822380) (lf 13758980235) (lf 13758980235)) (node (lf 16040960233) (lf 1130494775867523092) (lf 16040960233) (lf 16040960233))) (node (node (lf 112709673787531) (lf 138549404860446) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 810733700068573212) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003799) (lf 8265006135112823734324) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913337) (lf 1130512370469748792) (lf 7986913337) (lf 7986913337))) (node (node (lf 10182981059645083369476) (lf 1135012670153392192) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543159) (lf 1008901980485435422) (lf 4362543159) (lf 4362543159)) (node (lf 6376054815) (lf 1135012667535769664) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 1130538762775740532) (lf 3227913) (lf 3227913))) (node (node (lf 352291) (lf 112161461502028) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 95668786544686) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 936833943771676680) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 8560181040999756775438) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 98965710725172) (lf 8560226107782356140102) (lf 10134560903)) (node (lf 95119232770189) (lf 1135030261064368224) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480269) (lf 8265105209906579554348) (lf 15906480269) (lf 15906480269)) (node (lf 1990771) (lf 1130494776001740822) (lf 1990771) (lf 1990771))) (node (node (lf 7527046286980775231620) (lf 123156577935456) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 99517816152213) (lf 918820091528314908) (lf 99517816152213) (lf 99517816152213)) (node (lf 794711) (lf 1135006070466002996) (lf 794711) (lf 794711)) (node (lf 14020088513050675347516) (lf 1062958374113345606) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12282159251) (lf 139646433083459) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558540946620442) (lf 1008906378532012062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942181) (lf 1008916274136858696) (lf 942181) (lf 942181)) (node (lf 3211543) (lf 9076861008551869251592) (lf 3211543) (lf 3211543))) (node (node (lf 125905424130181) (lf 1008900884195442732) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231151800) (lf 105564391194688) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1049465172316979368) (lf 698139315498287116) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178833) (lf 9076861015148939018260) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548871) (lf 3178857) (lf 8781397866791225835556) (lf 548871)) (node (lf 100617059360903) (lf 1135006071808557108) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661167575174) (lf 138549740404820) (lf 117661167575174) (lf 117661167575174)) (node (lf 16980484325) (lf 1130537656284774412) (lf 16980484325) (lf 16980484325))) (node (node (lf 11342520455) (lf 138548129792067) (lf 11342520455) (lf 11342520455)) (node (lf 61026049810471) (lf 819747501627588636) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513254010252525640) (lf 900815588220796974) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1135041812513980596) (lf 1062939682415673380) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956877) (lf 95663149137955) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 98967321215006) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728715) (lf 8265042165009354391606) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 1062977065811017832) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 253979) (lf 900805697045331996) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 1135019264605519902) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 139646433132622) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 9002758782482003574796) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3219847) (lf 9003056033251550101540) (lf 872488965)) (node (lf 128104447385737) (lf 1008911879311720512) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012103) (lf 9297969755648862617644) (lf 15638012103) (lf 15638012103)) (node (lf 13503584176538450182190) (lf 1044920335231418382) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 13624254603) (lf 11275624478) (lf 13624254603) (lf 13624254603)) (node (lf 167130062766124) (lf 9297933718055750565916) (lf 167130062766124) (lf 167130062766124)) (node (lf 16309182611) (lf 9371954891426951331886) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 1130531060959739942) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12013707411) (lf 100060793167926) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 918828887084204062) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369885) (lf 8265042170506912530496) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 1108015258624950299) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572064459407374) (lf 9664315422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 810742502201393196) (lf 16980091053) (lf 16980091053)) (node (lf 7449944167) (lf 1130481580922486792) (lf 7449944167) (lf 7449944167)) (node (lf 3522869) (lf 9076861010750892507148) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 89620667826204) (lf 9002902921859335503928) (lf 1105927)) (node (lf 15771984011) (lf 9664364622) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162573) (lf 918828887621337132) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927441) (lf 1044920335634071572) (lf 16040927441) (lf 16040927441))) (node (node (lf 95117487743109) (lf 95668787241006) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 9371756723147742019612) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068487) (lf 900818886755680308) (lf 135804653068487) (lf 135804653068487)) (node (lf 958569) (lf 1130531062167699512) (lf 958569) (lf 958569))) (node (node (lf 12147990677) (lf 963880282359513160) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 864790088797028382) (lf 12416639157) (lf 12416639157)) (node (lf 15101321431) (lf 1135012667535818816) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 8559919828922833928200) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 123156577779808) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 918833291304992820) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 1062934733338279944) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 7305586274501646270484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 105564056191040) (lf 9003056057440805912656) (lf 11208351879)) (node (lf 130303739076749) (lf 774704900767727644) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806791) (lf 8264952088618760306734) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662515) (lf 936833944711200790) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603750407) (lf 783720904101576748) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702591025317) (lf 9371864809538799108124) (lf 134702591025317) (lf 134702591025317)) (node (lf 696393) (lf 1135006070466052148) (lf 696393) (lf 696393)) (node (lf 141304224719085) (lf 1130537660177088582) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 138549404860500) (lf 14429905047) (lf 14429905047)) (node (lf 1548443) (lf 105558351282206) (lf 1548443) (lf 1548443)) (node (lf 843843) (lf 9298167929425630068808) (lf 843843) (lf 843843)) (node (lf 3440925) (lf 8707502790911056789516) (lf 3440925) (lf 3440925))) (node (node (lf 8412490009117514285188) (lf 864786795630952494) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369609417) (lf 1144019869743693888) (lf 15369609417) (lf 15369609417)) (node (lf 16040960235) (lf 1130493675819008012) (lf 16040960235) (lf 16040960235)) (node (lf 3490133) (lf 7674584207470803320854) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 8560118002699601379364) (lf 1106053)) (node (lf 8486322024707362447522) (lf 918834389206007862) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646665) (lf 1135030262674980960) (lf 1646665) (lf 1646665)) (node (lf 16980484269) (lf 140754333827084) (lf 16980484269) (lf 16980484269))) (node (node (lf 11342520453) (lf 92369916755996) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971431) (lf 92369446354972) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724066449) (lf 9298059828740921819182) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 1130534359360454692) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 1135002774548742190) (lf 14026940559) (lf 14026940559)) (node (lf 93694038668630720082395158) (lf 112161460944926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1663131) (lf 8265060179407863906358) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 1099005862830047336) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1286173) (lf 963856091828633628) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 123151745400862) (lf 8389107765) (lf 8389107765)) (node (lf 7852564517) (lf 1008923970718318676) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 8707691942095406694412) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 7674674288259443916838) (lf 2483134469)) (node (lf 1044928033423917192) (lf 109960827093064) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638077641) (lf 8264961094718503436332) (lf 15638077641) (lf 15638077641)) (node (lf 17114718443) (lf 1130534357884059662) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155085) (lf 100066497314846) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 783712102304301084) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 7896026217641687826484) (lf 7852433429) (lf 7852433429)) (node (lf 1144050111280365782) (lf 1130534359494672422) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7748434236364146507923) (lf 900825483422728227) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1008900880973791262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 918839882737614912) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 140753327317100) (lf 3318163) (lf 3318163))) (node (node (lf 15101075613) (lf 138548129792030) (lf 15101075613) (lf 15101075613)) (node (lf 4362592311) (lf 94569274966060) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 738675560167014408) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 6125057700878335901710) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 11275468835) (lf 9003056044246666379320) (lf 4764803079)) (node (lf 3020251149) (lf 139647641436238) (lf 3020251149) (lf 3020251149)) (node (lf 12249124504285601153036) (lf 963864884029276204) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248919761) (lf 1071941933398343700) (lf 17248919761) (lf 17248919761))) (node (node (lf 95118293049477) (lf 100066832859171) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412501) (lf 864776895597117468) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 9298059832039456702516) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1693418338862825528) (lf 1098979474550980664) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1237015) (lf 1008918473160097859) (lf 1237015) (lf 1237015)) (node (lf 106115288703145) (lf 98961684070430) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348688) (lf 9371954901322555981888) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 7674584199774221926408) (lf 3162383) (lf 3162383))) (node (node (lf 10773348927599370608674) (lf 810742500590780460) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1581121) (lf 1135006073419169844) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1098963530357309448) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 7305658332095684329492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 109960827043907) (lf 9076861061328427384936) (lf 13356032135)) (node (lf 1062944631225090188) (lf 864776894657314844) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556239) (lf 819750795330633774) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224480056519836713138) (lf 1071941933532561430) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961593105863866925062) (lf 900814488306475052) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702322458773) (lf 1134992876326469660) (lf 134702322458773) (lf 134702322458773)) (node (lf 778267) (lf 9371954894725486215220) (lf 778267) (lf 778267)) (node (lf 9445872513900345000124) (lf 140750776918086) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237141) (lf 1135030262339436640) (lf 1237141) (lf 1237141)) (node (lf 1564827) (lf 1135012667535654942) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 963882476215320652) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 9076464693983683182604) (lf 3359007) (lf 3359007))) (node (node (lf 30239724199943) (lf 95667175981102) (lf 30239724199943) (lf 30239724199943)) (node (lf 13691846788) (lf 1135017068535447624) (lf 13691846788) (lf 13691846788)) (node (lf 16040943787) (lf 1130504670935449612) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 8560036930209727168534) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 7674737337554715590692) (lf 1138823)) (node (lf 101716168335525) (lf 1008906381753581622) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028807) (lf 7379481350381815316524) (lf 7047028807) (lf 7047028807)) (node (lf 130307497500845) (lf 1130493675953225742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 110512261177481) (lf 864780749122306076) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458745999) (lf 6420241642551826022428) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085524113) (lf 963865983540903982) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800631) (lf 140748495478820) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940553) (lf 864790095440904244) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407757334) (lf 123156577386526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321741) (lf 1135007169977679926) (lf 6510321741) (lf 6510321741)) (node (lf 17249050849) (lf 1130538761970434152) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164998020038606868) (lf 11275468830) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 123151745450014) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 1144052852273938516) (lf 15638241445) (lf 15638241445)) (node (lf 3244337) (lf 8707754992490189996044) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 9002902911963730853926) (lf 11074084997)) (node (lf 1400875) (lf 1135017066924834888) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9298023798844391161900) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 140747891392526) (lf 17114718383) (lf 17114718383))) (node (node (lf 42333143932933) (lf 10939432990) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282405043) (lf 9297942725255005323292) (lf 12282405043) (lf 12282405043)) (node (lf 5839151175) (lf 7379562419573154644020) (lf 5839151175) (lf 5839151175)) (node (lf 1144050110474928310) (lf 1130538757541249062) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 29139004465157) (lf 105564055699520) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 900815587817930782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 9371864829330008408128) (lf 8523620447) (lf 8523620447)) (node (lf 3514795) (lf 1108016360619688046) (lf 3514795) (lf 3514795))) (node (node (lf 123158188490896) (lf 98967321968692) (lf 123158188490896) (lf 123158188490896)) (node (lf 4228309039) (lf 819750800967778350) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 828747552714588168) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 7674674275065304383502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 94567664214060) (lf 9076861034940148318264) (lf 2617434119)) (node (lf 7315234853) (lf 139647641436244) (lf 7315234853) (lf 7315234853)) (node (lf 14027432077) (lf 963864884029325356) (lf 14027432077) (lf 14027432077)) (node (lf 130857723298000) (lf 140747891441684) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 6346382602072256233604) (lf 109962438402120) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 9371810766343270563868) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 8265060178308352278580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 936857584546742342) (lf 2089211) (lf 2089211))) (node (node (lf 47832447049751) (lf 5637783619) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992488) (lf 900819985864507422) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17248821457) (lf 9298077857433082495048) (lf 17248821457) (lf 17248821457)) (node (lf 3195157) (lf 8560181037701221892104) (lf 3195157) (lf 3195157))) (node (node (lf 95119098552453) (lf 918828891647868972) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559295) (lf 1008906383364194358) (lf 17248559295) (lf 17248559295)) (node (lf 15638241481) (lf 140747891343368) (lf 15638241481) (lf 15638241481)) (node (lf 3359055) (lf 8560117993903508357140) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188989884648439812) (lf 9664364579) (lf 9076870070726705397868) (lf 1188989884648439812)) (node (lf 1433647) (lf 85767544356892) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 7379562416274619760686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566549) (lf 140754333909014) (lf 8389566549) (lf 8389566549))) (node (node (lf 96216999387271) (lf 1008900880973791267) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002839869819446395028) (lf 1134992876326518812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 864791189248278582) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 1062963871671484496) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416376969) (lf 1144052852273938499) (lf 12416376969) (lf 12416376969)) (node (lf 2056371) (lf 109956800512030) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 1144026463994544204) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 6789140486433576091660) (lf 3490079) (lf 3490079))) (node (node (lf 10847144912192639614982) (lf 819754097892048948) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 1008918477992099916) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1130517865075179532) (lf 68726792233005) (lf 68726792233005)) (node (lf 3318163) (lf 8560181045397803286550) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 7305658340891777351716) (lf 90117)) (node (lf 100616656707719) (lf 98965710864436) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023060679) (lf 138549740404814) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639757) (lf 1071941932861472780) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731907719) (lf 123156242235488) (lf 9731907719) (lf 9731907719)) (node (lf 7449468967) (lf 774711505353801756) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 9298023799943902789678) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576181) (lf 1130512369127571492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95667176464518) (lf 900815593925050414) (lf 95667176464518) (lf 95667176464518)) (node (lf 31339772698647) (lf 9371954881531346681884) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 9371810780636921724982) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 1130538760359821392) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101165137297544) (lf 810733704497758236) (lf 101165137297544) (lf 101165137297544)) (node (lf 1548349) (lf 112155823800350) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 117653516222542) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1153011673955860492) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3424633) (lf 9002947946860493013028) (lf 1335443)) (node (lf 128104447402121) (lf 105562780581952) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 810742496161595436) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438291535) (lf 1130512367651176462) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2885804043) (lf 1008892084880957468) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 774704903049543708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 1144009971320127534) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140204310421719) (lf 936839992360697894) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3422740499) (lf 1008905279020490804) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669463) (lf 819749693805658142) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820701) (lf 7527172407557188288576) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 1130534364192292972) (lf 3162371) (lf 3162371))) (node (node (lf 34636696838159) (lf 105562780467230) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 1135030259721961502) (lf 12685058205) (lf 12685058205)) (node (lf 16443547813) (lf 698134917183275016) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 9076842996352382992396) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 9076861025044543668262) (lf 11074183301)) (node (lf 15772000427) (lf 1008918476381487180) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 7896107278036934131756) (lf 15772246155) (lf 15772246155)) (node (lf 17248936173) (lf 1130504671472320532) (lf 17248936173) (lf 17248936173))) (node (node (lf 95118293049483) (lf 139648916504606) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308920467) (lf 810733700471226396) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 9298023803242437673012) (lf 65426780905495) (lf 65426780905495)) (node (lf 974953) (lf 936849887965347896) (lf 974953) (lf 974953))) (node (node (lf 10537312403) (lf 1144019869408149568) (lf 10537312403) (lf 10537312403)) (node (lf 4362543157) (lf 1135002771930857502) (lf 4362543157) (lf 4362543157)) (node (lf 8523604047) (lf 1144019866924728384) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 140753864188020) (lf 3260681) (lf 3260681))) (node (node (lf 417827) (lf 11275468878) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 963865989043896366) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 1130517864806744072) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 8560226076996030562318) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 100065222246435) (lf 9003056051943247773766) (lf 11208302727)) (node (lf 130303739125925) (lf 1144037460319125600) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 9298167914032467279916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986896979) (lf 1130504671606538262) (lf 7986896979) (lf 7986896979))) (node (node (lf 7527046286980976582788) (lf 123156577386563) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702322573477) (lf 7896125283639350624284) (lf 134702322573477) (lf 134702322573477)) (node (lf 712777) (lf 1144013269854961716) (lf 712777) (lf 712777)) (node (lf 14020088513050675216444) (lf 1130533262130511942) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14429642899) (lf 117653516222531) (lf 14429642899) (lf 14429642899)) (node (lf 1564861) (lf 1144014369366392862) (lf 1564861) (lf 1564861)) (node (lf 827459) (lf 1008916274136907848) (lf 827459) (lf 827459)) (node (lf 3277079) (lf 1153055654153191432) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499013) (lf 1135001673762045996) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 105564391243840) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 1130484879725854732) (lf 7449976939) (lf 7449976939)) (node (lf 3244369) (lf 1153055654958497812) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 1153012775078117412) (lf 155659)) (node (lf 127005875364007) (lf 1144013271063314484) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457260597382) (lf 139649252048980) (lf 126457260597382) (lf 126457260597382)) (node (lf 15906676941) (lf 1107970729880502284) (lf 15906676941) (lf 15906676941))) (node (node (lf 13490004103) (lf 139648916652158) (lf 13490004103) (lf 13490004103)) (node (lf 34637770711055) (lf 864783497901375516) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513262256791060552) (lf 900815588623450158) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 138554908754100) (lf 1062939680268189732) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 114908697059469) (lf 95663149309998) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633258007) (lf 100066832859166) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056403) (lf 9298059833138968330294) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 1130533264412213352) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286299) (lf 918820095554846748) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 1144026463994478622) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 1008923970718318670) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 9076545758776975998988) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 9076861023945032040484) (lf 1409359877)) (node (lf 128105521160329) (lf 1135012668878323776) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512009) (lf 9371756731943835041836) (lf 13490512009) (lf 13490512009)) (node (lf 13503516619794991923246) (lf 1130531059349127182) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11476787339) (lf 94568939094046) (lf 11476787339) (lf 11476787339)) (node (lf 20401471532) (lf 9371720694350722990108) (lf 20401471532) (lf 20401471532)) (node (lf 133055269986450) (lf 7084369478396991160372) (lf 133055269986450) (lf 133055269986450)) (node (lf 140204310323383) (lf 1062940781927301158) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14161191059) (lf 100066497560630) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 94563234840606) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 9298059838636526469184) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 1108015261108060268) (lf 3227907) (lf 3227907))) (node (node (lf 1286289) (lf 9664364574) (lf 1286289) (lf 1286289)) (node (lf 16980091037) (lf 900814494748966956) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 698139315229851656) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 1153051256375050252) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 85771571191836) (lf 8560226100085774745656) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 117657408553038) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285802504266) (lf 7896125292435443646508) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 17248936145) (lf 1130531059751780372) (lf 17248936145) (lf 17248936145))) (node (node (lf 112709673787525) (lf 98967321215011) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 7527091322972686172188) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976533143) (lf 900818887158333492) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852597305) (lf 1062950677531951160) (lf 7852597305) (lf 7852597305))) (node (node (lf 12147925125) (lf 1144024267454660680) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719529) (lf 900818886352863262) (lf 106115288719529) (lf 106115288719529)) (node (lf 17114603743) (lf 1144019866924777536) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 9002641686692668473352) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 138549740568700) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 98967321428020) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 1130533257969762312) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 8559964871516177481748) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 105562780491840) (lf 9076843033735778336848) (lf 13355835527)) (node (lf 130304812884109) (lf 783712100156686364) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 7084369475098456277038) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 1044920335768289302) (lf 16577880275) (lf 16577880275))) (node (node (lf 43432789794823) (lf 810742501865848876) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702591025301) (lf 85767544750108) (lf 134702591025301) (lf 134702591025301)) (node (lf 794697) (lf 1144013269855010868) (lf 794697) (lf 794697)) (node (lf 141304224719037) (lf 1107994370387132486) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118209782145171) (lf 138546787287107) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 105558753935390) (lf 2056381) (lf 2056381)) (node (lf 843811) (lf 9371954905720602493000) (lf 843811) (lf 843811)) (node (lf 3473693) (lf 6051198665889813790732) (lf 3473693) (lf 3473693))) (node (node (lf 8412526037914533249156) (lf 900815592649981998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758963845) (lf 109962437705800) (lf 13758963845) (lf 13758963845)) (node (lf 15906726091) (lf 747682759690207244) (lf 15906726091) (lf 15906726091)) (node (lf 3539285) (lf 8560027923010472411158) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 8707691955289546227748) (lf 1138821)) (node (lf 8486285992611741450374) (lf 100065222443062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1144037461929738336) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 698140415144149006) (lf 15906480301) (lf 15906480301))) (node (node (lf 13490004101) (lf 774708756574732316) (lf 13490004101) (lf 13490004101)) (node (lf 105015105872015) (lf 1008898685977493532) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206733) (lf 918829986730311726) (lf 15101206733) (lf 15101206733)) (node (lf 8523800691) (lf 1098968479434702884) (lf 8523800691) (lf 8523800691))) (node (node (lf 9731940489) (lf 1144009973803499566) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 11274928158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956932425629850) (lf 100061195911222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067233) (lf 1099005860682563688) (lf 17249067233) (lf 17249067233))) (node (node (lf 33537050976269) (lf 1008892088102420508) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 138546787237918) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 1135024762163740756) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 9002839847275296391180) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 8560118003799113007142) (lf 2483200005)) (node (lf 8560118005452542083208) (lf 109960827142216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027399305) (lf 864785691690139692) (lf 14027399305) (lf 14027399305)) (node (lf 16040943791) (lf 1098963530759962638) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888523) (lf 105564055535646) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 783712102706954268) (lf 3691421747) (lf 3691421747)) (node (lf 64327672045589) (lf 8264961099116549947444) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144050111280365750) (lf 1098969578946330662) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1220629) (lf 918839888039215168) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1135001672419213342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 7896125303430559924288) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 140754334613612) (lf 3326211) (lf 3326211))) (node (node (lf 1581201) (lf 139647641436190) (lf 1581201) (lf 1581201)) (node (lf 4362592303) (lf 963864889532268588) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 1130493675550572552) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 7674584203072756809742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 11275624592) (lf 9076843020541638803512) (lf 1543626759)) (node (lf 7315234859) (lf 117657408553044) (lf 7315234859) (lf 7315234859)) (node (lf 15906480331) (lf 1008900880974069804) (lf 15906480331) (lf 15906480331)) (node (lf 17248886993) (lf 1130534358286712852) (lf 17248886993) (lf 17248886993))) (node (node (lf 112710479093893) (lf 100066833752118) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 864776895999770652) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 9371846808334429126708) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1024123) (lf 1130537659237564472) (lf 1024123) (lf 1024123))) (node (node (lf 30238650327059) (lf 1135019267223158860) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526453) (lf 1008905279020367902) (lf 12953526453) (lf 12953526453)) (node (lf 17248821471) (lf 9372081002112122585152) (lf 17248821471) (lf 17248821471)) (node (lf 3211535) (lf 8707601867903835865096) (lf 3211535) (lf 3211535))) (node (node (lf 10773348923200854310916) (lf 819749699845537836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592313) (lf 1144013272673927220) (lf 4362592313) (lf 4362592313)) (node (lf 1621353597059760200) (lf 1130537656016338952) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3293515) (lf 8560036929110215540756) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7305658333200028598407) (lf 112161125957708) (lf 9076897090125446414440) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 900805692213149724) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 7896026214343152943150) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 1130534358420930582) (lf 2007157) (lf 2007157))) (node (node (lf 9961593105864873598986) (lf 918828892922937388) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 6936804533563976614036) (lf 1144000075715428380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007699) (lf 9372080995515052818484) (lf 1007699) (lf 1007699)) (node (lf 9445872513899808129212) (lf 140754334302278) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416376981) (lf 1135030259721961539) (lf 12416376981) (lf 12416376981)) (node (lf 2056383) (lf 1144019866924613662) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 1008918473160114252) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 6789077436038792790028) (lf 3408159) (lf 3408159))) (node (node (lf 10846928735012479320070) (lf 963865987433283630) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125358017413252) (lf 1144024267790205000) (lf 125358017413252) (lf 125358017413252)) (node (lf 9224444023324234301610) (lf 891797947766325260) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391835) (lf 7305739397988488773654) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 8560181053094384680996) (lf 1204359)) (node (lf 92919941079177) (lf 1135007171320184886) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528713) (lf 783720898397323308) (lf 4899528713) (lf 4899528713)) (node (lf 139104127393965) (lf 747682759824424974) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13490266249) (lf 89620667334684) (lf 13490266249) (lf 13490266249)) (node (lf 855780147877691534) (lf 6641602571436743295004) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027399313) (lf 1008901980485697582) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 140754334023716) (lf 7986667575) (lf 7986667575))) (node (node (lf 936828446616682632) (lf 918833290969448500) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957927) (lf 138549740404766) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 1144014369366638646) (lf 8389402717) (lf 8389402717)) (node (lf 17249050817) (lf 140753058881640) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164998020038606860) (lf 94567664025630) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 138546787287070) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 9298167937122211463254) (lf 16443613413) (lf 16443613413)) (node (lf 3309873) (lf 1153030365653811212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122437) (lf 3383707) (lf 8560226090190170095654) (lf 1122437)) (node (lf 3154485291) (lf 1144024266179592264) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 9371810775139363586092) (lf 5302231115) (lf 5302231115)) (node (lf 140203773485231) (lf 140754333843470) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 5637693470) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 9371729701549977747484) (lf 12148170899) (lf 12148170899)) (node (lf 7986667591) (lf 7527136372163099492404) (lf 7986667591) (lf 7986667591)) (node (lf 9372058511608756486326) (lf 140748629696550) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 46731190509573) (lf 105558753960000) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515577) (lf 918829986595848222) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 105558754050112) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 1130538762373087342) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 100066833596470) (lf 1335331) (lf 1335331)) (node (lf 4228309023) (lf 864786797241565230) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 1130504670667014152) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 8560117990604973473806) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 95668451541038) (lf 9003083065844430651448) (lf 4764917767)) (node (lf 7315234829) (lf 1008923973939626070) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 1008900880974118956) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753462198480) (lf 140754333892628) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7526974222789667537028) (lf 112161461657676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337380) (lf 900805693018800156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167561) (lf 9298077846437966217268) (lf 5839167561) (lf 5839167561)) (node (lf 2056435) (lf 1130517868967493702) (lf 2056435) (lf 2056435))) (node (node (lf 10256632915856606773254) (lf 117653516173379) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499763) (lf 918834384642424862) (lf 499763) (lf 499763)) (node (lf 1153045214564942032) (lf 9371864833728054919240) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277077) (lf 1153030365385375752) (lf 3277077) (lf 3277077))) (node (node (lf 125905692598437) (lf 94567664304172) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559225) (lf 1135007172930797622) (lf 12953559225) (lf 12953559225)) (node (lf 15638241449) (lf 140746616168456) (lf 15638241449) (lf 15638241449)) (node (lf 3408207) (lf 9002839851673342902292) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1188989884648439812) (lf 10939924564) (lf 9076897092324469669996) (lf 1188989884648439812)) (node (lf 3154468903) (lf 963856087935860764) (lf 3154468903) (lf 3154468903)) (node (lf 100949364644899552838074382) (lf 7527136368864564609070) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 747687708499165220) (lf 8389566517) (lf 8389566517))) (node (node (lf 783705509597364358) (lf 1008900880973979692) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 1144000075715477532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 864791189650931766) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 1130533262801600592) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1220745) (lf 85771570888732) (lf 1220745) (lf 1220745)) (node (lf 1400987) (lf 963880277192015902) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 8265105227498765598796) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 7305649320498383061004) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120685952352403462) (lf 864790094165835828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 1135019267558703180) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429720636300764741676) (lf 1044920335097200652) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3375457) (lf 9002902903167637831702) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3162467) (lf 7674593222366639472676) (lf 548869)) (node (lf 127005875314855) (lf 963869285968166964) (lf 127005875314855) (lf 127005875314855)) (node (lf 118210990497927) (lf 139649252048974) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127639725) (lf 1130534357749841932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 92918464454791) (lf 123154966773827) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449468943) (lf 783718704608559132) (lf 7449468943) (lf 7449468943)) (node (lf 53331750395977) (lf 9371810776238875213870) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461493) (lf 1044925283906158628) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95667109314694) (lf 918829992434565166) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508519) (lf 94569274638366) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 900819986267308086) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 140751448268880) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1269787) (lf 819740903752515612) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 963882476215304222) (lf 4362575925) (lf 4362575925)) (node (lf 1089999768121016482) (lf 123151745450062) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3309861) (lf 7305658327697637818380) (lf 3309861) (lf 3309861)))) (node (node (node (lf 729663413244969092) (lf 3449251) (lf 9076734923155465437220) (lf 729663413244969092)) (node (lf 101716168319113) (lf 105562780631104) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047028745) (lf 810742496564248620) (lf 7047028745) (lf 7047028745)) (node (lf 69826438291503) (lf 936833944174329870) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5033287691) (lf 1134996726765027356) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 774704903452196892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 8265105211006091182126) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421687) (lf 1130517866820010022) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5570224147) (lf 1135006073083625524) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 864785690750451742) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 900825483825446976) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 1099008061853302892) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777399830) (lf 109960827043870) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 1144037459110920222) (lf 16980091061) (lf 16980091061)) (node (lf 1876133) (lf 1130480481410842632) (lf 1876133) (lf 1876133)) (node (lf 3424565) (lf 1153049057351761932) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3539327) (lf 1153055656166457382) (lf 1220741)) (node (lf 11745452171) (lf 1135019265948090444) (lf 11745452171) (lf 11745452171)) (node (lf 128656552321162) (lf 8265042159511796252716) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040960209) (lf 891797948303196180) (lf 16040960209) (lf 16040960209))) (node (node (lf 112710479093899) (lf 94569275613228) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 8264952078723155656732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 9371810779537410097204) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986815033) (lf 1130517868027969592) (lf 7986815033) (lf 7986815033))) (node (node (lf 12147925139) (lf 109962102161480) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 1144009971319816222) (lf 106115288719541) (lf 106115288719541)) (node (lf 6375989279) (lf 963875879145603136) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 140754334679156) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 11275468884) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 1008901985317683246) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 1044920334828765192) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 9003056021156922195982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 100066498052150) (lf 1153049061244076102) (lf 13355786375)) (node (lf 103915460010125) (lf 1144052853481914492) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 9371954890327439704108) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 891797948437413910) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 138549740724348) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 8265060165114212745244) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510256201) (lf 963869282075836468) (lf 6510256201) (lf 6510256201)) (node (lf 14020088513050138345532) (lf 1071965573368102982) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282159239) (lf 123156241842260) (lf 12282159239) (lf 12282159239)) (node (lf 1548467) (lf 900825483422728222) (lf 1548467) (lf 1548467)) (node (lf 827427) (lf 1135017065582329928) (lf 827427) (lf 827427)) (node (lf 3375389) (lf 5534662810227242549260) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 1144008873016803372) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 1008911880922333248) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 698140415009931276) (lf 7315742763) (lf 7315742763)) (node (lf 3195219) (lf 6789140491931134230550) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 286731) (lf 3228009) (lf 7305739405685070168100) (lf 286731)) (node (lf 127005875298439) (lf 864791193677463606) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575462789254) (lf 1008923975550238806) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906676909) (lf 1130538755796418572) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731907717) (lf 139647641436227) (lf 9731907717) (lf 9731907717)) (node (lf 61026049777679) (lf 900812294920405020) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 7896107279136445759534) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706416615604) (lf 1130533259848810532) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956873) (lf 1008901984982138926) (lf 9731956873) (lf 9731956873)) (node (lf 34638307581975) (lf 105564391079966) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728667) (lf 9371846809433940754486) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 1071984265065775208) (lf 17249067261) (lf 17249067261))) (node (node (lf 1269907) (lf 85771571281948) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 5637783582) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 1135030259721961550) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 1153012773467504652) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 1153055656032239652) (lf 2483101701)) (node (lf 828755251310133384) (lf 1144019868133081152) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107132035271) (lf 819749695416352812) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503584176538449985582) (lf 1062934733740933134) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 13624270987) (lf 95668450738206) (lf 13624270987) (lf 13624270987)) (node (lf 20401618990) (lf 7379481341585722294300) (lf 20401618990) (lf 20401618990)) (node (lf 5704933397) (lf 7379517383576880857140) (lf 5704933397) (lf 5704933397)) (node (lf 140204310192311) (lf 1130533259983028262) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161207443) (lf 1008906378532012067) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 94563637493790) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 9371846814931498893376) (lf 16980386013) (lf 16980386013)) (node (lf 3260675) (lf 1108015258960576620) (lf 3260675) (lf 3260675))) (node (node (lf 1581213) (lf 117657408552990) (lf 1581213) (lf 1581213)) (node (lf 9298023808193998979228) (lf 918828893258481708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047274535) (lf 698140414741495816) (lf 7047274535) (lf 7047274535)) (node (lf 3408183) (lf 9076897039547911536652) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543577607) (lf 10939924510) (lf 9002947957855609290808) (lf 1543577607)) (node (lf 1417261) (lf 123154966773838) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458444) (lf 8265060173910305767468) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17248919785) (lf 1062934734143586324) (lf 17248919785) (lf 17248919785))) (node (node (lf 95118293082253) (lf 98967322124340) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864371) (lf 819740899725983772) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 7896107282434980642868) (lf 135804116066455) (lf 135804116066455)) (node (lf 958521) (lf 1130533261190987832) (lf 958521) (lf 958521))) (node (node (lf 99516339626117) (lf 112155823800387) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 918833285130780702) (lf 12953526455) (lf 12953526455)) (node (lf 17114587351) (lf 8265105220901695832128) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 9076428662987640897544) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 139649252196478) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 98967321477172) (lf 17114325175) (lf 17114325175)) (node (lf 15503777959) (lf 1071941932593037320) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 7674584206371291693076) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 109960827043875) (lf 9076861048134287851600) (lf 11208417415)) (node (lf 846771849111306380) (lf 810733698323562524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806735) (lf 7379517380278345973806) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880243) (lf 1130531059885998102) (lf 16577880243) (lf 16577880243))) (node (node (lf 43433863667727) (lf 810742495423397932) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996881045) (lf 963856087936253980) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549291054145634376) (lf 8265105214304626065460) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9445872513900345131228) (lf 1130538759688732742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118209782145159) (lf 139646433132611) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 963875879145439262) (lf 1564851) (lf 1564851)) (node (lf 942147) (lf 9372081006510169096264) (lf 942147) (lf 942147)) (node (lf 3490077) (lf 7305577262904345001996) (lf 3490077) (lf 3490077))) (node (node (lf 8412526040113556504708) (lf 918829991159496750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576581) (lf 963880282695057480) (lf 15369576581) (lf 15369576581)) (node (lf 15906726059) (lf 1130494775330652172) (lf 15906726059) (lf 15906726059)) (node (lf 3277145) (lf 6789149499130388987926) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 9002839860469435924516) (lf 1204357)) (node (lf 8486322021408760414342) (lf 100065222492214) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 1144052855092527228) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590605) (lf 1130485979371716622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11342585993) (lf 810737553593761820) (lf 11342585993) (lf 11342585993)) (node (lf 131404458746023) (lf 1134999475544096796) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432081) (lf 918829987132964910) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 1130537657895387172) (lf 8523800679) (lf 8523800679))) (node (node (lf 114908697043081) (lf 819754099167117364) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 11274977310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1008906378532208694) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 1130537662458789992) (lf 17249067201) (lf 17249067201))) (node (node (lf 51129237020685) (lf 1134992877669023772) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107757) (lf 139646433083422) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 1135030259721961556) (lf 16443580645) (lf 16443580645)) (node (lf 3178801) (lf 1153022669072302092) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9002839861568947552294) (lf 9463472261)) (node (lf 1044936279962468488) (lf 963880281084444744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638012041) (lf 864785692092792876) (lf 15638012041) (lf 15638012041)) (node (lf 17114718439) (lf 1107970730014720014) (lf 17114718439) (lf 17114718439))) (node (node (lf 42333143932939) (lf 105557613084702) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691405331) (lf 7895990175650529263644) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262509879316) (lf 9297978767246163886132) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144050111280234678) (lf 1130537658029604902) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 29139004465171) (lf 105558351306816) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 1144008871808172062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 8265060184905422045248) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 1099009161364930670) (lf 3449251) (lf 3449251))) (node (node (lf 1843345) (lf 94569275457580) (lf 1843345) (lf 1843345)) (node (lf 4362592287) (lf 1008900885806055468) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 747682759421771784) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 7674593210272011567118) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 11275468867) (lf 1153049060304551992) (lf 2617368583)) (node (lf 59926403964941) (lf 123154966773844) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980237) (lf 1135001672419491884) (lf 13758980237) (lf 13758980237)) (node (lf 1153052362330144976) (lf 1130537656821645332) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 112711552835717) (lf 105564391079971) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 8265006121918684200988) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 918833285265195060) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 1130538758749208632) (lf 1040507) (lf 1040507))) (node (node (lf 47830836371475) (lf 1144026466477916236) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416622761) (lf 1135006070465789982) (lf 12416622761) (lf 12416622761)) (node (lf 15101305041) (lf 918844280381472840) (lf 15101305041) (lf 15101305041)) (node (lf 3244303) (lf 9002839845076273135624) (lf 3244303) (lf 3244303))) (node (node (lf 10773348927598900822020) (lf 864785696119324716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 900819992307105846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257865) (lf 1107970729612066824) (lf 15638257865) (lf 15638257865)) (node (lf 3457357) (lf 9002758786880050085908) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 112159850332227) (lf 1153055660595642472) (lf 1122313)) (node (lf 8707709974640019669132) (lf 918820090991067164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 8264961095818015064110) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566579) (lf 1107970730551590934) (lf 8389566579) (lf 8389566579))) (node (node (lf 9961593105864873598982) (lf 94568939372588) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002857885867424759972) (lf 963856087936303132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608356753915930) (lf 7379562420672666271798) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 1044949473161969744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237129) (lf 1144037459110920259) (lf 1237129) (lf 1237129)) (node (lf 1466539) (lf 918844280247222302) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 1008918473160163404) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 8559964867118130970636) (lf 3440927) (lf 3440927))) (node (node (lf 10847144912193109418018) (lf 1008901983707070510) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15302459524) (lf 112161461010508) (lf 15302459524) (lf 15302459524)) (node (lf 1941613) (lf 1130512367516958732) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 8560117995003019984918) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 8707755005684329529380) (lf 1335431)) (node (lf 128104447402149) (lf 1144014370574942262) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 8264925065921484406828) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298226494919463764140) (lf 1130494775464869902) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7379454313395251101828) (lf 85767544659996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664260774) (lf 7084324429206577840156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 963865983540953134) (lf 15101206673) (lf 15101206673)) (node (lf 65428660084791) (lf 1130504672680280102) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1204243) (lf 98966985932852) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 139649252048926) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321693) (lf 8265105215404137693238) (lf 6510321693) (lf 6510321693)) (node (lf 141304224555201) (lf 140753058619496) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 85837127663780156267462668) (lf 95667175669790) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 139646433132574) (lf 12953559197) (lf 12953559197)) (node (lf 1941733) (lf 9371954913417183887446) (lf 1941733) (lf 1941733)) (node (lf 3195187) (lf 8707800028486463782924) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 8781587019075087368230) (lf 10000375941)) (node (lf 3154468875) (lf 112159850348620) (lf 3154468875) (lf 3154468875)) (node (lf 99740291179273090748661770) (lf 7527172396562072010796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773452463) (lf 1130493676355878932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887797121270128132100) (lf 123156241842206) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 6715425576528734748700) (lf 16308936883) (lf 16308936883)) (node (lf 5839052823) (lf 864790089736650804) (lf 5839052823) (lf 5839052823)) (node (lf 7986913385) (lf 140754334040102) (lf 7986913385) (lf 7986913385))) (node (node (lf 46732801187861) (lf 1008911876090232867) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 95662746484766) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054863) (lf 963875879145553984) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 140753461534830) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 105564391735360) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 900815594260594734) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 891797947497889800) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 9002839848374808018958) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 95667175841838) (lf 9076897063737167347768) (lf 4765048839)) (node (lf 59926403915789) (lf 1135024763506229334) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611405) (lf 1135001672419541036) (lf 15906611405) (lf 15906611405)) (node (lf 140753462165712) (lf 738675561106538518) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 7527046280383705464964) (lf 11275624526) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 8265042150715703230492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 712789) (lf 98961684283444) (lf 712789) (lf 712789)) (node (lf 2056427) (lf 1044943975603830854) (lf 2056427) (lf 2056427))) (node (node (lf 10256777031044682629126) (lf 123151745400867) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516147) (lf 100060793061406) (lf 516147) (lf 516147)) (node (lf 843877) (lf 109956800561224) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 8560226073697495678984) (lf 3293461) (lf 3293461))) (node (node (lf 99517145063557) (lf 94567664353324) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559293) (lf 1144014372185554998) (lf 17248559293) (lf 17248559293)) (node (lf 128108474212521) (lf 140754333794312) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457359) (lf 8560181044298291658772) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1188989884648439812) (lf 9664364611) (lf 1153056760375722092) (lf 1188989884648439812)) (node (lf 3154468879) (lf 1008892084880654364) (lf 3154468879) (lf 3154468879)) (node (lf 1712209) (lf 864786791201767470) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 1130494776941264932) (lf 7852433461) (lf 7852433461))) (node (node (lf 79174434898054) (lf 1135001675037114412) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002857885867424645268) (lf 8265105201110486532124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 7896071254737473241142) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 1071971070926241872) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1515669) (lf 92369446895644) (lf 1515669) (lf 1515669)) (node (lf 2056363) (lf 1008916274136809502) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 9298122895628379537484) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 8707601870102859120652) (lf 3178789) (lf 3178789))) (node (node (lf 100617059377319) (lf 900818891184865332) (lf 100617059377319) (lf 100617059377319)) (node (lf 98530627489893313900199942) (lf 1144026466813460556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980484331) (lf 1130531059214909452) (lf 16980484331) (lf 16980484331)) (node (lf 3408225) (lf 9003056025554968707094) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 8560036937906308562980) (lf 90119)) (node (lf 127004935774343) (lf 1008905282241953844) (lf 127004935774343) (lf 127004935774343)) (node (lf 126458200129735) (lf 123156577386580) (lf 126458200129735) (lf 126458200129735)) (node (lf 130307900154029) (lf 1098963530625744908) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110510650499207) (lf 138549405024380) (lf 110510650499207) (lf 110510650499207)) (node (lf 25841409253391) (lf 810740302372831260) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502292552) (lf 7527172397661583638574) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 138554908754148) (lf 1130531060825522212) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 79724190736521) (lf 95668451000366) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 95668786282526) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 7896107283534492270646) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 140754334384208) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 237595) (lf 864776900026302492) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 1008918473160097822) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 138546787287118) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 8707610877302113878028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1153035864822644772) (lf 1089541)) (node (lf 128105521160357) (lf 963875883037933632) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027399367) (lf 8264952087519248678956) (lf 14027399367) (lf 14027399367)) (node (lf 69826438094895) (lf 1130517865209397262) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9597722763) (lf 1144003926019784732) (lf 9597722763) (lf 9597722763)) (node (lf 4362461229) (lf 8264916049926136627228) (lf 4362461229) (lf 4362461229)) (node (lf 14430134419) (lf 9298167915131978907694) (lf 14430134419) (lf 14430134419)) (node (lf 135805995245751) (lf 1044926383417786406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10134659219) (lf 864791194952532022) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 900814488306286622) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241755165) (lf 900825484228100160) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 1130537662727225452) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399822) (lf 112159850332190) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 783720904437121068) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 698136016694919176) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 9003074034455920082956) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1351813) (lf 105564055560256) (lf 8560181064089500958776) (lf 1351813)) (node (lf 15772016811) (lf 1144026465202847820) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 9371846803936382615596) (lf 1679437) (lf 1679437)) (node (lf 17248936169) (lf 1130512368053829652) (lf 17248936169) (lf 17248936169))) (node (node (lf 112711552835723) (lf 94569274826796) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 9297969746852769595420) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 7527172400960118521908) (lf 118211661586583) (lf 118211661586583)) (node (lf 974905) (lf 1044936279022436408) (lf 974905) (lf 974905))) (node (node (lf 10537312389) (lf 109956800512067) (lf 10537312389) (lf 10537312389)) (node (lf 101717107974313) (lf 819754091852234782) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523603999) (lf 1008911876090396736) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 140754334695542) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 117659019640918) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 864790095776448564) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 1130531058946473992) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 9076861011850404134926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 100065222352950) (lf 9076861042636729712710) (lf 10134610055)) (node (lf 130304812884133) (lf 92369445961756) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784583) (lf 810743596075876398) (lf 52232238784583) (lf 52232238784583)) (node (lf 16443662547) (lf 1130512368188047382) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789794827) (lf 139649252352126) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973625493) (lf 9298077833243826683932) (lf 101716973625493) (lf 101716973625493)) (node (lf 794709) (lf 1008905279020630068) (lf 794709) (lf 794709)) (node (lf 114852565098911132447113276) (lf 1130534361642156102) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642887) (lf 123151745450051) (lf 14429642887) (lf 14429642887)) (node (lf 1548459) (lf 918839882200645662) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 1144024264971288648) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 7305550241306580729868) (lf 3391773) (lf 3391773))) (node (node (lf 6641602578041397330052) (lf 819750799357165614) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 1135012670488936512) (lf 680003) (lf 680003)) (node (lf 7449960523) (lf 738675560435449868) (lf 7449960523) (lf 7449960523)) (node (lf 3277139) (lf 7305649325995941199894) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 7674674287159932289060) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 900819990696493110) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 126458200121478) (lf 1144031964371599446) (lf 126458200121478) (lf 126458200121478)) (node (lf 16980484301) (lf 140747891376140) (lf 16980484301) (lf 16980484301))) (node (node (lf 92918464454789) (lf 89620666892316) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218744414351) (lf 918826693429919772) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 8265042160611307880494) (lf 14027432137) (lf 14027432137)) (node (lf 138554908639412) (lf 1071946881670430756) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 114908697059465) (lf 1008901980485607470) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633159703) (lf 109962437656606) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 918834385179476022) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 1130534363923857512) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1269899) (lf 85771571331100) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 117653516173342) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 1144037459110920270) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 8560117989505461846028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 7305739406784581795878) (lf 1409392645)) (node (lf 1044936279962468516) (lf 918844284810657864) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147913) (lf 819749695819005996) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503584176538181550126) (lf 1071941932995690510) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7453250302387237781643) (lf 98966985670686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 20401618988) (lf 7527055294175667142684) (lf 20401618988) (lf 20401618988)) (node (lf 64327135158293) (lf 819754093865517108) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805189939383) (lf 1071947981182058534) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14161436819) (lf 1008906378532118582) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 963864884028997662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 918839882334961728) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1130538762238869612) (lf 3293443) (lf 3293443))) (node (node (lf 1843357) (lf 123154966773790) (lf 1843357) (lf 1843357)) (node (lf 1564735) (lf 94569274916908) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 1130485978969063432) (lf 7986864231) (lf 7986864231)) (node (lf 3424567) (lf 1153055654421626892) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 9664225310) (lf 9076734934150581715000) (lf 2617319431)) (node (lf 3020251173) (lf 138548129792078) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114947084) (lf 94563637772332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906709713) (lf 1130533258775068692) (lf 15906709713) (lf 15906709713))) (node (node (lf 112711552868493) (lf 98967321337908) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 8264961085922410414108) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 8265042163909842763828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 860217) (lf 1130534360702631992) (lf 860217) (lf 860217))) (node (node (lf 810733704834072708) (lf 1008918477656555596) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639145) (lf 98961281417246) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 9298167925027583557696) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 1152998479547695112) (lf 3293453) (lf 3293453))) (node (node (lf 10773132750418740527108) (lf 783720902826508332) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325167) (lf 1008905283852566580) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 1130534357481406472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293511) (lf 6789149498030877360148) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 109962102702152) (lf 1153055658985029712) (lf 13355901063)) (node (lf 1062952877763674276) (lf 819740897712521244) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 43435743043599) (lf 819750794927980590) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 1062934734277804054) (lf 16309182643) (lf 16309182643))) (node (node (lf 9961448981879698046982) (lf 900814494413422636) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702859460773) (lf 1008892084881047580) (lf 134702859460773) (lf 134702859460773)) (node (lf 778333) (lf 9298167918430513791028) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 140750777180230) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870385950048390) (lf 1008923970718318659) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 1008911876090232862) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 112155823816780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 8559955859918876213260) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 95667175931950) (lf 1368103) (lf 1368103)) (node (lf 15302492360) (lf 1008916278968844360) (lf 15302492360) (lf 15302492360)) (node (lf 16040943819) (lf 828747552983023628) (lf 16040943819) (lf 16040943819)) (node (lf 3342681) (lf 7305658333195195957270) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 9076626836764408348708) (lf 1335429)) (node (lf 8486322024707295297670) (lf 963870385479794742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 6641611587432091074604) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 738675560569667598) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13490069641) (lf 819744752848519196) (lf 13490069641) (lf 13490069641)) (node (lf 131403384938639) (lf 1144006674798854172) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 8265060175009817395246) (lf 15101206729) (lf 15101206729)) (node (lf 8523800663) (lf 1107975678689460260) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 864790088797028387) (lf 14026940557) (lf 14026940557)) (node (lf 93696104703966975552176150) (lf 117659019165726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321749) (lf 1008906378532257846) (lf 6510321749) (lf 6510321749)) (node (lf 141304358772929) (lf 1108013062084804712) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10478020865789331144716) (lf 1144000076923781148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107741) (lf 117653516222494) (lf 8389107741) (lf 8389107741)) (node (lf 1908965) (lf 1144037459110920276) (lf 1908965) (lf 1908965)) (node (lf 3211569) (lf 8560181039900245147660) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 8560181054193896308774) (lf 10000343173)) (node (lf 1044936279962452104) (lf 1008916277358231624) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044949476249747592) (lf 8265006130714777223212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911023) (lf 1130538755930636302) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957888517) (lf 112161125400606) (lf 24740957888517) (lf 24740957888517)) (node (lf 92487031301390908245950482) (lf 8264925057125391384604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 9371765743541136310324) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 1107976778201088038) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46731190509587) (lf 105558753935395) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 864786790262095902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338127) (lf 9298077853035035983936) (lf 6510338127) (lf 6510338127)) (node (lf 3482023) (lf 1130537662861443182) (lf 3482023) (lf 3482023))) (node (node (lf 1843393) (lf 95668787085358) (lf 1843393) (lf 1843393)) (node (lf 8523358271) (lf 1135001675372658732) (lf 8523358271) (lf 8523358271)) (node (lf 7986798631) (lf 1130494775062216712) (lf 7986798631) (lf 7986798631)) (node (lf 3522875) (lf 8781397854696597929998) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 94568939913260) (lf 9003074058645175894072) (lf 4764852231)) (node (lf 3020201997) (lf 138548129792084) (lf 3020201997) (lf 3020201997)) (node (lf 15906513101) (lf 1144008871808450604) (lf 15906513101) (lf 15906513101)) (node (lf 140753462198504) (lf 1130538756333289492) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 112711552966797) (lf 105564391891008) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 9298023790048298139676) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 918833285667848244) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072827) (lf 140754334187576) (lf 2072827) (lf 2072827))) (node (node (lf 47832446984211) (lf 5637783587) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526441) (lf 1144013269854748702) (lf 12953526441) (lf 12953526441)) (node (lf 17248821469) (lf 918844280784126024) (lf 17248821469) (lf 17248821469)) (node (lf 3178773) (lf 7674737322161552801800) (lf 3178773) (lf 3178773))) (node (node (lf 99517413531813) (lf 900814493138354220) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575609) (lf 963870387090407478) (lf 12953575609) (lf 12953575609)) (node (lf 15638257833) (lf 1130538755527983112) (lf 15638257833) (lf 15638257833)) (node (lf 3539277) (lf 7305739396888977145876) (lf 3539277) (lf 3539277)))) (node (node (node (lf 145136138895364) (lf 9664315459) (lf 1153056760107286632) (lf 145136138895364)) (node (lf 1062952877763625100) (lf 85767141703708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 9371765740242601426990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389566565) (lf 1130538756467507222) (lf 8389566565) (lf 8389566565))) (node (node (lf 96216999387275) (lf 94563637682220) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 1008892084881096732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 7527136373262611120182) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 1130531063778312272) (lf 2089087) (lf 2089087))) (node (node (lf 1515671) (lf 1144052854756982908) (lf 1515671) (lf 1515671)) (node (lf 1466523) (lf 109956397858846) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 1135019264605585484) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 9002686724887965515788) (lf 3473695) (lf 3473695))) (node (node (lf 10847144907794593103878) (lf 1135002773273673774) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15302492292) (lf 963882481718313036) (lf 15302492292) (lf 15302492292)) (node (lf 68726792478797) (lf 936833944040112140) (lf 68726792478797) (lf 68726792478797)) (node (lf 3539291) (lf 9002839852772854530070) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 8560226089090658467876) (lf 1204363)) (node (lf 101716168335497) (lf 900825488254632000) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047094345) (lf 7084360466799689891884) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 828747553117241358) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 963859940924637212) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 7379472334386467536924) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 1008901980485746734) (lf 1728595) (lf 1728595)) (node (lf 69826975162455) (lf 891803996086911014) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1543675923) (lf 1008905279020367907) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 783720896249823262) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 9298167919530025418806) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 140754334580840) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312397) (lf 98965710602270) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 1008923970718318622) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 9372081019704308629600) (lf 15906676901) (lf 15906676901)) (node (lf 3309875) (lf 9002947933666353479692) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 8781695105466144456742) (lf 11074117765)) (node (lf 11745468587) (lf 112159850397772) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 900814488709169196) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 747682760227078164) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95117487743115) (lf 123151745310750) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 7527082315773431414812) (lf 12282388627) (lf 12282388627)) (node (lf 7986667543) (lf 864790090139303988) (lf 7986667543) (lf 7986667543)) (node (lf 974965) (lf 891813891691561016) (lf 974965) (lf 974965))) (node (node (lf 10182836931262867980292) (lf 1008911876090257472) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3825655861) (lf 95663149137950) (lf 3825655861) (lf 3825655861)) (node (lf 8523604055) (lf 1008911876090347584) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 140754334629998) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 109962438246472) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 918829992770109486) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 1130512367248523272) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 7674737325460087685134) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 98966986424372) (lf 1153055657374416952) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 1144031962760986710) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832738445) (lf 1144008871808499756) (lf 14832738445) (lf 14832738445)) (node (lf 140753327947984) (lf 747682760361295894) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 7527046286980976582794) (lf 11275624532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 918820091125661724) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510272585) (lf 1008905279020580916) (lf 6510272585) (lf 6510272585)) (node (lf 2072701) (lf 1130531063107223622) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044238822162438) (lf 123151745400899) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 417835) (lf 100061195714590) (lf 417835) (lf 417835)) (node (lf 876645) (lf 963880277192065096) (lf 876645) (lf 876645)) (node (lf 3162391) (lf 1153049057083326472) (lf 3162391) (lf 3162391))) (node (node (lf 125906229469349) (lf 963864887921655852) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559289) (lf 900825489865244736) (lf 17248559289) (lf 17248559289)) (node (lf 15638012073) (lf 698136016963354636) (lf 15638012073) (lf 15638012073)) (node (lf 3539279) (lf 9003056024455457079316) (lf 3539279) (lf 3539279)))) (node (node (node (lf 145140366778374) (lf 117658684096598) (lf 1153056760912593012) (lf 145140366778374)) (node (lf 7449468971) (lf 1134992876326076444) (lf 7449468971) (lf 7449468971)) (node (lf 44535523156041) (lf 864786791604420654) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329300565) (lf 1130504672546062372) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 783705509597364358) (lf 864786796906020910) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1499191) (lf 9371909845535072895004) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 8265006136212335362102) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 1130534362313244752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416360585) (lf 774704907478728732) (lf 12416360585) (lf 12416360585)) (node (lf 2056347) (lf 1135017065582231582) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 9298167931624653324364) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 9002749775282748817420) (lf 3195173) (lf 3195173))) (node (node (lf 96218610196615) (lf 918833289694380084) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217785703672605851654) (lf 117659019165774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726093) (lf 1062934733606715404) (lf 15906726093) (lf 15906726093)) (node (lf 3490145) (lf 9076861016248450646038) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p34430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8560e38214a39b16fc21491cb8b2e17828e4c7cf0c561fe440d51c785d61a328acc1b5182502062db915880ff01fc00080808dd319943748686a2bb407c87d915ca38b05f47e651c38ece1dca8aed15d203d47060df85b903f1442e2e0910aa37306fc18181f923721e1a8aed01900a21adc80791c1200a071c2e08221042a0c848ae51c1a03216e40df805100fe1d143fc878f03ee0a0c8dfd0210c8e409a8dec28103ed1ade02883e30d8e1b3403f9027204a408c3a387450b7a19943dc87f90fa21e3c8de90050d6e0cb47f484bd080216c432390208d6f0f8c35b916d096e40842d88400a37b0f8c0df85b903f2100417f84b70d6d46ee13c8104a2bb40948ae91b4a373209c39e807ea36f1f3c8d881f6a36b0f8c2da84bb080146ce0228182a3631fe43c751afa25220228d6c28303ed46ae2ef843689af10ac89844d589aa140426b51a980e2438a8d3c6650b4216128d2c17b1f9946868d0815ea3470c3c8c651a1a30e1f328cfc5b5098610028cec80f00fa466e3fc8744866f1724032840c866b0cd41b68336a33316542f0519780a6028400751958d0e0af4345518d837e46328c9c78b0eab20843aa5191837e07dc8c7d14b00f946362d6805903f1462e0df811f060607e48c4c15f0f1a461e40c876285fb01ac20542f985fa0d9417c518583121b5429c83c30df6423c0d250d380e2434a8c1cc2919860e5460f4c2987160e141c38c288d1f13f427b83cd0e0d1a2e34785750d15460633d867d1a9145fe2d281eca2f7029c06c50698cca1a227e2c6650b421a227dec3cb065d3eee2c180249f273f147dd4f8fa2f641a48bf425d84ba3e3c3648f929f773eec3648fbca2ff45ec8254fc58d9e1b347e250698d9a41a28bec7b91021097636786cd1f41074e0de803104ba074a8bdc6cf0d9241328bcc66522d945de05380fa81bb029c06e4127824e029c01251758db21b5c39046b98cca1a3235ac6b50af61ae28b9c1c7042f172c10b5171878e43728b7c52b07ed209642287b786c21f143db47af904a1eba8b6c5c30e021aca8b5c6b30d620cb42685169864613428b3c0a701b545960c7818b01b5458e05380fca2c307241208024a2bf0ffc8aed13900fd456e028913ca2b30c140fc5157803a16128aac5b907ff0f8c1ff505d8d921b3c82e515387c60174200515185720e028a7c36906f609b28a6c1c70b8e16128a5c1030e7944b620b912ca2930a044f75147a28e282433c8a02a28f19ec33e8a56a28b01ec3bfc77f10521cfa8a1c80d0f3320843cc51418ba607dc89bc10310111e564138794a25b44b489b807aa27f44a43f0513d87c60ffc89dc07b22731f1c89bc8270e79441600d9104a26b108c20a8dbea26708fc14d4e559da60b4c72a513180760fd2897c5850db619ac289512d87c606fc3c387c703f21a6c200512b801e1df4413872290470e241ea47358e6a208a894c8270f8d2f561828bd48dc306f40e946678da61b82071c6db0cce144a06fc0df0026038a893c6d90a9a1ab4383512583120efc07681a6a2470e542fc86e48e2f1ffc40087c08de71b641e4854b0e2e1c1c2e1839f0a5a1bcc890c5e9222d447e2a586d90e2e44761e48708a237061c2588198a23314bc37951178dae1bc437986650b36161288ac04507e11ca600787290e4d443e037910ea227154437e9111a11a1fea887c4cd0b92103a886c59707dd442e0e3831f04420852884c58d03a51d761e687048e631cc43ae51078a9e06e2882c01f01f9440e1608380a0d70ae4198504fa0d6412c361904ea0d71b3c363906aa20305a4207470b8db21c2a87fc1c5008e009287ec59d08ba0fba87dc429219943e62ce845d07ed1d664148758902f209c40b4e319c6238bc28950f78b4a011c1f950f590521dfa879c6650d6d43c621690cd8b7e102a094c129070102be0c780ae8fdb20643f64771a19a1dc2877c5c521db173414e50eb8a52147463150e9803e05ba86fd0df0ee1439e30f82a0a1cb11dc420c7370eed1f7642087dca1c7173420550e1838e085a86fc83b0ff5437611f82a0a1b7173420750d9838e173410b474d90421d323ecc83b0fb11d6e40c875a9027208440947a98cca1a1a39dc73b0f51435e29683a521ab1b5c37950d38b9a0852868c7670ff91cde39b87dc8f2720bc3c950cf905a1ff2866c83b10551e961cd90b08ed31e9441287688e0b1b6438250cb831e03f2864c3b7078231e2863c67b07221b8a418c7a5104a20c241cc83910761e82862c23f0539430e11f861903b609ba860c5710d6542fe39c8834a17b02c42fa90b0a177170c35950b987862d6285bd08d105542a61c790a8a16b0ce41ba82a4a16707240e58380a16308fc13950af8882144a856c6d70752186c37a50958da64252855c05f013a004c07e50a98da614a433d86e2a14f426c1ea50a58f7a1d9e4178766a147075c1d0826c8f4720bc3d150a18572427e11f83a1070142760c385290331426e41687bca13328c407689a4a12f0acc18a50958a521b8a402c5a107e9040e41387868203040400c81028f871cec3e147258e4a20142b74841903e2102416c82f1059424e3dd909190761dc2847c8430ef320043bc508d907620e2845c0b104e542261d0826ea10f20e441d87ba8e731ce43b65085830e14741c48198a107062429d83b5034942062f9837b0a25) (ReplayFast.packedGroup 6 0x1bee36a86fa8f8b1b4c86346e38da61b8a1fec3e307f91b9636986e48dfb1b5437e477b8f8a1dea3b7c7c50edd1ed640087b48fcb20043ff47b990021fa23a3c7b90e8d10f63fc843c8e5f1fe439747cf8ff21f3a3a7c7f90e9d1f5640f87d48f6720bc3d9479d905e1e723e9c83b0fa51eae41d87aa8f3f20643cf47e390421f8a251c82909451cb6414872c8e9720a43a54723904e1c8a27ac7f709e91f4e3f884f48f6b1fd427a47b38fe613d2251c7e509451e7e3f384a2887b1f4c21e43618f6a0d823cec7b306c10ade3cf82b68e5b1e7415b400f8e5a003a395c72b001d1c8e391800e8e5f1cbc00751c18b7201748dbc46b07fd1c9e02b8726a35f01748e048078836201a8bfc1c522fd074e2c781d2a2ab01748aa51198dae4462892c5452249447636c911c8263063409846718db619c2125c1c904951c0e36c87028e0f1b6438347098db21c22109c1c7042508460e382108343062c0d041ed838a07b20f5c1c503d507a60e281e8841f071c10745f38dba17ca378c6d70de11bbe36b86ee8ddb1b5c37642c583960b120f3c1c503cd1bd636b86f4a12b0e5c84a51a58b924692885c06d2215449e1e69126a1b301c486c50ad8a5e42b28aec45907e545061ba836f066144de34c898484ef26ec34c89cc84e309c41b38276a1e710ac205502389ea0d8481187f4a1a71724205440980ca12dc20450a180ca409e2e2840a88bf167422f5025879642823b6c76d06c2408e40087b48f231ee43c850218e021ad280fc4f923d940662208462a01f0c6c1c046298b8618a2802c1bf050645027f4d1370ba53d46807818102b920768d785d290230f8c8f547878b960c84879412b8256144a0fcc1bf03f11d161d283808dd306fc393828d236d18a638086b0842f01b40e3832d042d05ce2cd86e882bb3d440ae8173096e1e1c80c900f0c521d147f484cd23dd1d160ae84b70f0e40648699005240a10948e9815d0b5a06fc3a287f90f1e46340fb91a305fe0a0c81290210d92408c8bc90268c53403c7a8817302ba1744118815d084a01fc0ae91ef096e1e1c80c807102ba10943a387b9203e436413c881d102217340ae86c92046409c332916d0d66408437b85a90c52157c2e9501fa3fa05727e6c04d0ebe45748ef478782ba10941f185ab00a2473c20041739ea205cc8078fcd0f0d3ece0e392028f0f48140ae842521a640147d9901f0f0d3ece0ae85ad1f66481c20750d382ba071c86991fd864247be36190249f9b05cc0ae85d121b608c20b9c15d1ea210942e89019086e16ac028900f23fa401411881bf17da12f425d8fe9204a0c8c0b98fcd005601f43a387450f721fe4408878f03ee0a0c81085c323dd47f6028815d0b5610940b98fcd005601f48e78747236a1ee4812881123f905ce028815d0b560f8c2128173239e47ac7f4500f82ba1b3c80752078b9a17148029021235b06fc8d64fb382ba01c4035900524023eca902c04f240a071c8025205809e01348028fe924070c7c86952018b5a1f1a8ffc06b081d471e33285a1238d47f62e5832123df43cc2e9858b2045436e03890daa2fb1d1c8be85d2a3ab45f43a351cf82ba10748e7501f904e1cf403f4179a29601da0aed01f02ba10442cb817900220fd2264c4c923a946f63a282ab0ff21e6a8d2c06f099a10328c5c0592315444e00580f08ec7019420541fb8822102a0bcc17902ba1044866901e82ff14e48894179a032057480f91a5083646f47a890050456472c0df805d0b7216ec2de817902fe40848128fe91f9a12ec08f830f02be1d8c40c878d050607ea3a8c8270ea147a63ca82aaa3b304148e2c279055546fe00f8104a3130c3c26191892381469680c815d201e46f4802841b1ea247bc2dc805d097a462c8d2415b8016056a8dec15d203e106c8f48f508f6320ec3d88360a2bb1d8c40c874282bb407c8ae815d00d63ecc0328f5100e24014024807f0e8a1fe43c787c70b6646fa35bc1bf050201fc8a581f282bb457480f86b70302407c0ae915c8f8f06fc8de415d8d6e05dc0ae90050d6e01247f48f51203216e41f184bd08021f1c413873d23a51d7e015807c82bb1adc024806d00d240647f48f511f6612f48e2802b023e057403c46b7a0321adc0318061009240142dc900f1fd20f8c8ec47278b6211cc1ff415d8e7a209c3af87470f721f4439f88290e4e0f8c200815d07fa15ac073800ea3f703b48ad46b7a01e406435b8f50a32f0c0c8e0515da2ba3d4480f919723f316fc217840aa3ef071c86951e580ba47928f6c4f7099d465e80f915d1ea206048f647538b7a43ca399c5b900ba06fc1f180a10502465c399872f0e4e1ee43fc88290fa21e3c3a9840103f6056407751f581e21d543e551eda3da47ba8f9c5090a06133a8f6d00f20320f8c02d91e923d9476618184bd23b210028f8c375053547b680281bf0b720c0c8f681f8a3df05d47f447958f2a1e1a8f6c7910f721f448f5c4bd080147a62e08223239710d48e551e7904e1d7a2b2c5650aba0c0c0fc445f8082117a8f2d1b5236202060df8080a3c7178c2fd51e1833e036a8efc11f02bd47762be8024a3b70f8c187919f23b347048d8d1b10f9d475e2c980410852117e23083f288ab117c22a8512a3ab131428951d382fa01f40158fcca3a309e407f51cfa27201fa403c051236915be41488070add)) (q (ReplayFast.packedGroup 6 0x473483352538b7e10a48cc428d851a4642927d14b03ed491e21682fca48310a41f9523b8b9a084a91cc5b100a200a489ec4692279474608e8f610822105c8e8510985ca442291bc4150ba5207640e83fea45f00c412b86e0a257016418181f88f97168c0f5478d85720f2c199411da2560472204c4f709a504763e5840900ca1e348158039023a07ac8fcc57108150476204806523f21f2c3c6902b007248bc08e840b0b9a171482190790cb20a0c08a8bbd246615c40f45233874242c28fcd1f9081148be3c6902b007210442d283f4a2ef058c09847cb8f1a4952204c78d20560474833923320e2106491787cb0436410c8bb911f081148be089811c8f971f2c3c6902b007248bc0f583a1246d48be919878d2056168c91752378f9642c41399067246641c420c912b0f1a40ac01c811d2472410c91b9176a4730dbc1ba8063041e0d24199816122c148de1408bbca46744ac833878d20560474919841320da125487b5233823a45dc08e84090f1a40ac11485992256419c08e811308d63ea405091f520f216ec2f047cba256419c3c6902b0072047408681191f8e41b402b841308d61f2c838822923a716640f447cb8b560ffc3e587e323a643da917c73320e145de0868fc6a25710d491b9070918f43d440585d28f1b04740869239023a044c7e38053037a073408e8fa904e200c412b80a102f63f8408f80950302416416988c72255056e029875123ce056c0774409823241b210fc05d0b7246b208ec1751ffe10247d48035023a3f1c029821f20ce019491b9071085e480441d809d208612dc115828120b20c0c0f9878d230e477c920510984ca079a10fcfff023a3f1c2048fa9006a0fe426a91772212410c0319201013a41c410f9234a21312f40298035050216e48849071245e1f443c887f1246548be3c191d1a0da165c8ae51098b7210648848400a2ef45dc219906ca2ef3ffc25e8fc70e5f11ac525411d88123ea401a8fff00be047404e84110e5e410c02c842b20ce12f42dc84010fa21e448bb827903ed1cbe02f811d218e10247d48035013a1cbc21a90708e5f017c2e892450cb104762048fa91ffe04743979043043e088c928472f8822493c02c80a700be12f42dc84010fa21e44917411d88123ea4919805f006a029c7ff86cf20e241f4111904300b20c0c397878d0f1e461c3e7864720f216cc08e865320da1e0c20590668f0712f42098400823b15f42df802520ce047425e815e8e5f47440f944099ffe1cbc7e39247215600ec0c0817b20b23f8408f802f24a6102481582d3039e1e0c3ad814109620fd42d0907a881305ec7f0818120b2086c114904320e216b491d918b0812419a929c25724a549568158225045249469289058a4a740ac11492518d9e41c2923d247249f10ac83352479ffe026c1fc84bd09aa271a399c6c920f51cbe3978fff02f63f8408f802f02f63f84919808b0136024c20880a100a63cbc795924720561b3c838842f249a419c3999042a49b17042cc924b842a084c0f5902503d11cbe3979240a4930dbc139472f830200bc7ff811f0142014c82c9247205600e4397809d00ca018c833923b20851cbe82c8fff043608a4821833520e20c0c2d6872ea48f00bc05881cd037a095c169827110b244ae89581cea48b00ec219809ca48716940f451f980ca47e2920c17b1fc148fe3ad8782a47b0cec19a830317ad48ee2dc818102ea05ec82c8fff240a3f8291cc1751ffd48de0c092358d9e4162919c18120b10b3e39f873d21ea040c0ea86e103ee07e41c682cf04760ee43ce87ad062948c6027875ea2d716e402e828308d245aa917d1d103ed48b63098658a40f16ac20a83ff0f9644a43f18809240d48ae14b85c721c1431e14b90c69023016c40852298ede066a913c3c507c147d602b8727050a47d2912c2b905e5488e2e58212a4430a441c0521f848e161207ac6430ab503ce07a800701e5483e90783fea43b0a14315521b850a27ba90cc52d0dd9485e2ce83f6a42b171420752138fa61d9288fc055223d18a63328628a42317a48d3520fa27e1222903c4890ba6111c903520d86c60ce2395c72b01e1482e01d859707e5446e140911aa41316f42f052078b0e0fca51ac4bd1469481625e918aa4071f348c391de815302a406d52018446018c04e475594020d0c511472b8eaa1caa8fec0a10e5147be032883aa39716f48e551ed8b2e0fd2400c11f100147ae22080aea3b73a047418512a16b0f2c85a486786ea0ce2397c1bf10ce07e4397878ea3a7111c24451cf8b560ffa8cfc0552401465e2d681f6a32746c48d751898b720a048b5d10922a944b62ce83f2a2470f2c198511fa38216e41409108a23703c48c981f6a2131f443c881f6a18f171c10950818eb6003a802c5cd081920ee2df840c905f16dc89648298a3a446a413c5cb22d520860279190903f16b480248198b12174a374c5b10dd1200602e91888fff1b7484047f9809648023fbc04f0f8d159602c85648feb01748ed47f387c6467a3f8c05d232d1fa60de91088fcf1b4c89146f38de6447a0ccc1870331069e0c481a68dcf1b4c37341d1837a07420e7c1bd039d07560de81d48337061c0cd419d830e06720cbc187032d06a60c481a8834b06240d241f3837e07ca200c3e3080107de0df81f683eb06fc0fa46f98daa1be237fc6d50dfd) (q (ReplayFast.packedGroup 6 0x56c821804b24fa419c2dc841b24fe10c4836913b236d49fe93c8597008a0fd293ec59724f2011421483f4a4f70b4c0e752799fc2079c93c9070a47f169491f527982b6410c08e8f6100563f1c0258179233d49de324906c83cf079c005527580860f4a939c38124e319a416251b7823a3d840258411085246dc833524b8b4a011c925526f8426409410a513d80da0c7c10a46eb8086168c17881ea863b01041f8415b823a3d847e3804b02b60c74375906724b244f2936c6cb20f51bae375926d1f520104364907b244316841fb507d8996103a375d26d1f52002c2e3807103f6174408e8f611e5e3cac22c865f20fa0fa492a873f21ea1b3c364905920f60864815802d0b1a0754163868b0d1a1c34375857f0cd218fc14a9220a4db002c2e3807103f604747b0802900f61cfc87a913d24d7163491752698b4a011c1fb513da056086491a507d80e2002c2e3840a863b092c005415b9f8e002c0ad824ba0e2079e323907c834704747b08417085a01ec39e9129097a0ff20adc6cf023a3d8400585c700963cbc795905902b608448fb8215052a0a44833801b002201b492c8fff205644f41c082df058a15d40f5415ba0b204747b0800b0b8e012c7978f2b05fe0c7c18e831b1ffe092c13c829104120e040ad81a3008e40aa0d1c027023a3d842c6925920ce103c20584b7082201ec39f873d21ea479c9178fa9007a477c7f0415b8706416408e8f6100963ca4796913d20ce103c20584b70822079c815802d0b1a01ec39f873d0e8243d48f387990dc20ab4127815b02be068c091879d22131ef41ea41e7823a3d8488482e51f52079c92f824d2379499e3cc82aaa27b04747b0804b24b240ac884913d1f5149662d5841d24b1092e18f8fff06360c7400585c7023a3d840258213003200440389067083a16ac125902b24b300b4926c58d2339092e7978f2b049644f47d49109249944f62d5811d1ec2107492f90798e7a44a4408424b83ce07a4172857304960e022afc57f0ae61a32005d079001641c42af8fa9227a496481592638b1a16a4463922ea4bf00a4025807aa4b3496439e810320f204747b0925f2086498602780f2a4bf49648cd880f227a41e400590710b52174c2c3858b0d9e011c83d905905d208640f54fb384323eca92cd13d24ab047403f8f60a47f011c1fa521d80fa1cfc87a922ea27b04747b0800b084a41c22afc00b20e204747b084250abd205e91f81d48abf495408e8f6124b23f1c025807d24b23f1c89e906720f2002c83885a90e7a466c40b880f0ba6157c2c3921d22f611b48365259a27a419c035875b8212458a3a1c75b0e85495689e9067001604747b0802d205616948bd8658a49b09841c0517b884e45ea907c80f23c3466c03f513da0f2002c83885a9023a3d841fc8051227a483c8ad802723c241b421b9206a41f11cc2348fc7021641b289ec041227946768ce85d2a27b04747b0805120f244f47e387270fa21d1c03e800b0cb2478608e8f61005a40ac2d2845907ed44f6053811d1ec2014483c800b20e216a489e802b1fc24784223845920da11a4907513d814e04747b0805120f2002c83885a9227a41b422c91e11fc21d7c39e9261208601a407e513d823a3d840289079001641c42d4913c903b16a4234881c8c5b165c218917a801704747b0862d20ce106c83c862d20ce16c408e8f6100a2165c0059043050645ac0fb906d0f1e10c48cd917b00f600a47d4400ba0f218b483385b1023a3d84028800b1e5e3cac034925520564934016925f20d949560238566a49b165c218917b1f5204747b0902b005a01ec39f90f504e2095c91781cf17561644110907b20b20b4c7f091ad808a20128bdc04122b91e4e08e84211ec118b6005806b21f5159e10e924c81e716cc8d640a3833e04248bd400ba0f204747b08fc700960a140059059085a159c08191290ea2028c82185c1044218b4078809f01423ea4079906700e247dc109831d054208fc3c9819f007a038406c8447022e41b492a807b091247463f187408f273f1c0059059023a3d8483c85670206028c821822122521d4402582850c5a03c40508fa901e6419c8fb82ff0b8201c48858fff23ce3f8408f862f82be12dc207462d88da11cc836906700e243c22b3c00b20b210b408e8f610096158639e8076885b04747b08027005a00ac8158fe107a7089c2cc82c985ce07aa005c11d1ec241e492c8fa90016009c016902b0b320b2439e807f082210848ae906c859304747b081032252028c079904320ce097e03890fa801749647d4811d1ec241e402592690e7a44a4079800b20cd03ce8e88726814716cc3fb400d85aa498a005d0791e5a3ca4142811d1ec2496402592690e7e1cf440b87410f3210b43a880f301e2003400580a321ea0aac1568567070e0f4c2a386fb107a210c3c9879d0ef2097c16481a503aa0c042b0872c8acf18b42b3862e885b41e42369267085a41b292cc11d1ec241e4142804b00520284934873d0ea203c4236847324ce49648365269823a01dc7b05267823a3d84025907908e6419c866807100ee410c39e85b302061fda932d19b00ed491e2df9246851b16cc014828ca4c716440ea5261820607dc13c8100a4bf11a48ad525d887e17ca92dc2b9066549662169066a47f48fc0a051d18082474292bc06701f5495608e8f61082e) (ReplayFast.packedGroup 6 0x7fc11642a3869e080c116429f85460dbc14f4fa988763ea2968c1fd06694b3e38992cd8c724b2295ec6ad257932b61a1834119594b2e0fe9141a2820a72964c3cf0e111c76296871c8423172c10852c78a361f12962c4a702614b0e1cf90d4a58313e426952bf80d2083a95ec16906654aee1e185470df94ae62cf81e8a4db04cc936471d8e3a4352412c6d50d320acc41286faa56f03b40d450e781ca439a95ac06d041d4ace2d1859f0de93ffe29c8ffea5630eac86a47e78a4a1f9a957c35f049e0b6a418c68110614ab621d844ea55708247de52a98d4a1aac953c60d0c021612952c3b7250314fc94052a3876e1bea950c83720b14a7e1c886810dc54a760eb82bb05e53ece2a083c30d2e3ecc82c528587524a1294cc0c925314a6e0eb82f2a53302fc01252978a06118a94ac59d07e91fae3da88348e770b7439d87eaa5271a440a88334a523151c807528f8a12118a225c43b08954a360f7831290630e4441886e283530eec2a081590d3606a418a928b8f5e1dd2942c52d25094a2631c83cf053a01a41505287a11a1bf2838c1cd20e14a1638c9250a50720b437152818d2e1bea93fc26d0b3e07aa93ec3970a5217d4372527982920bda93bc1d705e949b633982f6a4ab01a401252518c22435291ac61323df033c1394479908211e28dfc3c30df646de84781a6880f17242035139a1aa17d422750e9816217d413950e58c4e1bf2863c54502b20fec87281a8906320c416e507b907a20b43e247dd8dfa1f7423c507986ea09ba838c0b104e141b629086790dc5419e2a1900ea0b319e484a5043a16e1b8a815c6a10df5403e1de8fff8d321bea0cec13d03393f867b0819c9f6742dc37d4fa9889e3d863ea876a9e5f17243b14f2d888a144a794c5f90fce02ec41987d5089d1d160a88691066510be0fe829a86130f2c80782a485cb013c20d85b900fa44e420041fb8b32079e01c81e882b710bc8f7412d809601da005c1e7001504762dc81f681ff1a3434382b90e89002e08e8f6120e203fc815800b009a013c0288fff2086419c7d99234801741c418490671e523f8407f902b001617140ad806b03f604747b0802b05ca466c407873d02061cfc09686cf20b2086482181bf0b5a465c2e982790ac605dc7ff811f0e52027c0824f29a0e205f491a430981fe40ac08e8f6107f20c2401380291f5216941fa926908b210da184c11d1ec241c420e85ab05ca1cf4894881106111d66034922a861341c42d5811d1ec21074172873d2252100425b810302b63ffc1849043235e465c17f873384f2119e03391bf02dd0c2607f902b025a086492842e5823a01f47b0424b805a451493540ff823a3d8407f906700a2496483840ff839a04b40ad800b023a01ac1258fa9014e08c414b80fe849741c400585c502b601ac0fd811d1ec200b40e6812d24d608dc11887852456466c18f807b009a3ffa0d1d1e10f0904b60d1811d1ec2002c0ad90c72086013c096902b005a01ec39f90f504960a641848fa924d60b92184c30902b6092c0358465814e03fe08480fe87a716342e94309834604747b0800b02b6431c821804f025a40ac016807b0e7a040c125829904f2465c172c42920e1092e833800b0496056c096902b0016431c821811d1ec2013c92c41a382b6002c08e8f6108220a64833841d034641c214cc06b204d068e005811d1ec2105c93b412d801604747b081a3025a10448139067083a105c93b9070825b068c09690670016409c02385a5085207ac83886c920f60ba491a412d8346056c23290710b320c24096829905ca011c0f490ff22c2029c139429988ca41c42cc8466825b0c2408e8f6107a63f84015846520e2166400585bb02b6431c82185b9034607140278f2f1e5600540f582df05d20b94096830d1ffd04b600f812d0ce216142f8838105320412184c11d1ec20f4c7f0802b0016056c86390430b72068c4108279237e002c0ad90c7208616e408e8f61009e0f4c7f0802b00fa1cf48948401096e040c8d782ff0612068c0b743d388ca41c402186eb07a641ec366905888cb11947f086eb0e651196232800b02b6431c82185b9023a3d84027802b00fa466c40784b305d241ec2c585d289671694233c04703d51196005815b218e410c2dc81a3023a3d840279059061211947f0802b00fa208439e8279020644a48d7840105fe12dc874810502b51196375926c834704747b0815b00d6419c0d19071083a002c86390430b72019c7ff842da0f201fa186d07900f90c26005815b218e410c2dc8fff023a3d8402791b920b1068e005815b218e410c03590670b72019c7ff811d1ec2013c2dd8599034641642f084112371068e008859903d209340ad80671ffe07ac163800b0b76431c821806b20ce16e408e8f61009e3ca4796842d24ea0ba47f0907b023e1784324841120da01f40d1873f0e7a1d0423384650eb2040c3cc8141027e46bc0fb82af096612bc1c48309061a09ec81150c780d2431a7e3c73d0f27040c3fc415ba36e3ea47e390710c5a41b43c9815a9f8f04747b0842502b749540ad9043023a3d847e3873d0206079c3fc9070a36f49e402291b720e249f44028732a4fb056c821811d1ec246dc83885ad1f8e104492f873d0206012c0fc927f24fa416293fc15b208649e418181711ffd49f60be9278a36f3f1c08e8f610052)))) (q (q (ReplayFast.packedGroup 6 0x44a43cc86e124d649ec2ae85911e123b2c79287531dc2494c1108eab0556013c3e38279261638b23a9c0510836201c5d584011e560d3c25b875287db00ec6e480471d12009c1f693090e7e1cf487a91290dc2073c9358591058e3c2479284291dc2201c34686651e5503ee1b4818b06ee2a846248bad027a30841aa82f2800f078401d81e101f6001c60b93152632409c6de87ff0b1e074c87a880b0c9237142d584190ba54c6e05080bca63307840038c17262a10443ff858f0862109c6e28dbd0b56231c0e9531584b60da41bd82730a2213fc2318dc108924c064ec8c49036a139c62652658c8e37620d1c6491b89001e07d81e1004e001c9328df30b8a4c046fd85892622068c3c2840b23364c26208807ea60303ec00386471c1d499600380fb03c2009c97f8dfb24ca105c9805265804e014403d873f21ea4c446f3858f034716043708de6800f03ec0f08027000e068c984805124ca4bfc714930b04f20a5c75385b903ee1e2487a81d3008e3a1297fc0510b12107497f526580a2009c98a80471d0a074c9328784a62b162420e85ab22fa497a984c0272612096c98a873f0f2e0aac13c930b025a388298ac511031a141c27f850d031e43d40e990ff23b54c262e28427081523b68a5925e8347001c12d81e1004e068c2248ef5008e3d4493587810f0a1e648cd82ab04f24c2c0968e24834723b428884ff08c6001c12d807501f60784013836906f609cc0c789d90236068c77a8ed90532104408282971d46013c2d691908347096c0d18c2b8822108c14c8edc8347011c0c78c3d0346041414b93091759068e7408edd034649aa476c51109fe118c003825b00ea07841b4837b04e60fe44768c2b082e48be21b8c3c985701440c6818f1dea496487f8f5091db01442248ef5008e49647a8400781f6078401388ed0b1e48bc3c2919b262a4bec2c7922f0f0a466c3c0874d04b6009c98c841100ee001c02580bd089230aa98cc58f245e1e148cd87810e9a096c90e925f000e02f42248e251db210a414c53158c9203ea97dc05100ed498605e800700ed401620d84211db130ae71282991db123b607d93110c8e3a622d7c18f052e041207dc0fb04f207842d788ed182f00ec6d148ed84b60aac3cb90f503a61ffe023803b1b6116be1bd837101f60a74150827903c2009c98885810b5e163c3708661a4ce1e02312c2ab24ca1e6a2d7c0270a22141c27f850d0b021894155879b233601fc03b841100a2198207dc1e12622160498a931901f636c42d7930f1cf516be988931901f636c40f093150b02009c0c7862521c21ffc3a08799262e16ba3ffc07f004e144428384ff0a1a104403b8051009a476c72e81692009198617e91da8c4b169c2e685c11d023a140288589083a46722d7c1051c2d03ee2c785af2632078498893150bc616040c781d30f02204c3cc85fb262e11243128dc101f6369a312c5af03c24c4498a85e30b02163c0e98781102617ec2248799262e1e1415582af050618948cd818f0cc204147124661831e04141e881e1004e062c33081b90ab238e2330c49b00ee01448718e208c4b063c70d8ea301f7044407d45afa6320da41bd827303c24c4498a858109fe141c288850d0ffe009c6f38da30b1e1b843be810325f616bc9308dea8b5f178c6f3858f004e1b8487a880b0efa4c6c6fd85c1044243846f78de7037a005c1b48377008a165c6f082f30b0a0b4c33088ed182e1c942d786251c161a94615531b8b5210942e952fb86d20dec139818f25f62e9a98cc03b03c14c5e14282aaa62b3a3c701802703a61e148cd803b1b9a144428384ff0a1a063c0969313820a38c2988c18d031e43fa987c2830b66013c3cac2ab0f2a07da0f0c18d031e43fc0f052fb850a04146ef4581a61e4bec6ff41e183c20da41bd8273031a0dc40c78025038e0a74985930d25fa4c3c2c08dfea61f095c12d8e88a61b4c3414282811d5d4c36288850709fe143470d82831c614c2e0c781048b0337ac6ef8de70502096497e41e18b0206340c781e104b2096c983d0ff1bcd46460c7810504f24642982c3b507a923d60c6818f11e60092455c10d219507861b4837b04e64c140c6818f004a22ac0f088c491570da41bd8273031e06340128577260a144427f83f308c6063c0c68025118a22ac47a90ff06e21924118930725da4bf432580ed1c714c1e08790caa6070444865458186d20dec13993050a22063427f818f1bfe3aac01281c50aee15f47448257118a4c2c770858107e6118c983878921ea49ac981458186d20dec13981e18b0215f42c1818d031e215c04c81e0a617102c984c42b085208c2983c18f0b7201743e381f7237638b2982c18d031e071c01253038c923c22980c6491bed4bfe2d5919ca5fb06340c788e900494bee12c8de6a5f31734038924aa5ef02ec0cd52f583fa4bce1a7823483c3177c11881c5004a07842c252ad8bfe182c2c24f618902146405d819b1ec24ab2978c51b214e1b923dfc7af0f7d4bbe36e85ef0a254bb60e481c705354bae29c86d5030e14743d952d585e24b52974c24505414ab628c92aca5cf18242fe8584a5cb1a0c3428584a5c715ec2b8868c9fff0ef47ff52e1a35a068296fc5a1235a0fd496ec0d303414b6e284850309a54b660fe829e8bd717ac22252d787561bc2958c53325614b562d181eca5a7) (ReplayFast.packedGroup 6 0x372412d8b2f01da31422d7c08f034636d40368dad0a0e14341fc84d101ca0dec1b885af0542198425e8da306f60da41398dc904b6277c324849b1b8a1064621474b84ae4ae46d8466186f603941b88645054116be047806d1b5a12f4283850d07f213442d78dcd08e632622d7c08f00da36b425e85070a1a0fe426889f30c92371420c849b1919068e04785b91b46028402487c722361e3c23584730f9e37046e681a3080246d425b8dd50c9237143648dd10c5237620d1c41903450b9625e82e481f700ac0be8de0811f001c07d808f07db167401d84330ea5023e07d808f038e1d2a0e7c66124d5023e04790cb011e043407d40998a22141c27f850d1be6095c8ed408f811e0da41bd931104da03ec00381cf11ba4c3432089070062095c722926b0f021d342ce803b0e96215c2d7809907e6111c98d8e2100760fb48794e459c520a0475349079cf60a0470b48dd839e0dc41bd829b011e0da4988826d01f623742be88e904ae43cc74048dd81f61d2e0c6818f007600920e7c37106f60a6c04780fb1be637ac6ef8281031a063c01d83ed004a102c464809910b5023e0e780fb06f606341b8818f0e960a6c46e8deb1bbe11ac1408bc1120e27bc047802491bb0dec3a58369262209b40e780fb082606340c7803b004a237404d88ef1c8a251246ec8c511ba391612b8c2b88d6385a455ca2f131202ec4eb479b92fa270405d89b48e9722ac07d41cf81f606340c781cf0c5f071401c8024839f073c7518df701f60dec1b4837104da3d4412b810d053638941408ba7011e4bf22d7c18d031e231401241cfa1963a8c6fb80fb06f606341b48371031e0a6c712828110b6009401c826d1ea2095c4e740fba1c616bc3178c2b01f6001c3268f0481f703ec0e78e511c8a11fc87185af0c5e30ac0038511031a141c27f850d031e43fc32088f51d2e476c77282570e9647843cd4e978a22141c27f850d031e0144234846b1d1e38c412b810500f609e48de48f591ea37ca728c18d031e43fc9904e45839e18bc7228df3082e438c00385af1856456c2d893029c8b438c2d7862f1856001c1bd818d06d2063c87f826d0c9a063c0c690ff1c8a095c74c4e458a0e13fc2ad8e3f989e139c62940fb81f6073a624c3550459073e31785af21c64cac61540fb800e16bc871862f185614440c6850709fe14340c780fb082e37cc87f91db04ae073c3a58aa18c823b923a5c18f262e0aac8dd8e20839f00a43cb879b0e96466c93040fba1c616bc3178c2b01f6073c6f948f588d2380a0e7c18d031e4c1c0288007005a01ec3a087e3238a4c0a07dd0e31d8e49ec1b4837b039a09b474b862f0316073c55089d911ea046c0228c4901f638fc72241cf86d20dec0e6826d21c616bc3178c2b031a063c0e780250bbe23ba0e7c36906f60734136802921c618bc0c5804507d6275c54f8c41023638fc722813d00fe1dfc0e74e3f8052063c0289239243a01ec2ae873f21ea073c0829191027a38fc72881fd24553a5e0c6818f118a2eb474b8baaa4f7438c2d7862f1856001c288850709fe143498891db247243ea8ecc51106f6141c1b884ff0a1a063c14e9312a38b11a42444ec784ae438c00385af0c5e30ac7639239262243ee3208e8e9d8f095c0c6818f21fe3a02724c02900f130ae6fd8dc51dea3b740288417005206340c790ff1d0a095c03d921d0e8215743cc915b08d64764714462fa1c616bc61590fb1b8a3bd42108dfb031e063487f8e8504ae071c01280451c92009c3178e6b00fe1cfc87a927b02ee3b1a317c5cd0c5e305c17f874121c21e648e2462f809a047c03c873d23ce18ba78dc6431e354cae9918006a65305a40c153238c9a3762981c6411c0543b603d914b01e505e6027817901e530ae87d83f921c616bc1bd818d06d2063c6fd8dc51dea3a9c014804f21da3c3487f826d1d0a08c412b89b5023630ac90e855d232143b6027818d031e0a0c079878b0f320aac12b90ff1d09438e98185af265237ec9918f0d06f606341b48371031e109c87682a11c520a1487f826d1d0a095c8718ba6a60716bc994932306f60dc476e93030b5e4ca46e293231e1a37ec0c7841b1d76041471453298c9e001a993cdeb1d5e3a7c75d8e1aa6074c0c15053259d1e3a042d8915aa64719140035321805a00a46f352d580864b5289dc0511da344ec40345af9da216bc212841f1b813b462d784251da2001a98fc0bb139d43b61bd8371031e041487682fca1c7438c118531d8532046a92cc57f0c393ce66f38df31e6b014492c4ed18ca2376240fc05d103d3aee0508eb788e647d274bc3eb004916be003818d031e16bc6d190ff1b62498c749cdcd0c8637622d7c007031a063c36786c90d8643fc2d78ebb1c0e3b44749824b24c6013c0258f351d6638cc190922a8b5f382c74b824b24c6013c0258f391d6e16bc71a4ebb831e063487f81731c1e3a641259263009e3aea98cd3190b8e170c75b53199e72172c757531580a21002929c2f1029d3aee2cd866502e63cf475d92478bd245328eec59d0ea53eee0f1826c8fff06340c78fba8ea7115c1f943ed831a063c8ee41e18af21872003c1e106d20dec13980071bfe009c023803b008a16047448dc91c9a0fb43a987fe982f013403b47ff80fe04b420d8421084a38b47708ef9248e3c223a9cdff0e7e1cf43a090f50206)) (q (ReplayFast.packedGroup 6 0x55c7558067223e38b2043c37b06e20394235828100e60a6c0438c888cc301bc737806b1c5a01946e480490c5e055c755837b06e2198414d8281160e2ef42028bc302b21ada330ce2d1cde18bc0ab8eab010237fc01f86611e1216b48dc8ecb05021fe43c5878f0f32466c155807b049a00ac8bf82e71c9919867378e2d1d560dec1b883770852089c14d8ecb065e0a041818c6c8c5f18bc2108dc88c5f4c4403284131dc1055e0ab8dc900c618ba0abc157031a063c20b8ee100e243fa0abc0811bfe4c44024806900c601c47168dc91dc211ac0ab86611386033c9344661807e490a0abc21d1e1216ac8af4081816202047168c1b19261ccc5588dc9010238b423e80b11b563c240038029009e01ec39e912902061cfc0f781bf0a2213fc0588463031601ac0338ee11cde19841f185b9235e1004113815902ae2c4453380b50e5136ae5588733010238b423e851109fe02c4231818d031e174487f90f700d610da399cab11b923a243998f09084636ac755804f049536ae0408e2d016201a40034733810238b4058873319273aac034808e8e671ccc60dcab11b9202c488d473395623724027859700520204716847d0a2213fc058846300f61cf408191290e66438c1f9473388523b842dc91af0f0610040fb82ff1cde12dc3994ab1810238b4058805f000d18be0c6818f0c5d020605880811b922ac42358ee100ca001a558cdab1d56039423e851109fe02c4231837b06d2062c1b8827305360a045588c930176306a6d5c0811b9202c403180068103039423e851109fe02c4231837b06d2062c03a8081011e09cc08d80711b563b82040c0b10102446e23e851109fe118c20b84231dc23c242cb924121c7004400340818142012c75580811cde00a492f816f8e7a0a0486540819d56012c210925f0e7a44a48e08ee102de040c0fc82ff010105be2d685b71e123cac21491a481031cf4894804b031a4704770806f02de1334005808102ee3b2a03cc41100f1432e0df8751020607dc0f980ef0ad2054c3914dab88d636aa840c547034d2c3e035930a91eb490c744485580d204123a6cb0f10aa0dec1b8808f00d20a743a68b0f011e017c0d1806b200a2c3c1bd837110aa023c034829d00d6141c080805f0346019c024850d036a01fc268873d02063ce447a8c0109c22ffa79ccefd01e63a8a47ac8f500523c1491c81791d3d3c167728ec79ce20b947574e998a520e5c3724e9782b21a8473a4e59a24a394684983d4961f2c3c0478011031639440dc8497092644b2728cb0f011e004424a849b225937665ef8dd188da11ac7724db980e248ea6d8c5290dc936ae4c689db017628f25efc5110a0e13fc2868e251c6211a47104b0f90aa023c0c0811b1b45215642a86430c8a062c28384ff0ab606e404780830235215604786430c82191428384ff00be01ac0d1855b086e40145ef89bf0c8219142fa833b011e062c04181a3023601ac07c8437200a2a345878bbd17de0e241da92f117e218441538baa90a336ac321808f00920da40c5837103720f441f0835302fa06044dc81a31c1e062c4be885510a200a403b873f0e821e646d889c10c2626d40598729026a39626d8c0bb055d36ae321850709fe156a6d1c9990a220dec283837109fe143415089c3136e03b47128e31261a11a40388e2091bb0d4c1f0462586d20dec139808f00e201ac024864511ba4c34014862499333ce46fd4c8d85022e9a483c4172471237604780491bd61e5470146619d5639bc7708ecb1df216e420b91b88347023c0248da30346369c034866111ba372412d92651b6a1e546e648dda64619823cac28323d203ca330c08f0346369c0358dbd00d236d42dc80671b5a368c024801d1b8a19841418dcd0f2a370420a87f51baa170c46e85e9234e37442c592371012040c89491af08020bfc25b90211bb1237604781a31b4e01ac6de8dc50f2a370420a8da30a220dec1b484ff04e63724231825b089248ba3cac08f0346369c6d1866104f21d32330cda700d2371433082351b4e19840348db5009201ac6de85b903ee1e2c3cc88dd1b921e2487a926b1b62167c00887950e9709343a547959b4e01a46da804900d636f42dc87948cc301a46da804900d636f42dc81f70f161e6446e8dc9002219823a6c1110201068e6d1808f0022068c6de80711b6a0a043a689071b8a467c3c5879911ba3724330c6610555241e04781a31b7a01c4037837101ca0dec14d8db505021d3464c81bf1b5a368c050804900220da448386610b262e9c1368c8d03d532666d68db506e20ddc6dc832f06062ee2646c2c724ea0ba46d58dd10962047c017890b188742040a049078e9a023c0d18dbd00e236d4140837101ca0dec14d8da306d209cc6e4825b174d1d3604781a31b7a01c46da828106e203941bd829b1b460da43a6890704e6372412d89cf0236194c6ec49078e9a023c0d18dbd00e236d4140837101ca0dec14d86410c9e37346e0811b08da27ba46ec25b05551d4e22b82728e9b023c0d18dbd00e236d46e2919f0f161e6411a823105020044155824d0b4a1d2e1aa81ec8e5f2c140768bae8cc309343a545af88d627ba0d1c3f901ca023c283850d034636d40368dad09a212f42d78dc102361cba2d7c08f034636d40368dad097a141c28683f909a2368c1bd83690b5e0a146e6864504e6) (q (ReplayFast.packedGroup 6 0x57603a80070c8a3cd4615815c840f023c03a8231040e01b40249321000e03d4143807b0e7a44a400e8e851bf638a4735921d1d761fcc2c88f0d1e2e0a2e9088f10850f106c2128edc8497453c07a824b08360264710872f174d092e07a9321050e144428380750516453c0478049031613fc286807b0e7a44a415a82eb04960b3c8ed42eb936e2a145d38bbd093212441c98bc51ec22efa125d14f011e012464c824b04ae1cbc71442cf9c2e1c9c74742b5a6422ebc992825719310a1e03a82868517023c15a800681eb023c03a800700e201ac07a823105160ad608d88511b450a2e0478011000e109c8ee40f5800e03d40bcc427055903d603a808f00e20a2c11a837100d60dec14d806f0092046c07a81791c52108c712417982f2108c7348df71d4600a43e341799bf639ac7538e45005202842b040f580d601bc038804901ea37ec7358e291d4e391431440f5809201c4037806b02de03d498689ef056a386c7178ddf005205e215ac2b508da1cf43c98eae82df38947348df71d460ad401480a102dd03d600e80070bd2167c2e2858500d601bc038804901ea386c7098ddf0b5a00a403d873d2336040c40791a30ba638d42c586651c6503d602482b50e821e64003859f00221d2c003818b0a0e13fc15783d101ea06e215ac07b24be03ea145c08f0022001c2cf81e9049a0dc4035837b00e20a6c03a828b261a26dc312811a855b115c87b428b811e01ac143c0070c8a046c42841959d460a047124185807e06120c9d11302bd06162cf826903d100c60c5818f011e00c48b241578226020c0474115802200d4047408788b64592018c61301b10036208917c800f003477c80071bfe045c0434007801a3be400384331b92045472680311d12063c0c690ff0052109c770805107c610c478485ab082236840c2818b00fa1cfc39e810322524c5440883ff0a7a12e4737806700da38b475580a108de06fc8d781f70e520ad4145828701da18bc4bd81950326408a08ac0311d12011c0068ef9000e10c4784818d03161b249298f248063003477c80070866372401480311c9a01140068ef9000e10cc6e4802908623c2408a86c91e4904560188e4d001a3be400384311e1206340c5814f05d61b3c7654031801a3be400384331b9210c4784858d084e3b8402885ab082236840c2875f0e7a1b2436786c322523c947658f2b262a204425b82cf0f0e3aaa003c00702ae00c4716806b00be0ab2042c59105b2205a018c157000e00c4737806100de0ab2018c0070022003477c83fd0062372401680291d1237fc2d2915c80630ff40038011001a3be41bd83690b02021408a8dff04e600c447a43fd8ad6001c0448dc9001a3be42da80871bfe02841fe8eab000e012435b45b58ad60ff47558007009200440068ef9010a37242da8dff0f8f028435bc2810ac116d6316915d0b4a08c22c0c00700ca0ff477081511d56141c1b883770a1a06042688ecb065e12f41818a168ac3432c2b0456b81ca0ff475580070022003477c837b06d20dc414d8281136e045c13992430b022e9a1fec157000e01c403182ad9dc2106c6e44157800e00440068ef906f60da41568dc902ae01a4038806d1c5a3b8473785b5022e09cc6ff802924be028439f873d225215ac0ff83fd16722c9c15381b316c915ae5d592430b010ff61f18049040607fc1fe87290ad647ec48043fd82a6055463680ed07f916d6003815700e23b841f1806d1cde01a471682ad1b9201240068ef9010e37fc014925f0142269443689bf0e7e080c3948153141d055e1568dc9000e003477c85b51c5a044403580871bfe00a40ab45b59d560ab46e480070092003477c85b51cde01bc77085b90c5e021c6ff802924be456c4d2873d01da040c0fb462f801a3be408b8dff11da1fda2daceab055a37240038049001a3be42da81171bfe0a04314c02924be0284865873c8b6b0ab46e480070092003477c80871bfe00a492f80a10e7a426486542ad800e003477c85070a1a019403081191dc239bc2688a3482af3aac6e48ee1009216e41728e6f00ce38b48c787f6825b0a04181812d229607ca003c007001a3be408b800d1df2021e020845922c902061bd83690316063c06d80df007e09ba006c00d010237fc043837b06d209bc0898156801b18bc7168dc90096021c744802d084201ec156873f0e7a3b2c87a9129001a3c9435b8ee108d6456c39383fd0b6a3c8425b8f2b0c523cc235bc0871d123724016862f1c5a012c210807b0e7a040c0408dff06f60ab4020837115623aac14d822d233e0a045de84291e110ab60c780811bfe01040c5837b010e0da413780e1088e3a243178e2d009600b46d0818506e201ec39f873d0e8243d408187990fc61adc770848b15623aac14d919f0f8e0a04784855d03e60ab4155842903aa0acc1c383b1049e2ab43d8851d0eca066a558c18d031e071c03880248d6f021c744802d0c5e38b4025807b0e7a44a4235918922b61c9c1fe8eab0b6a3c8425b8f2b1e620c848104661a28a1b82317c087010237fc1bd836904de04240abc18b031e010406c4087831a063c87f80870d6e39ba043c6611dc218bc0ab8eab06f60dc40a88ab11c5a11ac14d808722912ac602f8dc902ae3aac3308ee10b72012431780811bfe01fc39e810303ee09e4399c10902011ade3308ee10c5e) (ReplayFast.packedGroup 6 0x3a8c734816f1c4a04b476140ef888e023c15a8007004e01d41bd837101ea03bc558806b0536046c4f58641261903be04780490006009c077800681eb111c04780490006009c003842901df37cc014807b0e7a1d0408187e30c82012477280f309123a7c0348dd88007009c00180ef0052001c3268e0e8007001c01382b501de0b3c016800301ea3d4423091650212055423591f521f503d600382b50316063c07d40ef856a009c00382cf051a047402883f9056a009c00380ef05d60c3403d873d225203d45ef8dd90e4e3bf207ac05100f6001c0c5818f055a093407a430d80d21d6a175c21d030903be1bd8371053a1ccc17583f922b62f7c6ec80ef1d45047600380270c82014403d873d0206023c0038027061a047403683fd0b62193479e43fd80a201ec39e912922b610041fe84bd1ce10ff623984bd1c250c36028807b0e7a44a4081808f00d2019c1758401061a03cc25e8e5e861b023c03480671d8d0bae2d885b91d5d0b96003864f004d04761fc9327261a0472167c43123b90ad60088041011d0ab639f873d21ea44a41ff855d0b621b84747428d804e190400340ef809e07bc03d873d020644a40798f3923823b92013c02701de0a2e003841108bd092e08b8086804f03bc013824a850f071401f80248497001c0c6818b031e0104230845f01c2459412682691d0a00b41258ea7038e2ac40128edd009201a4036807b1c5239ac39f873d21ea44a437087270fe616447868f1726320a2a125c02d00ea013c03d873f0e7a43d408186e10aba1fdc0fb8e2904f2042c587843681e316748bd402781de0104077800708c203c4558802701de062c0c780e122ca093412587e90f0a466c03d804f0096042470d424b800e063c0c580e104d22ac473d804f00f61cf408187f90496465a013c02701dd092e0aa8279161d03c607780f10496009e013800708c2485a125c24b0082001c143846100a201ec39f90f5000e062c0c780e1049a09a43f486451ea10a1e003818b031e3b6422d808702160384710824d04d2012c740807b0efe1fa2125c47d00ea001c0aec43708bd03c607780f1038e092c0ae8ee50b52001c0c6818f00820094103804924990576003818b031e01442d5915b00f61cfc87a82870082057423087e9049a0382143c00708e611a479a804108c2062c0c7815501b6038408582691ea1092e0e38007031a063c0138003005a05741038eb724aa0552103c5110316141c27f850d031e03ec8ed415d8316063c07d8e8e82ab062c0c78e1701f7118413480e081e303c4027837b06e20a7407780fb02aa0044013807b1f8e47620aac0fb009e001c0c5818f02aa116c04380e1021609a47178e8f005a3f1c03d415581f63b94288850709fe143477e911f0e6638c207dc04f000e062c0c780f30f2a1e3c126919b00f6009c07ac46101c103c60778075000e062c0c78e9f1d5e014479a8e7b0b3e0614134803f046a07b407082e908b63acc751858b103903be047804901ea03bc034806701e20a1c0aa80fb1bd63a7c72f80290b560c3207dc08f01de01a407880f5050e055403380490b5a0574014802b1be6379407d8e031bc2207c8dc858b1bde471c703415d811e012403d873d0206465c141808f00d2019c7824155811e01246fd8ea71e1a00a487640f1800e17a404780ef00ce01a407a80490c8a190c0aa815d1dde03c407c8639083615d404780ef00d203d403a8207011e03bc03480e5002201d4003824b137e269487b8a31147608d42a28613078607b40d383470ef2283c4219290849703d403a8436840f08c421b89be82bb023c00e80070b3a16120aac0070c8a170c0aa8edd1be63a7c7328ed91dd600a4211918f2345055607d802902aa106c7538e6b0fea3c5a0aac41d00f61cf489481551cbe39a44178e7482ab169c40840fb9bf637946f58e0b083a1fd2078c0070c86023c077806700d203d40248eef01e200a46fd8de51bd610742d591b901f637ba078c08f01ea03bc0348067000e190c77780f11d4e0b9473540f18af6001c32185e9011e01242838371083a16ac03d919b101e18fc2e987070b1619947a140ef81ea023c024800701de055476e8e211be60284103925f0e7a1d440ae80f1050a092c772415d811e0124008815d0497001c3218eee840f108c1038ed882bb37cc71080071dca374476c8207051a0574993420788220ab20aec285000e167c92f87410f320aac12681e904321b3c75f415581ea023c0248155083a16ac0ae806d040e00a403d915b0e7a44a412588111c25092e047806d000e11ac239824b1cd21914738424b8b562042103c5ab083a10b46f2415d883a023c024800702ba00a46ef8deb0dd2447c70186451bed0576047841d0092001c288850709fe143403d873d0206057470d80f31c62190c71c415d883a023c024807b0e7a040c2d5841d22b611ac003919f264e19147514155800e38a46fd841b1d763c6c78640ef81ea023c024837b06e2453c990828700f61cfc39e90f52252081c1f1815d04f20a6c104806d03fe03bc7428dfb1c5239ac0de921d04ae0284394855d160a055420040ef87c6023c024932100f61cf43a891290b56100479a8e171bce397405080ef02aa05644688722840f3b7404c87e91d010576047824b00924c8407a828700f61cf489482070b56456c0ae8f35059d))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8e348861f0dfd09d61d0827505e53a7e0eb82709d2713dc9664e8f8c7a18ec6e44e898c2609c2742c7bb212244946c74e8183ba0bca73dc14b05e539d630791188da317443684e718e1a2c0a737c54321c939ae51a88449cd347dc26a4e6582ce101426a4e5f87fe397684781a48e8b0ffc3a281a49c9b072c6e64e2d876e38b2722d2bb21ce420271cc6e5217e055a71ac4f7252d38ce4168767074214a41fe81570dca0dd48744e31829236d2717c6dd04860e02716c82b106e38a61678a349b6b035c6da435f8ce61ba2144c35f05120c4a712c3bf034d38860c682bb213d385e29483971c2e066270fc1e302960be270dc14d25b9385e85f90949c270d045674e0f891e48b2705c06d0425381e34382f69c070d045ec4aad8bbe2ab26ffd093034d37ee1d983b5168137de1d0837505c209b26f9c0b102ad37be1a08b609bd70dd41b3837b1b45379e1ba836705e937960ef8de1813608da6efc2bd0ce1376617a82f7008607a26e8c5250a522b926e6c2bb004937261d0909f21660af42c24dbda122069a6dac53103412c163558b049b5b004401d840f086d36ae14e8c930541369e1e786d90d561a946d1d0b3243e0e026d0c3b507622d82615c3b318553266416815c992701a410a4c4383ae08c2615c3b118e9306e15e8380982f09d417d4bdf870242cc121858485bf0e8416f4bbf83ca09c2593c04107ed19ae3358584961f078c13842df84de0b7c1c04b078c7a1612582c6a50b092ab60fe809b04692a86121925c950b0ec48534a358f860f52480c63911eb177c32c48ed8a82069a468c3b5034d21b61d380d704e521460eb81a305e5207e12185f28ff3177c3fc481d82b2205e2a081a484eb0dd413a47f981361fce0eb82368fc70e840f287c7847e09ba3cfc6330c6e16123c9c53125c11e2e1dd90c682ff1b540bf40e18b72038204cc21b01311e1e2d688188f070e2c978477f809e01f23afc41b22751d2e1c692ae8e67105440e472f8b5648da172c5a105c91cb61e692bc8547022415147278056305a38ec547237d1ba61d192788d6f0e8493b464f884a48c2317c05b0f0518a61f3879e89470f9c25142b783860ada312c1c30e5910f61f2843c88630e4c21843ff8a8e0ffa18bc3bd062d055e1cb81568b6b148494f45918b8a41f22c0c6c320b904762cf811c8ad716840784561808e490a2aec39f0e3914f629992d683f708a40fd44b9886a482a237c04722fd116e1e19091211a151c1ff81a50d22054426944318a4e4bda217c52707aa429497b442d8a8e20ac848908d034e0a1614292ba87ff0f0c37d43fd872e14a43b3882d033249b484a431983fa3ef218bc53f20550c362a583cd0e0d0bae29584930ab50b961f7853125bd0b3e2a39091211a069418386fa856b1c5488e42ad86de0d8c137428d814200bc621428b877a42e2125d1110df5081e1e5842e83470dd41b281d704dd065614e82a1014e49520b7c3a120f20bd20aec38b20d9055e294819a82ab186c88c412d879e18e4382411d807e09a40f6411588a61174289410b8b36491a07dc31906ba0c5a078c04507ed038640891b12255026603185cb2495021e0c6818f050d01de008840a80633fa40fb400780ce0412001c007000600c40d1809900ee475c6de4077813200c400180871b8201dc6d381a3000e0634283850d031e0fe42358413223e36d40e3804108be00940368dad09a212f42ef8bfe813300c400180870346001c0ae80030062371403b8da70346001c0c5818f01322ac46da8281233e1e2c230879901c2093415540998082068a043c099038e021c0018031034606340c7804100490266001803100ee369c0038db500aa02646de80f11b8a106437486451b9903c63278006813303c40d140878062000c0d180070022092a03bc0030062068c00380770022026408580868133000c018807700d636f40348db5000e3704209916b1d2501de00180310346458c00180310212068a024c357045900c60ab8007022a00c40458049011e0dc4031837b00be0a6c04c8077000e391407d8089137d03ee1f6841f0329026604489b680ef012404780650a0e143403084d106e2018c1bd805f0536001c320930d00ee08a44db4077811e019402f837100c60dec14d930d00ee27ac4f989ef07f6026207ac181045d012608a8049000d03be02e86e880ef0dec1b489cf136e08a413640498316063c06c80278c26036a001c007004e0ad40018049059e4012024c003056a009c03a800706f60dc455880ef011e01bc035829b0c824c34172811b1b4627bc07a804908423bf2024c07502360dc41bd829b011e01241bb80f30f1e466c03b832f13ce03ec2368e6906063b0a07dce130606387a03bc08f0092089c990807681eb3a8c70d846d1d5d03be1458003800e009c3278003056a009c00380ef01ea03ec1758e81005a0a3477281c7000e06340c5818f08c20094070804900d2093403d8e210e820a1493340fb800603d407782b5000e03ec0e6820681f703d40018e9f009e001c0138e81005a01ec39e8103023903d6077802723ae001a077c003056a001c0138593011e03d40779241056a000c04780f50092001c01380751be600a403d873d020603ec0348e9f023b03cc55040fb86f60dc4710811b0c823b946ec82a1243503d60248ed91bee2ac4037806b0052) (ReplayFast.packedGroup 6 0xe404e4dff876a37fa9bbc5a10d0d4dd69ab89a2a6e713849b8c4e71a8904c615d814502614dbe03380691e714db64f6936b854e27629b4c51b0a322e229b3d349137937368598dcd07014d963f28550a6c7139c2758a32a6c315ec2b886869e4307140e58f20a6bf019c02f8182a6bb139c5cd4c4983ae3122790c5830aee3c829adc15d0716429a9acc82d0fcd4d5e4cd82a713394d5629d83b521bf154486f81a6a6a70ec418953519ca2069a9a7c4eb09ce349a9a6c4e71705381e8888e06a6934d244db534b870e0e2c4f15349854e26d2722d08d212208fc1e58e44a68f47a48e1881ca68b006c008814ea6870edc1da8ba4a60f127c26c4db1872e1d9c41681571b6202c498353418cfa4c3299fd0b70dc90c6e1c0831b053508161028234a65b168c344530ba65a4c2c677532d8cf64cb299ecbd9179e0cf45f25279a4f233ba07ec013002203f299dc1eb003615d4162466b8cd6144a35cc6b90e0d4ce61628380a59315349645337869a0f8299ac35503ba024411653338cda0b1218ac3bb062906761c7852303394cc60c3818914f947d68fa883ca45705849154db5874e36d2997c38f248548461e59210a65b19e4673532b85664c32993c38505b94c961c28387184d1d2e1c586e489e31e8c3a5879c8513423414484f1201d4c8e2528512862309ec188512f8b9244ba990c3bb0786348298dc61310d94c661c886e69cbf0f2c0fe83c30a8e0c6472f833082ab0ea40aa47bf85660ec48ee87bf062544ee010801d22754c560ed8270a62716843464f1b8bb63c6a986c38f261903fe2d080fea61b46f48f45237873648da985c67d1b294c1e2fa82708edb0ee4159876ca607186413852fda17a1ef297bc66f094e0b12905c3c70736482a978c38925c3477496fc699232d4b7696e8cc1068232ca96ec343067e33fa96bc2c106614af60fe83cb1d854ae615982daa2b70edc8ad44a9895219c27a1c6991e854abe0c08230a5431b6c1618380a53f007c00a80daa51b42448468e44a5170e1492f428985660a22943c5df0cad49ee3b391e8a4f30cf468f5277a3d242fc2da5267872e499a93ac1d924db024411b5267907a21148e28a34a4cb07140e3822ea37b04f48de52618b5a07e284ec82b0eca0e3c84e82d121290a2636a86990511497e1db925586860f52929c60f0dd949363dd908d2501490e34c924284ab09543d8524b891e177c32f5243877a0cfc15981890a8e0ffc38e8825107e039411c87af251a0a6a920c69701ca1c7291dc6650d6548e61e3923786ae0f82759c3cd1d6545062df858486970f2c0fe834b246e1de442183ff25761a4430f9140a46f0d2c1e18547210206940728151245f48bc1035231a24a314a917c375063147161cb91c4a4570afc18c521f84120a6a90ec2bf0701486e3a2882b21514846848908d0e8a0dd4722520b847e42f441e87731c8947ee85490b7250147d63d182da9927170464951e9871e148c09e8198906314a409e8830a3c31ef48eec3b107a942f61cb85290ece20b485e4e458786391240ec3bb1039476e2b88688a3b320ac3e250bd82ae42f437251d78a52471e83d9290a38b1d9c416909d05ae425218ac1590a820c5494581a4a383165434451bf878e0f828dec76905b93cae29483971e56055a3e5c27304de00fc3e551bb8042005c06d51b9807e00f417951b7a3623d0c69051b18d321a6c6ce5197a1ca1eea583c63b160d39ee0ee8e7a859f0ef41678764a323151c1e181a4a31f0f0c1675081878642028c4d12d00720bca8bfc7450f7545f62018436a2bf0edc2a183d5210e403a8aec61f01ca0a7a8adce6b0df9453e9418772a29707240e3829ca2934aec1e18547236d4516150829d00d2458a89dc0fd25d944b6179911103d1446e100829e9f8f42347e386d507760624848908d21020c2c07287b104720a82185c3bd0a8e0ffc18581a49e633cc43b24c1b8db6306a88cc2a10536171c10a4e1b8a620e8c70d5113a24a34fa740c4a70a2505361d1814d1d01253e4a780248e8b151c1e19091211a1d12888c2f30b460bda87dc2550f3943a642186fea1cf14bc30786f4a1cb42341ff50e38bbe08d2144c3b9211a1eac14487b0a197426c84a50c78b921aca85cc7391085426615c872c9db30f2476c4f2b8ede3caa2ffc6310bfd41f630887c6a0f342941ea47dd8a861f7282ec05f00c60a6a815c1652555408e1ba82e304dd408636b83a105be09bc27f82e90de9401638883e09fd30e8434286170ddd397e34881511cbd3f1e30f92ba9ec30e5c84e4e31874238c272ec3c30a8e397495d4f438d2e347279ec50d0a0e1342761c3c31d853ce615c832e9e63150c9434e39872e14a471c4f2b906e1b9a013c02704d93c960ba822c9e431a1c17a4f1b8bae1612788c6990e393c362de86b29e130e5c84e876f25410c5e2a083c3062e056472e4f0587824a0277ec2e107013be609981829c670e5c7194eef806a09b2761c23f05364314072861f1d864202772c3c71db13b8603192229dbb018c10a4ed98e2a0f82765c17b05e53b1e11b822f00c645ca761d08f25753a3e1e78e8e9d7f12c437147e38c1a1f8a75dc52508921b92036c21121b2083c03684d49d6f0e2c3714eb38d5a1c2a757c0e525b13aae2a18b909d4f1a441ff46f987120e1c553428985121be22ffc5ff24b9)) (q (ReplayFast.packedGroup 6 0x3bc208822502ea07d414182811e1e0a6471541f59d523b24736841103ea0a6478785b302f6392c8c584b7097e0cdc78c41f59d523b24736830306f20dcc197841106fa0a6c2ae8f0f03ea05ec72584df0b66462c25b833689bf14142858f1f0ab231d426984df18e5157636e86d9021d07d677b8e2b1e1e11b463740ef8452086c11281f501de040c7648ea90aba05d4736455d8dba1b6402c912b060603cc2d381f31eca3c3a0fac0ef0206089410d86dd06e61b641bc8175065e15742d6919f187a1b6c28286d90a16398c70a805f03ea39dc6368e6709a2017435d80f30b8639ca636c5c91ecd07d6282850b0d220c148f284d303ea399c14192151ce530f602c912b234607dc0798ecf1daa09e47b4455d843605d407791291cc215747a788111d4115760ba821b1cc2089474e837906e60cbc282850b0aba172475c84d3097e0c1c04d8d068abb1b7436d81c50b0a168c61e410f8b8a18fa077c809044a086c114855d1d923aa46368edf23ca08a410d8225101215747548c6d1dbe16e402e8f191efa07dc3c787cf22a612dc07785c31f0903be754837d06e60a7478780ef22d638ac77b810f02013e1636d86d90d613df61148f1904363aa436e86d904f20a0c7878f698b8618fa7b3c6dd0db607142d2858498db08a410d822518d93d9613c863e98db3aa476486dd06fa143c36d837f0a0a0dcc27e8379038a1694215912f0b0a3c6419885c5060a0a74787828318d9157636e850f06fe141427e81c50aba169489788c6987b1b2c75a455d987a15727a7c5ab0b5a3a8261ec6dd0db607142d285850b86231a54fc6c51d71231e36786458d863b522aec55d0d9e3b022aec55d0d9e3b3a2aec5ab0ba616242ae916b0d9e3b341f68ec48abb1b3c74e41d1a47e123493440f589261274325864901be3e942ae849d0926037c07a864b1e9d00c602e803081eb12742498649092e2a7c0e8805f21ee03d492241d1953e125c850849d0926037c322864b03a242847cb41d1893a124c06f849708fa30f42c688c70b5a01542e98f691016096487a81d0918f16347c38f8504b216ac46381d0987b124c24b8c3d21ee3df261ec5891eca3e147b3805580aa30f27b2c5890b563e342e98809225205d44088f649f1b162402b8f8d187b0a040184a9f892e428424e849301be19143258f6b1f2e3e6c7c185ab01be11f42c685d3101643d40e882591f55074661e8a9f187e0744370843b0a4e0e3c0198fe108993e5e20c8f9a9ed7018c01c821b013915767b5849d0926192424b855d083601d44df8a33a1ee08c22aec49d0926037c32484970aba28cc8138f6d80220fc2519c4251f2d15767b58075093a124c06f86490c8a192c24b847d13ae28c4517898908764fb42fc8a390a5a43542ae86ed06c60d9c1d28a1f13fa0a9c4df89eb04620a6c96a82991eda04f451953ed8a4e113c3eb876f08613dae24e849301be192c24b91a91f36125c249849d0c96191432480df1f4a107479a89bf13ae28bc9f682191efa4bfc2fc802b14723dac29691ad0dd94fb603a90f7046d00c62d68030a1d3151c1e091250c4e1de48744e8f892a184c32d47578db23a3a2b2c767105a20a484a41d58682477209fc11f006604fc3ab873102061e142b281d4a7d70964330437186ee0dc419753e985a60b547f153e785aa12c45e653e585fe040c8d740bd84b602f29f1c02d00f5454e2dc91529cd739ac95153e18a02156a125c53904954f7e307870d0dd94f761cf871b1ce91c161e78704a7b7147428b898ea4bb180c92e52fb87864a0292ac38524a948ae0768478955b0d3c556514b805a4bea61cc389187139be1a7922a9ba3146c6e844a9878239ba161c2c3095116460378590904b0dec00185f506d209ca0cad14b03290ef61de8824a47b054491e482f80ba20ba635c3bd18d54f3e1c493cea5430634950442d876610b263bc3b707660ec463b53ad838e4eb29ecc2f5235a0bca9ebc3950dc54f561c9819aa7a70d8c1994c39872630e29e8c4e714f14f3e83c819aa2ef05148bb53cda11a3ffa9e5d0bf0fcd422e1fe815706ea422a411c3b510454e4e9c9899ca7934e1c2f053c78ffa15429e2c019002203629e1c97d139627144e68fb313314f062e68584964f118459353bf849217ca46fc8d909ca237a206c5710819092e1258550a77b14e495153bb86da0d8c17a53b3838a4eca9dcc5330de94ede1db817e98730e5c61c52638846498a217c393085d408e2758bf29c3f0e840f18e1f20460bca9dac38903354ece0e4826ea763146428b8c94a75f054426a5177894e45da9d6c5cd25594eae19d8182a753146428b8a3ea74f170432c53a584b23d429d1c1691e713e7612c82571f394e8687b83ef222a168417c539fa7061962870c5d721c14e762ca859905e94e6e9b68a20a73313842738b96a0470e848115397874a4b9437a52598aea49629c3c1c5270d2c9642d82a710ad29c65b38b25086229c2065c0cb00494e5615c83cd065d079e2cf81e6a2ef0aec8bb41e18ae207829c9c9e7103a27ca9c8c51b0a3a1464573538f8b3a19625efc3a117bd4e3625286a309a54e2e46482a711894e2628d851d0a2e2be29c3c1c704594e163b38430a70716741f74b278b3a2c9a9c0c36d06c60bea9bfcb0d06822c2a9bec3cd0d4a4b5a9bdc389070e0e2c554537980ca) (q (ReplayFast.packedGroup 6 0x175464440759ca601d42e78db722d6373a2e7c5d107f23d9c2e7803101de394c36c80510bc6191403d80290bee061476846458e7a4f9440845f7a2d638122f1c03101de137e7568eb1030a241c6f640758ba200c47b380ef0b8601d426f8ead1d720614083875e89bf3d9c2e180310b5e394c26f877e8b5f17442d280ef0056041c0c2800b1c9e1b141648ecc89bf3d9c2e180ef0ac20934729873d0e82040c8948799235e454c15783410d361fdc76a41078b4a03bc01484df05922a3203acf670b8603bc2598dd70d8a36ec1748c42806311f47b385f500ea2fac083886d1b7e03bc2b085f506fa0dac1398e530b4a3d9c03a8beb020e371c2c485af014e169c36b86d907f219146db85e30062170c2e982791bae20243fa85f71b5e033c92b464597d617d423e85a50dba1b6c32245af9b8e11f436e86db1b5201543228db6820f2fac07785610bea0df41b582731ece394c6f88bd50b8e041c2d78e231dbe3a842c480548b5f2f5407785610bea0df41b58273020e3d9c2e185c717d6169c72985af08d6387471b8e2b00ba16242e98809225246d22d7cf6717aa170c2e380ef0ac217d41be836b04e637c4083811302ea0dcc1be829b0a0a0de428584d90672284c70685af050226a452581591cc1383670e8e15061e38da5eac5f517d62f526f8c0ef0ac210ac9bc80cf21ed041e02f810722c52fae03a8f670b4e394c2cc85bb0b82178c21a923e8bc736fc6e78db70bc611a414191c922a901d62fa8074951b37f470686c51be101d623e8f6700ea1664436c5c50cb101d6077856106fa0dac1398f671ca601d42ea90f7019e26fa03ac0ef0ac20df41b58273016201d423e8f671ca61b5c36c84370cb243dc31b886d151a2fac5de8bf117e614a41cb819b217212a20fcc5ad03f13b4e8d48eac97ab11f432c47259d820dcc1bc85bd0b823bb45ea8ea08d430a0c410469d8d923c0202bc05708d6473a2fbd12902060f8c0df91af22a61a743508725182a17dc5fe4ed1a2d63c8a72bc6c71cad3ad60bd8e4a9ce71b6c36c85cb06421aca5eac33117a90b2602182c89cdb0a0c5de4e53882248fa724ce411b7e108476d4e418836104c6e14e27a26a370c20e8eda9c130c0c4dd4cad8b3207142d282e71d5203bc656856098871af46e948079b9e36dc1be8373053a201a2ccc1c50b321572403c28317711e1e36786c91da51aee2e58ec11dbe1b147764645a29a1962173c6dd0db64f02112c5c70dba1b64235863f052e36a2077c0ef043a089410c8ec91ece172c3638f18844b1b3c0778f670b96086432241278db61b642e5832d0d75047636d86d90b961ac2077c11d044a049c0778ea103c314140e285a509fa1b74287837f225e3ae417386bd1d6903be7b3804701de04746db8225024e089c1fc805103c210dc752920708d23ac42e186c31d71078608e812701de36dc0f08029005637b472084590ad61b2475a41e1823a089409380ef1b6e3d9c11386db0dae4bfc75684570d92078475a8c43265907de907872e82f31b6c36c90c6823b03bc08e812702f207ce3648dd282f30b9c112411d844a049c0f9878f2336040c4048179083a0b9c0278e490f0e1b247048807023a3c9a0bcc1f30206202409385ad044a1b6c36b817903ee378e2d286dd0a1e0dfc28284fd038a341c2c58ee9225e1b0c7a041798db61b5c0fb8de302f21b247744de3a47e104421387871dc5341e68384230ba5341e36e850f06fe141427e8edb1e0244bc35e8f0283e7049c21281f28b6f467c0798eff1db60a6471342e78db61b5c0fb41f3809e049c2d6822501e616dc0f982e905ce3cdc729858b005607e62e991d50efd07ce02780f30b4a16b40fc82ff0dba143c1bf850509fa1b640e281f31e7644bc773807f10231cf48949153096e1ad20f9c04f01e61b6c36b86bd03e5201e2d286dd0dae0ba40eb8f271c12118430e45b7824e08942d6804f03f23d9c2e185b700fe1fde2d686db0dae1cf48cd9129101e454c2e9869b0b1607dc7a045b79ece170c2e286db0dae3bb435e8ee903ef0ba499641f3a65a3cda093c225044e03bc0e28dc71d52378c40880471ece169c2e285c31dbe3c643fa8e6d03ee1e3c3fb8e2b024e07ca0fbc7cf100d07ce02786dd0db207cc78c85b703ee09e431f85c51da23b7a0f9c6dd0db61b642e190bb0c7e0bfc13c81f2902339cc6f18225044e03bc6e38ea9009e3c3c079878f233639246fe803f0f9e16cc0e285a522f63b7c8aa8473102238ac73681271a0d39ce6f18225044e03bc6e38ea9009e39cc78780f30f1e1e548cd824d00f600ac72582e708dd39ce11282271dee378c7548e731e9e17147b34f4f9ece089c76f80ef1b8e07142e18f190fea39b4023875f024f019c014802b1bfa049c7254e739d521b741be83730db20a6c715863f223e171476f4de3844a089c75480ef1b8e378c76f8cad06aa11ba6f1c22701de106c6e34d079d52013c8768f0e995b3d9c2e28f0f049a4c3a637c6971e8d31b66568cf5067e32e261ed19322a5157636e86db2281137e014802b1bc5089607782350bae3d9a0fac6db0db23c32077c21b044a03bc208817503ea3cbc1bc8373065e141436c850b066f134435a41f583ea089446342299dae1b147a341f582ea08a410d8ea9044a3b2473681f51dbe16e40bd92051c9507d6114821b1d52) (ReplayFast.packedGroup 6 0x49e36d86d90b7a1ac208ec0e11e3e017c36c8127096e078475e8221023a31bc5f941e181c23c7c09386dd0db61b640f08f3f0b76087c2ed8585129612dc36d86d90d6231ba10fc0e11e3e078479f85bb0dba1b6c16441e183c2187c0f7837d06e60a7473641e18c3e07bc0708f1f0dba0df436d8373053a0a0c4818f1a824f038478f80611de6017c0f081271e7e16c419687d10f2208a410f8ebc845314142858228865b454c2008ebd00b6442c73c412781c23c7c0308ef300be1b7436d85bb024e0b2646c83ec8453442c73984d8824f00c40938e9a83c3038478f80611de6017c0188e9b17da049e110822b1d7a37748a9802d0fa21d1c3bf40e1824e0184779841900be1b647398ebd01c21ad417f8323059230f2070c0611de610642d584b701c2454a093c6c31e8d03860188e9b0f9e203c1e9406180c203842df81271e8d03860308f4701c2049e3618f1e81c31b7436d859722ae102a03ec34f239901860308f1f0b92434c36e86db0b2e455a030c5c900c21d8c6ee4061a34a39e402f80311d3600b4026842500fa1cf40818e7302f23af417f926080bf017c76b81e103ea396a02fc0e11e3e017c0e380611de60b9c76b86cb0b423d12070c05f038e0184779859705cd018602f81c70dba1b6c41d83f900be1b6c28283730db20de42858061104e0cca030c05f065a08a202fc2ff00623a6c02f8ddd06e60de475e8331065e469477991af0f1e466c8a5405f9dae0df4282837306f2142c070805f00c601940308e3b05363af47798e79065e0a041818bb91e8e13642618c7281c3038475e91a90db6141436c850b024e209c26741279de6384425e8ed7024e396e3638f46897b3bcc76b80311d360dac28283790a1639e426884bd02f6396c17982d3199938460e386dd0db6106441dcf1f0c5b17041f6c5970b09038676b81751cf20fb477987f101c21e2487a81d287db0dcc1bc81ef065e05e473c81ef00623b5c282850b1e8e134c25f883b045e48f20e9c0311d36104c20c8f071e3e18b41f68e1103a63cca5dcc0310db61b645dc8f0d1d8d3d9e1e5823f05724094710818f104a46e4012936f243d3d961ba836705e5073e12b81ce819703040654f4f8b3e491a7a0d1e916593cee0a4929a9e6f0d6c1ea4f278952423c8924f2586921e3278cc33b24213ba623e93649da31f0c767c38903a91d4e848908d21061d4c95145af871216ba766c3cd0e11394e1e28e529ba70f246e94ec5878e4312733c0cd04d93986388911c9ca70d1492d4e4f87be08da723c0312749378e1be8de28feb0e643fa4e3784b23e0a711c0e52291387699f92ba9c2b04240474e0d81ca37c6058811a9bc700c41374de18726096c0cd4dd780620df41b5826e9ba70e7c8024dbb857244b26d7c23f101b0f3c4064d0781ca11f49aa4cad89021542644c39906a63b62621c60f25612fae31c92d897ab177c6f04a9f9e4a0cba546c3450c8921b61d486110ddd20be1d4925090231c6c30892c2901b18e41504807a1364c123cac3b70f291fde1d581a08feb0d149134795870a493492f431585660cfc34d83148d6f068c35b475fa14a06623a9c1510d221352239c75308e611a47da4753a07a11ac7db47418a5a152c387855a8e4f42dc0ae46c58a92134235dc3c722651a8629685490ab519862a685128c8b0e6476c45f782e213422f1c2b907424a6a2e8d3cb0861173e1a493a28b5f0edc1ea4599872e1d9c4168ebb02ad162e33981331c2d137e2c793ea80a30144016866088b34e1c46b431fa1ee033c2b043058b1a1cba0c2c5c9234d03be023803115624be2018c031030a3d9c07784b3063e3b141748f010d921afc182431f8d8e1b3c182cf030b7a3bda164c4bd1cf1078676b86cf1e3d0616077856106fa0dac93484590ea5041e1cb90a71d3101d677384bb1e7500c62d2926900ea00c407785610db61b5c34386c90c263c9a03ac075006203bc2b0923f086a3c2c309926880eb16940778075020e0b240c281e1195a3d9c2d38e531dbe391c2dd85c100563b9c3508ea083c3061407785a5020e0b2425982e900ea11f47b385a70ac2093472986dd0db607140f08ee91c8e162c01581f91a0e3a84406880f229a1e648cd8ee705564c5c39382791c46399c18f92be83c307142d282e7020e07847b380ef096606140e285a50a0a13f436e850f06fe44bc08382e900ea00c423e85a71ca6013c2d7807b2336203c6f1418581de12cc08382e900ea36fc6e985990d92371a083c0751ece169407786dd0a1e0dfc282837309fa0de40e281071b7e36ec173912f0b8a36dc1988dd7060a201a083c0751ece041c2e085cd0d75041e03a80ef0ac209347b38107195a3b7c75085bb009e1e54773410780ea00c47b385a71ca603bc26f8185020e37d47608ea10052208436282831dda170c77341078ba23d9c2d380ef0ac209342d28e530dba143c1bf850509fa071489785c5020e173c76786a11d39173e54f804f0d8a1e5479d44df81de15841268f671dc63ab42e2804f0f2a3c8a03ac3f908fa3d9c2d286dd0db601d42e0914d086e03bc2b0847d245a43da03ace531ece01d42e7803101de137c2dd85c31e163aa478c8185020e20ba26fc03101de137c0188f6701de394c8b58f231e1e06142de85f71e7600a441745cf86fa0dcc6db8dc70b760a746e784690506)))) (q (q (ReplayFast.packedGroup 6 0x16ba107c23f041d087e11f90dd041f0a6c8588f4f04d908061c4875f0b5d07e6848908283ef153438141f5874a1bc20f9d091224907862a5852d0e0e056c38441d3a45644920e7c26304ce0e02049c093011600920bcc415090e44fc8e7415b8b86448486a41278bd217142c2412382460c04312876102bd047641e88430ece1de40d3810f9ec20a340ab410380822c9c1fb85a10de903ce03290f2814700f405140e180760fc203dd2230666083a027d08d09510006027800100621b5c1b58379118e1e1c8d682f31f89015e19e91dc80ab141436c850b02f20cda027c04f00aa015a030d3871e35017e9c5845880af017c00085970dba1b6c02b855d0b0a17042de86531c92175c079872480af15f49e44055809e000401886db06d614141b986d706f2142c0ba817b05e6015401a811324020cbc0fa84d302b601848e0805680c3142c28284d300620de41b582f300c201ec7318e9d1daa2004760407b86e60de4197807b0d8e39da03dc07b1d723bb42dc920480f70c1c25f8cb080c3395c721405580be193402a40578062015c73f8e9505ae38f202bce5505aa0b64721405589fa143c02f84b90ca6118a028c5c104463b72027c00100620dac1bc8051009e015402b82f300623a1c1be836b012a01846fe826d04ae2742030c0311d0e049c22f8f0b04b2274202bc17b00a1015602880311d0e0154764404f80623b241b5837900ae4f64027405780623a1c16a82d31e2a46b4725405585a63ad2028c0311d0e3b241b58379046e014417a8f1505aa013e0188e87024e2ea412c8257009d014601886db06d61b5c1bc91ad0b420bcc344404f9bfa117c78540018002017c1ef855922e9012e9ac87bc805314a49e740018302049c030805f006200a4027805500023d447438e8d1b663a0c21185890e5e2eac32c8809046244a402b804b1c31000601886d900a2389c2c68c47175608c403d880b101243d489487e9000200b46e18dbf0e66473c1128dce80f701ec76d85ab07a501ee18283d30d2a39cc77640519dee3c2c6e38edf0b1e105c0284055809e049c36e86d70b3a117c30e864300aa3bdc6e38dfd1dbe241c787405580aa00c436d86d91c4e23bc6238bab187e4ab411885a704020f4c60c880b0c4e43d49358e0480ab00c403d404f8062013c22f864300aa01ee7a88db31d0637a44838e9080ab095c6fe8da51e6a37d2027c031009e01ec02a8e8d1e163cd4771405580f600c412c8e871d06108c2c481f680971b7436c85c7052e18fa014c06100be00c4014804b00f6015474382591e1501ee0188db304b2372a02ac05f00c200a4025804f0062108c02a8e8d0b1a00b40fc8ed280ab013c21180310b1209648d48e7d00aa196414c8e18809f391c77d404b87f200c4025807b1ea2370c01687e90efa040c0278ea5038e0b9c2d0869c80f700a403d82990cb101ee025812700f646a46d4803106fa0dcc118829b191a36da03dc03108462eac8d482308097038401480310dba1b647438ef71e16371c2c7802d0dc21e043c288130f32466c15582790096111c8f1810f1e1d012e0208127009638ac08480dc809700c4743802d0096108403d40e18052049c28784fd08c601d40708ef71e1637f422489d9263a1962070c02900ea13f42878463024e00c4070811d1b96369422481cf175a23cc2d082e704610476211811c839f01d408e842303e501d601881cf00ea3a320e7c25904ae380208ec659263a275a070c3f900623d446e18df924d61df4081804f1d4a071c17385a101c21af4780404f809e16da014c12700621b7436d86d70b3a117c30e8643275a08c40e980291ea237e477f8ea50506073a014c37d06e60a7401480311b6e39f475892631bd900a601885ad03c204746d98e911bd2108c1418029104104762c68257023a36920f0cbab174e108c1418dce83a700c47438dc71bfa3c3c7548257261d049e018837d06d609b422f8de2823b108c01681f881c33c0c7398ea480c31b7436d8061038e18b203ac25b1bd1018602f80610c8e194c8e6803106fa0dac1b9822b0c9a0a7413780e11b9e3bfc08e842111de01d2070c0e100623d4475281271df5038601880e11b6e36cc6e5812785060964474807481c300c421080e11d5a3a3414185b3009e493c9f140e180ea00c4477890304b20a0c73e40758bb61572030c05f0c8e017c03080e101e608ac1be8373053a142c28284cf0dba1b6c36c86530bae176c72085851292252c4a289030c4e01d2079c50b0a0a133c018837d06d60dcc323864d0ca60a7413780f31d4a3ae4758841308d212ec6af40f381e604741418bbd17820fec5e1411d80623a4412c8f2281e72ebc5d583fb17650386018837d06d60dcc7418ea101c2191c326829d1dce09bc771828304b22e9a070c0311d0608ac6df802d009e1934771858f04b21b843be810301e6191c77340618a0a142c093405f823a038478f80611de6017c28286d90a16074c20d84131bba3c1c11584b92396408c24984cf09c636720e9c0e11e3e018402f85050a16074c093c1f522d2049a0e9c0610a0a142c2678f4703c204740708f1f00c23bcc02f81d31cf23d1c1b98379083638446ee8ebd067208ac1878bd683a704740708f1f00c23bcc02f910b1d7a1a648d7878921ea106c0e98ddc83c3038478f80611de612dc09384bb1e8d) (ReplayFast.packedGroup 6 0x152c967475d8f761cf6848908d07b51cce19e869d87162a1437145078d3a225c1d883410a0d1af63de81d48d3b229444786bd113e05a439988950e5e1a744504733838e0d2479c83631e411cbe28d872587160d0c40387c48d971c4c17546bd89ba226a34ec1b5109118b628d8eb68b67432c1ea4505871218921edd08122ba4aea06cc3db06aa03642bb85830d19036628283db0676071c0e2834f06aa060406c82308a0714bc9ef40d98b8603642d985030a7a0eac299864d0de9140e2818049037218b434ac92109ce2472316c5c30c5a225c1ea87bd0ece47a4495462d856618b44479341117118b6159862d1142139c44d462da6822594312c53b0a3a0f549e787bb0f8202c484887e5034e1544072847d023516ce0d781b510be219442482b3268221ea06cc5b3035e06d406c45b38a0616cc1ea81ab0f7a217c4418887105a4b1a2e1c3b5076222c22d9c50307aa1ef441685b311d6224c85488fc8b670f543de87670b66229449285b7a3d225a22d9c3d50f7a20b42d98895258e22822d9c3d50f7a1d9c2948de1020d036600b81c50042215c43280d91092221c27e83b10b4e041a287c6390539141e44d935b114914161ed804910d20cec1a783550356249c48c889905664d0449c4503870a0e1c4754415a5b6118a1edc1cb24ca4e1c25d8175013610541ed831916490f6e43783db09d6220a1edc86506820ec442b8175038a06bc42685b310920f6c0ac887f0a0a21cc24985028a0b10bc42b45038a9215f42c1852b05d6193438984630d664b6a20ac4bb009221a21efc5330fed0f6e7f282571ee5023e8cb85ae809301241a98507270e01240e2808f06c6072c765424fa02a096482b4049849e22a4024884c849f023c1e4824f11ce0124445424f811e06cc2a38189078a0f242be8583038a1acc1eb885f10ca093c42b4049812a0122127c699071a0cfc1de824f202d0e7633d891a811f023c1ce81b30aee160c36b868909fa00047a283df082a214a1cec08f06d61b5c1a98f20811f07240e5808f073e140a047c39d0a0a072400e81cb07b6023a1cec5050b6e143c1cc88fd0aee160c3448337073223ac1ce8893038a0f7470b905f205a04cc9f4450f8a0a143c2dbc1c9003a072c047c381031616cc047450f87ba0e74282850f0b66071412d8e368b4f096c2d345b3802e008408980d88b4f09647bf45058a0a07240e58503870206cc281458f8b1e249433e89688b1f19ec33c891c8a1f000c28790b28abb404c12b8f908a1f1414283839d073215dc2c183dd0d12143c2ae81c5012a215c27e8f2b04ae40b22aec095110d143e04a88488a0b071c0e285050a0f06cc429450587b608b2024c1c7038a0122281c017003a00840c580d9011d13f6443867b10bd130e466813d1121009e1cd8017039207140108027276512f60e381cb224512ee04a9386890f0cf4234cdb123c111661da83b7118511261598830883b1f0c98244178a5a0bac249860f252d10562ef9264866f23ac33d88fc8663233433d88e4865b14ec2a385451b1d0c3e1b1832e860f17f4183870909ee140c86a83670be50c1e1b1836f21aa13ec2f942e3960a1d72170c6a903ed0aa619e932a841f0f2c11f82a103160e9c1c082bf0582083c06180d10049076604881d9045909a631c870a814707f4835408794c61a6450c4075836609e41e8824d04d2209403a83c71c4208fc1cc8377237206541f080a305ee0bcc0eb8647010e417418381c51ece45e415482e31db20b845ee869b181d0b8e283850d099d0b868bc82e10d322c2a154c0031baa3c5c775841d0b5620648a182a885c3187c283850d1cba054426c89c71d2e26ea134c075078e388411f83992166306c17182692112079401f879f032909a61e3839907c2028c171826905f208fc60d859b060a190c170875a860b0a84923829a85c701d481283c7047e0e6460d90b32466428c136859f060a0c3c17181e30b3e0f1c2b38ec50bd216ec6e4430f824e47dc76242e3878e0e6411f826d2146078c03a909f060a3934812911901ee0c3c0db8175013a42cc07282e32466167c60d83e11db21e7c7078651254e3b142e584d51f1e0cb4198833707db26a424089a6866f3c442708a5e8663284c2408a10865b26bc5318a1923621c72187c075078e0e6411f826d03c6428c81292330b3e0f8418791f70ca210dc30983f2861f0f1c1cc923307c2190c762430587320f1c91983e10c860b868b880691d89028e11f807507320f1c0518df7104a0e02051c075078e388411f839907c200f40ca8647078e08fc0519089073201d41708381010e0c1c01e8e21032a0f843258304860f01ac038829a860b08fc051908907320f1c03a82e10702021c82e81e5007a10dc1fa40a3878e01d411f8399007a38840ca864307c101d61cc83790dae1b6c01882f500ea378c2cd868680eb0e641bc803105e60bd436e837d0db60f1c03a80a305420a6c2d0914c80eb0e641bc803105e604cc17a80010db61b5c0d68687273a166c6f28075176e2ec47848a8285cf00c41be8de304da190c0ca410b85723d9c36d80311bc6042c17a42d98032004406d42c982b20cfc34d83bb212d0aae72881a48437086c76e429985720d2417b428d8da614843d9428383e61d92131c24724b908ae8499124845316543d442258d521a8c2c24221a10e)) (q (ReplayFast.packedGroup 6 0x4374085861f0aee081c1da8daf0bba1bac5e988cb119e2a1c2a386fd1cba1d1429488430eca20ac0cc877902ba047c840805302391bae1da867b06864c142d987bb24222a5a2eecbd1182a45fc94545c387964bb411f829b0412087c2be8583104a0e041cd820f21ba042c2bb8207161a2f9c5e38a8b243620345f445838796437411f880d25da0a6c104821f0afa4a640c6838107360e0c06780b1041e187c2bb82070b06170c5458a8f152e2a441db85250a861bf442187e5195a06d454945c3847e081c1e592ed0aee437430f829b041215f410780b1019e087c94c818d07020e0c1cd880d0b06099429481571b621d9441e87fd0dd6170c2ee8bfc8dd71bac2a1921116251bae6028545163917762e18c05195a45622e1d2110dfa0edc586458397ce2fec54a8c151806149c0cd83b71e6115f61e586db21ba1b7411f829b229a18346eb421f87960d9415f82c12532087a2bbc3cb047e0a6c10486d7075215dc94c818d243915de1d486d7079608fc4129103043d042e1d0810a8acf04f41004487870a121a0e7c031039d105e38c8416873b17741ce409980620262283c0310acd0c1e386830689fb0e6c8df4269879e09a225ec59520d10b561b782d48977181c550431b87960c6a243c33d0f7d11660a58e1e873b0d546f2435d86aa39ea16ac37d1bd50b362a682250e0d0abe160867084fb1bac138426ba4221eea0f8c3ab03c31c3473a4161847e4c6a066c2bf02c23ef2013c70f03c100861d4861b23dd00760678e88802f202c013826b101607240e28017276609c4844838307520e9c058835d003a1fa44a0401d86ba02c42838331003a0ecc06680cf097a0cec01081870162071c0e286d302ae1d943b78837212a0b3416a87b104f609f40848fb0819b141c443852900470d0c9e7401d8a0e1e24488401784d6202c066801d06c60ebc0e481c504da02c42fa86110c26005c44388730716149437288370f860f5419d83431e42217a00bc1c9038a204c00b8507100e38e419d80218976239200ec5f503920714308861303e2204c2838331003a24444868e39016209b41d0835d0e5e22b200ec611038a072440985070766007447284bb067613f200ec3b30c22141c1c481870bea071c0e286d31d32041c415883506761ce43c28f6106ba0b2c16987b104f609fc80586432011005e0e281c910260cc400b801d004600844a98905129e0ecc3c188db067612ea0f8c873000615f42bb81c70392160c0e581c503e20e045ef83a706ba141c42d83b3110e041c429848706762a7c43241f18db200042e1888710a60e2c29285df0dca499441b81bb867628d2066c80b0376184405885f5128238e444c80cd10d106ee40581c9038a09b440583a7113217d41d489411c7209ac1d089191d3220d439c8f610c2624cc05a8577026a00bc47f85830d1219ec4348847038e06ec0e288d7055e12ec04a82310f2e0d3c3268729124e07c4822426b90160e7422c88691166071c0e481c504d61fdc136426b838a07244098899103217d4058826b1c7241f44a048199166071c9d987f786c63b0c26189428fd322643c4c52902ae1dbc41b87c488b3202c013c1b3035a009a1cec80b038e07141ce87f70f32130c22c84fd067612ec47288a90f12239c3f4926707b513f61c481c50392204c1ea87bd1b6213f447288c1012a18923fbc1c50392204c0e381cb1122223c28384bb06aa1b5c1d4833b112a4ecc1c285f50eba000c45383cf0701199e084826c897b005c00e802300424f3c403851d129d0e761ce84bc890f0e2424344bd897a184c9d98363227512f60e287990a0e130c0e381c9237609c413685f506c60a7432084bd06764abc47288e7076e041a25ed26510a50e760e283a7073a0e2c1c2879911ca24941aa8f20873b07240e283a704da035c9d985f50f32130c1ce913b079612f419d8f210fed12f60e393050eba1ef44aa8977105a12f21cec4c30bea0e7446183b707aa1ef441688c1116e12f6292874a873b130c2fa833b1186199c25e883d105a0e7446046678986230c29c81af117912f619d92a30d2212f41a088b0873b072c0e286670e9619cc29282f50739204e1d38e6690170364462475d8eba4c12404c1c703920a7414d861f1c450a161429080900f149c9e74801867a0acc99344c3838e07242614799875241f23c3c3a90c224eca3bec70d0c224ac234ac523027a0d0c10045c3876e0ecc48945b78a961c222c7c34111a5143e1c48527033113f6198897086bb0d7448c44c3879e143a1aec3310d2a0cc428384c306ba25c2261c4e712d21cbc45c435da4ee259219bd2c10ab50cc61988507066e0d242e1833b07120f543de882d036a1df219bc33b0b1e0e2419b89690b660ed445c433787120cdc49291e926821d9c1ae9108866f0e242d99277076a22ba198c7870a0e1e642db83370662385c27e9277098612ec42f44fd86862472198c787066212ec27e43378a520e240e283d50b66041c9e787bd04b636c419b47f786860d0448a45b7924a0d0c3cc838907aa1ef43b385b68f330ed41db87990ebe230a3c3cf2106c61e1a3f4cdb10ee51e661da83b311591e2646688c50f0b0e843c240a3868e028a32ac63f0ca91e1e1d081b522762c923c2c1cb038a1e0617a858b05e51dfe083825b279d1df6443905910f51b2e2a586ca8ebf) (q (ReplayFast.packedGroup 6 0x22fc793895e84430a34110892f051a22fc0fe828d10ba24fc0ad897510820e2472f875d057215aa110c28d10ba24fc0ad897510820d0434c82212545056e146896702b613744b74307871205642a082aa85af149c05d83b5279d056e14682d712e61c340ad41f7894a377a0adc15b0a9a0a3438381f707920f3c49f890f067e18c4183433f851a0b5c4b982a710da23ea183c28d12ce21040ad854d0e0e0f2449f9127125e07dc16b89730ce60aa44918635039d056e14686ad125e1a8c35482d712e621041f289670a460c1c8b68631044a0cfc49183a51fd2073c0ad88fb0dde14bc1c985f512a202ec22892290fad0cfe4208523071e0acc33e833f027a1cec434485f85660cfc9a0430790820a344b385230d5a24bc2a682d712e6398449f838910be0ec418384fb0a5e254476793cf085e1ef405888fb0ece47a40cc89230266222c12186050be5222e1d486a9044a073c30b81e5182d0c1e146854d05ae25cc730893f10be259c356892f0d520c1c11283b110820a3476787bd0ece47a449187870c2a185c4454307851a0b5c1838972911723ec2178950911318c418342d7851a22fc4af828d10ba24fc42083970a521b4c0c383e707ca15143e987b30eca1eec4158773276a3d8489280b1121e3adc98286e505ae17d46f08923246623ea443c6bf0dc521a642083e7027a12d242ec28d10d12106146885d1082228a3efc18907ce0f9436a87de90d7024473780890049218612182411e59217642e84e711392176273885c85cb0eac43582e510c20f7a442c16701a605c41ef46f58116034c37a48838b361a32069c0c501a600920adc70102b521fe2ca8593043d21f6273896a90f7210c3f28cac90eb1384273896290e7139c49d487189ce22ea437c4e710f921ae02291ad252a087a434c1b3110921962a1895e90c32c9c10f485f851a0cec1a08343125e4264491485d835621f242cc63505c1215e386912690971ab41344841835622122b5c3431245040e1d5853302060f7c022856b07ee167410f4475908211d2423d2bb08da4202146c28d108e06d4438484789d206d443e47df8a8e1f4a206c3f107de004420647db8f764a2a146c1b505191cb638c855a851b0a3442745b785720d24396449986824d6a246c7b3107a4a02146c28d07c60f9442387410e1e11f4246849910ea21dc2a287df10ba0f3c2db80270c3e0eac1d48475109621649c287da908f211c0da888c908f0a3438c81b5051a211c2a386d503120f9c1f288751cea0eac1d2884b10c221f48f485232425211e14685470daa06241f383e5036a4a1442c88470a4e484c2184847835e06d4425451587164c12146c515036a211c3898877051a1d7c42e4847836a223428a885f108e215c0d781b50a2a14a4425485f8a8a151c4b085410a8a211c1da871312b24d6c1a0895b224e24a242dd0910ef21eec42193050d8e4a8a42bc6d303120f9c1f287d30f6620ac41e8eb710a71afc1ff484d87161b4c0c483e707ca1f4c3dd882b260a1b3475b48498d5a1352423c1b7036a21aa28ac1b511110a3624b83e5031220ec2a283e70da61ecc28a828d01da0f8c2ad854b224a1ddc39b847b0c4e25b23efc54501da0f8c1f2847d08ee1f7c3bd912490771dcc892483187324542413c1db0bb608da15fca450902293a143c23f06ca0afc1378287216120861e581fd053a1d741ba833b1cbd2066848908d0509204e1f283e70f65202e1e592ca832f41e40cb46038c06044a404d3bb1e71115e22b93828fef146c83d8ffe8fd30edc1c5851b07aa1b1c366904327791efe2738b9c82ff189c0bf479f8c261e922bbc3cf2189005e00b8576823b005c08e42cd802e0b32171c01705c5024e00b8092824f005c0934225802e08920adc01702b5009e00b80268f2f005c7b340cb802e032a0c2c01703091e1e00b93968cd7005c335473d802e2c1a379c0171609163e00b92a88b0b005c95344c3802e1e7a198c01725cd07a600b92ac839f005c97241cb802e4a620e4c017234d071e00b86f2838b005c88b4113802e1612012c017004903660e781e8810b14bc929405f896200cc04240498a92103a00bc0170f2e036200bc05f002e235c3c38048802f214c45481c7022607144738017054e23243ae88090796163a0e2c017054e130c4644113839207141c38389118a204c448405f80be06ac429405f91521efc46b88e5038e2244198852911c206e43cb88c500be044c153825b11921d2c261882b0e7a239a089c3b50a521e5c46285d111b6125429d838b03361d9484881a701ca046c04b88de80bf235c1da85290f2e23141c586d30312071c0e580b10226066c71c93cf0eca0cec848908302a2094c02f8fbd0f620c0446947bf80921e5e12680168e47423484885470e4606923c4d04325f516de1e785b68f0b3ffc8438ece8e57424484691910e474a4c1ff46f582f60f7a376c1db0f8d17a629786f4865319742f4865e864b0ca419283808dd7047c02987228bbb014c050872a8b870afc962450780e2141a042c11f0109160e292843b09e9087e1d593b8841f16542c986ec823b063494c882482170f2c976823f0536082410f857d0b0620941c08383041e43740858577040e170c08e8b1b14ce2c2433d83430b660edc4068b1c823b0f2c976823f0536082410f857d0b0620941c08383041e) (ReplayFast.packedGroup 6 0x187c8ad4345868a0f8a3bfc5451b151cee8468ea6850f161414347118a662042188c7730eea1e743d783108c5b14e4240847988764494076862708f106c60d889ac8adb1ef4767456b8742075c15c87808ad3162c17a43018a3615aa011c0b100450a3626182a0838f120431393b68363071c0d883010efa071c18092850372071c0d883010e220a32180c56914ba0c0452d81af13220e5c0e381b10ebe27cc1df81b7144e15b43b990910ece20b43dd81571d320f5405885f5238a271c74f8a048adb06c43af862d13e50c0652e81c70ada27cc11f830103621c54513880d076a17f61c580e51b7a0f922b6c5fd0ad918b68928a4a8bfb0c0438a81b08603071c0d886d90602062c1d385fd13e60f3c11f8381047e0f3c31c812d218a451433685cb0b0a42c22fec301035a15b65138a4b07160efc1afd12521220f92180c54f038e06c40dc828d879248dc4e341c7838e0a3429d873a851b071c39d81c706be29744ef8301144e0e1c0d8870d18864ac452086090bfa0a3415389f2851b146431c82e31496285c1468cac86bf15a40e3873b13be0c045138387076a0d7c1f2c7bb10560f54366862c86bf277c1808a27076a146c1f289f30362271c2b682530e5e281431c86d3070e071c0c490910f62069c15880e525b2285c1a0869d06aa0d7a2b6c1b10c72146c1da874b0f0620ac1a09091142e3abc0d3456b8fce433c65643e58602289c15389de860306b40e3c1c7144e277c0d882a713e61d7c0dc41c7860226444ef81b1038e296c29d93db038e296c9ee8a41149610c48688cac860326444ef8a5d07ca289c2b48529076a06c415389f30c721b4c1c981890fae42444e381a7034a039440692d90472285c3d883010efd0f964ef856914ba06c4525871507ca28144c885d1148214a436983930fae424489289f30ebe18e40968a5b0ad60eec50b86ab0d4a07a4854865b1dd220d22b5ca4b212244944f98189034e0394406823906ce1ec476c82b3069a285a1f2cc890363297c0d889f31e4e292a185c3c30daa0624848908d06161ec21f1c39905720ff41f241b194be06c41f18a050ada277c1c6856b035a289c4e387db142e0cf43ae81ef0d32121a3edc1fd06861d722b6c3e30ad628141d58533250a18443cc881114b6087c858803f0b4607ac513928b257a1eec9e68a1687c70f8c4ef856b0756151c2b68a27070e271c3db87db142d0f8e94283e28363297c52e81b113be210450283950ad6151c0d68a27138e0d0c409875d03fa285a420c56b0a8e06b451389c71026285c3dbc2b9068e397a0d8ca5d14be210450283910ad606c451387b7142e38b42da8a528f6f4af44e341b18f6e06c2420c56b074e062c2a38075144e204c3da8a1690270e2c3edd00f210e07523dac23f079640947618c1b1bae082c2c2456b8a8e0f0c3da8a270ad628144e387db212242341ed86fb03fa1a6450b456b902629744c887b5144e0e942b589df1082290473a871907c70f8c52d4841878610bc21880bb059e0cec3b29211142d15ae2b58990902726443da8a270712151c1e1881313be08fc2b58a0524ce1bf430f8841217a47141b185af251a1eea420c3c30ee61ef484083d501ca0cf415083cb142d204e4c887b5144e0e241e186d503121f5c4e39091211a0f6c0fe8a171c5a0c2c74c82530f6115ae2b589c68fbf0e7c2b643e7a3220f9c84047d78a521d944158de11d311ed61f187b48f6f146c1e38547047e05849468a410ff632b452547b5836e296a39dc1af14b515b638d8353237d01d61a980748ad70e8411f92bd03ae428c50b87c7016217d471c8a5d0c3629041678a2706a201d2167c5270786201c16793b48ad3151452544f586de1d120d8c1b114b50f9e002867b00a642a470b8835023e04e439c815f02ae47f43b043e58ee620f41ff91910d22054472943e389ce294a19fc70d105d0b2e05893ce851b1c5c0ea415b8eca1fec41581571d761542002c00510e2056a110ced11005002604a811a800b00240ad853b108214740c383e707ca0014369839709ea1ed4409877b0ede20d43fe819b212a1b942a880b11d7620a42fa822108fa253449d8e350e2a2564966912512150016002887d02b50886420815b0a3a14ec4264009800a056c29d833f108214740c383e707ca25e4369839709ea1ed43b78835212a20a44b64005800a1c34146400582b614ec420851d030e00141f283e709ea1dbc3e1877b0ad612dc110873b0ad20e241da83d521064ed4842833b02a202c40998183012e00243db82510fae0f8a004c56d00120b2a3ebc3a904721844139473b836608822b4c87302b50b2e16581228ac70ea40aa83ef2706168437744e58b420fba1f1c15b11ee1394478400584420f8c778815b001200142b4856309d6139c4a380970852376c8ce8f1c851b0cfc146815a8ad721d40ad4451812e189219fc3e707ca056c42092eb107a11443b992bb0a7214743fe8551210211b419f81b310ed114619f81b3109d0cfe19f815b0a72210428e83e707ca4bac3fe85510ee620f445a92bb210211b449a433f82b621041f383e525d61ef441e8389076e4ef436383d4851b139c4b6422190de056e146815b12ea2194146885d127e056c4ba884104420cec19f85af0f761f7c291896684430a3411088e2867f0a3445f4221851a056c4ba8221121e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb42c288e104de081c259401f81ae1c6c46980810e2a01d41e3823f0736007c072910501fa0b9c1c082c524e24ccc2ba857b01a20d5c0d688e10c9a19444868f8f057e0fb490591370e39034611f894f1b55007e06b88d30e36020403a8715078e08fc1cd91710d7618cc31b86430c96191c4a687a51bae09bc01f821b12ce0d5c00f80d10cda19a44868f8f057e0fb4905898d0902262a486c90d209d259e99d91188103000c040882490bb20b442e49658c7e4a1a469c8d301ae0e6c76c83571189258e4db89c3139a3c9c4cc49619492284c4c6885f140124ce01d83f690bb49f442e44fd8d4e4b5a02ac05500d603f43ad892a80ab13f40bb839b111e01d41e3823f09aa01548828960803713f41e3823f073645c435d85c7227a24cc03a888f223247dc26a801b12c34ccc79e838090df03f443780751255257e318811292b7184c9254941928213521f0c5db02250b7e6eb839b05be0f824acd2e30ddd25561ab8234850f082414393110701254611f90c303fe25442614953912a060a4a8d2a10d01253e0f5864304dd1bb6105894281a308fc0ff86ed01a24a848a648e1847e0e6c470494d878e08fc1cd83810c86375a040c5f501010a1e160820b050d21260b488488cc31b643304403880616f426a427d8c3609f4856494b8a9a3aca4a4c5bd23e5251e2528114928b15d486049438d5e0cd24a0c4a50d6524fe7b290a292770dd41218333055f1a9c0894261894a0aba10bc21709a1007e0d683d9073649d472787f322ca036c130801f267101ce20280728b8746a4797833482d705ac2e142af8d4e0aba49cc647046924d63e28b9a89bf00b426f48e18f4a238413749338db6181c6eb492f80764882495c23f073649fc3d249218a1a248201cc23f20ba027401c8eee8acb15943b94129831a04a2494c1d71bce428a493c65d065218fa492c2730b3e09b2491d2a10c0d248628592f7070124761c8838f15ad24561cb8914923703b446b491989ce352a48ac5651079244e01d84369223153496648d38f02234c461490f93e2449452445ff848617fa428c3a110a12436523848114a1242e2e485bd086d12ee38084ba920f0edc1d88b62920b139c57c49038a5e1e1a47fc4e715d523f627584e715b512ee25d8224902b139c4c7474f89ce280a2fdc74f102a17ea47dc1c925b523de1a093ce91e71ab419a48f189d627f2425c54d109523be2758b7691d7147428b8ad291d347a465e48e79a9633148f48ad891cb48fc13848e38bb61962470c03f22cd237e4fd8a25130e49dc51548738ee642443dd887291b3236452c40d78a9e035c0dc48d9932e282c93b8a6491930d8c92448b3831a3a02340c8b3018e009206bc0d70a9a0e9c3408eb30d5a449c0b4864326c610242698e65094e236446446818d024d8c46287f986aa1fe2462c4e7138922f64f49125144508460c1807306aa0842340c0d70efa22f4462868091b70ed492a48d9874e03448b0814703411a064d186811361235e29d90de9183139c5c648a589ce31fa0b6c16d02d60092451c1d7211121ee8c08cc30cf232fa06bc8c31182035c9d4889b26c622943c088cd10f6228c469c4e714923c9c4f8487b90f6233e2738a1490f714e42738fff10f62922466c4e7147d229629986830292229400881671cca022c0c1861906921aca465c3b70ff638a440148c981a209ca340c9ab13421a044cf417f890205fa463ca3f09022922460d3630f02230c46088c589ce289452b872f1405230e2738a5891831e044618405114a13e427b845b0f762302461c8c30d22399480f88a491871e041ff88450f86230645d84e70fd22892452c3a7029245dc452440989f2102245fca2d14ca057452c48bb89ce295a3fbc5f302251e4e24093548f03139c4d546198ae20fda2fbc4e71449050e15c833881af050c85680d7074e1e4c2fb90ad0c36035c29884050806123c2318441087e0fac0e4802502c64b6a2fbd0ad1b6a46b430d8db501ae14c4247878108c614242fb4143917636d406b8147028622cc3fb840526c5181e30c860702251fde7188db502e2135445d817b01ae051c0a188b300e6172c3fb86a7117d22ce4598024917f035c1d3818b00e6080c193832b096638bc98181128fef38c427387f6917b146c28b8a569177058408048b98d5e1a9c8ab48b780623bf245ac3b7078231aa459d16123d500de01b83de8ce3129433848b189ce35e2457cfff19f122b60b48f2491530d540eb808925a5015e1c28056914f200c3e19254912b059c44a48a58342034606180d091470e9c0c5823f079621043088799043e168c34648a18c2242c244fc4e71add227669b8d310b6a32ea44dc611043d226611f826c912f139c5b54681867a1a0434e489582c600923fbca5914ae280c3fb8a149127139c6a44891874e3cea447c3c5266d0f5e1eb835124e52236379812c9117139c62c40d181a2009243ec15f10ef461c00746058c2e18140894875a32e3b3a234c34108d121ce1c591c5260921c61c7819a90df0b648b1486b8bb621ac97a4869a16e16d2432c715259921763b3908a909f42a43b89124909b150c8ad48418db6440a375caff09522bb2002c0050dd5177600285dc821f0014087400f800a003a2b7c0050add1ca600287288fb742448928d708f07148434093188f03184c06b8e3487c7) (ReplayFast.packedGroup 6 0x2bdc28f896d15fa0b7c21d8aee92db0d2415c816906322a4a135c26b07a91e7e3c381ab14fa1be41a1875d03fa2a4a3c3c20f15210afe4b6879f195230743c38c7519520edc1a082be8f0f1e1c63483a50572327c5e2835d09d2323c550c39d07ed1e1e1db878718392a7e0d58ace952306ac581479f92da0a9c632879f1e4e314a547c1ab14f9048e36a8189211a1ec41ff8693024525b64b68a8f183a2a446348a9587da2492548c1ab156e31d405d8769193d2a3e15381ab154e2cc45478c2707da22a2547cc5b23d21d948489230950b1c341d2888921aa1bbc27b81cf11c3238438146578a9a2224386870305c21a8c11283310dde165432b496d8e1a449c45482a7124b329426e8c9e9153318426e8c5a87db1c341f64859844a39921f6c85907d91e7e1538b308f0f0d0c15fc1ab085e2ada03ac8890e1a0afc34786ab00e91d5e66c91e91ae91cee8928d728c7b0a9c64b414583562b52021c355008605143cf456d8e7625b227fc5470712149c1db85af279e0aac10087bb0172047c84885dd034d13d61c481c1038624b43ce856c83cb0dd427a4195875208fc13790b1079e1b6471081e5032a18f431d875709fe1e1a0cec38f033a19f48de466989ba35320ecc1fd1cde19a41a781d89003020c01241d981f203dc0ec80248ed31c2c3b4819c808708fc021470b827a20022e3c3cd20d6496c2e3870a829705140a58024900319f4400473d82a23be2302c93f1801010e4548042802f08fc1e783a9002e042407c8e152162249442086050e7a082c2bb4a83869e48ba537c38514cb0d0c9a8456983ca15a4888493f83ae0d5449f4a5f868210ba52ecb41193e31a41a191e9214a208a52dc1450049294e61b80bb15a929461a0830694974c141ea83b3168129060e081c30f611e266c891e919d90e4633d83910f111fae25087eb20d91c9e1db8727250128d628f82de804f0e9401349298f5e4d4a470c5bd0cad127e2a381890daa127c22d4819a5fa14523dac3a10f6920462a383b50d320d0438e92a301ca20fc422829f0f5e1f0c0f78f3706250c361e6830d0e12163c35286ab0c620f8432f458b83ae428c494858b1ec9123640c876481d3149c1db8807017202d42d782010f7642448468f0501d10f5e379830c87371804112431b88621d941db8f19085d0b7e36a84a10919045e11f83c707361b5c388871b10221844378811710da46fc27f88e105be4a7c3e5831b07ad1136236844c944f4b7c945420f8e1a083a50bc283086128561c783bc940b1bcc38549f38a4e4ed2074d19121020ffc08f80e90d3221f24efc559209521d634c8874938f0394788475b8eb60a7a4e1c5c523520a7a087c11f021d223619d85148c1319ec1a185b285c7146c3a542bf8e1a222415f857105c501d635286f3066201d2171c63505c5083e4448639259a223427b8609041e195a448c68f11221bca38bc5370e2e20c2448c5a30b2a22424d6c98f086227724c8c6d9079e388411f83a1101a4a2407b811d03963eec6e642b590da204444481cf09ee18d415a40d78902035a4b5c24512d525e61ba836705ed25de4ea8431130d1f9e3f38994910f197432c86110e411bae78286ea84a71f5c1c58e2d0616094c74c47e987160edc3f483e50f7a42344168887277925d61db83b51715110e22181d487cf42a4415909107cd25ce5518ecf1859127e24f87d292e30e1c1c289d092df1ff42cf46378c6e446a119c1fd046525b6846909123220f6c0a88e6892d70f2c8a8496992f602ec4cd496781ee03e4012486783fa219c10340d1806203424aac05714dd25463868910929f167c4a6ca7717261744595492b8a9a08941344287876e10ba113c28715b104a636b83cb047e0ea43788017019202fc07c8025025205aa08bc39f237e0f1c11f886d0f321bc4308892b0f96089c08b492b8c22408248ec01702121bc20adc3970a32056a432c54d10c9246e94691d8921b449467149078e2a449a471c53721a220c2469c5370a722e5245bd1a9275d22863068bbe912309c408bc1170cbd171e2e38e0a842f085c267462995e64494540400f8c52003a442d31f130121be4cb80bb13c9167e29b8830838f14640e3430787760c1a2c1c6d30b0503662cf80d89063146465647a58c1a238a176c2ed116d1e7e1d0929c8f2f0d54448416382c622121e2c3c5106104fe169813e8ea70ed448346f18752228235dc01b036119a611f82068a0f2ac428340a38796028a2d9c3890b650aae1da82aa8ca314e43a9464b87421e5a242c3b3076e0ed45a24443a10e3ffa1f6c70d11120e9415f81cf09f21bbc3048331044a377a173c2e71a5e120c69142e7890a120469242bf874a073c3784287886230ea0b7c6110572228c0eb834706de090c0b783330d5e073a10dc5370a762da206bc3bf1235035634c824a81030ec42174075874a1a1437740438396428a01fc443277d00de0f68043007e0f7a01ac035006d01569bd891d2305007e61c819a8037035c1cd88d3003e01d491c81ad111e020402a801a81030f1c11f886f2232004416c892a803f035c4698081003d034611f828681031e7c11f83c7228a191c1cd861304de01d40409163052e41744aa84b281031e7c06a839b047e184c1378075078e1aec4a884b2803f035c4698075078e08fc1cd8081003e0d340b481ad1082)) (q (ReplayFast.packedGroup 6 0x32046a88b6f060a2b5218cc4e91a510c162a391e917ca0c143b242b185620d0c18c86931732148c2b346938a8e16bc52e87bb0f7a0c143b391e9180d0c66158934314fa2adc1a1838d04d60d3c54942b19606365c65483430cfa13749868d9d18260ac40b4834f06311a3e386820f224e249226cc1691c6a118c0e4850906660ce426c834f1b71195e2ef863788de08da22dc6370cae0a9c22d4657854e354231bc70d224e0a9c30246279c6a072438346058cd2351a2b1cd7509ba35ea29accff001e344228fcd51001e360227fcab710be327a23fcae515de11fc56e447b854e2f12182c3c321224234840919101ca054496c8ea3060911e62a3847888b72dbc227cf271a7d10761538ab683ef1a0c0fb43f9826e21f21f1c5410efd0ef61a18bce8637185448143058796219a16dd1f1067100de1d58533256600da16bc61116a62c64144c3491146075c428812d854609040a540e9801e076c096816f01d231d46348c9f09ba32941f68875195103a614482bf05b61b541da81871e4e13d468a834101d10a261d486110e1a2224417886d09ee0a240e7863511c10a2666f8ce7224a13743b98ced0ece27cc05882d7179d05be096816f193e0a246cb8305057d05be144832d076a061c18d8ca9193631a421d8a35194a2f140b4816e86370afc16d83059e4e123428789f3026602c430242db9b1e44943b987670a1e27cc09980b1127e304a15fccf11e4e337a144c6110e1a22241e6912700ea20bc4368ced18d2337c27b868f0a8210ec38486f30c3e0b6a141c7f304861a0c030412d83562b1455b8a7d03562bdc1d98611025a21b47f4867315de10ec0768283159e384c26e8afd07da2c0c313869909521f7441f847d0e6a1b4432f42838c220d2422c83f683b70b1c00782bf25ba0a240ed8283055a0c6c5d242ad858e21b42af83a90c222d845cc8769016209c413984dd0b460dbc1668b9e850721b433986110506327c42f8c7485070e141418d171b0a44943b987670f4627cc83892b88507217c8f482831a29076e16392dd0356076c13d8a7c83b706ac56782b3105e2adc163886d0abe13dc27c861107524b745778a7d08764adc57e86570c3e2a4c2a280ed0ce60e1416b80c9017e22540ed82ad059a0b6e2ca865f08fa074a0edc1cd03b60b6c11287a109b21f641fc847a85af09c413981db06de0b32115c22b14950a2616382bf25ba003c0d582d7058e4b74182838516c22d0414487bb14950c6e16392dd070a2d845a08b9905121e8438543058e1a2e9216bc70d18560e141d48611031209ec4038a4b01621eec3de82730ece08e48f48d970daa0c2c27a80e918e909ee0c48385159e2adc58182b30d32151c95183bd107e09ec49442bf801e0afc16b831b17320c14893836d89ba2e7a18dc82f09ee0b1c43684f90c220ea44ac836d06364a2c1f1845b0f750f8e1638795194a12343c4431b8636304a1b6c82f058e21b42af861111210c6e163855f012a0d3c413868d0cca1a3c6cb896509d235aa16bc00f057e1c3416b830596320afc5d28095069e0d0c293830502d2060c0998200860b1e545cf42d78a4e061c17f8385075218441da82d70daa151c1a188071496080415580b1016a02e43dd813504e6424411c90810f62014c0e187290ec21e540af42d78e1a0e1465483431d0a292a15fc1ab14fa06ac55b82c707521844096886d12b2157c15f8a930c2225942b142bf95ee449c0b2c4dd15f904b60d5870d1606048e7938aee81030db41ba82bd0609003e00782bf010230c40d586f916620d040918c650a8e0f8c408412392a222a2040c2bf001e0594096812301010b3e75592a281032d841a0808116c1048e09680bb05ae0b3c05d82df074a10c43b2909123224204029908d076a0e1c21792811c06048c11c928d1a2e0db4274835d1542342216fc2cf19650b5e09682df06820b5a16fc4310eca42441da8d210e1a0b7c5ec412d951e2a7c09683870356384c970428787fe1074422412d850e0e940d58b0312a21c3431c812d03522bf457785bd0b9610ec32e829f08fa126c0728add0f1629f2143c1ab1589059616392dd02ca30c40d58aa7050e31945988385265e204414a875c850f2544598831518c1059616392dd02ca0a1c0b282c725ba0b5c5d280bb0a4e0b1c96e8b6117220acc21d84310e1a4b3427b812d0d220f3c31c87650ed61eac3ea935303de0a741b381a921aa16f42fa865d08fa113a16fd2cd0a6a069c0728637101a0d9c0d4c889025a4b3427b81c482cb05940d58acf144e29f20b2ca8f058e4b7405181ab1525028e0d58acf16060acc4a8870d111204b457e92cd035213dc072880d0c6e0d9c0e2400f857e0b7c28f800f0146309c59887b71769028e1079343014610ba09ccf251e724aac348820b0dfe187c15092e9048e052c0e7829881470cec1e5820f06362d4c58c83a5057202540fe8e6f01464bd418c835d0b9e08b42eb8165004a1ac498882451081003e36a82df0a4e06ac99886f9041e4d0c13c878711f22cc42a3879525160d0c15587bb09fe08044039091211a10ec09c8135027a02d484083ff0fa6014c349800e8f0f0b7c1a1820f268610ba28fc20f0a3e33c46cb8c1307962ab40fe8d6b0b9e136c6ce451f858e304c04a834f03fa11bc11642df83564cc410793430f0e29f42a3879f158a) (q (ReplayFast.packedGroup 6 0x4a637b81290b5e0e243dd87bd21221e8c8408b5325722d820a2c36f06ea0d3c197400f8366002c00780a3a4d21e62007c00b001e03a40518be482470dbc1a4816922ee173c49d820d22c1028e00780a300162c64074c611114602541aa82830d6d028e05181ab00ea03a457288751a21028e005800f058e184414480a302de2fe205bc3850d324ae441c92a2801f002c007891d25ba1bc40588799039a06ac09180b714fa2d4c5b08769173102de0d58075016e2b1416f8cd8816f01d41c285470dee13cc5678af70d320acc33e91f52545003e0078b6f028a2e1a007c00f0ee61d9c05b400f80ea420400780e90e76325a030c11300c2081205bc1ab016e03a43ab8ae4828b076c5a9412994fa09ec56240a381462dba05bcd47198247a456a40b38a8e285203ac0b300ea02dc0d98d50816f002c30881ab07521c34436882f09ee06cc6a384dd1a9a0fb405b80b102472b5467f8d4725ba067466040b784e209cc2d1836f0d7102ce03a81b31aa21c346a391270cd101d603a800b075202cc067861b216207845d28d211b1e32a40d5834116060e2411540b380ea36841e8800b016602dc5d28d811a42149c074834105961bc205bc3d100161c34436882f0ce613dc96680b701d234446ba84dd055235ec1f68cd8816f002c386886d111218441568b53039e18d454240b3801606ac1e88a7d16062b9438680e91d2620ba03ac0750712002c1d480b3016e033c30d90ad0a5e48d424a81e102520dd41b78243174a32a46c784d902d208ac357833b066502de0058129016e215c6c040b380ea0e2400583a90166033c30d81e121622e946548d8f04560d0c15f8e9f182502ce2b180b3016f0f4407480a28167247400540a387a2002c5c381db05ad01d603a800b02aa06ac738407587a206ac5728b0314fa083c074400f9a7e03b4640400b81460e9400781e127ba002c61b8c6503562a9c03a8c3110ea2cc203ac00b001e028c1d281e118ca316c26e8c6118a60d240b48b31028a3c9c60e400b80ea028c1d2800f21ce1a0c342860f092a4f740058b6f1a8e13746a68d3f1e4e320426182630cb2240c2de85c1115a0a7c4e38cfe8017048c1c980750146003c00580b3016e2d8434c81d50f76423416740b7869205a40a282a7168102ce25b8075016e02cc43a8d168167028c1d2800f00ea1b540c383b70c1e13d4153839321ce1a0c342849510ea02cc63a83d509862f6419d82630cb2025403040b780ea028c007834902d2051405b8c9f1e4e361205bc0a3001e0d240b48145072601d41d28523016e11ea0a2c3a521ce1a0c342860f09861bb41318902816f05a41a482b922ee0edc04a835d016e1d9477c8198816f42440f287232102080c07280cb23d60092059c52307261eec3de90910ece42048c893b50332014c05b80b307f1002e03a81230726028c1d2800f0c1e078415881451e861ad41ff800b107a21143b387c303aa345c2918de085630db45cc414580ea028c0a28c07054e1edc64f414580ea028c15384dd194a1edc6064123801e4f740a2807501460e9400790e70d061a140918a9f03560a9c53e8ab702cb130c408412380ea028c0d58af714fa05944b68123156d05960d5816480eb028c1d2800f03c2183c6cb81ab1606148c9ee8d510a5e439c3418685092a2e949a180751a420d0476793cf0f7602c48488463065a10fc15381a7120613f407284c3274e0a7a03ac0a3074a003c0f08d9727ba354424a82b9069213746ce917702d20ac406592ab00e90ac69ee83a503c23544307852f08c610fc15389030dda32a203ac2a71951003e03a8c4d0366003c61b4075836613fc03a8cff16de0ac46a886991a6a151c1dd81ab15aa294c29384310eca1dac848908d0faa420437f8d3f08761132158c0a307da181209cc1a90b960a7a03ac4ff16de34d40d58ad501460d2403a8d510786151c15c83a508621d94848908d034a42040a880e5056232041e58138889f113c6a84285907a1dcc14244ff8356003c5728b8709fe14d41a092f1001e028c28f83ed0ac513fe051800f00ea147c5fc87b70c7913f654a8ca8814706cc05184fd03562a9c6138c3709fe319494587bd0ece47a462d44ff8e1a140c3398c5b05521374618912718c113f661b800f189912d641e92fa88b7270c205430f81ee4ba216ec365061d0ac68489112814706cc051419d85660672051c1ab05624b740518cc119662b1467382dd18d2116c6788699011e2d4a22dc70d1222137467642dd854e3302051c38d05624b740d580a308b6351c6a88b6f15aa33fc33e813d05661a6416e90e50f41116e05182b1035612d422d84f389e64a2c51387bd24f6345a279cd2110be365a25acacf14fa289c58140a38e1a12d40518d471902244433440a3896a0ac40d580a30e1a13cc5a08b9912220db2279c4f312a213fc63a44f391121c34279860f092a140c0f092e306c6189c05884fd1a2e0c546c844fd8ed2137468e44f3801e158a051c6f725ba29f455b80a3152512d60d59331071a0ac496e823b054e351c5b78ad519fe19f4291813d07760acc16e87a10f4e1ec43dc84f30969116e5b0885f17310c1697183630c4d0ac61588cc119ce0e1c5a9830519e20afc63484dd19da2f3c1e58095069e07f497a882109fa176c2614305841e0a9c63442b188b606ac34782b11a8e) (ReplayFast.packedGroup 6 0x9148f542e9a172043a0ddc4310fcd001e00381b304f606ec0038c8909ce230c7938a488563139c570427d89d63102121c10f034906ee0dd8006840b023440041bb83661e02074c39906a1001e00d827b000e081407481bb0a32035c2758d5f0ff22ffa0ddc51901ae09f2074c3b3036203a45d082a7165e06ac53d81bb0b3e2e3a074c2a7165e03a458b4205803609ec0038b6d0a32035c69e4007803606c4003827b170a34cc1df81ab15c60e241028d7d0fb60f92102c2a7189603a45fb410185623502033cadf1e4e2ba200dc01b048609ec080820500ce0ba422886ba893f346443a8d9888a3146406b83bf08a216dc2738d870fd2176a228c4eb09ce23fc68984d91ab90ba6883937b0a32035c1538c5505d21fa42db8c5685d32a8c1df8c2d068213ac2288c3e80cf0fb417486bb0c22019c1d2851901ae0efc8bb88ff0bb60e2424689f30a1e02c409982730482458444a808327561892174c51901ae0a9c141c4e7189d081614181ab0409040600d824304f6001c17484f504f6127c080856306bf139c1af45638ff2139c5fa41018b6e040413d44f587da127e4588f27113d0d7e2758d5685d306ac46642b195a217446194243800e09ec00d8243056214ec17484e715a6056c84891251a750ba62738d308563224c1f685ba850706ac35d4243835617da00dc27b000e225c15882830036090c17483b309d60d7c0dd859f11de1fe458941bb87420e2c3fe8803037621721afca730ff2299a174c2a707164da43f48b350b6e2c8c0ea87c10fca253a121c00704f6225c00d82b105064da41d9917714ea1fa45c585b716b60d0408393cf0bea02c41538b2907421aec03388a104e60fcc121885922c10b3e1538b2885630a0c1538b3309d62dfc3fc8b1a85070fb49a687bf038e230200dc1ab00364dd213ec2a718a101b61cb8564800f01b4141827b0562001c1df827d07160d7c27a427d89ce364a003c1b1092a0e9487381e10c1e127c91a80cf01d209c4167824104fa0ba404b811b000e060a24fc66909e90ac60369370855b0a9c4ed40739e4e3492036c563050609ec2a7806d00e61c8415682b088f703b452742b18cd2176c23d84e70fd2361a156c3a10d7612543099235055a3a3a039c27b0506158c03691770b6e01cc08083a10d76184c91a80cf0bfe019c4509161044a3994167410182024dec1df853b0562069c892908311fe19bc3de84e70ece255c0878d8685634dec1df9091054e0f94108c4e718b9048e27389dc8203146c28e82b080e716dc8bb83a30a62386c0d581490202068406280d3112a4d8c8bb821080db0e9430790e70d0a45dc302849f0d7648d406780e904e2019c8b08241024609f4036923f05d22254041935f00e5127e1f6861b0a5e183c10284950cd223fc2ed8389091a066c05884631c6a10e421f849f12061eec279866f854e25ca334cf27054e18f62738c5e8c37147428b8afb1e4e2baa302c1ab003608122edc4e71b11158e141827b0ac616ee27385af9a763c9c6a54563850609ec1f6856307421aec3099235019e17fc03388a1059e08948bb8e6522c1158e29a91250ee642443b3882d0bee06ac1978c391126425441487d7186914d62738d3a8423024c20282111cc90bc61b78363246a1aea141c28304f50b3e16f86ba85070a0c0d88b6d054e2c5c1678b2e850745dc17888970a6a158c1d09235003a033c45082df0482090c87f8e65044a0a0a2b3c4e716590bc644b83a521ce14d42b19235003a0b7c12082f103c60ba404b89528ac7139c1538b2c8a6b006c9ab451f8a3a145c53c44fd905620d48488739034a1cf47b044f589ce360a23dc51b0a2e361a13dc27b09ce319a13dc27b08f613f429d851b114a0ed43f4838b07ca139c8489083034e138427a851e8a470d04312451f87162acc6518909193a043c2db87670d7a31c227ac4e7035627c2087c053021e066223dc47b04f706cc13d447b89fa11ec2738ca088f711ec27084e7193911ee27a88a482a714ec848908d231e420c0d392bb279e08040a9846d08f513d61f69177074a13ac2738c8b1946147c27a93b102920f7c873816301a6123c37a81830d0639941a4890b0d65147e27384eb191627c40d58097156621d4638834902d2060c0999085040213fe3b286c721c913f62738b3e89eb147428b8ab289e70d240b486af066a173426a44d98682025c282447b805e17721a8c3511db111361d28e7487f30e940f0436d8af6476a162c66f05890cce9eb909515350cbe2738ad285c71a6c50e42dfa47e007216bd08d0fad0b3e0eb801c857f13842738af485630a9c55442ad8cbe090c2dd863e851314e429b8af285070e841e8854f0c26125491a8243050618fc2dd87210cbd0a0e3908e8e84f7139c4f842558ece20b46f082e28457146c3f4420589ce0a9c4ee4203868226ea0f5c4eb09ce359a0f2c4e10361076e27086ba833b12cc00e416f8a521b4c3eb810704aa4f3a0aac365241905167ae84191ead04a66d69220816714943924075a616417a033c0c9161d003e03d832e8017002c1d4800f215a007491a84950486019c0e7923f0baa383c2e28097086d019e005800f003a184424a8047019e0ea491a8241047242b42d181cd0ce642c49ee807503d606ac04a811b01ca2154082933100ce051496e812919822b5467f80b316dd)))) (q (q (ReplayFast.packedGroup 6 0x98c43a84eb195e332c5568bcc83270e2428e83b50a760314153827b027233a40e181c10ece0ccc3de86cd2609054e1c483b50a7642448468153034e1bf4236819284bf097c35c84e715c21aec2cf8aea87b72ba42cf8af284c70a9c13d425f876a1ae436885172712148c8488263212242343078495076a14ec09c8afb0f2a1bf41ed8af50c3e194412f86588da31b4435c83b50a7615442738523076a14ec848908d034e1bb4131c26315651bb6575846d25762bec09c872f15f1064e1da853b2106064c0d346d18d721aee1da88a68d7303142738ac28913075455e419380a612243f0875123ce064a298c69103de121a011c02327a216fc35c853109ce2e0c2cf8b8c8d7316fc2738b2d17062e741db86a9868610ba31ec59f14ed008e28f85bf0046139c596863d0cd30a9c59f463d82722e6c9cc884b0cf61ccc5af40238b7e125428f93d10f7e0edc2738b15012a008c08d45c19be24f522dfc0c50b7b139c5a84563827a30d48f48c1e827b10c42b18d31027a32ea298c7fd0a6216ee3b38f40827320341b381388a6b183c38686390cb514c63fe88030ece1f0c8f48057054e2d7c58a8beb167d148e3dd92548257053c0c6812a89fb21bc52344d9867a05ba20ac52f0c1e1a4420a439d93d212a45114393869e4b421afcc5f1a3635e41d8833d085d0c6e240824a86170b542f942bf8ffa1d9c1538a708507070484a4263a24a2baa108c9db054e288a062c2c7018a1384003420789c22cba0e0c82b106a424439c81c083f31d9c0a641c38a360ed429d87d7029a07e20e0c1a5029b42443698189034e290408740f786aa0ae40fe8e6f20564cd401280f7048a081a07cc3a306aa03e4018922481f30d541d182b91cde1aec815814d0049031607c81ab03ca23141aa80f9018a4d8c2ef839d07ee077493641a1915e350a062d17702920e8c70d85310342031406988950112060a07cc0f90ace03e40e181c112a203e43bf81c103861f7c15f866f0eae21d431e41c189c2222a07cc1c127a207040e18211273245dc4a882bf0ea61e0407c934d050610c42178765211a1b1c9de40f9874a183c18d852f21ce125426c868301f2130c06582630cb2118c0e785bf12910afe1d283490dae1b4414c868305724444912902b079605a437686b885071d4c5b18a5f171508463ef88968383070410883870a76070c1d286d7057e25442738afb10b6110c8418acd02a20d2436887b7050508460e187df065d070627381c1038613f41c983a50a3a0c2c1a9853b0dae216c841908102a2039429184d909fe0d7c1088d0e89ff0ed421884ff085d148e46287b7119d13f61c981c109ce070c1d2851d061621d41a9c3b503d6296404b862506821cd45568722861718e438687050352172c2de85c085071cf40c141398c721c3409c87048383070c27387df144a1f7c9a784e11a8a45dc29d81c11a6210c43b387fd106234ea0e0c4d9015e03e41f5802482a714ec28e88cb0aa20ed40a981c10615084604b83490da2060a0e1c1c30ace070c9c4821106a60a0c4bf8aab03661fa454e428386a608440e1938909fa0a0c3f48c5e85074e240e1821106a613f41da853b122a01b424881a70ffa154431e92bb08da0a0a27ec123036619ba1a9c21103864e243bf812306a619bc1da83970a7609f404b8625067613f436686e2893f13f474c4491872e1d9c4168ebf0331084610881c383864f440e1935d03864e242e884e713562e0c0d98b6b09221fa45ce4491892a4e642758b79012e12420e1c49f03864e2440a890503660cbc27387e915f5127e0e1853b11fa205404b88ff057e241418082b1093612462db854d04d21a8c48581e9078f153413489110c7216ea174d1850e3a0ba41ff434b87fe46441ed8691116d070e0e1834b117606cc44984e709d6127c6b28aad18110d2e0e1839327121744273834b220e0f1c24887e903d512461da853b012e189419d84fd0f150f1e16389191a624d3c9b9809722ee14d41e387730ef220b4421885321290f1e9a78491126e4644840810f01ca1d9408d908d0196419c1ed82090de90d2e16381b3078e231446188790cd20d2c46741c38726070c1a988bb11260ed427384e109d6364c6b285b7012e148c68c41c3a712139c2e886d3058e0e4c29d81890d520ed43eb9091034a069c072880d04721ec40e1810f0ece1dbc3de883707aa1e2e36690948d530d4c31c8d31144a4d3c9b984950b6e153448882690d461aa40f485bb920219642ec85ba86a70e641a98ee48f13043c8c8478782960bca3bfc4e715491cf615c83490e7909f6273827c8eaf139c617473d8da2462239dd09527ae29a239ac4e718151c8e2738d1a8e173ffc5ce46f989ce2d7a37ac4e719f5170614f8d070cb908568fb82150b8210da368c2b920561aec0a546bd8a76234a35dc18f12d51ae69888da28407080c4de46b795120d045454693935a28fa113c2271a711a3e4bb8a208cdf139c61a4669872e1a647e391850e3a1d94087414387064dec1c381e1155503061058142815f091407b8441018202ba30dd1f71dba172c26a45bb879e1c0435185ba863715c42b9831a8c0b43bc8ff45db89f24a3a2ddc2d51b5515969ce8dd88ac70e4c28e819889eb250426844d9892a0e9430790e70d0a1a0c2618263053e19642e081ce88a308fc1d08fba86a3) (ReplayFast.packedGroup 6 0x8e036805500a2008c06281f111761cbc3a7406d80aa01440628101070e146c1da853b02a620ac41a88370fca1f0c2a8930500da18943aa41538a361b7c3f488be827b01440f2410180aa01440118101021b139c5244101821a1eec8489125020104361c393050676031445d9363118a00dc5ea4101870e4244846908302a2139c52c89f108864ef4467869107262712036d2551415015e4d8822b136501563c080518356008e02a80570436043428e802301ca031444b85630eca1d9c3b790910ffa20dc84081a70aa2089c1dd83bf00a201b40808481113901460288c7c80db083c37a40558a9e06e40b78057043604340c3802301ca031409e805504a201b40a98c351a9234ec63f86d3077e449411d90910ef242741b04251818a015c086802301ca015412881e10a3a21ec12a889324ee1b8c41584e1212235140d3884b077633ea12ac057018a081a128c51d030e031436a83c321021dcc8488767105a007c12891e9186a352484e90fb0dc9094665f8491198507866a98d4b24ee331209ec0e5018a09440f08143034e1dcc3b388e7027a3c9c47485ae84a31254128853512310946297860f0a3a420438e87730ef21a449a793730cde1d9c42193d5257602c430f84630cb210a48f9420789ce32fa0b7c057112d054e8f492770eca320c8488e2480db14ec65f8cc304f601b4712414387860efc642413d84f647a463f410d865e015e2a781b90286008c02b810d0a7603941da81a721221eec3b9851d26aa031409e925518421204611413d876a208c19d8767018a10c492a8cd51792120c04a8657198d043629d80e5076a069c84887bb021a49540a9410d876a0e2429d80e5034e42443dd87730ece421428e93b5005e02c49aa818704aa09446f0825724aa031408684e719d1043623e852f0c1e118c21c846f1d1604343ce87b31ea60484256842100fe1d0c0a040578ace050c0b78057059e0a9c2e04057857e04f45948b2b0b3e200c3e1805704c62c8c4258206827b0afc28e8301060a0d4c09e87bd0ece20b421887c5171104f602b813d155a2c442e88b1a860b2544107813d07620cf421784e1170904f65ad813d16b90c06062813901764d3215fc0c5060a434425f416f82de0afc2b341e1892a183c386888903c2140c1b192e30212189a15fc4e70cd105be0a1816f092a18e431e851d0b7e0afc3de8767105a47a449a42bf892a18e431e85bf00ae4e649ae884b24ee2d7a0b7c0c502de2c8413185bb0f79098e0628333164105be2df82bf0f761ef4846851d0ece4ed405891e9092a1efc385939902de4ef437c8169082905be3b391e9210a20b41c4851d030e1efc5cd8263076e05bc39d42bfa5161efa12ac51d04a9098e3b391c523d22e6a0a1c1430046098c29d80e5076a069c84887fb0f76031415f859f24aa2b0215fc0c524aa2afa131c14314d229d413182bf14ea03145368a770a6e167c1808803041e1f0c4aa4263828603141af4143a20e008c07280c527a214ec1da81a721221eec24486f70286194492a82628ca31eec24a86390c7a49541f28ac6891314ec07283b5034e42443dd84890ca22aac54c8f27154519461538abb251609ea244c53b01ca0ed40d390910f76031424492551535122629d83b5034e42443dd80c524aa14ec1da81a721221eec1c3877910862b2454384892576187c410463d8c1e1c3432d40238a9e008c0dc42d18176274a11cc7650ece18949e3416f85a205ba06bccbb01ae09ea0e1c1c318f244943b892c6838714740e18238820304046974227844e34e44718d4280e701cc63c4625a122423442345c1963e04f459e42bf94d60afc31e42cf859e2cea291cc871ab63c9c6aa406780ce2aba28bc27b1e4e2b0227fc51901ad13662758cc686a74e44062835309b225342cf87fd0ece20b421887c5166513662758b74860329a453a8a77060229fa1a9c35314d904e609c835f276a1d9c3de87fd097e13642cf928b172913664ba9254897f2d342cf8b4e86bf29b453a8a8114ee1c5c945435396422d342e88b5486674a2c59a4305964210c45a64263818a098c54d427d8e5e324212fc4eb0d9a1b8c668423989d631e209ec8e3086104e628e851914e9008e062802311d6225c2738ad3186a04e4698813d0ece1ff42cf8d3a827330d40628495027231fc11c8d27012e34ec89287730ece170211ccd3b03870efc076848311ad04e624a8cbf0a7634ec0e18d27012e046c05888710eca1d9c3b79091211a1ff441b8551108e352c09c92c71a91070e208934e80a344942cf8c7a8047008c12f805102a60e241da83430c4a025c13e419390e644920a9c0c509ce3092028c25f076a064c273805102a60a9c0e184ff076a08e20a9c3b502a60a9c0e1c6a91929054e1c483b50312054c1a98639027213620a9c2ff067a070c1af842f027235da028c51d076a14ec2238051054e1e5492a84eb02a61eea11cc52304f214741da853b2122423484186fb097e495427581538f82054c9b24051892a139c0628051054e14741da8ca30e5e0d0c65093cf0c1e1c340f08503111202c41824051818a0ccc4068639027208e414f868b00a213663978d19129613846c9405183de0e241da818905fe0acc19e8057090e18943dd86c30d7e014478987b086670e241a941c387120acc26c419384be0314273819319d6)) (q (ReplayFast.packedGroup 6 0x9ec29d80070046025c28e83890a0a139c27086cd03e201b414181ce80e702e4003804f00361474011854f01aa13840f8807301ad0356162801b009e02e413d80230c22001c28e854f00e60354058926904e103569da8765091a424448640b9800e006c04b804f028601ac27385af18fd01ae1a18504809f06cc03580070a3a013c09182c516aa1fa45ab404f8046006c035854f0e420b1c036804f000d01b64ad819c809f1af40368b73166e2dc45b38b69009e056a036c6bd0a3a121405c860900da1542035c1b300d60354091c2c516910356011806b00360b1413d854f169e2d5c03981c7169901ae00382c700361474011854f00e601ac5b98b3716ce2da41e0817e80d70b1c0118611075201aa039c3a90936439c0ce855f25c6177c31f888680d7006c24d8023012e001c0c88139016209cc138811b0482041403591ab0965006e2758023003601cc11f80070a3a06cc4c8880d0246039406a853b026a32e46688389076a4d4427381c104bd04d61c784e71a4e14ec1da8a6481ab2d945a58b7f01aa13841d88b7b10962d6200dc073036604d429d800709d614740d481f3038609ec1df8239096e006c6688c6d19720e5c41182ab26b6054c0f5c1f90f79070e003807309d604d40d981a903e607ac125872f03863492125c00709d606cc1df82c718da34ac282809517e107ce0f982390b6e139c665423989c207c466641f389ce349c3978d6483d709f463c41a980e6008c09a84eb07521c3473a84e71aba322c27f8d56826b13ac2738b7882470ea4308870d12b206a2030c82700c1035e06b8cbc8173200c3e187fd105a42a4091925480e706cc03940b5a17a25ba039c4eb004601cc003851d0a9e04d439080b51a5a2e046b68389076a14ec39784e719a607041d08eb70d9a206205ac1eb000e147405c80b503e621d47ff8699126234ac48a8201872e0ba20f9cd0b0fd233d205ac0070a3a008c05c83c309c20b1c05a819d019e125474782f100121d6476141eb800e147401180b9078614e400083cb03b23914761822b0ff6082c10480b50aa2047493784d90902332209ac4eb004601cc11f80070a3a1bc448e802101621af409a8d2d170234341da88f6826b0a2c28e813503d621d434c82e7049507ae28e8cf51a0a08e49da413596ca1e145ac4073836601ca05ac4e1016a34ac498813c816b14743f480b51ab102e65b287e916fd01ce0f584eb0046001c16f90c903e601cc29184e103e202d413d862d199102d643a851d09c20e2429c86d5030e0d0c94593cf04020aac9a887bb016a02e409a805323be290443b41f396ca2ddc59c81c716e9001e0d58006839f338466d862d19e506561d980d4800f06cc003832e81ab495484d92c6800f001c0d9802311fa126c033938901aa08fc31c880d01ca4f4429d83b5034e1dcc41681950bbe240470785f50e96098a0cac3b50a76069c848822b02a6098a06ad3d1004623f4003849b00ce06cc06a81950ff20ed40e7872f02a607cc56041cf876a14ec5788ac701da29ba0cac0d5058a06740ca872f157e13fc560419595e203b413140d584f61cbc55c406787521844444870d067e1bbc32d865f09ee165431a85df039e044c3e5866506de1c1a003c1b3065e008c03380d50a32146c28f8007056208fc12a40d580ce23f401180d515921fe454b40d5804623f40338289000e08fc06a83a10fc6032491a83f681ab1fa41da8ac1158e0ac448e848101aa2af2003c3b500ce0b3c15a800703290a265408a6d09c21fa43fc81f114fe08ac051406791fa126c04b828900460e141a183050a32147c1da935101ca046c0678ae900ce1e54180430586860e1447e849b012e0a2401193d1076a4d4498284e701ca1eec3e0811b0fca033c2a883db0c4a2baa158c23f00420ac2180c3b524aa1eec11f8a27251a39141788aca859f0ed43dd9255058a065215ad091211a0ad43758628858b13840f842bf8692192a15acabb25022ad2131d39115ae2b9c53f879315e108ae309801d0456033c9194255958e2b9c1d09234832b29b428b8ac881031b641e780c91c4206544b385f50c2e0204001909e84a314a424841d38a8a074a07cc14901f106a638681a8845706742b042278e1a0ad20a1c3b5028503260648450800f12dc003421b8a760f8a08bd3dd022d083e13d8c6883e30b1c003412f825e0b120f2c3b90621054e1c583e4827b475c1f340c59f3a3d42011c023035a0314011813d09ce26ac50193db03ca4f7452b87c509c220ac0d8909102a62364432890e83cb4f6c29d86930ece1ff4463855082a714ec4158835212242343f29081257615442368a48827b06cc011405180d20852011c051004617da086c59b0d11015e0be83de8047008c028810d00ae04f435d8152827b014402b813c8047014402b802313b1054e2cf89da827b03144e8410d80ae01444cd405780ae054c02880c5027a236c3e087e50b3e043209ec13d0f821f942cf8a00827b0e1c15381d504f627e44dc8aad11e1015e0288153027a03140f2899f0a3226c402b8343054e19ec4ce869d109626820f2c05102a604f4062899f03ca0a9c945899d12a226ca0f2c7c10fca167c4d4416f89ce335a0a9c05100462332091c3b3168504062738ce480db2e242408b928047008c02885f680ab179c315843d1035008e01180510245) (q (ReplayFast.packedGroup 6 0xf3c134829d048e089206ec0dd0e4200d419d8067027e051a0b1c007146d051e003808118523684059c0b307a904fe08081b11096058206ec70d01ba02040038a07135e28645138a6281bb00d41a7810281a3177c081407f869e08c40f781a0806b019c0c8803500fe05d40bd80d101ba06a4003868b26163f8c80086cf20ea07ec111902d027e411206ec0d1006a01d2068c00700fe05d401a810103621c8406892dd03521ab404d85c309a9034600380350e4201fc033810103621a2c98580d103f61934323824f129630dc6318c5b1b424d6a068c00700fe00d4345930b01ba04040d887210a9a019c0a386ad02c603445f74163800e1a44048846f252a08bc12781ef184e30dc2438c3081bb00d403f80670136071c0e18c29260a02ce3de882d016501fe0bf807e80eb001c03a407f800e00d403f80758d1601d203fc007006a037403f86530d164c2c7aa904d084228da03fc0350e42019c03f414784d2058203fc0070d164c2c7aa9051084a01fa06ec0350e42019c08081b101ba05a40a3864d0ca617541e38160828f019c31b8103800e272206ec0070822060c0a3868b26163d547fb804d00fe414432685df23a6415c26f901480ff01fc8cd880f0b021c0482d85a907a611bc80a40d3a35a060a01ac0351886040a01ac03510fe04040d8864d043e034c0ba843525c61a3433281cc81a70b9401a864d043e191c3298067020206c42ef85d502c210a4069816702d205c410a875b07bd034e26a855f039100d60038067020206c40b1803502ea05ec1ef81c125ba06a40b5808901a6037400381a925ba48bc0b041c3800e2f920cac007032a29320e0c70d0386058c01a8067006e07020e6c76309a907060b081cd013a2664040806303821d740cf41cd82c208bc0f781fd0343001c0d041c382c61c3404d81a90385071e0038b188387001c08081b100ce4d9c4cc80812686070498287bb033e09ac2b6419f800e304a0b1c3ab0a6604040d8810305ca058c0c1819f0c1e123c873917d08c6157c47d41c1800e4c920d4c007077a2f920d0ca07145228640438486832b001c6fd8971135e27d40bf8e5882c3001c514816113c105fe0038a07068628a20b7c0071a520d0c6674161854e27d2033c1ad00cd056e0ad8c090cf62f320adc6790cfa2f42068c4e9180d030e0038a0714c2298c4d78a5510d20ffa05cc00724f102de00389f514c626bc8748a4c8167001c50380d114c1019e0d7800700ce02e45038a2914c226bc0b080b31485019e003808101720e9c0c58a07135e0d0c52685450efa226c53186730f321bc40e685a3018602dc0338a1882a7001c640844f16dd02e60038a29140e0d0c1c289af13ea001c1d980b882870f2c10491f1205504e62a081890da614843f541358c720f3c0fe834f10164df414e86ab048a21ac16a41239a3e0c545d14101835e0402085c00714c1040626e80d7800e295206ac007140d03462da8a548173396452640b58d2e0b8a051c007236d02060038a2880db001c6c7406b8f6a0dfc15f4067847e0f2c42084c3047e0f2c42090c5041603442c2826e804703944684007800e076c011405188f627da027c46123d500861b293d2803720740ac8189070a0cf415981e4802f22d464283b91a05001e0d98017000e019c027884b26e5001e00380178036025c011804f00ce18e424d80510aed001e003801b012e005c011804f076a141419d806b004214ec0ec8081021617f45e8406780ce008400380170046013c11f801b014601b41d087f9246a03540d080b91aa602d469c40b989c23ffc05c40d5907a210c85e87e51a6e167c6a040b98a76340467b8cfd0ada056a036c02100ce028c2a780230036126c3908017000e025c28e806d0172245c6558cc3198a1a642738200817314ec28e80b90786035c8548d011a6e350434c831a8173354c68190a90776035a051c007002e008c00d80970a3a0ed403585050682028c3fc8bdb0fd22f72051ccb50fd232da033c021000e005c011804f047e006c04b83cb03b2020403381e1040e147448d889280cf14740358bd30fd22f42010c023009e08fc01080a2802f06cc44b80670046013c00380170b7a0e8404086f91d9e1ef485e935c81030e8411f83490c9600c4333857c802f001c0338023009e08fc01080b9002e020425f8221168d02e600380670046013c00d851d123a1d4c37881230595019e033889680e74b2431d82cc80cf013c011806709ce006c04b8639093615dc0398051847e203431c83cf00a2177c48087a5086e1804495860480e7212c2708b9680cf019c00384e70a3a2e743f48b9a80cf008c00d80b9058e008c027823f0042001c0c886f1016204e2027c1b300e613840f8820703e2008c00d849b009e019c039827b01aa0efc00380970a0a0cec09a85df104e050c345810102de01b425d85810d8e1b34839414383e209ec27f84e719b904d60ce8bcb09fe2f22091c34126fe1fe45a340d580e613840f885bc8173126c03340738036013c039800709ce025c01181b30936019c03580d50171035e415883521221ce40d38e0d10e103566a4884f1a7502e627380b880d70ed403540b998fe1cbc65040738366008c027801b0936019c2738b3f16d606545cd404f8366013c00d854f00e61c8405c8143000e147401180d509c207c403680d681ab) (ReplayFast.packedGroup 6 0x1ae07c800b068601ac16f80f7067901ae07c83cb0676153c035884b0c7204d401182e9061e02940e382b91322150481582e502961f5c84881a7034a03940a8880d24b60d9c1bd91111b4d01ae1a183cb0676058407b82b90a36067c0e3874500d61f5c172416186760ef41af82c502c207640fe872b0fae05fa2a7c1ab01f114f6067858a856f1cc415b435f86860e9a0bfc34306bd00d601a81b881f3020407c8341097903e607c817e82c30d0c19940f98572040c0dc879701f2058229dc3650602174416745398a4e174405d837f08a20ec49e745378b2e167432f450f9ec2143a29ac21514a211421c2c83d10861c743b3882d0ef241643c440c384120f0c1c280c30279148e27084e707a90e46294839085c70ba405281c705c629440e1451f891e4494144451d81060254109451b868211ec28cc0f70149145e40982cc8a1f143c2464505854e123a281c223224a097a21ac435226103061e586af0181001e0038dfa877b001c1de447f800e11fa005c007001513fe0038dee82f3001c0bc4087800e021a27bc007267913c6003930a89db001c9a144eb800e4cc2274c0072641139e00392dc89c3001c6d044df800e380a26cc0071a391346003892c897f001c44044bd800e286225dc00713e912b60038c1c8923001c5a0448f800e329a246c0071afd122e0038b008913001c5214485800e13b2241c007091512060038c7488f7001c567446d800e344222fc0071a1111660038cfe88a3001c68f444f800e3482221c0071ac510f60038d748873001c5cc441d800e345a20ac0071a8d0f9e0038c9e87cb001c6ca43e3800e31821efc007173d0f6e0038d4c87a7001c6cd43c7800e36721e0c00716f90ee60038a7c8757001c5c343a9800e2d821d3c00716a50e4e0038b6e871f001c4d74385800e24f21bfc0071a9d0d960038d3486c3001c694435f800e309a1aec00719b10d4e0038ce6867f001c660433d800e33ba199c00719e10cbe00389e08637001c6184319800e318a188c00716610c160038c4c8603001c61b42f1800e316a174c00718190b9e0038bc485cb001c5da42e3800e2f6216fc00718210b5e0038aa6859f001c56a42cd800e2c0a165c00715b90b260038ae4858b001c56242b5800e2bda158c00713250a2e0038bf88513001c6c64283800e257213ec00715dd09ee0038d8484c7001c68a425f800e34fa12ac0071801093e0038a4c8497001c64b4243800e2ada11cc007194908be0038c9a8447001c6404221800e2e4210fc00719bd08560038ba28417001c6b44209800e3542103c007174908060038d8083f3001c6cf41f3800e298a0f8c007195107ae0038c6483cb001c6b041e1800e333a0edc007191d073e0038c44839b1a2c33841c18c1a4c52014c3b7005106863899126833b134486984d282d7001c0da8d4e825b1b6c36e81128247075c1d090a3025a489206ec3a106aa49d422c835d0bae0af42c240d18aba096412d8f788187001c6a891fb1a9d02960038a9280ab14fc36a81870a521f5c2e89091211a464484083ff25761a7c26087d3014a11c402a40b388e21f4a011c007004606d40058ced15fa366c1a180c28047008c0da80b3000e002c06880dd02d6048c0cac0071b4218220b5c0071b420d0c9988387160229f456786d30cf60b2415984f10f590376003800b01a203741a1816b032a2e8c0038541076a002c1c3882305561eec0a8909111da03945418c10832b001c1a190a9106e1f0c4118135163105ae003813515250376003800b01ba04e41538ca68273001c6fd860881bb001c20e40d1800e2d4c6778ac5076a15045288cb3054e083c09a816a816706d40118007001602cc068879516050346003934301a218246cf40d1800e0d0c34b80d08167001c9a18cf119de2b1416b9280804704e40598023000e03740038343036a2bf4061d0a9106e1f0c4118b9e8047001c09c80c3016606540da8b0118c6367c5d18343070a001c2a08d8d000e0ed44118e590f76329c848823f004620320cac139032a06d40038343215220dc3e1882309ba2e620cac007036a2a9c0038a7d032a001c24d84e315b906562a088db0e4a1eec6e89091019e067446880e5001105ae0d48147a6b6059a09cc007016604e40da8cee8273001c09c81b519d904e600380b3028e06d45a98007071205ac24a8cdf19b210ec09c8ce682d7001c2a083b5261642542d9882b106a06a48488739012a069c706815682cf0ed4294838910460aac0f587ba828f001c0da8ac481bb06d46cd40c3816606d40618007076e1e5457e86091b3503468fd808f1745030e00383b719da247c6778ac50d2e14fc9408727107a210c3b3877916a60e5c29483b704861c72059c007036a002a02bc32d11a100de01b805680ff06bc01a40578b0241443639072806f19cc35f85810d9a414a01ac00700ce04040d88035067605f40bb818101ba00dc02b807f01a2030c61493430165034600384110bbe0d6417f80d126163f8c8008fcd1ec5034625e842909a9030e00383191a8d015e06e803500ae030c22f92b08187034401bc007006e01fc06e8147261641d436180c2828f00dc345407f820206c403380dd1222065404040378a66037429e92e30756157c0e28101036200d40bb92b10b361a34252818b25b619840338037030201fc081413f8a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec7d4405580aa05bc03381b51475019e3af816e80ab076c03389d703c20edc02a8a310a861bec84687d70415015634881e100ce076c1db86d502de275c51889a50a860a9c0c489eb03ca08ec29487d700aa094c848908d0362088c84091910dfa1524072847102a2187c85a87d323524c1a0f0c2b303b628e20e7c3470ad5019e0f082c703b60acc51c83b700ce073a0f0c1db134a0c1c0f08222860f05bc0ed89fd035e08ec1598a39069215ac4df42b383b60acc18389a503c23c9c11189eb0f6e26fa183c1db14610ace0b79285056606bc0ed88ab13fa08ec0ed83b70686201c51742b382de1c642268493022e076c0d8879513f9082e11d81e5835e05ba0f0c16f10ea09320edc1b502df05bc0b141cf8c1208ea0b7c16f04460d041d8800b04164d6c221416f80160f4410583c1076a05bc0ed806b26b606ac0f2823b0a8a0aca0b7c1cf0016082c000816f03b606ac1e0823b076a18240f083a1057e010c26f881882df0794005820b07160ecc0b7830704460d04189416f8766002c1e8820b071605bc189ce5907810c1e0f2800b04160d240d583a1057208ec1fe883b0781073e15381ce85970b2c83a86c320fd0b2e36486bf20ed0ace3048166856306dc0da8a1e855313e49f042878a920cda140c969134d09a650f89d7054e27aa126c1af04770b2c0da8988844f48fc9ec41d38876074a111c45f036a283a0e6c8d912c221340d6404b876e012a0d6ca0d144a28ac4c3844913f5059600584950b1504f68ba8ed6827312ec09e8223027206ac121413d836612ea081c221092212a410340e9836603560d68087897e0ac41c780e9097a035416381030a520e5c09e81f3010e059209ec1b9079206e406a8399039a2372081c0e9003d035607484bd0562035442f80d681d303a425b81b9039a0e3c15884bf224e07cc12680d5027a089c08540e9837207341c782b1036203a40f9823b01aa0e44085839f071e07cc4478102847707cc3fa8103862e12f2074c1b9047603540748102849b06e40e687f4847706c41c782b1062a12f411d810b215220ac848824f224a040c09a84ba84770e3c18a84bd03720734113c39f111d07360dc82b1039a0e3c11380d4845b3c9c1274227897e1c5438d81f30216077e1c8813c839b073425e838f05621c5438d81f3068a042a0e6c38f05620bfc25f801f0e2a14a41cb81f3010e471c0b2c385252104fe8f490bf0f05045e38c86a081f71a9c16081cc81a314ec1bf40b987160e54180407f835a01fa057c3cf04d218e411f85310539007e05b82df016e045c22880b90216007c0b2833d06fe0d04113401f812a0dfc228834106aa06ac24580af045a08dc32682150a6a208c1e987bd22ee1d9c00f831910a20074287401f86fe208c3de87670f76424412680d10a7202c4246801f019613bc0ff88d1091e03b414440af8356122c1aa80950e42077c0578939042a0dfc22883410a6a208c1e987bb027e424428f40af86fe075c18c838703ba11441a081ab03aa085424587bb060e14e484883d3091a45dc05781ff0a3d02be01280af0a0902e605b8117021602e407d82de82cb06ac24540fb84760dfc228809506aa06ac245834102ca0f4c34d821502b220743ba87af01f6138c0f790e3041508ee11d837e80d30d5462487f300d2438211dc48f05be0d5404a82a7063203743fc81d7104e00741f940b9816e045c1bf810b08a20cf405c81ab0916089e159934107c9059648881f910ea085208bc0b70366042a05bc00b02ca08ec3888117071e0ac406b84bb016e035414091e8816f002c08b8227016d08ee005832f04761f7c0d682b1071e002c25d93dd091210c4140c76521224494127423b80160cbc25e80d5035a0ac40818187071a002c9ee8489073e1c6c1ab92390976374c11d81f308621b543b64165801612f404080f9050e1c34043816505620e242dd4165801607cc07c8081076201fc1c7854707fe1c741bc883f06b60e1c3d78313065e0a0444d84bb0d0a1a0c0b24287801603e404082a900fe040429981b1105e0e3c1f6832f03e6021c1c382868553002c1fc85810016035c43686730562020425e85a9055203522c0c0810b7a0ac21fcc00b01ae1604339800b065e0ac407c84bd01020ec42df842f055212241fc80d48b7f02042dec38901f216ea2c0c00b065e020415884bd010a037c2c0876901aa040c00580f906aa3e522ddc08103e6021c1bc85af8a86093a05bc087016d16a61f685a381ae167e26e81b080f701ec9ca459586da46622c5c2df05ca02942e8828a85b70f2c16d4581891202ec158457da21a4e7a13ad35b1329078e8dc81e304e90f862eb83e08aef1b5436981f88a1f04cc287404b870e012c1ea456d867e0b3c22c885f082901d639080748acf18543014407807646ca19cd11507e200ec0c14145828a108420f84131eb101be03783391172101a0a2c145084a106c8304563961a2eec5f08f2717d115761e68a0481e349a417d859d01e115462708223077e0e4a2a7c34926510dee1bd88608a374a541f888050bd10c9619292b4877b1a5c1bcc3b71cd5048e1c585150556048c3de41f58a5a07d21afd38311c90ba618c800b065d0b5e24e89d485470b5c0da897e82ff2f9c5e38be324ee2a2a0b0c37900620bca091c4ef250502fe09181d701ba178c05f82a314b5) (ReplayFast.packedGroup 6 0xa8c0ec822b1ba21c92021c0e9059e021c15882a308f60acc0278043058a008c161854d015e090a021c0e9010e0acc167847b04fa0ee4052809506820ac4151804303ae1fe41aa80690486007423f823701da194c7dc42b38566090c161c27d010e03a4167800b09160e2c23d83b905770ed415ac3411cb10ace07482cf010e029415882a30086008c48880e9059e021c005848b08f609f41dc85450a2d0ac6158847b05660b1404082bb0a32090a159c2b5056211ec15d824310960acc04042bb81d20a9c16742b581d20b3c1a180e9059e0204005848b059a0edc1c383d50f7a20b42da82b485670b1c0748023059d0ac617f801f01d20b3c1a083b126b60ad214bc5271e5108b606a8559052e08b47ad81fd20c907860f08364849f126c24b808083ef07dc98491d1049d0abe44c836321b90a6e14d8fc3041e3f0214dc1f504323efa14bcf5f04323d6a14ac3d70c623b32137d16104dd0a4e08d808085170aa4362423f83e61ea20f0c23f03c211b41a083b126b610f20f0c23f05260784164828b0c120d72145d301047e078416481cf05150a4e1da83aa847f07cc24640d98ee6424471987bb1119032615c83a1104a08fc06492330796036413641978712065a147c497022d0a360db808084d7099c4d542698c3e23d2133c1b50871099618882a7092101ee1e682b900f5096e26f81c2828b289404085490b3d023e4de808f13990316062820f0289096629f83bc84af10442e9425188221212127c41109050936208840080ab108402a424989c6015211dc4db00a908b620d80548433106402a420f882601520fec42500a907de211805483eb107c02a418ba1de062a0f1c3a103c507be1a0915e83db0df41bd416d85ae0c0205fc34f017d04e618e835e80470f44011401798ee005a098c16b1455035e06b81f2821f165c21a410583ea07ca03fc1ab00fd009e01381f281e70e5c08740ef878609aa065c12d17bd02de096866a80a301444d840ab8a4214a415a40a98272083a038c2510829013e05b87208093144440f4031808e16941fb8031008e2ac48d48427015617340798049023601c428380cf019611842378659009e129c207404f88aa164409840498b9a16940238ab1006203bc03880ab0102012405490d907ee45bc2078105022610fc45980250492013c01f410584c21a9c07192db088205b2077c5cd0b4a03bc0408049008e45bc8d484270ab602a408240efa4d2020402485a5008e45bc0188ab1015603bc10c85cd01e601c4283843f25de103c25384c9098e1a040c192d5006d0416389863e8153169402380312352109c05580a9020a0fda0e5c5eb0a2504162e680f300e21184229845d02360d440408105004904be0d580ad835e0202054c0470a0e46a40568427015206bc0e540a983de00c42d280470a0e2ac48d480ef043202b414a8291084e17340798071025e0bb40c181cb0152131c20741cb8102002c0d9865f0c721c82097c295052203bc0fe80ab0062011c55880710b4a07b41328381025e02a404081cb25420a32054cab122de01240da84550152144a0f7c5a5008e141c55891a901de086405581fd015a0a5414884270b9a03cc03881ef023602048b780490ab606bc0db875f0e320a34207822d03ee0fda116c4a50062060c26982ed0d2219b41c08383044608b450589f913f621d44c1422d845a121c9218a2c845b286c4c2886303be2872111c9a312f6267c4d887530c1107de02391a90b4a141c05580ad052a0a4421385cd01e601c408d91eb0102009420b828d221e4a8416182ef0d1502b621386588157011c8d484270a0e02ac14b86590b9a47fc934845d01de02ac14782930062011c55882190b4a1734079811503ee1404056822303da099c491422385760bb496241f788ba114c0188513094a181c23782ed030504162078049116502ae0188047156246a411d9269045a16942838223020a2154055861301de00c40238ab1235249a422984c921b2109c10c85cd0a0e11bc1e2925b079a07dc2e68149124e012439041f783ee159a11dc5cd23fd08b601885a5008e141c55891a924d2088c08284270b9a47fc86c85cd00e211940edc5db1c6a118c269843f055d041686c84270b9a01c4295845d0a5e47fc20486ad0d4e0c9c08981050be2197c0ed8720820b00fc0824223a1b217340389100822b131c2658114815b2ac4038802512ce02b40408513009317340388048841725e46e641f3801602020f0c1ab0101062e86d91ff0535058e1fd805482c3193417541498c1607a40969322828b05147bd82591f31051612b825b2039042e4a381e881f327344e289cb0e4e26f206bc3a50e3239d206ac437028a0152060c53707e90206043818b02c60e8c06b82b90b460d240a486e902d20584888808102161a0c06a83cb0182368a06ac16301ae168c2db81f303c20e3a040c0d702c6168c2db81f30b5e0354040838f01f20e2c28a83790f761a4484888ad049e449425d40d781ae02dc08580d5010212f41d880f926b5078611684ba820304040d841db87b20f741c0416f8b0a23220b1c07f010d01560b1805505620d820b1c1b70366058a02ac16f049a076c02a838913d60ecc1058a390c120a9c4fe89d703c226fa105c05503b605bc1e8928504d10796389854b061907860e781d708d2088a033c5f90862)) (q (ReplayFast.packedGroup 6 0x1dac4fb87d50a5a44e206ec8bd23861a3a05cc07b01720a9c15140b980860ab450b82bb13a5006e51e8a2113da262c50891250ee627043b3936d14424a1452286d302ae02c40e08273214618044ff8225003606c203fc04300ce01fc0d081b1049e092203fc47d0086019c249807f01a2037408c80b901ea155409081d30421048603387130a961c241b1870308fa093c021849301ba27bc4e7854508760a5c09089f705c222240e241198086019c24980dd0a4e4a1408c89e913de27dc4f383b50e4a12641a0815c824306c49c9816308e90466033928508fa010c24980dd077e074c5278a231426044624c8a4881bb28f451089ed142244941c490910f760752068c1b700cd02e644280bb03a6276a03fc98b1302074c4c640678102010e02181b3093a002c24a812102ca046424e80670ba201fa033c49d03660484021849508fa019c18d81370315019e09081b302da010c24e84ad076638fc05c82b50621010e0d9849d00161254090847d01ba044400f81670356010c0688195034e21d40334167860a0d941d5820102ce11b2033c52503d6019c03641a78a4e0854188806704410656293801f04c6019c18d418b83d60c1471f831108f212b20b3c25303560b220b2c3190a0a0dfa08cc24b060a0a9c1b241118232044497a81ab024212740b24111822206ac090849d0016125432492d90b1505762a28166828313a4276839280eb06a403a41358902098c793844e82431254127813881bb1274055c081010f0784029824f092a4e8409a4053826a021c02981df03b202ac1b183670746048431c829d0542062c32c8c930bbe087408480c503860bc2055c1ab03be048431c8659079e0c3c0ca80ab009e014c09a81e10c8a076406e821b010e02e436c814102ba1d9c41683fd1ec21b8c1ba8377026619cc944829d05420be410581dd1925057627086390c8a1dcc3de81a71046039412d880d053e0dd410e81ff0f0d04860278053032a04d40f0864503b2021c05c8121028208143b3876f0f7a20dc0ea815d083908160f0819500a6076404a8f6102ae04cc058800908ce060a090c551009e037412d812083c306cc0d581d9026a014c1aa82e283bf04d40ef8a8d026d077e0d981e100a606542fa81de83c3014c0ca80dd043607842fa825b012a06ac027814109c2127a0f0c1b3067617d40ca8053026e077e0d5804f028213840834135835606cc0278053000e008c22c8393082a0f6c9a3833e81bb09ac26e83de810f06ac02780e903b20654029808703be26442a881210676076407480530356077c4c88551009e0654043812104b614f404a80dd104e0fda090c3970282048409a41df804615b20ecc0e9026d06560408195001606cc1bf4195803e0f4409b405380a6007c4838147810204de0d58006824339640904135a6b60f9a090d35b04f5014e040805300ff06ac0274053828e04d40c8800700fe014c043c393024213fc27085b280a745dc0c880870a520e5c0298679229e097c2a28191000e11641dd86df0a06069c4c88639079e0c3c072820520b2034441a84950e7237cc14940538322001c25b84e10cf2057424c8e17105613441318137027642442a281a7034a014c073887c828f01fc09a8191010e001c1638267082a10741a081670a8a09ea09acc8900fd048633c826a80ff03a4090807f000d048603f804f024206542b6412189ce0cfc1a984e126b5047625c938f1265033e6dc82168197466c03c40bf8a564062054c70f224d01ee1c48387054501860e38255033e3c9c173401d803a0a2471f800700da018402782210fae0cb484692a30d221f5c848919102a23c94153822e80c3013c141821f03be088200ec00709da013c00e8288809302a4247401d8c12087c0e78254800f020409a80cf000e002c00e82ff009e0764024826500c2123c2e884ac80c30a9c1748e3f0c1244943b981210b3209fc0e940498102002c03082df00c2020409a80cf000e002c0278049035213c42d94049879a0ae41a480bf00f641ac355804880f70d24065820d00f5032e1e68e0b0092496a05fc3a10ad101262c786a505720f3437980cb0c62012203dc3a106920ae436c807b04260474192857b0482052c7034061810202fc1a78081012a002c09a8023129603ec3188060819f0204005884b026a008c07b89910b1600760408135009e002c00e884b00460b1c07b82df038e0ed410d806b028d0076005813503c2033c24a85ff0c26007471a85a50aba1bcc31a8113045603ec011422b869202fc2e341e1826a001c0058447009e0e2417f826503c20ba471f84ad21d6182489287730ece20b40908f6102ae4254372823d0bca00bc05e86770bf5078609a800700160f3402782a7091e02a43eb83490b6e424411c849511da205c072815124b64e54355851d052602c40ab876f106e05741f341d984960a9c0f041c389ba0f8a09ac08103b20cfc1c9800b06fe013c854882b2122140c09a81c283b316dc0a0c3db09ba105209ec00b06fe416420a4121872e1b4c0c38767105a1e747b08157212a41640178121028219d415b40af82c611da052cdff1045013e027808705620a8c02180bf014901a61a482bf00d604f2027c2c501d20b3c1a182c501d20b3c043804f04860ee41da827d0016122c1c58e58809f010c1dc80e9059e021c005848b0562) (q (ReplayFast.packedGroup 6 0x60c2b29345001d009e005824f0e32009c32c8169080e05a419a86a70d5e07a490b402782d20cd435786a705ba0dc40d0800b049e009c15c85cf1c0e0dcc31f85ef0aae05ec26480d4804f05a419a83710062068400581b7049e244c01340318d5e06842a484c50c7e155c977402782d2002c39081af004e014416e80310a921b1427c85090a16129c0da812b0306022c02a864302fe09bc9a440558016093c390854902d206bc0138051066a0dc435786c509f21424253850b0256060c049805501f619640f4811c80ab17643268647007e02da028c5491b72033c26a84f90a12142c770812b030500c625980278016177c04d82350016093c2ef809b01aa006601882368017002c00c802701a201ba013c0190ab2002a00cc00b008602042a4801905d6038200cc169004e006402a822d080e47b200cc027001600640b4834f00a208b420586af05950146878805109a901568d489430815009e005812f003205a4008802702fa4d148f6822d03a246a440440278022002c00c81690a9e060c1a7845723da48640ad8f6303fa41d2005c169004e002c2a482870516156c357852b1eda102a005c0a9004e449c00c812f0372002c02a818102f6025403a818105320be41d081fb03ce197a02ac027015200640b48055080e030202ac12f0372002c1a484f120de01547b1406f8102002c0438720804f05a403784d50d5e009c06a91ed0b2e101c1a785e0815306dc07440518b2e482201ac15b0e3202a2013c16900de00641308181004e024404480350d8a129c01280511f1e07d4107803900fb1b3483140518c8e193401f83e08073043c8234035804e02540404027804e03a4013806f109207cc3904027830205a40378019035e1b140da8027006a018c203809c806b0b74855810f01c200ec01a829b013a4a542ed93c5007201444be89b924ee271201cc3cb007101be0b4806f0302170a037d1a902d201bc19a834d025e01f400380a880fb05a48d4806f066a0d3c03e834d0a9206d426991a90e2602b42b885c507ea0fbc07e8041216a176c309807b0ac60a9c4db40ada3520bf4205801107ea4a542b9865905b618fa03ec169235201bc03e833480df46a435782fd081601bc35680ad036e06d4097869125e6034c19d808e81a74bcc0a18962811f2664047897c80df1abc037840a815b04bc07480a98e42002c0dc406f802247b2010c0211dea07f46e0402180aa07d46e240198032008438c802102d24d8403787630d8a12949bb406f8d160d2406940358076146a010c0190102002c34585b703661c8200cc01900420d241a6803500420d3c0c083490032449c005859506da010c32e80a9124e0ca406a90270aea0b041e591a900dd008600c808100161a2c15c8169008602b40108226815b08fc114859b0cbd02a68e0810d0cbd00660b480a90692157c97180190392135200cc68b0a5a4b8c2af8549235200642698155094a220c86a40198816006429686d70a9207141b480ad099102a605480d382d2034a056c2eb088902a62a482eb02d2060419c4027869206d40bd829905f20d8c7b585ce8037006c1468a208037269c00d80ad131602a44ff8081004e291443a8a1113821edc4f6928526d5009e00d80ad1316269c05489ff10ea28444e087b7039e4db200dc0ad13160f4405489ff134e0204523801b079a009c522875f13da28f489280d92735006e523801b142102a604080a9035e262a054c9a7051a28841da80810c12291451f869509ba217c52381b10152284200dc9a70036020406d87411489036e1468a2101021d7c4f689a7077e0d049ad8a3e807b1a5c4e640178bea3a7c05881570ede20dc3b387bd0eca4234451824103ae0e843e381a3072e064404081cf212a19cc17d82f5026600f419d80db0d96005c06e81970739037651681d5143902e623185db25b610fc0c286c480f7020405c81b1051a275406e81af054601ec4ee80ed13ca1c3c4f1906d24ee20dc4e887c30b6e3b3c4e940ed8102266c43a869513a6274407689cf0e32278c216906c81db266c3db89b481bb277414689d501ba278c9a580b903620204836882d035e0a8c07689e5224e274c07ac3b1093103b61db849924ee274c4e889b513361edc14289ce81bb0a3405c81b1015a0a8c4ee80810a5a27542a4855b1336037400d89e481bb02044cd869510ea27444e990d7020a13cc3418330817313744ee40af942603b44f3407f85a22612033c9bb137227344be91d71395006e021801b0ebe020200dc067035e034402180670a96124c389824f08fa01fc30f87090e063b341b1836f003602e494280dd01ea22f4511898702621dcc3bb8527072e1d9c39b819b015e02c40d882e10d4605ba07ac0dd00ce152c389807f0c3e1c0c766870906c6010c24980d106de006c05c9285049e11f407a8a4f132a44943b9877713961d9c39b89f3015e02c40d881c10736232207ac0dd00ce152c389807f0c3e1c0c766870906c6010c24980d106de006c05c824f01ea284c4c291250ee61d9c4f980b121ee09b207ac38b00ce152c389870900860ebc15d8110815f1504076843b015d0376033854b0e2601fc30f87031d9a1c241b18043092603441b783af003602e494289e913ee279c24c89f08173034403384930e26010c23e80dd017226044f78885139e149c21d93b5052e) (ReplayFast.packedGroup 6 0x23c003936681a3022c348833b0186023a025c18102ee033c060806101aa1674202812d00960fac0f487ff0215012e0c08177019e03042ce80d5011a05f4054805700960d541a491f701a2496430e8561024e17b49bb938107ee03f4152936681a301842c283a1094a030c15e84d3247603c2025c1810b3a033c0bb80c1011a0cec0548057025e03441a7804b0b0a030c593926907ee021c07e8899055e0e0c30f81cc8097167406a808d24b2187409385ed0096013c32e404b811a0eb492c80610d66134c49083af0036236403d81ad085e012c4ca40d1830205dc06780c10b3a04b406a808d0152015c097835901f61614093811301be0eb42f6874d07ee03f41849366819f060405480570192008406a8061252a48fc9c190fd0022184c22981490b9a08c407e845b26cd0326030864d0c8201b42be40c380c24e32060c40322f902fe13b808e817b011487c406f8b924d8401b400580de001202ac055000900c60188004804f009c00240b981720012059c0bf000902c60d08004815b0a2c00240ab852a0012052c28f0009028e362800481430584002409783ca001204ac2a90009023608b800481170a1c002408393be0012040c75f000901d6365800480e7105c00240718e820012036c2eb000901ae942800480d345bc00240618a92001202bc1b50009014e38c8004809f1c4c00240498a960012021c71f000900be24980048053156c00240238ab2001200fc557000900762a98004801f14ac0024009845a0012003c3cf00e50016040804300a6001c0748004800f03a40038009041207cc1c981310102003c097804f01860cfc1a49211105604f2007c00702a600260748146800f020402183d1001e007400f812f009e14a40118007040e1c94004833301ca036402b40238102010c1e880530009007e055801f001e0f440408005033e03dc556800b025e008a00fc00f015607ac15381f0803b0f440f981f9028e007a007c12f07a207cc37b87210102010c007865f0bea197430f8049071600141db804f0a52041c74c8e1d00d642dc081400f801e0f4437b800500920e2c1db801d07be1e5412c92a5074e0cec035812f107a013c7198264803b003c1e881f30dee00141db8081008600a4035812f003a3c9c0049241047100a62a383d10dee01241c581f30e420edc040804322b6187c32d85f5020e01d2007c3d103e61bdc390800f07a21bdc0248005076e020402181f3001605a42ef85d50bb213540d586910d4e013c00e81130a861bec41e882d1d3217d432d863300c1003e1e886f7000a10a40054009800a00241038049009e13b4040800f0052002a007c1f30012081c002801d009e13b402480810046003c014c097023602c40ab80290eca42340358102801f0d2410385430a5213b4040800f023602c40ab87650ede423441b81030dfa3adc1e580f70c3e19cc18f8de70541003e0408095038d0026024804f0a5207cc002801d071602040178157033202c4099811b030202540468097010605d4005802305720024007836306de36ec17b8273246a19cc2fa86e7105620cc84887d5224a07c412586250895002600280810016008c16380490716013c29481990266055c05884eb07961e3406486911b760d9c150861f00d21eec0044069865a14a41c584ed03e615dc848908d1482015c0d286ff01e608ec1e3402f83e6001400e87652122013c892876f106e1d9c3de804907164234294802f03e214541ff86c10dc500be3b387bd001300142768049071601ac1ea4005809204bc0278071011600bc02b8773105a3a642fa808100da028c0a0838b000a424400481090fae148c9198068805f01c40a0804900da022c051812f009e0cb40728009014200bc8c7826280130204021876510561f5c0ab8e99016217d400484f724660b92050c0e701d604bc027852903120e2c0f985772122423452081a5005e463c1ff92bb0c46188423887d30982198c092815f0ec21ca4251856f027619fc70b402f8682113a002c12f009e14a4196818904f20e2c0f985770f761ef43e1909114821d9c41691c500ae06940ab8f611d3242540a6802f0142047c00284af0bba1d242c180bc8147022c1968189009201c41c5814103e615dc05680a304c6113c26c812f05560f541bc915b009e13043dd852901660292051c38b065a0aac0ac83c701460de2056c07101160504024838b07aa1eec848805701ca1ef43b3908d00da0204021812f009e055c05880090236025c1a5819e811701c41d482070442022c024406d809201c40368221040e0ea4045c38b03dd01b603880490116020403681f1054e07ac0d5804f0326449406c833281170cb40388049102604d2038c049025e01c402740878462436406a406986220c6c0f5887500e9012603a81f3003e01241a782de8093020403481f302d60cf40fc801f071208541448f27068603bc024406983e602040b5801f00d20ba4153848f01ee0b7a034c1f3010205ac0fc801f042a0a2427680691e4e123a038c45904120e4c9488071107901d6097804e80df14b43964055894e1b12028c07b0376006a018c549001605a42ec85df08061934323803109aa4b6c19a84d31b72129416a87f68063191c326800b02d2100c2ef85d9035e1c643538229022600fc21486c50a12129c2f9881f01260dd41b78367048e)))) (q (q (ReplayFast.packedGroup 6 0x93c01080d5098e45f403083eb07d222540968002800f093c01080d5011a001c25284c526ee00da003c021049e01140b880d5080a45f402b808d000204bc0308019001e01d41f4812d000600940a5818d08aa076c003401982e201842698021049e00ac022917d00ae0004097926907ee15cc01680b1004e006431f8291046600d406f929f2112053a01ac24f24d2015c000812f04e21e6c00e4019849e0062013c0b1000204bc01a80270ca900b61278001128a013c32f402b8b42093c48581c90cca1ea4444808d0d610076127825d030203540158f9f1e963e843618faf1f5a013c02c86b5000213347d38f77009a00b400e9268805b16247bf802d00f21cfc87a85a70dc101660c08f4b05fe0c8c1908349069e3ddc7c484b3009a46347bf878f005a032a015c6c904ba06047a486bf1f4a3e8c029804f00ae05dc0be8f751ede0134258802b00b212dc12887ef0e8e01e202cc6b50692451a00ec44703ed005626e8a58801b016c027805300b20cec0548057025e05f400e801f036200341a793c2801b06c402780b501aa01740d8804f21b649a4206800d00be0fdc00980151b5a15ec2bc84ab088a07b4136836906d6144a02fc1c1017d017616c80410c32103a006c0df00ba3e2c7a68fa31ee23e042d6864f0b1a003202ec01b09fa0a0418b807e80b7035420682cb0252171432e405981aa103401b812900de1714029865c8053018401440558712456a01fd1a90ec608c201dd10d07de03841f8857100ee035201cc249036100d61e580cd0b9e053a019c11309860c2a010c02102ea015c032803500aa024c019803900b2028c252850d0a16043c26a803b0c363b84195824501fe1b3c03e403b8d9e40da01ac03300b205d402b802100ca00ec0bd800b247e201430d900320723fbc02f8fd0806700e402c8057021e00ec0c0817b00ba00d4019923f100a0be410c900720820b4c2588a02806712dc0bd817500ae0084032810f00b200e402e80350066028c252805509aa04bc0548433012602b404f86cf20763fc401f85b122da40fa01fc11f00b600fc31787c90f9a1fb4128834111aa1adc09d8728806b1b3c7e9403380ba00e402c817500ae008403280a3094a13e4087805509aa06040bd812f015212dc00582dd11e61abc2198093000202b404f8063244a4c4c01980351fa9018e2d2856124d2031c0ed403385ba0bfc91293130d9e00ca02ec03902ea015c010806501461294286850b09aa043c02a803b02f60264031861b1dc20cac01282ff048a027c07f86cf096e00cc3668fde806700cc3669028806700cc3668ffc8067016c08f8032807f016c034403982ea015c010806500aa0174049809f00b2028c286810f09aa06040bd84b7007e00e48198fd91fea026430d811f00b6404417f8033a3be06f40198876807f05d402b802100ca015402e809300b2028c252850d0a1613540c0803f205e186c770832b048a03fc3649048807f05d402b802100ca017421980ad0002015404980590146143428484f909aa06040bd84b70b56020c30d82ff007e24bc364904d1fee3f6c317805b240500fe77085cb00c20fa405b8633007d020e2d58433096e3fb47e7903100b618bc36487cd206a461c49780b923be111c05382ff02f245e4239405d80b205d402b802100ca043c0c0800b0c3640bc10c903280b3043c0c080590112017410782190106415202ec08900b216e402e81bf02ea015c0108065014613e4087805509aa06040bd84b70866024c12680010f921f343f68251012202547fa4091896e16e402e824d0f9e203c219810f012224cc2c382568123017422383e90166029c0488f8f1f2611ac0bc4095813e043c7ec811f09621ca48288033125e02e404e9010811301642dc805d02ea015c01084b7011209343e887910d9a1b3c3f88065021e135404a8ffc811301640ba80570042043c01d818102f6002c10c923f100a0be47048fcb1fd64f9c7fe405982ea015c0108065007606040bd808900b2002c91f880505f238247e48fe727ce3fea02cc08902ea015c0108065021e01540bd84330126000402c86cf1ff1016604f8433037e028c27c810f096e016418186cf1fba047c8ef87610d9a1ca48318033125e02e480d809d818e1582044c17500ae008403284d5007606040bd8fd71fe600e404486c9209202562d08091814a1ea2044d23f100a403402f904880cb00ec032842b013901a608f91a104990086010809b00160224048817500c201d41fa8571081613d2033cf950d9e3e92010c09b01220fc200cc0010cb1001e00c80668007003c0c790ae800300040ba817b011a001c02b85f5025e018401d859d00d200a4027800307ee4a5426b861308a6026c26a8561029205cc35782f900cd0006003809501920354010800080cf019c4cc4001a7064a542038001022902562ce808d000e015c2fa812f00c2033c32684290142177c0148095099e02f493487a905f225f44e589b9027e2712067c59d000e17d403080d522fa04b4067801f0006042c06883f68033006411a40d180c2004c20384c70395033e04680070152015c030802900da02f4934818302a205a411b80cf133227144e589bd0cf2048a067c2370405022e10180be809705a4353808a800f02a402b812f067606040bb80cf0182012c32685930bbe022c34880d10b0a) (ReplayFast.packedGroup 4 0x1d9484692a50029000e02b803900030184001800b000e01d4036812f0086008491f8001008247b41fa80090ae200fc02b808a8003003c0018007005e48fc0008270801f000c003802f0042003c0468001025e01d400990190bb60064008801f02ee008c866806f0815008e0018057000e00bc000812f0042004c91f80c500f5007e030819c8033002c03083f5112a2514269401380ae01049e291ed07ea47e400440078006001c0408139003202a40094019800613948868007009e03841f880810022002c16591731465004e02b9366800f000c272910d00160fbc4a2803b00460b2a001c24f000605dc01080c10002001c061804f049e197c32d85d912bd001e054824f00060cec02b808d025e004c1a488d911be0edc8a380190b66001a00cca5714121a544ca4013849e000c19d8057011a000409780a900260d540d6896111b2088c3a98545000e09a402a4013815204bc02b8003067602fa003c275131d000e054800300ae001c2ef824f011a27144dd89bd01ea272a003c0030bbe093c2ea80010062012c2ec802909f600cc02b80b112c5000e0108057049e0234000812f00c203540038183099a000c00c83f7008e08dc0238041002600dc34591950d0e078c179857f0f360da422280e3003e019a00cc24f01aa13342d080368007)) (q (ReplayFast.packedGroup 3 0x144e589990012002c37b8007003614940028001020202a425a8767105a014401e897d011e1c9419d8e331371002e007800b001226644e680030a82234440e824f0092020405785370155003e02789cc801700244e28c990ee50026003801b000204040548987030e002451689a3144a1504250800b0ef6160c511400b9346020445e400981520004080898713463ecc512400780ea001405480f8800b00040808003049e02a4029806b000a01c40a2800700e6021406b93c525c6103c004803d13720d0c04740098006093c04d91aa800f000c054824f000a0514035807b00e20004080801b000e13744c740078862) (q (ReplayFast.packedGroup 2 0x1ec05d8885054e261a004c0810006177c04d824f012e021a002c0050016006c29280070012000c0008101015228b44cb89b30e4a174450587f913c9002e004807500290026002800700020404054800925f620f4846882d09ba263c3eb83911d3201ec00b8a028013268c39389aa800b001426e8a56800f) (ReplayFast.packedGroup 1 0xc00080570361000e02b80030152000408080070136177c005801b000a0204934800901be003c001824f00020034015801c801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34430 : (runProg 6 (evenMask 217) (s34430,get4 s34430 0) p34430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h64 h76 h79 h80 h98 h103 h106 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7396 u64 64),(R u1 Z3 1)⟩,⟨Z969,(R (R Z4830 u8 8) u103 103),Z969,Z969⟩,⟨Z1789,(R (R Z5392 u20 20) u103 103),Z1789,Z1789⟩,⟨(R u120 Z2764 120),Z6084,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4029 u8 8),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1154 24),(R Z5072 u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2032,Z5537,Z2032,Z2032⟩,⟨Z2965,Z6366,Z2965,Z2965⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4381,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1363,Z5185,Z1363,Z1363⟩,⟨(R u109 Z2318 109),Z5661,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,Z6620,Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4754 u8 8),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5276 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),Z5810,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,Z6957,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z7542,(R u65 Z29 65)⟩,⟨Z1024,(R Z4850 u8 8),Z1024,Z1024⟩,⟨(R u44 Z1836 44),Z5434,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2801,Z6134,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z195 1),Z4170,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),Z5093,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5570 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,Z6416,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),Z4450,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R Z5209 u79 79),Z1395,Z1395⟩,⟨(R u45 Z2335 45),Z5701,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3313 u124 124),Z6674,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z722,(R (R Z4772 u8 8) u79 79),Z722,Z722⟩,⟨(R u93 Z1531 93),(R Z5301 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z5935,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3563,Z7024,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3884,Z7620,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1076 93),(R Z4870 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z5466 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2867 120),Z6184,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z277,(R Z4246 u79 79),Z277,Z277⟩,⟨(R u93 Z1293 93),(R Z5119 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2205,Z5603,Z2205,Z2205⟩,⟨(R u60 Z3056 60),Z6500,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4546,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1420 60),(R Z5230 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2395 45),(R Z5730 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3353,Z6704,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4790 u8 8) u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5332 u20 20) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),Z5998,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,Z7139,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3999 u8 8),Z7770,(R u65 Z116 65)⟩,⟨Z1127,(R Z4896 u8 8),Z1127,Z1127⟩,⟨(R u98 Z1969 98),Z5494,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2893,Z6244,Z2893,Z2893⟩⟩,⟨⟨Z298,(R Z4294 u20 20),Z298,Z298⟩,⟨Z1341,(R Z5158 u106 106),Z1341,Z1341⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z5630 u103 103),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R Z3180 u64 64),Z6582,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4647 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1483 29),(R Z5253 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2492 49),(R Z5763 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3424,Z6876,Z3424,Z3424⟩⟩,⟨⟨Z925,(R Z4808 u8 8),Z925,Z925⟩,⟨(R Z1654 u88 88),(R (R Z5365 u20 20) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2678 u124 124),Z6034,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3689,Z7285,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3793,Z7497,(R u1 Z11 1)⟩,⟨Z979,(R Z4836 u8 8),Z979,Z979⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5401 u20 20) u106 106),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u120 Z2771 120),Z6092,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4043 u8 8),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1161,(R Z5076 u20 20),Z1161,Z1161⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5543 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2994 u124 124),Z6382,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4393 u106 106),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1374,(R (R Z5195 u20 20) u79 79),Z1374,Z1374⟩,⟨(R u109 Z2322 109),Z5667,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,Z6654,Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4758 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5283 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),(R (R Z5822 u103 103) u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,Z6968,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,Z7554,(R u1 Z36 1)⟩,⟨Z1031,(R Z4854 u8 8),Z1031,Z1031⟩,⟨(R u98 Z1847 98),Z5441,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2809 u56 56),Z6146,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4190 u20 20) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5100,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u109 Z2128 109),Z5580,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,Z6428,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z440 65),(R Z4483 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R Z5213 u79 79),Z1403,Z1403⟩,⟨(R u45 Z2339 45),Z5712,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,Z6681,Z3320,Z3320⟩⟩,⟨⟨Z750,(R (R (R Z4776 u8 8) u79 79) u103 103),Z750,Z750⟩,⟨(R u93 Z1535 93),(R Z5314 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2576 49),Z5960,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3570,Z7029,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,(R Z3978 u8 8),Z7702,Z88⟩,⟨(R u93 Z1088 93),(R (R (R Z4876 u8 8) u103 103) u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1940,(R Z5474 u106 106),Z1940,Z1940⟩,⟨(R u120 Z2872 120),Z6210,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z285,(R Z4258 u20 20),Z285,Z285⟩,⟨Z1309,Z5126,Z1309,Z1309⟩,⟨Z2232,(R Z5609 u103 103),Z2232,Z2232⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6512,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u76 Z497 76),Z4566,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1442 76),(R Z5236 u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2409 109),(R Z5736 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,Z6725,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4794 u8 8) u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5343 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),Z6010,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3644,Z7179,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4006 u8 8),Z7805,(R u65 Z126 65)⟩,⟨Z1140,(R Z5058 u79 79),Z1140,Z1140⟩,⟨Z1983,Z5516,Z1983,Z1983⟩,⟨(R u113 Z2928 113),Z6262,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z317,Z4314,Z317,Z317⟩,⟨Z1348,Z5164,Z1348,Z1348⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z5636 u106 106),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3195,Z6592,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z548 76),(R Z4666 u106 106),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1487 93),(R (R Z5260 u79 79) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2497 49),Z5781,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3454,Z6896,Z3454,Z3454⟩⟩,⟨⟨Z932,(R Z4815 u8 8),Z932,Z932⟩,⟨(R u98 Z1750 98),(R Z5372 u20 20),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2708 113),Z6048,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3713,Z7312,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,Z7516,(R u65 Z19 65)⟩,⟨Z984,(R Z4840 u8 8),Z984,Z984⟩,⟨Z1818,(R Z5410 u20 20),Z1818,Z1818⟩,⟨(R u120 Z2775 120),(R Z6100 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4126 u20 20),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1187,(R (R Z5080 u20 20) u103 103),Z1187,Z1187⟩,⟨Z2069,Z5549,Z2069,Z2069⟩,⟨Z2999,Z6388,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z388 80),Z4414,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1381,(R (R Z5199 u20 20) u79 79),Z1381,Z1381⟩,⟨(R u109 Z2326 109),Z5675,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,Z6662,Z3294,Z3294⟩⟩,⟨⟨Z671,(R Z4762 u8 8),Z671,Z671⟩,⟨(R u29 Z1507 29),(R (R Z5287 u79 79) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2531 49),(R Z5838 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,Z6987,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,Z7580,(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),(R (R Z4860 u8 8) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u98 Z1856 98),Z5449,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u120 Z2815 120),Z6156,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z247,(R Z4206 u79 79),Z247,Z247⟩,⟨Z1254,(R Z5107 u103 103),Z1254,Z1254⟩,⟨(R u44 Z2152 44),Z5592,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3046 u124 124),Z6436,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z455,Z4513,Z455,Z455⟩,⟨Z1408,(R Z5217 u79 79),Z1408,Z1408⟩,⟨(R u109 Z2364 109),(R Z5718 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3326,(R Z6686 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4782 u8 8) u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1554 29),(R (R Z5320 u20 20) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),Z5974,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,Z7082,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3985 u8 8) u20 20),Z7720,(R u1 Z92 1)⟩,⟨(R u24 Z1098 24),(R (R Z4882 u8 8) u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1949 u34 34),(R Z5482 u103 103),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u120 Z2880 120),Z6218,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z290,(R Z4265 u20 20),Z290,Z290⟩,⟨Z1317,(R Z5140 u103 103),Z1317,Z1317⟩,⟨(R Z2237 u108 108),Z5615,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6522,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z512,Z4603,Z512,Z512⟩,⟨Z1450,(R (R Z5240 u79 79) u106 106),Z1450,Z1450⟩,⟨(R (R Z2459 u16 16) u64 64),Z5746,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3382,Z6798,Z3382,Z3382⟩⟩,⟨⟨(R Z905 u20 20),(R Z4800 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1606,(R Z5350 u20 20),Z1606,Z1606⟩,⟨Z2628,Z6018,Z2628,Z2628⟩,⟨Z3651,Z7218,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4011 u8 8),Z7835,(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),(R Z5062 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1993,(R Z5525 u106 106),Z1993,Z1993⟩,⟨Z2942,Z6278,Z2942,Z2942⟩⟩,⟨⟨(R Z323 u8 8),Z4331,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1353,(R Z5170 u103 103),Z1353,Z1353⟩,⟨(R u45 Z2305 45),Z5646,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3207,(R Z6599 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4702,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1491 93),(R Z5266 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),(R Z5790 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,Z6915,Z3460,Z3460⟩⟩,⟨⟨Z953,(R (R Z4819 u8 8) u106 106),Z953,Z953⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R Z5380 u20 20),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R u113 Z2720 113),Z6060,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3733,Z7326,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7531,(R u65 Z24 65)⟩,⟨Z1017,(R Z4844 u8 8),Z1017,Z1017⟩,⟨(R u44 Z1826 44),Z5421,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2779,Z6116,Z2779,Z2779⟩⟩,⟨⟨Z186,Z4146,Z186,Z186⟩,⟨Z1194,Z5088,Z1194,Z1194⟩,⟨Z2074,(R Z5560 u103 103),Z2074,Z2074⟩,⟨(R u60 Z3006 60),(R Z6398 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 Z397 80),Z4426,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1385,(R (R Z5203 u20 20) u79 79),Z1385,Z1385⟩,⟨(R u45 Z2331 45),(R Z5691 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u120 Z3304 120),Z6668,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4768 u8 8) u20 20) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5293 u79 79) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),(R Z5852 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3547,Z7004,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,Z7602,(R u65 Z64 65)⟩,⟨Z1042,(R Z4866 u8 8),Z1042,Z1042⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨(R u120 Z2822 120),(R Z6166 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z265,(R (R Z4226 u79 79) u106 106),Z265,Z265⟩,⟨(R u93 Z1281 93),Z5113,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2191 44),Z5598,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3050 u124 124),Z6444,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z476,(R Z4526 u106 106),Z476,Z476⟩,⟨Z1412,(R Z5225 u79 79),Z1412,Z1412⟩,⟨(R u45 Z2385 45),Z5724,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3337,Z6694,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R Z827 u79 79) 80),(R (R Z4786 u8 8) u20 20),(R u80 (R Z827 u79 79) 80),(R u80 (R Z827 u79 79) 80)⟩,⟨(R u29 Z1564 29),(R Z5328 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),Z5986,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3613,Z7120,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3991 u8 8),Z7725,(R u1 Z102 1)⟩,⟨(R u24 Z1108 24),(R (R Z4888 u8 8) u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z1963 98),(R Z5488 u106 106),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6230 u64 64),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z294,(R Z4274 u20 20),Z294,Z294⟩,⟨Z1327,Z5147,Z1327,Z1327⟩,⟨Z2241,Z5620,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6570,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z531,(R (R Z4623 u103 103) u106 106),Z531,Z531⟩,⟨(R Z1461 u124 124),(R Z5248 u79 79),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u80 Z2481 80),Z5759,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3413,Z6850,Z3413,Z3413⟩⟩,⟨⟨Z921,(R Z4804 u8 8),Z921,Z921⟩,⟨(R u80 Z1642 80),(R Z5358 u20 20),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u120 Z2666 120),(R Z6026 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3680,Z7242,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4021 u8 8) u106 106),Z7844,(R (R Z163 u8 8) u12 12)⟩,⟨Z1148,(R (R Z5066 u79 79) u106 106),Z1148,Z1148⟩,⟨Z2001,Z5532,Z2001,Z2001⟩,⟨(R u60 Z2958 60),(R Z6292 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z332,Z4349,Z332,Z332⟩,⟨Z1357,(R Z5176 u106 106),Z1357,Z1357⟩,⟨(R u109 Z2314 109),(R Z5655 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),Z6610,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4731,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1495 93),(R (R Z5270 u79 79) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R Z5801 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,Z6948,Z3465,Z3465⟩⟩,⟨⟨(R Z960 u20 20),(R Z4826 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,(R Z5385 u20 20),Z1765,Z1765⟩,⟨Z2754,Z6072,Z2754,Z2754⟩,⟨Z3756,Z7364,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z7492,(R u1 Z4 1)⟩,⟨Z970,(R (R Z4831 u8 8) u106 106),Z970,Z970⟩,⟨Z1799,(R (R Z5395 u20 20) u103 103),Z1799,Z1799⟩,⟨Z2768,Z6086,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z172 76),(R Z4030 u8 8),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1155 24),(R Z5073 u20 20),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2035,Z5540,Z2035,Z2035⟩,⟨Z2979,Z6368,Z2979,Z2979⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4382,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1368,Z5186,Z1368,Z1368⟩,⟨(R u109 Z2319 109),Z5662,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,Z6624,Z3258,Z3258⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4755 u8 8),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1500,(R (R Z5278 u79 79) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R (R Z5817 u103 103) u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z6958 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7543,(R u65 Z31 65)⟩,⟨Z1025,(R (R Z4851 u8 8) u103 103),Z1025,Z1025⟩,⟨Z1837,(R Z5435 u103 103),Z1837,Z1837⟩,⟨Z2804,Z6136,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z206 1),Z4171,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1199 u88 88),(R Z5094 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2107,(R Z5571 u106 106),Z2107,Z2107⟩,⟨Z3037,Z6418,Z3037,Z3037⟩⟩,⟨⟨(R u1 Z420 1),Z4451,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1396,(R Z5210 u79 79),Z1396,Z1396⟩,⟨(R u45 Z2336 45),Z5708,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3317,Z6676,Z3317,Z3317⟩⟩,⟨⟨Z741,(R (R Z4773 u8 8) u79 79),Z741,Z741⟩,⟨(R u93 Z1532 93),(R Z5305 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2557 113),Z5954,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,Z7025,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,Z7625,(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R Z4871 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z5467,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2868 120),Z6192,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z281,(R Z4250 u79 79),Z281,Z281⟩,⟨(R u93 Z1299 93),(R Z5120 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z5606,Z2209,Z2209⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6502,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u76 Z486 76),Z4550,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u60 Z1426 60),(R Z5233 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2396 45),(R Z5731 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3355,(R Z6706 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4791 u8 8) u20 20) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5334 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),Z6000,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3619,Z7146,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4001 u8 8),Z7784,(R u65 Z117 65)⟩,⟨Z1128,(R Z4897 u8 8),Z1128,Z1128⟩,⟨Z1974,Z5501,Z1974,Z1974⟩,⟨(R u49 Z2907 49),Z6252,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z299,(R Z4295 u20 20),Z299,Z299⟩,⟨Z1342,Z5159,Z1342,Z1342⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z5631 u103 103),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R Z3181 u64 64),Z6584,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4651 u106 106),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1484 93),(R Z5257 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2493 49),(R Z5769 u106 106),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3427,(R Z6882 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z926,(R Z4811 u8 8),Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5366 u20 20) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2682 49),Z6036,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3691,(R Z7291 u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R Z7500 u64 64),(R u1 Z12 1)⟩,⟨Z980,(R Z4837 u8 8),Z980,Z980⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5402 u20 20) u106 106),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u120 Z2772 120),Z6094,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4046 u8 8),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1165,(R Z5077 u20 20),Z1165,Z1165⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5544 u106 106),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6383,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z383,(R Z4395 u106 106),Z383,Z383⟩,⟨Z1376,(R (R Z5196 u20 20) u79 79),Z1376,Z1376⟩,⟨(R u109 Z2323 109),Z5670,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z6656,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4759 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5284 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),(R Z5823 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,Z6969,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,Z7559,(R u1 Z37 1)⟩,⟨Z1035,(R Z4857 u8 8),Z1035,Z1035⟩,⟨(R u98 Z1848 98),Z5442,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2810 u56 56),Z6148,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4194 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5101,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R (R Z2133 u97 97) u106 106),Z5587,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3043,Z6430,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z441 65),(R Z4486 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R (R Z5214 u79 79) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2357 109),Z5715,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3321,Z6682,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R (R Z4777 u8 8) u79 79) u106 106),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1536 93),(R Z5317 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2578 49),Z5962,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3572,(R Z7030 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3979 u8 8),Z7706,(R u1 Z89 1)⟩,⟨Z1091,(R (R Z4877 u8 8) u103 103),Z1091,Z1091⟩,⟨(R Z1945 u34 34),Z5475,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u120 Z2874 120),Z6212,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z286,(R Z4261 u20 20),Z286,Z286⟩,⟨Z1310,Z5129,Z1310,Z1310⟩,⟨Z2233,(R Z5610 u106 106),Z2233,Z2233⟩,⟨(R u60 Z3067 60),Z6514,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4586,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1444,(R Z5237 u79 79),Z1444,Z1444⟩,⟨(R u109 Z2411 109),(R Z5737 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,Z6728,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4797 u8 8) u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5344 u20 20) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),Z6012,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3645,Z7182,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4007 u8 8),Z7806,(R u65 Z127 65)⟩,⟨Z1141,(R Z5059 u79 79),Z1141,Z1141⟩,⟨Z1984,Z5521,Z1984,Z1984⟩,⟨(R u113 Z2933 113),Z6270,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z318,Z4318,Z318,Z318⟩,⟨Z1349,(R (R Z5165 u103 103) u106 106),Z1349,Z1349⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z5637 u106 106),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3197,Z6594,Z3197,Z3197⟩⟩,⟨⟨Z554,(R Z4667 u106 106),Z554,Z554⟩,⟨(R u93 Z1488 93),(R (R Z5261 u79 79) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2498 49),Z5782,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3455,Z6903,Z3455,Z3455⟩⟩,⟨⟨Z933,(R Z4816 u8 8),Z933,Z933⟩,⟨(R u98 Z1751 98),(R (R Z5374 u20 20) u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2713 113),Z6050,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3715,Z7314,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,Z7517,(R u65 Z20 65)⟩,⟨Z985,(R (R Z4841 u8 8) u103 103),Z985,Z985⟩,⟨(R u44 Z1823 44),(R Z5411 u20 20),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2776 120),Z6106,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z182 76),Z4130,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1191,(R Z5083 u20 20),Z1191,Z1191⟩,⟨(R u120 Z2070 120),(R Z5551 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3000 60),Z6390,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 Z390 80),Z4418,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1382,(R (R (R Z5200 u20 20) u79 79) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2328 109),(R (R Z5680 u103 103) u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u120 Z3298 120),Z6663,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z688,(R Z4763 u8 8),Z688,Z688⟩,⟨(R u29 Z1508 29),(R (R Z5290 u79 79) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2549 113),(R Z5841 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3528,Z6989,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,Z7582,(R u1 Z43 1)⟩,⟨Z1039,(R (R Z4861 u8 8) u106 106),Z1039,Z1039⟩,⟨(R u98 Z1857 98),(R Z5456 u103 103),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u120 Z2817 120),Z6158,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z255,(R Z4210 u79 79),Z255,Z255⟩,⟨(R u29 Z1255 29),(R Z5108 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2155,Z5593,Z2155,Z2155⟩,⟨(R Z3047 u124 124),Z6438,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z459,Z4518,Z459,Z459⟩,⟨Z1409,(R Z5220 u79 79),Z1409,Z1409⟩,⟨(R u109 Z2365 109),Z5719,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3327,(R Z6688 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4783 u8 8) u79 79),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5321 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),Z5976,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,Z7087,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3986 u8 8) u20 20),Z7721,(R u1 Z99 1)⟩,⟨(R u24 Z1099 24),(R (R Z4883 u8 8) u106 106),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u98 Z1956 98),(R Z5483 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u120 Z2883 120),Z6220,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z291,(R Z4266 u20 20),Z291,Z291⟩,⟨Z1321,(R Z5141 u106 106),Z1321,Z1321⟩,⟨(R Z2238 u108 108),Z5616,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6524,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z524,Z4614,Z524,Z524⟩,⟨(R u76 Z1451 76),(R Z5242 u79 79),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u80 Z2471 80),Z5752,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3384,Z6801,Z3384,Z3384⟩⟩,⟨⟨(R Z906 u20 20),(R Z4801 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u24 Z1611 24),(R Z5351 u20 20),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6020,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3668,Z7221,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z139,(R Z4014 u8 8),Z7840,Z139⟩,⟨(R Z1145 u88 88),(R Z5063 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z5526,Z1996,Z1996⟩,⟨Z2946,Z6280,Z2946,Z2946⟩⟩,⟨⟨(R Z324 u8 8),Z4334,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1354,(R Z5171 u103 103),Z1354,Z1354⟩,⟨(R u45 Z2307 45),Z5652,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3208,(R Z6600 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z594 76),Z4703,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1492 93),(R Z5267 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),(R Z5791 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,Z6921,Z3462,Z3462⟩⟩,⟨⟨(R Z957 u20 20),(R Z4820 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5381 u20 20),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2731,Z6066,Z2731,Z2731⟩,⟨Z3735,Z7344,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,Z7533,(R u65 Z25 65)⟩,⟨Z1018,(R Z4847 u8 8),Z1018,Z1018⟩,⟨(R u44 Z1827 44),(R Z5423 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2780,Z6118,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z187 76),(R Z4162 u106 106),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1195 u88 88),Z5089,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2075 120),(R Z5561 u103 103),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u60 Z3009 60),(R Z6400 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z402 u88 88),Z4434,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1388,(R (R Z5206 u20 20) u79 79),Z1388,Z1388⟩,⟨(R u45 Z2332 45),(R Z5692 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3305 120),(R Z6670 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4769 u8 8) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5296 u79 79) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z5855,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3550,(R Z7008 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3881,Z7606,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u29 Z1044 29),(R Z4867 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),Z5463,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2828,(R Z6168 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z267,(R (R Z4227 u79 79) u106 106),Z267,Z267⟩,⟨(R u93 Z1286 93),Z5114,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2197 44),Z5599,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3051,(R Z6446 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z477,(R Z4527 u106 106),Z477,Z477⟩,⟨Z1413,(R Z5226 u79 79),Z1413,Z1413⟩,⟨(R u45 Z2386 45),(R (R Z5725 u103 103) u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,Z6696,Z3339,Z3339⟩⟩,⟨⟨Z830,(R (R Z4787 u8 8) u20 20),Z830,Z830⟩,⟨(R u29 Z1565 29),(R Z5329 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),Z5988,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3614,Z7122,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3994 u8 8),Z7727,(R u1 Z103 1)⟩,⟨(R u24 Z1111 24),(R Z4889 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1966,(R Z5489 u106 106),Z1966,Z1966⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6232 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z295,(R Z4278 u20 20),Z295,Z295⟩,⟨Z1329,(R Z5150 u106 106),Z1329,Z1329⟩,⟨(R u44 Z2244 44),Z5623,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6572,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4627 u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1469 29),(R Z5249 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2482 u108 108),Z5760,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3417,(R Z6855 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z922,(R (R Z4805 u8 8) u103 103),Z922,Z922⟩,⟨(R u80 Z1644 80),(R Z5361 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u120 Z2667 120),(R Z6027 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3682,Z7245,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4022 u8 8) u106 106),Z7846,(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1149 24),(R Z5067 u79 79),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2003,Z5533,Z2003,Z2003⟩,⟨(R u60 Z2959 60),Z6350,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z347 u79 79),Z4351,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1358,(R Z5177 u106 106),Z1358,Z1358⟩,⟨(R u109 Z2315 109),(R Z5656 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),Z6612,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4751 u8 8) u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1496 93),(R Z5271 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),Z5802,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,Z6950,Z3467,Z3467⟩⟩,⟨⟨Z962,(R Z4827 u8 8),Z962,Z962⟩,⟨Z1770,(R Z5388 u20 20),Z1770,Z1770⟩,⟨(R Z2757 u56 56),Z6078,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3758,Z7367,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3765,Z7493,(R u1 Z7 1)⟩,⟨Z971,(R Z4832 u8 8),Z971,Z971⟩,⟨Z1800,(R (R Z5396 u20 20) u103 103),Z1800,Z1800⟩,⟨Z2769,Z6088,Z2769,Z2769⟩⟩,⟨⟨Z173,(R Z4031 u8 8),Z173,Z173⟩,⟨(R u24 Z1158 24),(R Z5074 u20 20),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2041,Z5541,Z2041,Z2041⟩,⟨Z2990,Z6378,Z2990,Z2990⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4386,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1369,(R (R Z5193 u20 20) u79 79),Z1369,Z1369⟩,⟨(R u109 Z2320 109),(R Z5664 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,(R Z6626 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z618,(R Z4756 u8 8),Z618,Z618⟩,⟨(R u29 Z1501 29),(R Z5279 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z5818 u103 103) u106 106),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3495,Z6962,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3861,Z7544,(R (R u65 Z34 65) u97 97)⟩,⟨Z1029,(R (R Z4852 u8 8) u106 106),Z1029,Z1029⟩,⟨(R u44 Z1838 44),(R Z5436 u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2805,Z6138,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z207 1),Z4182,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1200,(R Z5095 u106 106),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z5572,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3038,Z6420,Z3038,Z3038⟩⟩,⟨⟨(R u1 Z421 1),Z4462,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1400,(R Z5211 u79 79),Z1400,Z1400⟩,⟨(R u45 Z2337 45),(R Z5709 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,Z6678,Z3318,Z3318⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4774 u8 8) u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5306 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z5956,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3566,(R Z7026 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3886,(R Z7631 u64 64),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1082 93),(R Z4874 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5468,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u120 Z2869 120),Z6198,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z282,(R Z4254 u20 20),Z282,Z282⟩,⟨Z1304,Z5122,Z1304,Z1304⟩,⟨Z2229,Z5607,Z2229,Z2229⟩,⟨(R u60 Z3061 60),Z6504,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4558 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1440,(R Z5234 u79 79),Z1440,Z1440⟩,⟨(R u45 Z2397 45),(R Z5732 u106 106),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3357,(R Z6708 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4792 u8 8) u20 20) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5335 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),Z6006,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3620,Z7160,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4002 u8 8),(R Z7786 u64 64),(R u65 Z118 65)⟩,⟨Z1138,(R Z4903 u8 8),Z1138,Z1138⟩,⟨Z1978,Z5502,Z1978,Z1978⟩,⟨(R u113 Z2921 113),Z6258,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,(R Z4306 u20 20),Z300,Z300⟩,⟨Z1344,Z5160,Z1344,Z1344⟩,⟨(R u44 Z2253 44),(R Z5632 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3182 u64 64),Z6586,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4654 u106 106),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1485 93),(R Z5258 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2494 49),(R Z5772 u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3451,Z6885,Z3451,Z3451⟩⟩,⟨⟨Z927,(R Z4812 u8 8),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5368 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2688 49),Z6038,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3699,Z7309,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,Z7513,(R u1 Z13 1)⟩,⟨Z982,(R Z4838 u8 8),Z982,Z982⟩,⟨(R Z1815 u97 97),(R Z5403 u20 20),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u120 Z2773 120),Z6096,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4047 u8 8),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1167,(R Z5078 u20 20),Z1167,Z1167⟩,⟨Z2067,Z5545,Z2067,Z2067⟩,⟨(R (R Z2996 u106 106) u124 124),Z6384,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u80 Z384 80),Z4402,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1377,(R (R Z5197 u20 20) u79 79),Z1377,Z1377⟩,⟨(R u109 Z2324 109),Z5671,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u120 Z3292 120),Z6658,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4760 u8 8) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R (R Z5285 u79 79) u103 103) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R Z5830 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3503,(R Z6970 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R Z7565 u64 64),(R u1 Z38 1)⟩,⟨(R Z1036 u88 88),(R Z4858 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1850,(R Z5446 u103 103),Z1850,Z1850⟩,⟨(R Z2811 u56 56),Z6150,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4198 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),Z5105,(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u44 Z2140 44),Z5588,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3044,Z6432,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z447 65),Z4493,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R (R Z5215 u79 79) u106 106),Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z5716,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3323,Z6683,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4778 u8 8) u79 79),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1552,(R Z5318 u20 20),Z1552,Z1552⟩,⟨(R u49 Z2579 49),Z5966,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3574,Z7034,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3982 u8 8) u79 79),Z7709,(R u1 Z90 1)⟩,⟨Z1095,(R (R Z4878 u8 8) u103 103),Z1095,Z1095⟩,⟨(R Z1946 u34 34),Z5476,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u120 Z2877 120),Z6214,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z287,(R Z4262 u20 20),Z287,Z287⟩,⟨Z1311,(R Z5131 u106 106),Z1311,Z1311⟩,⟨Z2235,Z5611,Z2235,Z2235⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6516,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z502,(R Z4595 u106 106),Z502,Z502⟩,⟨(R u76 Z1445 76),(R Z5238 u79 79),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2420 109),Z5738,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,Z6729,Z3375,Z3375⟩⟩,⟨⟨Z883,(R (R Z4798 u8 8) u20 20),Z883,Z883⟩,⟨(R u93 Z1592 93),(R (R Z5345 u20 20) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2617 113),Z6014,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3647,Z7207,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4009 u8 8),Z7810,(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R Z5060 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1987,Z5522,Z1987,Z1987⟩,⟨(R u113 Z2934 113),Z6272,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z320,Z4319,Z320,Z320⟩,⟨Z1350,(R Z5166 u103 103),Z1350,Z1350⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5638,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3205,Z6596,Z3205,Z3205⟩⟩,⟨⟨Z558,(R Z4671 u106 106),Z558,Z558⟩,⟨(R u93 Z1489 93),(R Z5262 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2502 49),Z5788,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3456,Z6908,Z3456,Z3456⟩⟩,⟨⟨Z934,(R Z4817 u8 8),Z934,Z934⟩,⟨(R u98 Z1754 98),(R Z5376 u20 20),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2714 113),Z6052,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3729,Z7321,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,Z7519,(R u65 Z21 65)⟩,⟨Z986,(R (R Z4842 u8 8) u106 106),Z986,Z986⟩,⟨Z1824,(R Z5417 u20 20),Z1824,Z1824⟩,⟨Z2777,Z6108,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z184 76),Z4138,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1192,(R Z5086 u20 20),Z1192,Z1192⟩,⟨(R u120 Z2072 120),(R Z5552 u106 106),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u60 Z3004 60),Z6392,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z392,Z4422,Z392,Z392⟩,⟨Z1383,(R (R (R Z5201 u20 20) u79 79) u106 106),Z1383,Z1383⟩,⟨Z2329,(R Z5682 u103 103),Z2329,Z2329⟩,⟨(R u120 Z3299 120),Z6664,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z689,(R Z4766 u8 8),Z689,Z689⟩,⟨(R u29 Z1509 29),(R (R Z5291 u79 79) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),(R Z5845 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3545,(R Z6991 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,Z7585,(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),(R Z4862 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u98 Z1860 98),(R Z5457 u106 106),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u120 Z2818 120),Z6162,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z256,(R Z4211 u79 79),Z256,Z256⟩,⟨(R u29 Z1266 29),Z5109,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2161 u34 34),Z5596,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3048 u124 124),Z6440,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z465,(R Z4523 u103 103),Z465,Z465⟩,⟨Z1410,(R Z5221 u79 79),Z1410,Z1410⟩,⟨Z2382,Z5720,Z2382,Z2382⟩,⟨Z3333,Z6690,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4784 u8 8) u20 20),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5322 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),Z5978,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3595,Z7099,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3987 u8 8) u20 20),(R Z7722 u64 64),(R u1 Z100 1)⟩,⟨Z1105,(R (R Z4884 u8 8) u106 106),Z1105,Z1105⟩,⟨(R u98 Z1957 98),(R Z5486 u103 103),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u120 Z2887 120),Z6224,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z292,(R Z4269 u20 20),Z292,Z292⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨(R Z2239 u108 108),(R Z5617 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6528,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z525,Z4618,Z525,Z525⟩,⟨(R u76 Z1453 76),(R Z5245 u79 79),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u80 Z2476 80),(R Z5753 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3385,Z6836,Z3385,Z3385⟩⟩,⟨⟨(R Z907 u20 20),(R Z4802 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5353 u20 20),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u120 Z2660 120),Z6022,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3675,Z7224,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z4015 u8 8),(R Z7841 u64 64),Z141⟩,⟨Z1146,(R Z5064 u79 79),Z1146,Z1146⟩,⟨Z1998,Z5527,Z1998,Z1998⟩,⟨(R u60 Z2947 60),Z6286,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4338 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1355,(R Z5172 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2312 45),Z5653,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,Z6606,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4707,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1493 93),(R Z5268 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R Z5797 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,Z6926,Z3463,Z3463⟩⟩,⟨⟨(R Z958 u20 20),(R Z4821 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z5383 u20 20) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2734,Z6068,Z2734,Z2734⟩,⟨Z3739,Z7347,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,Z7534,(R u65 Z26 65)⟩,⟨Z1019,(R Z4848 u8 8),Z1019,Z1019⟩,⟨Z1828,Z5426,Z1828,Z1828⟩,⟨Z2785,Z6120,Z2785,Z2785⟩⟩,⟨⟨Z190,(R Z4163 u106 106),Z190,Z190⟩,⟨(R Z1196 u88 88),Z5091,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 Z2076 120),(R Z5566 u106 106),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3015,Z6408,Z3015,Z3015⟩⟩,⟨⟨Z406,(R Z4442 u106 106),Z406,Z406⟩,⟨Z1391,(R (R Z5207 u20 20) u79 79),Z1391,Z1391⟩,⟨(R u45 Z2333 45),Z5693,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3306,(R Z6671 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z696,(R (R Z4770 u8 8) u79 79),Z696,Z696⟩,⟨(R u93 Z1529 93),(R (R Z5297 u79 79) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z5856,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3555,Z7011,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,Z7608,(R u65 Z66 65)⟩,⟨(R u29 Z1056 29),(R (R Z4868 u8 8) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1894,Z5464,Z1894,Z1894⟩,⟨Z2831,Z6180,Z2831,Z2831⟩⟩,⟨⟨(R Z270 u8 8),(R Z4234 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),Z5115,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2198 44),(R Z5600 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 Z3054 60),(R Z6448 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z478,Z4533,Z478,Z478⟩,⟨Z1414,(R (R Z5227 u79 79) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2393 45),(R Z5726 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3351,(R Z6698 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4788 u8 8) u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5330 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),Z5994,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3615,Z7125,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3995 u8 8),Z7730,(R u1 Z104 1)⟩,⟨Z1114,(R Z4892 u8 8),Z1114,Z1114⟩,⟨(R u98 Z1967 98),(R Z5492 u106 106),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6238,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z296,(R (R Z4282 u20 20) u103 103),Z296,Z296⟩,⟨Z1330,Z5152,Z1330,Z1330⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z5625 u103 103) u106 106),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6578,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4629 u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z5250 u79 79) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),(R (R Z5761 u103 103) u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3418,Z6857,Z3418,Z3418⟩⟩,⟨⟨Z923,(R (R Z4806 u8 8) u106 106),Z923,Z923⟩,⟨(R u80 Z1648 80),(R Z5362 u20 20),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2670,(R Z6028 u64 64),Z2670,Z2670⟩,⟨Z3684,Z7259,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4023 u8 8) u106 106),(R Z7848 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1151 24),(R Z5068 u79 79),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2030,(R Z5534 u103 103),Z2030,Z2030⟩,⟨(R u60 Z2962 60),Z6352,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4362,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1359,Z5178,Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z5657,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),Z6614,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4752 u8 8) u20 20),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1497 93),(R Z5272 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),Z5805,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,Z6954,Z3488,Z3488⟩⟩,⟨⟨Z967,(R Z4828 u8 8),Z967,Z967⟩,⟨Z1787,(R Z5389 u20 20),Z1787,Z1787⟩,⟨(R u120 Z2762 120),Z6080,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3759,Z7385,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,Z7495,(R u1 Z8 1)⟩,⟨Z972,(R Z4833 u8 8),Z972,Z972⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5398 u20 20) u106 106),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2770,Z6090,Z2770,Z2770⟩⟩,⟨⟨Z174,(R Z4042 u8 8),Z174,Z174⟩,⟨Z1160,(R Z5075 u20 20),Z1160,Z1160⟩,⟨(R Z2051 u56 56),Z5542,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6380,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z380,(R Z4390 u103 103),Z380,Z380⟩,⟨Z1370,(R (R Z5194 u20 20) u79 79),Z1370,Z1370⟩,⟨(R u109 Z2321 109),Z5666,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,(R Z6628 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4757 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5280 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R (R Z5821 u103 103) u106 106),Z2522,Z2522⟩,⟨Z3498,Z6966,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R Z7545 u64 64),Z35⟩,⟨Z1030,(R Z4853 u8 8),Z1030,Z1030⟩,⟨(R u98 Z1845 98),Z5438,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2807,Z6140,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z221 65),Z4186,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1203 24),Z5097,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2122 109),Z5579,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3041,Z6426,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z434 65),Z4470,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z5212 u79 79),Z1401,Z1401⟩,⟨(R u45 Z2338 45),(R Z5710 u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,Z6680,Z3319,Z3319⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4775 u8 8) u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5313 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,Z5958,Z2575,Z2575⟩,⟨Z3569,Z7028,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3931,Z7699,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u93 Z1083 93),(R Z4875 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z5472,Z1924,Z1924⟩,⟨(R u120 Z2871 120),Z6200,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z283,(R Z4255 u20 20),Z283,Z283⟩,⟨Z1307,Z5125,Z1307,Z1307⟩,⟨Z2230,Z5608,Z2230,Z2230⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6510,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4563 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1441,(R Z5235 u79 79),Z1441,Z1441⟩,⟨(R u45 Z2398 45),(R Z5733 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,(R Z6712 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4793 u8 8) u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5341 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),Z6008,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3642,Z7165,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4003 u8 8),Z7789,(R u65 Z125 65)⟩,⟨Z1139,(R (R Z5057 u20 20) u79 79),Z1139,Z1139⟩,⟨Z1982,(R Z5514 u106 106),Z1982,Z1982⟩,⟨(R u113 Z2927 113),Z6260,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z315,(R Z4310 u20 20),Z315,Z315⟩,⟨Z1347,Z5163,Z1347,Z1347⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z5633 u106 106),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3183,Z6588,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z547 76),(R Z4655 u106 106),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1486 93),(R Z5259 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),(R Z5773 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3452,Z6892,Z3452,Z3452⟩⟩,⟨⟨Z930,(R Z4814 u8 8),Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5371 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2693 49),Z6046,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3703,Z7311,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,Z7514,(R u1 Z18 1)⟩,⟨Z983,(R Z4839 u8 8),Z983,Z983⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5407 u20 20),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u120 Z2774 120),(R Z6098 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z179,(R Z4122 u79 79),Z179,Z179⟩,⟨Z1186,(R Z5079 u20 20),Z1186,Z1186⟩,⟨(R u120 Z2068 120),Z5546,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6386,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z386,Z4403,Z386,Z386⟩,⟨Z1380,(R (R Z5198 u20 20) u79 79),Z1380,Z1380⟩,⟨(R u109 Z2325 109),(R Z5673 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,Z6660,Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4761 u8 8) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5286 u79 79) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),(R Z5831 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,Z6986,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7579,(R u1 Z40 1)⟩,⟨(R Z1037 u88 88),(R Z4859 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1854,(R Z5447 u106 106),Z1854,Z1854⟩,⟨(R Z2812 u56 56),Z6154,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z244,(R Z4202 u79 79),Z244,Z244⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z5106,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z2146,(R Z5591 u106 106),Z2146,Z2146⟩,⟨Z3045,Z6434,Z3045,Z3045⟩⟩,⟨⟨(R u65 Z452 65),Z4495,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,(R Z5216 u79 79),Z1407,Z1407⟩,⟨(R u109 Z2363 109),(R Z5717 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,Z6684,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4779 u8 8) u79 79),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1553,(R (R Z5319 u20 20) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2586 49),Z5968,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3575,(R Z7035 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3983 u8 8) u79 79),Z7710,(R u1 Z91 1)⟩,⟨(R u24 Z1096 24),(R (R Z4881 u8 8) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1948,(R (R Z5481 u103 103) u106 106),Z1948,Z1948⟩,⟨(R u120 Z2878 120),Z6216,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z289,(R Z4263 u20 20),Z289,Z289⟩,⟨Z1315,Z5133,Z1315,Z1315⟩,⟨(R Z2236 u108 108),Z5612,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6520,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R Z510 u106 106),Z4602,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u76 Z1447 76),(R (R Z5239 u79 79) u103 103),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2435,Z5745,Z2435,Z2435⟩,⟨Z3378,(R Z6730 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R Z904 u20 20),(R Z4799 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1594 93),(R Z5347 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2626,Z6016,Z2626,Z2626⟩,⟨Z3649,Z7216,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4010 u8 8),(R Z7816 u64 64),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),(R Z5061 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1990,(R Z5524 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2939 113),Z6274,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4330,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1351,(R Z5167 u103 103),Z1351,Z1351⟩,⟨(R u45 Z2297 45),Z5645,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,(R Z6598 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z564 u79 79),Z4675,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1490 93),(R Z5263 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R Z5789 u103 103) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,Z6911,Z3458,Z3458⟩⟩,⟨⟨Z936,(R (R Z4818 u8 8) u103 103),Z936,Z936⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R Z5377 u20 20),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R u113 Z2719 113),Z6058,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3732,Z7323,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,Z7520,(R u65 Z22 65)⟩,⟨Z988,(R Z4843 u8 8),Z988,Z988⟩,⟨Z1825,Z5418,Z1825,Z1825⟩,⟨Z2778,Z6114,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z185 76),Z4142,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1193,(R Z5087 u20 20),Z1193,Z1193⟩,⟨(R u120 Z2073 120),Z5554,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3005 60),Z6394,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 Z394 80),Z4425,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1384,(R (R Z5202 u20 20) u79 79),Z1384,Z1384⟩,⟨(R u45 Z2330 45),(R Z5688 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3300,Z6666,Z3300,Z3300⟩⟩,⟨⟨(R Z692 u16 16),(R Z4767 u8 8),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5292 u79 79) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z5846 u106 106),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3546,Z7003,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,Z7599,(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),(R Z4863 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1869 u108 108),Z5459,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2820 120),Z6164,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z264,(R Z4218 u79 79),Z264,Z264⟩,⟨Z1278,Z5110,Z1278,Z1278⟩,⟨Z2189,Z5597,Z2189,Z2189⟩,⟨(R Z3049 u124 124),Z6442,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z466,(R Z4525 u106 106),Z466,Z466⟩,⟨Z1411,(R Z5224 u79 79),Z1411,Z1411⟩,⟨(R u45 Z2384 45),Z5723,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3335,Z6692,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4785 u8 8) u20 20),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5325 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2590 49),Z5980,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3596,Z7103,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3990 u8 8),Z7724,(R u1 Z101 1)⟩,⟨(R u24 Z1107 24),(R (R Z4887 u8 8) u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z1962 98),(R Z5487 u103 103),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6228,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z293,(R Z4270 u20 20),Z293,Z293⟩,⟨Z1323,Z5146,Z1323,Z1323⟩,⟨(R Z2240 u108 108),(R Z5618 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6532 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z528,(R (R Z4621 u103 103) u106 106),Z528,Z528⟩,⟨(R u76 Z1456 76),(R Z5246 u79 79),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u80 Z2477 80),(R Z5754 u106 106),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3412,Z6848,Z3412,Z3412⟩⟩,⟨⟨Z920,(R Z4803 u8 8),Z920,Z920⟩,⟨(R u80 Z1638 80),(R Z5357 u20 20),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 Z2661 120),Z6024,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3679,Z7239,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4019 u8 8) u103 103),(R Z7842 u64 64),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1147 u88 88),(R (R Z5065 u79 79) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,Z5531,Z1999,Z1999⟩,⟨(R u60 Z2957 60),Z6288,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z329,(R Z4343 u106 106),Z329,Z329⟩,⟨Z1356,(R Z5173 u106 106),Z1356,Z1356⟩,⟨(R u109 Z2313 109),Z5654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z6608,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4730,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5269 u79 79) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R Z5800 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,Z6929,Z3464,Z3464⟩⟩,⟨⟨(R Z959 u20 20),(R Z4824 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z5384 u20 20),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2742,Z6070,Z2742,Z2742⟩,⟨Z3741,Z7350,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,Z7540,(R u65 Z28 65)⟩,⟨Z1023,(R Z4849 u8 8),Z1023,Z1023⟩,⟨(R u44 Z1835 44),Z5432,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2787,Z6126,Z2787,Z2787⟩⟩,⟨⟨Z194,Z4166,Z194,Z194⟩,⟨(R Z1197 u88 88),Z5092,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2083,(R Z5567 u106 106),Z2083,Z2083⟩,⟨Z3016,Z6414,Z3016,Z3016⟩⟩,⟨⟨(R u1 Z408 1),Z4449,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,(R Z5208 u79 79),Z1394,Z1394⟩,⟨(R u45 Z2334 45),Z5700,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u120 Z3310 120),(R Z6672 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4771 u8 8) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),(R Z5298 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),Z5868,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3560,Z7013,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,Z7619,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R Z4869 u8 8) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z5465 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2839 u103 103),Z6182,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z276,(R Z4235 u79 79),Z276,Z276⟩,⟨(R u93 Z1292 93),Z5118,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2199 44),(R Z5601 u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6498,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R Z480 u12 12),Z4535,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u60 Z1417 60),(R (R Z5228 u79 79) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2394 45),(R Z5727 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R Z6700 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4789 u8 8) u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5331 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),Z5996,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3616,Z7137,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3998 u8 8),(R Z7731 u64 64),(R u65 Z115 65)⟩,⟨Z1120,(R Z4893 u8 8),Z1120,Z1120⟩,⟨(R u98 Z1968 98),(R Z5493 u106 106),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6242,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z297,(R (R Z4286 u20 20) u106 106),Z297,Z297⟩,⟨Z1335,(R Z5157 u103 103),Z1335,Z1335⟩,⟨(R u44 Z2247 44),(R Z5627 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3158,Z6580,Z3158,Z3158⟩⟩,⟨⟨(R Z536 u12 12),(R Z4631 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1477 29),(R (R Z5251 u79 79) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),(R Z5762 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3422,(R Z6873 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z924,(R Z4807 u8 8),Z924,Z924⟩,⟨(R u80 Z1651 80),(R Z5363 u20 20),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u120 Z2673 120),Z6030,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3688,Z7280,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4026 u8 8),(R Z7852 u64 64),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1152 24),(R Z5071 u79 79),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2031,(R Z5535 u106 106),Z2031,Z2031⟩,⟨Z2963,Z6360,Z2963,Z2963⟩⟩,⟨⟨(R Z349 u103 103),Z4378,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1360,Z5182,Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z5658,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z6616,Z3237,Z3237⟩⟩,⟨⟨(R u76 Z605 76),(R Z4753 u8 8),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1498 93),(R Z5275 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),Z5809,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z6956,Z3489,Z3489⟩⟩,⟨⟨Z968,(R Z4829 u8 8),Z968,Z968⟩,⟨Z1788,(R (R Z5391 u20 20) u103 103),Z1788,Z1788⟩,⟨(R u120 Z2763 120),Z6082,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3762,Z7390,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34430 ok34430)
