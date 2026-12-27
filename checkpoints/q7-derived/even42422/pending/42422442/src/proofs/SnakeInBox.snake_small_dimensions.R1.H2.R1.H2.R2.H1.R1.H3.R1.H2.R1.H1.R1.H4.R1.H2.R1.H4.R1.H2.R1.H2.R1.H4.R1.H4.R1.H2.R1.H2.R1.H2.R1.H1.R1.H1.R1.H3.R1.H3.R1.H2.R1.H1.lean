import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s24020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379382255796850196496) (lf 57349) (lf 57349)) (node (lf 103914386137229) (lf 882780299124572168) (lf 103914386137229) (lf 103914386137229)) (lf 116561655931012) (lf 15369543845)) (node (node (lf 79791760605869319544422404) (lf 6346436651858344083484) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766217) (lf 108861583835156) (lf 11342766217) (lf 11342766217)) (lf 12249124497688330010636) (lf 16040943791)) (node (node (lf 10671480971) (lf 8855337967672552390696) (lf 10671480971) (lf 10671480971)) (node (lf 131953073651856) (lf 118759604551736) (lf 131953073651856) (lf 131953073651856)) (lf 135804250415303) (lf 3227907)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 9002893903664964468772) (lf 31339772813337) (lf 31339772813337)) (lf 761885) (lf 3506497))) (node (node (node (lf 2483134469) (lf 92368640737296) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552459918) (lf 6051198665889813790732) (lf 999903581552459918) (lf 999903581552459918)) (lf 15503777927) (lf 16040911047)) (node (node (lf 6198790635083801870468) (lf 7822239228152575868956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 90170020102166) (lf 15772000427) (lf 15772000427)) (lf 5436416017) (lf 16175177961)) (node (node (lf 9731956877) (lf 109962706092076) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299813) (lf 127556637229126) (lf 64325524299813) (lf 64325524299813)) (lf 53332287332425) (lf 3457297)) (node (node (lf 118208171532435) (lf 11141341222) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716906541208) (lf 9076861023945032040484) (lf 101716906541208) (lf 101716906541208)) (lf 1826975) (lf 3457357))) (node (node (node (lf 1105927) (lf 8855337954478412857360) (lf 1105927) (lf 1105927)) (node (lf 1026919682631073957) (lf 6789140486433576091660) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 57730333745221) (lf 132506789388457)) (node (node (lf 1946263563) (lf 92369580261406) (lf 1946263563) (lf 1946263563)) (node (lf 15906218149) (lf 8707601875600417259542) (lf 15906218149) (lf 15906218149)) (lf 64327135043605) (lf 13724904574675183108148)) (node (node (lf 46731190542357) (lf 116559910174766) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 135254426697816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709622395033) (lf 3473695)) (node (node (lf 48932092846103) (lf 8559919828922833928200) (lf 48932092846103) (lf 48932092846103)) (node (lf 499741) (lf 1062958370958999622) (lf 499741) (lf 499741)) (lf 140752589668572) (lf 3473761))) (node (node (node (lf 11208351879) (lf 7379508360984463310872) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 118756785979406) (lf 1384489) (lf 1384489)) (lf 128107668906121) (lf 7584194667)) (node (node (lf 774704907278172292) (lf 123155906297886) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384938639) (lf 130852890460196) (lf 131403384938639) (lf 131403384938639)) (lf 134705007206549) (lf 17248985325)) (node (node (lf 117108257235077) (lf 116560447045686) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 8707610890496253411364) (lf 101717107859607) (lf 101717107859607)) (lf 1810643) (lf 3506477)) (node (node (lf 119309428007049) (lf 130851011411976) (lf 119309428007049) (lf 119309428007049)) (lf 4228243487) (lf 7852597349) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 83572547584016) (lf 1138821) (lf 1138821)) (node (lf 990895282651873428) (lf 8560181037701221892104) (lf 990895282651873428) (lf 990895282651873428)) (lf 1630279) (lf 7047274567)) (node (node (lf 92918464454791) (lf 8855193845887406506012) (lf 92918464454791) (lf 92918464454791)) (node (lf 12416524453) (lf 129752305074196) (lf 12416524453) (lf 12416524453)) (lf 13624729743) (lf 62129856946281)) (node (node (lf 11745222791) (lf 8265105207707556298792) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 135252279214136) (lf 12282405043) (lf 12282405043)) (lf 9076798002144061571270) (lf 3449251)) (node (node (lf 84023517546404981246148614) (lf 1966192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 8707755005684329529380) (lf 3825639449) (lf 3825639449)) (lf 1810645) (lf 3195205))) (node (node (node (lf 4630814725) (lf 94567664025616) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418941878276) (lf 90169349013516) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 48933166964805) (lf 15503777959)) (node (node (lf 7379454317793767399558) (lf 8855337961075482624028) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1053937981860438154) (lf 10066984982) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 62128917192721) (lf 1990771)) (node (node (lf 1204243) (lf 117659287601196) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 135253218738246) (lf 101716973740181) (lf 101716973740181)) (lf 12691792317210438565960) (lf 3162391)) (node (node (lf 6715326495144419672198) (lf 15570526312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558540946620442) (lf 8560262118987189125158) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 70925010329681) (lf 3391829))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (node (lf 10846928735012546469894) (lf 8560027917512914272268) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 48933703852041) (lf 1080992019110461608)) (node (node (lf 3020136461) (lf 95668115193886) (lf 3020136461) (lf 3020136461)) (node (lf 8707709974640019669132) (lf 9445471638550141501462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 102762974708232082422267924) (lf 16443547829)) (node (node (lf 83418980732527781374738436) (lf 131953073193006) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 140753058660456) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1008925627905540248) (lf 3227941)) (node (node (lf 48932092846089) (lf 6124994647185017716744) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 8560262136579375169606) (lf 12685058221) (lf 12685058221)) (lf 876645) (lf 3195235))) (node (node (node (lf 13356032135) (lf 7822320290746845429784) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 6789140487533087719438) (lf 31338833174537) (lf 31338833174537)) (lf 1044953874296258696) (lf 132507057873069)) (node (node (lf 25840603750411) (lf 7822194198753371848744) (lf 25840603750411) (lf 25840603750411)) (node (lf 16174669997) (lf 101166210285606) (lf 16174669997) (lf 16174669997)) (lf 9003002018649834406036) (lf 140753864851644)) (node (node (lf 117110136348821) (lf 8855392028460266979400) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 7305739405685070168100) (lf 135801968418967) (lf 135801968418967)) (lf 1827019) (lf 3424565)) (node (node (lf 7969822186296669536392) (lf 6125057697579801018376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015575691422) (lf 7852564549) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 7822122127965194256400) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 1044909887320621064) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12027736550504451858438) (lf 7986798663)) (node (node (lf 92918464454789) (lf 6715389547731715719196) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160357) (lf 6125057704176870785044) (lf 128105521160357) (lf 128105521160357)) (lf 130856783528134) (lf 70926084153425)) (node (node (lf 9346855575561) (lf 1376296) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 118760409858116) (lf 16308953267) (lf 16308953267)) (lf 9076798002144061472918) (lf 3178761)) (node (node (lf 118207768879251) (lf 972854493581082636) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974313) (lf 9445624768634053771300) (lf 101717107974313) (lf 101717107974313)) (lf 6510338135) (lf 3162439))) (node (node (node (lf 13221568645) (lf 7822230214356251344912) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370608644) (lf 108861046964236) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 57729796874311) (lf 13282160193960349040712)) (node (node (lf 5033287691) (lf 116558702215196) (lf 5033287691) (lf 5033287691)) (node (lf 11068532865973856059428) (lf 135249997512726) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14295916691) (lf 16443662515)) (node (node (lf 14161191059) (lf 8855247898978539700270) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 15838576720) (lf 103916265447589) (lf 103916265447589)) (lf 123709622509781) (lf 3391773)) (node (node (lf 7896026205551489900678) (lf 16510050422) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564851) (lf 8707908139066776682552) (lf 1564851) (lf 1564851)) (lf 12987084341976450695256) (lf 3424599))) (node (node (node (lf 2617434119) (lf 7379400274593406222360) (lf 2617434119) (lf 2617434119)) (node (lf 100617059377319) (lf 9076536751577721241612) (lf 100617059377319) (lf 100617059377319)) (lf 128106595147973) (lf 1080992018976014504)) (node (node (lf 86321394720901) (lf 100066161770526) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 91270471270436) (lf 11745452199) (lf 11745452199)) (lf 134704470319301) (lf 13798700558169410289718)) (node (node (lf 117108257235091) (lf 109963242962996) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 140753461313646) (lf 65424633159703) (lf 65424633159703)) (lf 761931) (lf 3162407)) (node (node (lf 101715094462613) (lf 91268592222216) (lf 101715094462613) (lf 101715094462613)) (lf 1548461) (lf 1925349) (lf 3260777))) (node (node (node (lf 40133315338247) (lf 117657945423896) (lf 40133315338247) (lf 40133315338247)) (node (lf 57728185999397) (lf 9002749776382260445198) (lf 57728185999397) (lf 57728185999397)) (lf 1663115) (lf 16175177901)) (node (node (lf 87420906365067) (lf 7822230227550390878248) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611218065) (lf 127554489745446) (lf 11611218065) (lf 11611218065)) (lf 65426915254343) (lf 2105473)) (node (node (lf 7822230220957885309074) (lf 117661166649416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 8781478931584518651940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1663131) (lf 3359035)) (node (node (lf 253979) (lf 6789149491433807593480) (lf 253979) (lf 253979)) (lf 175930450886716) (lf 16443580645) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 86871082516496) (lf 1409359877) (lf 1409359877)) (node (lf 122606218043535) (lf 8560262102494514708488) (lf 122606218043535) (lf 122606218043535)) (lf 13490512007) (lf 16577798375)) (node (node (lf 92919001391241) (lf 95667980976156) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 8560027921910960783380) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 130856783495310) (lf 141303419363561)) (node (node (lf 1225023080250851340) (lf 98967589650476) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987412517) (lf 134153572876356) (lf 64324987412517) (lf 64324987412517)) (lf 48934106603545) (lf 3326217)) (node (node (lf 100615582834823) (lf 738675561106538518) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717040857256) (lf 9076770951952484466724) (lf 101717040857256) (lf 101717040857256)) (lf 1843423) (lf 3293511))) (node (node (node (lf 11074183301) (lf 100065222246416) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 129751768203276) (lf 99517413499013) (lf 99517413499013)) (lf 57729259986953) (lf 13282160193960348811304)) (node (node (lf 11476787339) (lf 131951865233436) (lf 11476787339) (lf 11476787339)) (node (lf 15906218155) (lf 7231862349700968775702) (lf 15906218155) (lf 15906218155)) (lf 1744981) (lf 1108019665060905138)) (node (node (lf 1220629) (lf 7896107279136445759534) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 17180917840) (lf 134702591025301) (lf 134702591025301)) (lf 123709622509721) (lf 3522845)) (node (node (lf 31337759301653) (lf 1044925283906158628) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 1098986069003206724) (lf 1466523) (lf 1466523)) (lf 141302345490649) (lf 3318163))) (node (node (node (lf 10134560903) (lf 6715371531134182948888) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531660455) (lf 82472901722126) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 128106595147913) (lf 15906726059)) (node (node (lf 6346382602072256233604) (lf 116558836432926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 11006509092) (lf 16040452263) (lf 16040452263)) (lf 134704738771141) (lf 135805928259766)) (node (node (lf 86321931657349) (lf 1474612) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669491) (lf 7231871364596804927524) (lf 135802102669491) (lf 135802102669491)) (lf 778267) (lf 3309863)) (node (node (lf 119309428007063) (lf 9127460872) (lf 119309428007063) (lf 119309428007063)) (lf 516143) (lf 1990891) (lf 3244397))) (node (node (node (lf 40134926082057) (lf 6346391615862070296604) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 90169885884436) (lf 101716168335525) (lf 101716168335525)) (lf 7315529741) (lf 13503521126143666995246)) (node (node (lf 96217938927759) (lf 7896026211044618059816) (lf 96217938927759) (lf 96217938927759)) (node (lf 95669055717520) (lf 140748629475366) (lf 95669055717520) (lf 95669055717520)) (lf 103366625961301253300994070) (lf 3162371)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7969876235535350530084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 794717) (lf 3375425)) (node (node (lf 1269899) (lf 8560036922513145774088) (lf 1269899) (lf 1269899)) (lf 11953940565910847266820) (lf 15906676933) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 7822104113566684741648) (lf 155655) (lf 155655)) (node (lf 121506572181645) (lf 9002893888271801679880) (lf 121506572181645) (lf 121506572181645)) (lf 125357748953220) (lf 1892455)) (node (node (lf 79791760605869320014209030) (lf 6641584557038233780252) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15637749927) (lf 9932767252) (lf 15637749927) (lf 15637749927)) (lf 12249124504285802479628) (lf 16040911023)) (node (node (lf 11745222795) (lf 109962437656616) (lf 11745222795) (lf 11745222795)) (node (lf 131952939434128) (lf 127555697705016) (lf 131952939434128) (lf 131952939434128)) (lf 119311441649815) (lf 3293443)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655849) (lf 9076680879959936892964) (lf 3825655849) (lf 3825655849)) (lf 15101305045) (lf 3522881))) (node (node (node (lf 4630618117) (lf 92368640737296) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 82472767504396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1035945575462789254) (lf 16040911015)) (node (node (lf 7379382255801213173892) (lf 100066027552796) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452171) (lf 101165136543766) (lf 11745452171) (lf 11745452171)) (lf 7584096337) (lf 17248952557)) (node (node (lf 9731956873) (lf 109962706092076) (lf 9731956873) (lf 9731956873)) (node (lf 64324987297813) (lf 129755660517446) (lf 64324987297813) (lf 64324987297813)) (lf 53332287332377) (lf 3490065)) (node (node (lf 100615985488007) (lf 13154607172) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 8560118003799113007142) (lf 516157) (lf 516157)) (lf 1843297) (lf 3490125))) (node (node (node (lf 1006706695) (lf 109960827043856) (lf 1006706695) (lf 1006706695)) (node (lf 1026915284316102788) (lf 7231862344203410636812) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 48933166948361) (lf 128108474212521)) (node (node (lf 24740957921293) (lf 94568603549726) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992653) (lf 8781388851895389683734) (lf 12684992653) (lf 12684992653)) (lf 102762974726248130400632900) (lf 16443662549)) (node (node (lf 46732801155093) (lf 117659421818926) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 140751984918616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1008925627905638600) (lf 3522847)) (node (node (lf 31337759285257) (lf 78074452492296) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 1071965570347958342) (lf 4094074925) (lf 4094074925)) (lf 140752589668568) (lf 3490145))) (node (node (node (lf 13355835527) (lf 98966247473176) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 135249460641806) (lf 31338833174565) (lf 31338833174565)) (lf 1044953874296258756) (lf 7584194605)) (node (node (lf 774704907479523460) (lf 131951999451166) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 134151425392676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134704470204565) (lf 17248985309)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 9002758795676143108132) (lf 135802102669479) (lf 135802102669479)) (lf 1810635) (lf 3522861)) (node (node (lf 828746454143238280) (lf 134149546344456) (lf 828746454143238280) (lf 828746454143238280)) (lf 12819292335) (lf 7047258181) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 5829873768000938803216) (lf 1204357) (lf 1204357)) (node (lf 990895282651873420) (lf 8707754990291166740488) (lf 990895282651873420) (lf 990895282651873420)) (lf 1468229559387750471) (lf 7047274535)) (node (node (lf 110511187370119) (lf 92369446043676) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342749833) (lf 130851816718356) (lf 11342749833) (lf 11342749833)) (lf 16040845511) (lf 62129856946257)) (node (node (lf 11745353871) (lf 117659019165736) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 140749837434936) (lf 12148170899) (lf 12148170899)) (lf 8191327264458147414166) (lf 3482023)) (node (node (lf 84023517546408279848181766) (lf 10402988040) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339638497305) (lf 8781541981979301953572) (lf 31339638497305) (lf 31339638497305)) (lf 14832803997) (lf 3260741))) (node (node (node (lf 9463472261) (lf 7379481334988652527632) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927599370633253) (lf 91268860657676) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 57729259987013) (lf 9076870068535266164902)) (node (node (lf 7379454317793767399556) (lf 109961632350236) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 127553416003606) (lf 1417261) (lf 1417261)) (lf 12396716473473078722576) (lf 7986913395)) (node (node (lf 1543675923) (lf 123156845821996) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 140750776959046) (lf 134702591025331) (lf 134702591025331)) (lf 12691760790363645214744) (lf 3277079)) (node (node (lf 7895918115861830975622) (lf 15838961772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 882806687403638840) (lf 1564861) (lf 1564861)) (lf 70925010280529) (lf 3424597))) (node (node (node (lf 1543626759) (lf 123154966773776) (lf 1543626759) (lf 1543626759)) (node (lf 10847144907794660253702) (lf 8707601870102859120652) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 57729796874249) (lf 8855486620552901755048)) (node (node (lf 86321394720907) (lf 95668115193886) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 7305658333195195957270) (lf 1433647) (lf 1433647)) (lf 102762974726248130400518164) (lf 16443416757)) (node (node (lf 83418980840614172431630340) (lf 1425454) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 130857722298476) (lf 1499191) (lf 1499191)) (lf 1008925627771322520) (lf 3260709)) (node (node (lf 10330573028832560988180) (lf 7305586267904576503816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685058205) (lf 1044953867785797712) (lf 12685058205) (lf 12685058205)) (lf 942183) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 109961363914776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 7231862345302922264590) (lf 57728185999399) (lf 57728185999399)) (lf 1044953874296242312) (lf 15906726061)) (node (node (lf 9961376916589078724614) (lf 94569274638376) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11745435793) (lf 107763280150566) (lf 11745435793) (lf 11745435793)) (lf 9003002017000365523092) (lf 140753864720572)) (node (node (lf 117110136283269) (lf 116561655005256) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 7969822192339821985828) (lf 105015642742935) (lf 105015642742935)) (lf 1826971) (lf 3408183)) (node (node (lf 972878684850667656) (lf 6789140484234552836104) (lf 972878684850667656) (lf 972878684850667656)) (lf 175926021685304) (lf 7852564517) (lf 3162487)))) (node (node (node (node (lf 80273610948740) (lf 85771570872336) (lf 80273610948740) (lf 80273610948740)) (node (lf 10551960982613777399830) (lf 1071931485487497224) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1468229559387742214) (lf 7986798631)) (node (node (lf 92919001325701) (lf 94568469331996) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416524425) (lf 6789140490831622602772) (lf 12416524425) (lf 12416524425)) (lf 122059348295822) (lf 132507192107241)) (node (node (lf 44531361898509) (lf 95669054717996) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308920467) (lf 127556503011396) (lf 16308920467) (lf 16308920467)) (lf 9076798001593970114710) (lf 3211529)) (node (node (lf 87421443301511) (lf 10403086356) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 8560262117887677497380) (lf 101717107974297) (lf 101717107974297)) (lf 6510338079) (lf 3211591))) (node (node (node (lf 10000375941) (lf 98965710602256) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 9395896332) (lf 99517413531813) (lf 99517413531813)) (lf 44535120453641) (lf 13282160193960349040680)) (node (node (lf 9597722763) (lf 116558702215196) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 140747555733526) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 16309215443) (lf 16577880275)) (node (node (lf 12013723795) (lf 98967723868206) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 15972810832) (lf 103916265447573) (lf 103916265447573)) (lf 119311441764553) (lf 3440925)) (node (node (lf 7896026205551422750854) (lf 16509788278) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 9002902928456405270596) (lf 1564843) (lf 1564843)) (lf 12987084341976450695248) (lf 3178841))) (node (node (node (lf 4764917767) (lf 85772107743256) (lf 4764917767) (lf 4764917767)) (node (lf 100616656707719) (lf 8560117989505461846028) (lf 100616656707719) (lf 100616656707719)) (lf 110514274869385) (lf 1925227)) (node (node (lf 95117487743109) (lf 100066161770526) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452175) (lf 101166076067876) (lf 11745452175) (lf 11745452175)) (lf 117112149942421) (lf 135805995245751)) (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 135256305746036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778323) (lf 3211559)) (node (node (lf 119307280507029) (lf 101164197019656) (lf 119307280507029) (lf 119307280507029)) (lf 1548445) (lf 1990885) (lf 3309929))) (node (node (node (lf 40133852209159) (lf 117657945423896) (lf 40133852209159) (lf 40133852209159)) (node (lf 57727112224777) (lf 82473304375316) (lf 57727112224777) (lf 57727112224777)) (lf 5436432453) (lf 15906676909)) (node (node (lf 9731956875) (lf 98967321215016) (lf 9731956875) (lf 9731956875)) (node (lf 16174653609) (lf 130853024677926) (lf 16174653609) (lf 16174653609)) (lf 48934106488855) (lf 8657969249)) (node (node (lf 7822230218758660702340) (lf 131954818023496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 9002839860469435924516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 999920077649821850) (lf 3391803)) (node (node (lf 1286299) (lf 7305658325498614562824) (lf 1286299) (lf 1286299)) (lf 175930450886712) (lf 15638241477) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 86871082516496) (lf 2483101701) (lf 2483101701)) (node (lf 855771350710796430) (lf 8707908112678497615880) (lf 855771350710796430) (lf 855771350710796430)) (lf 118210990497927) (lf 15638257863)) (node (node (lf 110511187435657) (lf 7379508363183486566428) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485291) (lf 9002749779680795328532) (lf 3154485291) (lf 3154485291)) (lf 1071978770662473870) (lf 16175194345)) (node (node (lf 1225023080250851336) (lf 7896026213243641315372) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339638464533) (lf 135253084520516) (lf 31339638464533) (lf 31339638464533)) (lf 53332287348809) (lf 3162383)) (node (node (lf 118207768879239) (lf 11006148635) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717040857240) (lf 8781695104366632828964) (lf 101717040857240) (lf 101717040857240)) (lf 15101321375) (lf 3342663))) (node (node (node (lf 13221666949) (lf 7822320286348798918672) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 135249326424076) (lf 125906229502117) (lf 125906229502117)) (lf 48933703852101) (lf 13282160193960214593576)) (node (node (lf 13624270987) (lf 131951865233436) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 7305649325995941199894) (lf 130303739125901) (lf 130303739125901)) (lf 64327403610181) (lf 2007157)) (node (node (lf 15944596496403) (lf 8855337970971087274030) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996881045) (lf 127557845188696) (lf 103915996881045) (lf 103915996881045)) (lf 119311441666201) (lf 3359007)) (node (node (lf 48929945346069) (lf 76974940848136) (lf 48929945346069) (lf 48929945346069)) (node (lf 855787295240175770) (lf 1107993268392165444) (lf 855787295240175770) (lf 855787295240175770)) (lf 141302345474265) (lf 3375457))) (node (node (node (lf 11208302727) (lf 7379454317788934766616) (lf 11208302727) (lf 11208302727)) (node (lf 1035923583082487942) (lf 90169483231246) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 128107668906181) (lf 16040943819)) (node (node (lf 702640716170477700) (lf 116558836432926) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226767) (lf 118758262374436) (lf 12819226767) (lf 12819226767)) (lf 119311307415701) (lf 135805928128694)) (node (node (lf 99516339658901) (lf 8855337975369133785142) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015777091751) (lf 7305658340891777351716) (lf 105015777091751) (lf 105015777091751)) (lf 680011) (lf 3326247)) (node (node (lf 101715094446217) (lf 118756383326216) (lf 101715094446217) (lf 101715094446217)) (lf 516127) (lf 133056612319460) (lf 3342701))) (node (node (node (lf 79790579942186610048679940) (lf 7822131141761518780444) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 91269397528596) (lf 92919941079177) (lf 92919941079177)) (lf 7315431437) (lf 16175194347)) (node (node (lf 10671497359) (lf 100066832859176) (lf 10671497359) (lf 10671497359)) (node (lf 131953073684648) (lf 107764488110136) (lf 131953073684648) (lf 131953073684648)) (lf 119311441748167) (lf 3187075)) (node (node (lf 30238247673875) (lf 117661971955796) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653868811560468630) (lf 8560172045895129923620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321693) (lf 3408193)) (node (node (lf 10478164998020038606868) (lf 828737103596027912) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 117111478853765) (lf 15906676901) (lf 5756068777307456864272))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7895891089861657165840) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 846763051944411276) (lf 891787498379329544) (lf 846763051944411276) (lf 846763051944411276)) (lf 1026937276696404100) (lf 7449944167)) (node (node (lf 79791760605869320014209028) (lf 7379454319987958022172) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335497) (lf 118757188632596) (lf 101716168335497) (lf 101716168335497)) (lf 12249124504285802430476) (lf 1080995317913796782)) (node (node (lf 96217938911367) (lf 109962437656616) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 129754720993336) (lf 1466419) (lf 1466419)) (lf 135804250415255) (lf 3326211)) (node (node (lf 84022336846697872777953286) (lf 1753174) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 7969885242734605287460) (lf 3825655833) (lf 3825655833)) (lf 1843421) (lf 3547567))) (node (node (node (lf 2483200005) (lf 7379472327789397770256) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 6051207673089068548108) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 16577781959)) (node (node (lf 7379454313395251101828) (lf 100066027552796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772016811) (lf 107762206408726) (lf 15772016811) (lf 15772016811)) (lf 6510223377) (lf 17248952553)) (node (node (lf 9731940489) (lf 116559775957036) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593337364) (lf 130855172161606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 48933972287513) (lf 3522833)) (node (node (lf 118208171532423) (lf 1269840) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 882796791798988838) (lf 516139) (lf 516139)) (lf 53332690018385) (lf 3539277))) (node (node (node (lf 1543577607) (lf 116557896908816) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682362613892) (lf 7305649320498383061004) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 57729259970569) (lf 132506789159081)) (node (node (lf 1946296333) (lf 94568603549726) (lf 1946296333) (lf 1946296333)) (node (lf 15906218125) (lf 9002749780780306956310) (lf 15906218125) (lf 15906218125)) (lf 102762089264516544363790356) (lf 16443662517)) (node (node (lf 46731190509573) (lf 123156980039726) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 130857453863016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1008925627905638552) (lf 3178789)) (node (node (lf 48929945329673) (lf 81372987424776) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 1098987168514834502) (lf 4094074909) (lf 4094074909)) (lf 140752589652184) (lf 3514795))) (node (node (node (lf 11208417415) (lf 7896026202248525037592) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 140747018862606) (lf 22542605918217) (lf 22542605918217)) (lf 972888033719779464) (lf 13429734148749317144620)) (node (node (lf 1171471) (lf 131951999451166) (lf 1171471) (lf 1171471)) (node (lf 11745468585) (lf 135250937036836) (lf 11745468585) (lf 11745468585)) (lf 9003002018649834406084) (lf 17248919741)) (node (node (lf 99516339626117) (lf 131953610063926) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 9445480653445977653284) (lf 135802102669463) (lf 135802102669463)) (lf 1810587) (lf 3457327)) (node (node (lf 972861642219094152) (lf 135249057988616) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819292319) (lf 7047258149) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 6641530507245635469328) (lf 1138823) (lf 1138823)) (node (lf 8117414155484147122316) (lf 9002902895471056437256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1468220762355195910) (lf 7449927751)) (node (node (lf 110512261111943) (lf 92369446043676) (lf 110512261111943) (lf 110512261111943)) (node (lf 15637749925) (lf 135249863294996) (lf 15637749925) (lf 15637749925)) (lf 14966907023) (lf 62129856913489)) (node (node (lf 6420178585566483398790) (lf 131952670539816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 108864805060676) (lf 16308936883) (lf 16308936883)) (lf 9076798002144061571222) (lf 3514795)) (node (node (lf 87421443301523) (lf 10403020812) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825541145) (lf 9002902910864219226148) (lf 3825541145) (lf 3825541145)) (lf 1810589) (lf 3293509))) (node (node (node (lf 10000343173) (lf 95667175669776) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923201055662084) (lf 101164465455116) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 40136939708425) (lf 1908841)) (node (node (lf 1138699) (lf 109961632350236) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 129752439291926) (lf 59926403915789) (lf 59926403915789)) (lf 5839167571) (lf 16577896691)) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 14496235600) (lf 99517816152213) (lf 99517816152213)) (lf 12691792317210438467608) (lf 3424537)) (node (node (lf 7896026205551489900690) (lf 15973179502) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 891813886658396216) (lf 1548467) (lf 1548467)) (lf 106390194929471084095537232) (lf 3539285))) (node (node (node (lf 2617368583) (lf 131951059927056) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192706764806) (lf 8781388846397831544844) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 57730333745161) (lf 1049465172316979368)) (node (node (lf 95117487743115) (lf 98966650126366) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 828744800177422358) (lf 61026049777679) (lf 61026049777679)) (lf 119311307530437) (lf 1103514964915290292)) (node (node (lf 86321931657363) (lf 100067638165556) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 135255768875116) (lf 31339772698647) (lf 31339772698647)) (lf 778333) (lf 3309861)) (node (node (lf 10330573028832560971784) (lf 675614716265152520) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548469) (lf 1062968266563715152) (lf 1548469) (lf 1548469)) (lf 1594336947366314084) (lf 3178857))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 7305649321597894688782) (lf 57727112241161) (lf 57727112241161)) (lf 1663051) (lf 16175177957)) (node (node (lf 9961448974183116652550) (lf 94569274638376) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174669993) (lf 11140726822) (lf 16174669993) (lf 16174669993)) (lf 1761367) (lf 140753327849660)) (node (node (lf 6641530511650192507012) (lf 8265105225299742343240) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 8560118002699601379364) (lf 135802505322663) (lf 135802505322663)) (lf 1728715) (lf 3178809)) (node (node (lf 972878684850651272) (lf 7969732104954111623176) (lf 972878684850651272) (lf 972878684850651272)) (lf 1441222253663977528) (lf 6778560549) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777399822) (lf 1098953083654373384) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 14430052551) (lf 6912794663)) (node (node (lf 110511187370117) (lf 94568469331996) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637881001) (lf 7231862348601457147924) (lf 15637881001) (lf 15637881001)) (lf 130855441318030) (lf 141303419363565)) (node (node (lf 44531361898505) (lf 7822230229749414133804) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089971177462849682) (lf 129755526299716) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1777753) (lf 3227913)) (node (node (lf 100615985504407) (lf 972858891627593748) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107875993) (lf 8707836070477622345764) (lf 101717107875993) (lf 101717107875993)) (lf 6376054815) (lf 3227975))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063557) (lf 118756651761676) (lf 99517145063557) (lf 99517145063557)) (lf 57730333745223) (lf 108807456308923179341512744)) (node (node (lf 11476770955) (lf 117658213859356) (lf 11476770955) (lf 11476770955)) (node (lf 11611234469) (lf 6125057705276382412822) (lf 11611234469) (lf 11611234469)) (lf 14430134419) (lf 16577880243)) (node (node (lf 14161207443) (lf 7896026214343152943150) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 16375513168) (lf 101716973625493) (lf 101716973625493)) (lf 119311441764505) (lf 3473693)) (node (node (lf 1253401) (lf 17181139072) (lf 1253401) (lf 1253401)) (node (lf 1564827) (lf 972885277557784644) (lf 1564827) (lf 1564827)) (lf 12987084341976450662480) (lf 3277145))) (node (node (node (lf 4765048839) (lf 86871619387416) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 891789697402585100) (lf 100617059360903) (lf 100617059360903)) (lf 128107668906183) (lf 7449976939)) (node (node (lf 95118293082253) (lf 7896107270340352737310) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 107763145932836) (lf 12819226791) (lf 12819226791)) (lf 121510599237829) (lf 135805189939383)) (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 140753998184566) (lf 101717107957927) (lf 101717107957927)) (lf 778315) (lf 3227943)) (node (node (lf 101715094462601) (lf 107761266884616) (lf 101715094462601) (lf 101715094462601)) (lf 1564735) (lf 1925351) (lf 3342697))) (node (node (node (lf 22541666230281) (lf 131951596797976) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 6051207677487115059220) (lf 57728185999369) (lf 57728185999369)) (lf 7315529797) (lf 1080994218402152620)) (node (node (lf 87420906365063) (lf 98967321215016) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174653585) (lf 134151559610406) (lf 16174653585) (lf 16174653585)) (lf 65426915254295) (lf 17248952545)) (node (node (lf 7822230220957683957892) (lf 131954818023496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 9076626836764408348708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810525) (lf 3473723)) (node (node (lf 1302683) (lf 747672310303211528) (lf 1302683) (lf 1302683)) (lf 175930450870328) (lf 15638241445) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 7379454313390888255504) (lf 4630585349) (lf 4630585349)) (node (lf 999886538786652302) (lf 78074720927756) (lf 999886538786652302) (lf 999886538786652302)) (lf 15503909063) (lf 15638257831)) (node (node (lf 110512261177481) (lf 98966515908636) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745468587) (lf 9076536755975767752724) (lf 11745468587) (lf 11745468587)) (lf 6510223433) (lf 17248952559)) (node (node (lf 1225023080250834952) (lf 100067101294636) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64325255864357) (lf 13288210502) (lf 64325255864357) (lf 64325255864357)) (lf 53332287348761) (lf 3244303)) (node (node (lf 118209782161559) (lf 11007123492) (lf 118209782161559) (lf 118209782161559)) (node (lf 833265998702641304) (lf 9076843009546522525732) (lf 833265998702641304) (lf 833265998702641304)) (lf 1827031) (lf 3391821))) (node (node (node (lf 13221798021) (lf 7896107262643771342864) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 140746884644876) (lf 125906229436549) (lf 125906229436549)) (lf 57729796874309) (lf 132506789404873)) (node (node (lf 7453250302387237781643) (lf 1277980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684992677) (lf 7969732112650693017622) (lf 12684992677) (lf 12684992677)) (lf 48933972254741) (lf 1675403390463279188)) (node (node (lf 46731190509587) (lf 109962840309806) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 129756868477016) (lf 134702322458773) (lf 134702322458773)) (lf 123709622493385) (lf 3408159)) (node (node (lf 31337759301641) (lf 6789032397843495747592) (lf 31337759301641) (lf 31337759301641)) (node (lf 499765) (lf 972886377069412422) (lf 499765) (lf 499765)) (lf 123709958095064) (lf 3408225))) (node (node (node (lf 13355786375) (lf 92369177608216) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981128999046) (lf 101164599672846) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 119310502109321) (lf 1071986469458493610)) (node (node (lf 774698310208405636) (lf 117658348077086) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 127554355527716) (lf 16040583343) (lf 16040583343)) (lf 134705007206597) (lf 1112522164304265398)) (node (node (lf 117108525703317) (lf 109963377180726) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091735) (lf 7969741127546529169444) (lf 105015777091735) (lf 105015777091735)) (lf 104576584825608356753915930) (lf 3391789)) (node (node (lf 119307280490633) (lf 127552476479496) (lf 119307280490633) (lf 119307280490633)) (lf 4228309039) (lf 1876069) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 86871887822876) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 101165002326036) (lf 128104447402149) (lf 128104447402149)) (lf 12249124504285802479684) (lf 16175194343)) (node (node (lf 11745239183) (lf 7822320299542938452008) (lf 11745239183) (lf 11745239183)) (node (lf 1080959579624636560) (lf 108863999754296) (lf 1080959579624636560) (lf 1080959579624636560)) (lf 119311441748119) (lf 3195139)) (node (node (lf 30238650343447) (lf 131955623329876) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 8707745998485074772004) (lf 1515577) (lf 1515577)) (lf 761941) (lf 3440961)) (node (node (lf 10478164998020038606860) (lf 8560117987306438590472) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 125907571875973) (lf 16443547845) (lf 6198790635077291409424))))) (node (node (node (node (node (lf 1106053) (lf 83572547584016) (lf 1106053) (lf 1106053)) (node (lf 990878240020267148) (lf 7969885227341442498568) (lf 990878240020267148) (lf 990878240020267148)) (lf 125358554259588) (lf 7986815079)) (node (node (lf 84122371432583) (lf 7822176177757792567324) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160359) (lf 127553281785876) (lf 128105521160359) (lf 128105521160359)) (lf 16040681671) (lf 1974385)) (node (node (lf 10671480967) (lf 7896161319033439420456) (lf 10671480967) (lf 10671480967)) (node (lf 3691421747) (lf 130854232637496) (lf 3691421747) (lf 3691421747)) (lf 135804116066455) (lf 3350935)) (node (node (lf 84023517546408279848181778) (lf 1835104) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 3825639465) (lf 8560181053094384680996) (lf 3825639465) (lf 3825639465)) (lf 15101304989) (lf 3178821))) (node (node (node (lf 4630683653) (lf 94567664025616) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 675616915288408076) (lf 29140078370853) (lf 29140078370853)) (lf 44535120453701) (lf 16577781927)) (node (node (lf 7379454317793297612932) (lf 7822320292945868685340) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15771984011) (lf 108861718052886) (lf 15771984011) (lf 15771984011)) (lf 7583965201) (lf 1153054011731837160)) (node (node (lf 79724123619464) (lf 116559775957036) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740197) (lf 134153707094086) (lf 101716973740197) (lf 101716973740197)) (lf 53332287234073) (lf 3277077)) (node (node (lf 118209782210711) (lf 14496784472) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007659) (lf 891803991053746214) (lf 1007659) (lf 1007659)) (lf 70925010329689) (lf 3244369))) (node (node (node (lf 2617319431) (lf 116557896908816) (lf 2617319431) (lf 2617319431)) (node (lf 1026919682631049348) (lf 7969732107153134878732) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 57730333810761) (lf 1080992019110461640)) (node (node (lf 3020038157) (lf 8855220868584682405918) (lf 3020038157) (lf 3020038157)) (node (lf 130303739076749) (lf 9076536757075279380502) (lf 130303739076749) (lf 130303739076749)) (lf 102762974726248130400632852) (lf 16443547861)) (node (node (lf 46732801187861) (lf 131953073193006) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 135255500439656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 977398781112287384) (lf 3195173)) (node (node (lf 48932092846101) (lf 666607517010395144) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 1107994367903793222) (lf 4094009373) (lf 4094009373)) (lf 843877) (lf 3539297))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 6125057700878335901710) (lf 57727112241189) (lf 57727112241189)) (lf 1044945627757707400) (lf 16175177963)) (node (node (lf 25840603766799) (lf 1294366) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745468561) (lf 140748495257636) (lf 11745468561) (lf 11745468561)) (lf 8117540287063797563540) (lf 140753864851676)) (node (node (lf 117108525670533) (lf 1490998) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 7231952429390097743908) (lf 135801968418983) (lf 135801968418983)) (lf 1827027) (lf 3391797)) (node (node (lf 972878684850667668) (lf 140746616209416) (lf 972878684850667668) (lf 972878684850667668)) (lf 12819226783) (lf 7315693605) (lf 3195253)))) (node (node (node (node (lf 1204359) (lf 7379400270195359711248) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 972852292208951304) (lf 1302559) (lf 1302559)) (lf 1468229558448218118) (lf 7449927719)) (node (node (lf 84122371432581) (lf 6641602571436743295004) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168319113) (lf 140747421515796) (lf 101716168319113) (lf 101716168319113)) (lf 16040648847) (lf 62129722695761)) (node (node (lf 1187857) (lf 131952670539816) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 13153992772) (lf 12282388627) (lf 12282388627)) (lf 9076770979996205891734) (lf 3547567)) (node (node (lf 100615582834835) (lf 738675560435449868) (lf 100615582834835) (lf 100615582834835)) (node (lf 11511025036863824265240) (lf 9076689887159191650340) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1826911) (lf 3342661))) (node (node (node (lf 11074084997) (lf 7379508356586416799760) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927599102173188) (lf 107761535320076) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 48933703852103) (lf 62129453998121)) (node (node (lf 1006739467) (lf 8855392004271011168284) (lf 1006739467) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 130851950936086) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 14430150867) (lf 16443662547)) (node (node (lf 12013707411) (lf 1409068) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 15570108496) (lf 134702322573461) (lf 134702322573461)) (lf 12691792317210304249880) (lf 3375389)) (node (node (lf 7896026202252887867526) (lf 16509747227) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 1044936275599687736) (lf 1548459) (lf 1548459)) (lf 12986944728738600517712) (lf 3359063))) (node (node (node (lf 4764852231) (lf 1179664) (lf 4764852231) (lf 4764852231)) (node (lf 10847144912193109417990) (lf 9002749775282748817420) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 119310502125765) (lf 1080992019110232232)) (node (node (lf 95118293049483) (lf 98966650126366) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 1062931982679932950) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 119311307530389) (lf 1684411689229664310)) (node (node (lf 99516071190675) (lf 7822320306140008218676) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 135255903092846) (lf 65424767508519) (lf 65424767508519)) (lf 761939) (lf 3326245)) (node (node (lf 84122774184073) (lf 90169080578056) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 1062977062656868432) (lf 12684992669) (lf 12684992669)) (lf 1892581) (lf 3211625))) (node (node (node (lf 22541129293831) (lf 8855401009271242670104) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833158153) (lf 7969732108252646506510) (lf 31338833158153) (lf 31338833158153)) (lf 1925323) (lf 132507057823917)) (node (node (lf 9961448981879765196806) (lf 95668786282536) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16174669969) (lf 118758396592166) (lf 16174669969) (lf 16174669969)) (lf 48934106587159) (lf 134156258083004)) (node (node (lf 7822122132367603810436) (lf 8855401035659521736776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 8707691955289546227748) (lf 135801968320663) (lf 135801968320663)) (lf 1728667) (lf 3211577)) (node (node (lf 237595) (lf 8560027915313891016712) (lf 237595) (lf 237595)) (lf 1441222253663977528) (lf 15906709733) (lf 3342711)))) (node (node (node (node (lf 872488965) (lf 7379409277394614468624) (lf 872488965) (lf 872488965)) (node (lf 105014031999119) (lf 1107960283043332104) (lf 105014031999119) (lf 105014031999119)) (lf 15503794375) (lf 16040927463)) (node (node (lf 110512261111941) (lf 95667980976156) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637749897) (lf 7305649324896429572116) (lf 15637749897) (lf 15637749897)) (lf 130856783528078) (lf 16175194349)) (node (node (lf 44531361882121) (lf 98967589650476) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 130855037943876) (lf 1482805) (lf 1482805)) (lf 53332287348821) (lf 3293449)) (node (node (lf 118208171548823) (lf 10403102742) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973658265) (lf 8781623046772594769956) (lf 101716973658265) (lf 101716973658265)) (lf 15101321431) (lf 3260743))) (node (node (node (lf 13221601413) (lf 100065222246416) (lf 13221601413) (lf 13221601413)) (node (lf 125906229469349) (lf 127552744914956) (lf 125906229469349) (lf 125906229469349)) (lf 48933166964745) (lf 13282128667113555558440)) (node (node (lf 13624254603) (lf 117658213859356) (lf 13624254603) (lf 13624254603)) (node (lf 11611234445) (lf 6789140491931134230550) (lf 11611234445) (lf 11611234445)) (lf 1089988771796639890) (lf 16309182643)) (node (node (lf 7748434236364146507923) (lf 100067235512366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 16509747280) (lf 134702591025317) (lf 134702591025317)) (lf 123709622509769) (lf 3490077)) (node (node (lf 13745439023113) (lf 828752501791981604) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 1071964470836330564) (lf 1466539) (lf 1466539)) (lf 12987084341976316444752) (lf 3359067))) (node (node (node (lf 9597689991) (lf 6641584554839210524696) (lf 9597689991) (lf 9597689991)) (node (lf 819750800968704134) (lf 1044912086343876620) (lf 819750800968704134) (lf 819750800968704134)) (lf 119310502125705) (lf 16040960235)) (node (node (lf 95118293049477) (lf 109961766567966) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 108862657576996) (lf 11745419407) (lf 11745419407)) (lf 121510599237781) (lf 135805928259798)) (node (node (lf 117110136283283) (lf 131953475846196) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957911) (lf 6789149506826970382372) (lf 101717107957911) (lf 101717107957911)) (lf 1007711) (lf 3260711)) (node (node (lf 119307280507017) (lf 108860778528776) (lf 119307280507017) (lf 119307280507017)) (lf 516151) (lf 1990887) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 1245208) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342766245) (lf 675621313334919188) (lf 11342766245) (lf 11342766245)) (lf 5436383245) (lf 62129856929839)) (node (node (lf 9731956871) (lf 7379517376979811090472) (lf 9731956871) (lf 9731956871)) (node (lf 16174620817) (lf 135251071254566) (lf 16174620817) (lf 16174620817)) (lf 65426780905495) (lf 17248944352)) (node (node (lf 7822230220957885309060) (lf 1638472) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 7305793448880598712356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510321749) (lf 3350935)) (node (node (lf 1269907) (lf 7969741112153366380552) (lf 1269907) (lf 1269907)) (lf 5704851525) (lf 16443613413) (lf 3416479)))) (node (node (node (node (lf 1409392645) (lf 7822176171160722800656) (lf 1409392645) (lf 1409392645)) (node (lf 999903581552459926) (lf 81373255860236) (lf 999903581552459926) (lf 999903581552459926)) (lf 14430036103) (lf 16577847527)) (node (node (lf 110512261243017) (lf 98966515908636) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234443) (lf 828743700665794580) (lf 11611234443) (lf 11611234443)) (lf 7583965257) (lf 141303419347177)) (node (node (lf 79724190736521) (lf 100067101294636) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 118760544075846) (lf 64325255864341) (lf 64325255864341)) (lf 48934106505241) (lf 3408145)) (node (node (lf 100615985488019) (lf 11006861348) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717040758936) (lf 8781713118765142343716) (lf 101717040758936) (lf 101717040758936)) (lf 14967038111) (lf 3440973))) (node (node (node (lf 7231862348606289805445) (lf 8265042144118633463824) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 810742502202318980) (lf 6125057699778824273932) (lf 810742502202318980) (lf 810742502202318980)) (lf 44535120437257) (lf 128108608430249)) (node (node (lf 1155085) (lf 92369580261406) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 8560027923010472411158) (lf 11611185293) (lf 11611185293)) (lf 64327403610133) (lf 1675403390463279156)) (node (node (lf 29139004497941) (lf 116559910174766) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 130856380121176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709622493337) (lf 3440927)) (node (node (lf 48929945346057) (lf 7305541231908302716936) (lf 48929945346057) (lf 48929945346057)) (node (lf 499757) (lf 1044943972181082182) (lf 499757) (lf 499757)) (lf 1153045214564942040) (lf 3440993))) (node (node (node (lf 10134610055) (lf 7895981166252251250712) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981531652230) (lf 9530114062) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 128106595131529) (lf 1941613)) (node (node (lf 774704907479523466) (lf 117658348077086) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452239) (lf 129753378816036) (lf 16040452239) (lf 16040452239)) (lf 121510330671253) (lf 135805122822326)) (node (node (lf 99516071190661) (lf 116560447045686) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505339063) (lf 8560036937906308562980) (lf 135802505339063) (lf 135802505339063)) (lf 1827037) (lf 3457325)) (node (node (lf 119309428007061) (lf 129751499767816) (lf 119309428007061) (lf 119309428007061)) (lf 4228309023) (lf 7315726437) (lf 3244399))) (node (node (node (lf 79791760605864921497911300) (lf 86871887822876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416524455) (lf 107762072190996) (lf 12416524455) (lf 12416524455)) (lf 12249052440094292082700) (lf 16175194287)) (node (node (lf 96217938911371) (lf 7896107275837910876200) (lf 96217938911371) (lf 96217938911371)) (node (lf 131953073684624) (lf 12348686392) (lf 131953073684624) (lf 131953073684624)) (lf 122610110881991) (lf 3219847)) (node (node (lf 47830836387863) (lf 1736788) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 8781532974780047196196) (lf 3825655861) (lf 3825655861)) (lf 6241820701) (lf 3473729)) (node (node (lf 85837127663780156267462668) (lf 8707691939896383438856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 125358554284229) (lf 16443547813) (lf 6641512492847125954576))))))
set_option maxRecDepth 524288 in
private def p24020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e62395c5f319ed144639587e10a2133fe306840e99fb16146254cfb8092103a67cc6b107750db614186a10c910d9e1b3836d07751fd6228864a86af0d5c1ae83ba8f931fd43e485cc8fd71fcc3f54ce98c3611442f9864c98cf33a403e40858c26319a041c0830002021267bc4510c8d30be00e83f883a307446174cf58d36193a62ec7230e791e2662e878899e7184c1a8824c99df00ec6774cf18c2a093226ec61d09b933be22d840499db185460186db0bb213b43428411059633ae3cc8cd9049533a638c8ce78eee1e6c6324ce58c2213c42084ce385b230d2670c1e1052602a2654c7d30c6d1f563ea875a8edb0d3418f876d1951337e00385fd09b2101266ec2c3056e0eea66dcc0d0f2533663dc875899af17643424cd5858a0372669c5df0c6d334631b8ccf989e1f32666c5e909760fe2288c7970819143e28785670a21332e35685fd0bb5332625e83f8998f152c20a854498af17f426c8c56998b0d4465447d58eee1f543194cc38c2213dc2084cc1991a01243e98cbf81021c5e3dc8716997b075c02c80a6997718941bcc05d08450dde1bb83b106f132e6015811f0dbd32de2f8864c996b0d3c135824d18b618e2659c7ed0e3932c62818422995f001c0d54cad84d2092c62f80809957175c16b806104b532a6305805104991d5e09581b9069a09340c48757194f1f843954349846a05ac1a2c349075a0d12652c59d082a1422651c5830b2e16f2605c069181532860cb859f0a19327e2cc85c0950b00ac050800d01b906c60d88a7d038a2c020d8c1c303922a120d6c1b1001e06b264ecc9d193e2b741378b02993f09cc13a8ad2993b27744e98271139d278e4e289e30646273a64dc035047d32661ed85931875325e1c68862992b04b40b64c938b0614f42de4c918b0a1bd42e0475f8fc61d7a647c499092202ec08647638f0a1d8a646c6090c6d322e300824689a7134c2b94c898cae1a12643c0b301b13216080801286b30d7c1ac83ba99070f941f3825e99030f8c1b84c7f825a06aa63ec5cf0ba21a1263dc7770fa931e601082ad045931de096817298eb02cc0864c6f8b3a15ca36fc0b301b91b6e36d85d70dbd05560aa8c6e98e7189c12f45c58abe158c248421f8b42087a2e1c5c50abe170a638c5fd080e162c27183f298df162c1f9422187ce0882105c1f3041531b62cd85bc98d702cc06d47e78fea1f9a634c29f002531660248c5898cf0d3c12646fb8e221bec3c8840e98cb185420742dd85ba1a12631c05508211fa63f087e898c30c241dd4c5f97da1c4227ec13509fa12da3a3c74718bb1fd43894c5b97da1f3262cc40f00fe1fc63c887f30e211eae3f887aa98af1174018840498ab185c3244c53800a1d143f986f898a30f641f64c4f8fe61e42626c0590145312e2cc85bc98931abc2b94c4786361794012822e988b178c22086368edb0e3c3a887f30ed9310e14e80b90219310636586ea987f04b40b740e3832e167c11140df81be00240714c3d894a04625f9c3e517e530ee60985b0987307c41ef817d042530de36386c30bb530a62d98c1387e212163e187c50f0112060fa821e851f12042a8848482ef1bac37686ad0bee176a0b8c171001605da055c02f0bfe0cdc1478244815302ac00380a88dff00ec20046fd800a1bfc37e472d8fe21cb23a7c5f307fd13761b0828704b901be024811700de2c72038c5e5045901be08b80451552045c024804300de297c6098b3280df045c0378071008e010c020800114be2bb416b8629186a304412d8b2f06c209dc3028aff15b217943a78637161e1f3c37f8747045e08b418d831d055a2a0c59a8b310076138c61444d189a213742b94c358c3a0a0c12d4c3386220eea3b7cc230edd30c63f987cc985f04b40d74c2d807a004a615c5f907fd30a62fc8406984f309c31b47dd8fe61f72613cc230f9d3096300803d0805308e3fa874698431ab436e4c1f80720cf40b9474f8c0a178c0008637018e1f5411687078e0e1d3a3dac013017b07e405e42d585aa0b441dd47438fc21ed2387c7430b661c3c3e34c19802206ca39dcc190e75307609681a897bf161c5ef4c1b879e082260cc7f90f75305e0b38155002505860a881610025305635a86dc8413162c1044c13891e2c72110c5a103ea042c1104c118c52097a393c7e10e4d1f663f687d8981f16141e686ec981b1fd43c44c0b8c5209723d7c7f90f5d1ec639187bc8ebb1fdc3ae47098e121ec2603c1f3180d1e363c687b90e991da63b487f10e65301e2c68c0698131e243fa87ce980f0f4c1054c058c32191a328c5cf0db1193e32785cf0ca1300e30f86d898030edc171470b8e161c8408c47318ef61c8e3fb87308e1b1c3439147678fee1d9a5ffc30917fb0a741e483ba97f70f2c0ad83f297f3082c10383cb02e52fde1ca81ea97eb058c0f64bf383ea065410f4bf18bfa10125f7c74517db1fcc3a847838e1e1e0a3b2c7e30ec92fae096801297d307d41104be7895e13a25f2c23505312f8e3bc8be18ff21cea5efc3cf04152f761ec8737878207bc1f880c30f0207f4386873697b707bc06181fd17b304645ebc7310fee1c7a1fac0c9018a209a104c1f302ba08221f9c1f304110e8e1fa83a307e52f560f7857b078207ea2dbc1f10b260f6c10945b5813e07b22a6c5b70a9a16d25e9c38507ae0fca5e8c46f0921) (q (ReplayFast.packedGroup 6 0x1d622e4cd9f1a2201646758cb50b9200b40158031107e2b62688c05919d632d42e4803100162b6468881d7035606bc1f28d5f17d1368623b8a289b3f01642e4800b172d20fe0eb808f107e367652d8113145120fe41e8d6312622fe4273883f1076145c56d4ceb8b92002c02c8b9700b236740ea81d719d62b4a6cec0590b92002c0498b969b371c743aa4d999b26178c01387cf181a0fe26cbc5f30805365623884969b27178c31a4d918c42108a6c7cb6d08622da26c5cadd087a2b522e4c5c900b22b4c0ea8293014d361e56e844715b536163f08cf08b93016456c85c9014e32f40e78ceb196a12546b18d7d1262126453c8adb06fa17cc2f88ad509ce0d1457184bd063e253a675cadb15b22b7467584951a5a111c568826b120533ae56e84471b09172614b85c8986333ac63245c98b92016456c8c3103ae028c6c38d8a9b1b17e42014d8b80b20a040928a5b172e2b5c5688a29009e04a40968c65015e29e43c98d89803e1bf2618c5c900b22b646188adb172e04b453c81c710d530c66c38261036a073c04c8adb14b62b7456b8a79009e18246a9840f15aa313c61887cd0c7212a44214d8780b236162118507198218846c1ca5b17332b745688ae517322b826c0c12d172d24c62b3856d0925172656c85c900b2075c49880a29aff2b742188ad69263075c1be8059052e0a0417b82eb14b62b745688b97086210f40968ad715aa29e42118c570c420d145718ae1063e1a3416689308b93172456c4d7d95b610bc56b45c984c2016414b82811986141c2e4844715b935ee1d583729af3032c0094d718b362fa26b4c5870796082a6a8c587040d330e6618b8508622e4a6a6c6990c9d352e62585991ad534fe24a8d2d85b2188c12d4d119a222e142138b789a2310ec2178b7699db160c64f4b99809a1a343fb45c994de2e4c5ae8b99009a17240424b97835606bc1f285a117d11726305804d0eb21e642e48b850862103a2e4cbed0f9a1d543ef860b084618842e48b969987111c2178b86998318a42114cb58c36108a656c0e90df930c6304840f0f2e313c3a187cd0a5e323425c85dd08092fe662585991861172634682cd0b912f6e30f8cec8ff309fc6a647f78c1632d23f9c04719591fb621c8cc08fc707cc5fc47cb878e2f6a3e2c60b1aa11f0e3068d3e8f73015468847b7805635c23d3c0571ad11e8e21a8d2c8933185c24c436d8bde0db216ec0551985085634e82dc83f707bc0fd41f183e208520fec1ef03f907fe0f781fe842707c4109421183e208423c2c4411a951ce63c287388e4b1e1439247a18f8a1f0a3bbc7c50f451c163bb87048e331ddc38c47038f721c0a3ccc7b90f311e763f187a08e431f8c39047018fee1c023bac7f70f3915763fc855c8ee71fb43d346f98fe61be22e6c7cb0b9915763db855c87531dd41d447018ee60ea2002c70100091be637c80048e071c0c00247058e0a0012686c1f31a1933fe0278cfe994714c46514cf180aa33c263cc5e718f1319602a8c6481c707d40714c4784e2311a5efc1f317bd04de0fb8136840b07cc102420783e6081a106c1f3041908760fa821c844707d4111421b83ea086a283c6250a0d137603284dc99b3018466c4c1180d230426bbc60b1aa535d625785089ae706340094d71852635be09280a09aa711046a94d6d8c16353c1264d6b8ac6125a6b4c293024602822e4c6790b9218ca6b3c12319c1352e0138d4a998b181c6a78cc49acb115c2808cba9ac7157c618c56309251d463048751186232326b0c5f91a05357e2cd854897ff0f8c5ff4d43862e05ca3adc7770eb51e461358d428ea31d443c8824d08220d2c27681ae86ab0d541dd471d8fda1c740754d5d821a0be463a83010172356e35182c89ab3187c36b4d5798b618d26aac03108ba32f26a9c027188a30246a5476d84d61db26a8c26b010a353e62d8636999f333c31a4d4d84ba096c1aa82d48f531fdc3d44d4b8bc63322698c27f1a6134ae02386371a5634da6a4c73107d5351e6248573026a12da26fc1310ae5134e26f84d29a8b178431b4d438c1634126a0c3cd077534fe67f82cd19d51bee30486fa9a7b044403f4c7380ca0dbc6394d3b8c12103a69cc5c90c6934de00c81c5010134d608180129a6713cc2084d3186c2302a697c0b70ae534b62f08c8c98f71c6463d86349a5731ec38c4d29825606ec0c44d2583b63492658c0671961133e267857299eb12342b9450780ce141c211475780a21d5a24cc29709311a6e14b8cf489331a6c3254495892a15a424c471b8fe61c6a3efc7ed0fbd0d960ec83649a4f0774692c02d014d348e26c854699df17cc26d8cee8ee31fe43b883a88e57186c3954d21825606ec25e80270295347e35686d69a37346c03e4d1189e6344268ec5ef0cae1a4c33a4d1b8e321ddc3cd840c9a2309a46884d1981ce062a688c6151a220d346784d1783ba345601680a28f671e443f987b30a55339e02a8ce719e1344e0e780a699cb01546724ce799ce1d6a688c7e10821343e20780ed19661e52686c58b040d342e2f88d098c321922683c56d0ad21422394c7f30e5134161a6824c9a0700dc201433386660e821b2c50506ca06b2680c32b05a60eea194c33306520eea672cce50fc2021210fc21f18e933de09581889963186c22a8cb099b30b5c61a4cc386a2330c67887e199b2) (ReplayFast.packedGroup 6 0x18e46698ac50d222b043708ac889c32afc55a860b009a0a4c4cc809f013a025c130842508ae114c55e87c5157218945cc8d53069629d43aa8477090e122c51282c38e3a13842b98c150585138635986dc8587080c0b7816d09c20d0416180de8e3b004409885730406036a09ac293063e023404f809d012e0984212871d12de2a445ac89b9170e2d7c5b6804f18ca1f0c4b68ce70f362e6c1a5834f0eb606bc0d68b9d0496004409a861f16c52d661308b6116b62d640278b6f8c12103c2f18cd096c3098456c896d16c22da45b38c6519ce313c1a587cd035e364c008868f19aa2dba5b0c04d04c22d840d7834b170a09325b0c04d04c200440fb8135170a09341258085069606b4166826116c2319462787cd0c6e17842f18b8117062e2634d8b7e96c30b2c5c78b8b0c3e2d825c2c75917da1e643e68c6516ee2d962f18636952325bc38e8293063e023404f809d012e0984212845d152226e45c38b5f16da2e4c0278ce518ca1f0c4b68ce7173a1e6c5cd834b0c3e1d6c0d781ad0496004409a8b6385962d866b185a10ae6037432d82f30d092a46149808d013e027404b8261084a2b645488b6916ae18246328ce7189e0d2c3e681af002233545c28b6e95231174130842515b22a445ad8b5d009e18242078c4f0f9a1e8c31c8cd316c61a445b086e116c92a464b68a90970b177c34786349523023404f8261084a2b64527834b152206ba527c04d1ada093452785e10eb22fb43cc87cd18ca18e45c686910dc22e42548c04d013a025c130842500223354527834b069e2b5c63287c3189e1f3431c8cd30d0e2e845ed8b9e949f01346b6824d0bbe1d645c4879918c925be38e831f011a027c04e8097084a115c229896e948f2db43058da292df098456c8add12de2b42522c785097a1e2c60687430f9e14bc254863892df01344b78b7917320d2c0d7801108ea03741628b9492df182c0268ad51732354c1a581af025a29e238ec293063e027c130842515b235dc6bf8b850e3a28fc4b7847716b128fe5228a3f148631942f18c4f0f9a32324b7cd7d08ee2dda38ec42504c2027c6bf808d013a11745238a4f038e1c745228a3f144204b44b78ce68e3b044c0578d8316b62a440278609081e31fc3ca820f0e39360e6be8ad6970b2da45ab8d7d1481291e5c28b5d1afa291a6bfcb8716be35f45244a4f9afe291451f804f19ca182463287c314a2313c526861f0f9a1e8c6698a4f1496195c6654d7f8226201a6bec04d015e044c6328ce70f2a0d2c65981ad041e03aa6bbc31f15b234e622988d49527356469c8b5716da35dc5494d5988ee291a69cc1c71a2311dc5104b998bc635b2561cb7b16b2290c026860b049a044c0578d9a92df0d2c0d747df94f22b4c0e38ada863f0c7c02d87df12dd2a5e520847716cd25be6608d3e8fbf0a0418f415782ae04da34dc6ad1ab117262f483f8863f0c7c6cb869a8a930604208431f94b62b4418f85490fbe2a5c054810f0b92049456b886b009631943ca8cb312de15240bf897092df25bc07545c98b922a8254bc7df0a921724149826115422b5c5688db115a51f7e18f8ad900ba1f7c0538031005623524b7c0af145123566c18a288fbf152402e8d9119760a4c5cc8ad88eab2afc55a8ac3009a0b34346824b0eaa2fb43ef87cd1a7219e23dac3ab06f5001600280ec8a930c7c4b788d50f6a15242a385831b3e327a4b7c29711a925b63058615170d235656c8d7f00ba32d421185cf15b2362c0188402907b186432647b595b235f402e8cb51b0d0c7e41e87b5152e0c7c2e488d50d371a6c24a48d580562354092893980b60a0405248d583c2344241eca5b0f6a2a5c18f85c9024a2b6424a8bf9198620f446a80e71b4e24e44b6867f095225ba6d9c3e5043523566d388d49b630d346734b9997322b4a6d1cb6715262db46a98b6a99d70c2c09b47b58b922a5c02e8d91198232d465d831f15b21ed4092805d198232ec0158da2952f2b6454b8cea9b5f1a643234dab8c32347a6d2c30f026d0c7e5148ad9063e360e23b8ad499d733ac56b842715a933ae02e8cb51b1500166598004958f15a42de482f8502016c69647c5957e2adc55c8ac7156a178c02687c48f6b360c569431f94b60c7c2f98d9709310c7e54b85c919d60c7c6d2463b843a159c3da431f83ba078462b849515422b646ce81b5063e02640438d2d15ba29e45698ae30eda2b4218fc345105e2b4c53c831f15c518e631d85c70c7136966758da503b636aa6d6c59b043936ae56c8d9d152e172441e8099010e12546d58d2d15a136ae56b8c650f2636a60268a7914522a84095801f015e1bf26d2cad91b3a33ac54b8da500b636a404c8d3e9b53172441ec83d1b4f2b5c56d84f3154136966758a970b9234465688ad31b4a34446738ad69b4b0d345504bf189c62fc2675c03100ba33aa6d1c0a515a20e545508ae506a225726cfc6a50c9d365e02e8cb49b1f185c24a4a97952e357e0188d968f6b086c10e83b1076615a409b87b48933126424a4a9795b22a5c02e8d7e952f2b646bf8a970b922b6465d8cc11abe07846c34d5f86ee2b4c568883f11f634461358adc952f2b6454b84091afd330e2d0821c952f172456c8293050234440da8abb19862e1c6c78b5b03ba315c54b876d171934460188ceb8846173c201483f869a0d3c56347038e06))) (q (ReplayFast.packedGroup 6 0x14b427a80df15ca08041b340e980460a04074802300b6070456c831f1a722b5a074c02300b60a0469680e9092a0c7c22c8adc81d30c7c011805b050234b407480ed0096109456b845315c22b5455086050bc6073c53c8785181218c2076cad9063e008c140805b1a5a03a404a809b00b6109456b84530c522b8456a825b0c0a178c16586310f9e1f34606871b08ee1e140768a2914f202b4009814d01b503a656c868d15c1025e30b85ef0d261922011ca5b15a2008c04b80e915b20c7c0778135024a368209acad9063e03bc09a847708ea28a456f8149858a2a1209ac42508b2118404d8adb036a31943cd875b0f2e1d0c65387950ee618540268135029229e40ed81cf15a62a846d3834d091505263cb8743097a12942974135836a04d40e78aa109e6212209ac1350a5e14b425584bb097a13c43438a9b1a162a7209ac5ab15ce1a94094c4a3109903be22f8ad481d30c7c011845915ad008e52d81490046025c18f8ad90666118c568842512da2b5c6328c4f0f9a0744074810f1b3a2b7456a82dd0bc62b7c31882c50d0e0c0a074c42512da31943c9879b0f2a32cc62787cd01d22b742128c65189e1f343ca8cb3009a25b416e88d5024a04a407782cb059a04d42f186310d0e0c0209acb7d16fe0b1434b82fc825304940f08807026a2a82074c1e10eb6013402c81c11b3a13bc16e80e901de03ac16582cd015e263c5258a4d0d2e0e8417d83c9073e0ae41ab40e9809a083c0d581ad18fe04a41a5824f01d21bf42d28a43004e28822d2c477003e2a520e8c5a515ba31943cd875b12da2b4c02681d10f222ae22d2cc650f2a32cc3cd804d00b2075c0e08d9d152e13bc1358d7d147d14a634e830083a3178c13586370f9a074423b805903ae070451f433388ba2b6a0a4ca5b15a20c7c011851508c6025c4b6814906662b72277c0590382292405780eb041e06ac63f81291532007c38243518b0a1b9a199c351063e109456c83330062043c6ce80a115ae00346328cd5189e2b7c3e682dc86672b6418f842506a21694018851506662b5c63287950f2e1dcc3a184ab0d1e369c56f84ef0a510cce1be8515063e109456c8ad70b56369c63287930d3604e442483331ac6049410583a3116a1dec3918bd48d372a8453c8da90376049440245a580b207046ce8ad718ca1e4c3ca8cb3009a28a405780eb041e06ac63f81291b1229e2295c3af041513be2fc84b9080d0d4618f81d503b6013428a842515ae29e46d38aa118ca1e5c6538d2906960d4436d8ae48293052456e448b9a32093a16ec5df0d1e18c20a4c023029107460268bed189e1e446328aba82930c7c212804d15ae2b4c632826b189e1f0c67287cd15c22b943d1869b15c5008e568802314b502c6028879080470c7c22b802315b6017456c81d101621edc6d040b1863e07540ed8add009a06d42128ad905ba02fc550899f133629e40138785097a04ac3c3878b0df21c9c3a180b102910b766d08ad883a30c7c2298ad4838300ac6b7402395ba070401141499a420524297852b078a15ec0fe85a509de157439741c184d62b4a011c31f08a6017422b8097084a2b6401181c10f6e07446ac8b7883a301743db81d115aa2b7402685e31ada0d2c23b8a250e061b6c52841d180ba1edc0268ad503a211dc52441d18c16178c6a98d6d0696074468841c1863e114c22b81b50136076c56d842509162b62011c31f08ae2b6c56c831f084a114c0268457012e0b7401181c10e3a049456e860b0dba1f345f6824d0eaa11dc512834d14811d5655c834d16cd1c760e0802300ba0134050802d15ba182c3aa8c5b0db9070602e8d810fbe2172011c0230f8a0ddc0e08b6716ea2db4381c5e31989070641f81c110b1008e02e804d0e3a04946c08a470eb22dec5ce8a49172e0214057802302521c0a3acc60b009a291c5cb81290eb22e646a9834f15391d660268b83152a290c04280af003e1c0a38ec04d00ba0284005802b005a06ac0d7820f06962b0c5cc8a931492044c3fe42dd863e01342298097084a2b6416e871d15ba182c36e87cd17da2b4c3c88aa08eab182c52387911572354c53a471d813606d42128ad9039e122e4108ad515ba291453c42dd809a114c21282dd16ea2e745c1860b1732354c41f81cf15390b76229842505ba1f141bb835109ea23e216ec613009a114c22b8425039e368c1a78ad517322b7204bc297012d04d60bf8848812f2b7409a829304c20c7c212809714ce29a4028860b0f220d343ac87991ada10942f085e314e229ac62b845314de34cc5364097826a0c7c56c809715a10b0e207868d199d025e14982dd0e3a0a4c5b385e3136e182c025809f013a025c13084250c6e35b466287cd06962dd45f68c4f08ee092c6328a41059a2da45b88457148e1894243848b05851c76305804b013e09842128791069a1d645f687990f9a31943aa871d08ae2e645bb475582f2070462286dd06ee2e0c27a88648e3b2e645bc46dd8c6e18e42f085e30d1a2e245c042dd80960a4c130842508a6117436e8b6916d60b7463287c319ce2dd46278b710696187c3e687a318422dca36ec60b069a293a09ac13514b51ace3e684e1989e319209ac29304c20c7c2128ad9026a2afc55a8ab7009a182c2708abb18ca339c3aa8c4f069620fc3e686b31572364c3438bda8d67109422e8abd0f46) (q (ReplayFast.packedGroup 6 0x1d7c3bf4dbf8ae215ac24b469388661a4a3dcc4370f7136f60df84f3082136ee30e864899f7183467d4db98bde19d42ea86469a0b00e46824d0f809e343a1dcc1f703ea140c0d543b5809209bc0e4808086e707dc1da83b903ea06ac0d981d906e536de2c98d3c99ef13b41a58045036e33da6dac61d04b536c60fb81f9002536be1ed83ee9b53182462c4c418b120f34620476b8c5201a43b54da7819207f26d1c5211085196e32d85729b4315ec5ba4d9d980e00cc6684d9b834206940094d05867a34126cbc66d0cce176a6c9c6c50d92176a6c5c075023936261f2859f034e12026c3c5d70b9e1b326c1cc070b1a0f4c1f98033080e31c433686ee9aff15ec6994d7d87ca065410d4d778b3e065c10e4d6f8b3e065c2404d5987ca068c10d4d538af634cc6a1c7b10b6135063d885b28e4b153408c87250f8d34f60f88d398e7616c2699c3c7018607f2690c0f7083e125268cc3d30dd534462568519098d2fc62c68bf099a316346684d0b877e3052682c5ff048d33d62c68bfa88e7156c23984c498df0f2c6374ce58de2327a66bc58717f533461e983f2974316145d04ccf896a04da662c06104ad32b614d866301920aca654c585193d32562838cc106e531fe0a7815f002531ee23880bc98df056c1024c5f8bf6090a55fc5f7157e19d2626c5d719ad31262c38c4a987b161c64f4c218bfe17ec3774c1585360aca5f8c3d30dd92fae1e9820897cf19fc07e849697b7165c2e04ba18dea327a5cec471173919be12a8c808cd319bc33485da96d70f3c06a8205029a05645b58563010e004c634812301792e3e1e88b8e973f034c5cf43ed870e0fb25cfc0cd00252e7607980bc973711cc2614b998bf21012129c25306e12e562c38bdf07e600cc067814d00252e3e2c28b8e9723188c12c4b8d879e2e323d6c4b1026d1ce639c87ac971f1bd45bd4b8d8b0e2daa5c5c23306812e26257850a970f03546034b85883a176a5c1c53918952e060b1834296ff160c5bec53f18952dee33886ec96f3166c5f94b7187ce2dc25bbcc490d992dd609f81fa96e705a41f941ff878615f4064814703fd2dc607c8d7096d703541054acb89d2139401d8d8c847f00e411f49f38b0e082a4e5c0c701ce07c461e87210e81272656589cb00aa014c4e449cb959627cc02889ca9597011402380491595104602384370c2a02043f8841096d3073c63f4b67805e090a5b1c4591b2d1fd62f987f496c31dbc18e838e8f1b00a43b7878d19992d6e019817503e6080c2b94b5980be2faa3b2c6cd0612350212fc06104bd0b3e2f2801b0e261c446118bed00e208bc24583c305360b3a1d4c59f090101be040806f01050b3e30580470916093418383dd059e1d941d445c989821722564c10f18b12b1638b87d31587182c31b4ac18c16311255fc5d90d99110e00c84431991092601a8242830b1c443948bed0e260d340958249195a0612549c60115252af63a3822e852300e414844cf8bda133a55dc6b106291dae300803d0ed52ae601c833b047e0f3c64a4ab7806e100255ac01903861fb2550c601007a101a54ec2a907752a6e00e80808ba317642e886cc9533005c0218d3c952f140c2278cc0952b0a2419b8244952700f42024a91802e181408b8a758d1a13fe63d807e89f713fc27d85728297052c1174a718e2e32a2537c4db0dfd0b0e30282c294db08b4535c2ab0dbd29a601e878a94cf00ec5f8478b84fa1e2a512c5f31449296e2448cf485230a442fa8a51866a09123b7c31d0edd293e2f88646948b183c00b811114891dbe2f5822e8d27183400b811718b1192e30d864a871f1dbc1c7414b8d26052a526c12d0901292e2708710949317cc22d864c91ef0ddc1a688f6948f183c0238115148b0b3403f8c5f0495115630d84550c99290e032878a948328fc3fc85cf048a090c19382b505aa0eec1ad8256947f0af4198823e944b11442014a218c52096a4dcc2b5077526de0218cff0fe201f24cfc05b014d266e0eb8c4c9333009c18d822e931f0144682496f8d361f3a4b6c5cf048523e630d864c90cb058c5f34859832204da41fc05903aa029a3fec5f504851f7e2578c6e8fa3159c2de47c5805217b4664831b0f871e3c383822e8d671acc31a47918c2e36ba3c5c61d0bea1dae12e825b048a2ffc12147598c02090a3aac82f09291d0e15f82428e4f06ec38ec2bb09e61eca38dc05903aa0282382c02f047d1c0e3058701988e179461346dd80b60a04050469b984608ba349c7270e951696018845f014914be01485e50c6a1f3c611822d055632e2296c5e50c6d13be3cc87d309af182c5b244cf80520fe411784b91a85122e305826d04950d4e380876b06a50d9e2d186f686af011c1368d36866718a407e825a85c3212442585171089097e170862304bd0c7e26b84ce830b04ac0dc81848577014c69940238046296a076c2bb0cb203b2168c309067d0806313825a83a3147442441ad854a176a09ac5670ada125a077c56b0ae2124a074c4e3080d008e07480ef0046016c6968409092903be140802281db02d415440e9863e03a456b845715b503a6011805b063e109456c828101d2043c6ce899d15ae34b40e0845908a618a46058ae1036a2b7456a825b0c0a1a342f182cb05a218c43e787cd0fa230343ee87430f0a19e453c8655039e2b7c55082c5094a) (ReplayFast.packedGroup 6 0x1054744c59d1d113b661518c7a93a311bc3ef4683867e17fc12146818d021a0c2ed41a38346067c00949cf93ba274413389ce945728ac51b89bb04da28a276bc56308e2382a514ca2b146e26ec5148a331472006c2f2822f0896308c3e785509cdf39bc7684ed5895e13ac27485331ac13b4e25a85729cd30f2c0b28e689cf7168473d4ed1877e0fc2767c73f0e5a072a688c6bb027234425c2c497092a11bc5c24ecd8bfe092419f45ff867e17fc1a14e7d8b4239f2765c067035d094e1f282529c2f0c2470b4525839604e4668447d8a4a0fdc261855b08f93a8e72a82b28353017c0d449f994421252157ce55055d27c605d846f153927a64f889e904e227e274acea304020dd272cce951606396413689d29d933a544e98ae904da2c0a763c73107dd2f5e5eb811c9d6f15fc75b4ec598ea001c6354ec38b1a334419c86ee9d83064c6614ebf81ca046275ec58d180e0b143774ebb81d22bea75cc57f07823ade0a081fa9d6b099c574466f833219ba759c6230d093ac61e486c90ce61ba2757c2c106813ab600682569d5715a4754c0cf01793a9e6428cc29d4b105c24a46698cd238fc2ed4ea386120dc25dac3f717693a86240805f17d13a7e1e4816501ae081274cc3c91d313a7620a859d09213a6e01580a29c73167471c4e99847617c41a04e979d2e09bc1348ad09d2f274413189ce9d2b3a54135826913b93a56578827513a13a4e19683ba9d23321418583ba9d1f09c45684e8d879208e40b2833e94b301840328a589d0f016c12e42538346094a5fec3e717f9386e2c58e1a97232e447434e8b800e095a744c9310a153a1e6088cc509293a161eb838507dd3a0e185812d067d3a0602a841285c709dc1714e7f8ef20e8a73ec3b1061639ee6428be89cf31bdc5854e778b3a330273ac163068937261e48dc9067d39ce3318b309ce31bbc6c982a5854a38fa71cce390a1539be6e08d0a9cdb10542324e6b9c9e37c206cc03701b139a611a833e9ccf1c8c7304e65960a2c1c3448b029c1f0f047074e6382be0cfa730c3c11be1397e0ec84809c77105424a4d739c76046a3a0c1931ae51c2e38587409cbb06343d64c85820e321269ac3e103e104160848d3481ff041407f4e5b8472057c1a24e1981ce0f8470c4e5994ba33145744e579a1639563af87349ca7019412d4e5182a605940094e4f8e620fc2726c1951c01392e5f183f09c932f8c0f84e47876e0ebc1a040ff81fe004a722c14f0025390e18686b89c8300e41214e3f88de197271ec30b002538ee38687809c7315b42484e37965e2b641338aec835b06b41dd4e35806a1ff2719c20b07e600cc36f4e318e620e8a717c27315b138b618683ba9c570c341a34e299b920d1a713cdc5187138965f183ea93730f2419389b89c4700dc2034e21802206ba70fc05b04ad02e605c82a89c3b0c9c1dd4e1b82d20832704c58b1c1138662ca81f09c2f0f941dd4743806a1d0a5b9c3cb16e538560c185950425384e1c683a29b930edc164467b8cf619f42ed4d8b87960fca548c59d092d290e0638d8a830b01440c249cb87c2272a520c44b152109e613c8a408fc318543f045518c163722239c55108e50ed621b83b4858710c4161427d84fa290a522c04d14892dbe2158b6e999317f41ff43238bd60c8a207c049081d2dd61e28b7480df005c0374ac184d62b025c5c3c917150d5e2268356866701a41994027804e332266ac03719a91db60dc876c9b4f0f1c6d34dc780c2371a1dcc06707711fd630d87f48b93009c2e44b6980b22da25b9c58b16e528fe1448a3e952f019c54b4e018b423802163c5fb058d37a61978de881d317f40744759807a1d6268cc58d1a31357e22f8d5e998301a46604c8b807a322a708c579094616ca6d3c5811b4d383e2c08d491b4d16fe2cd853f0b7d38362c083ef0e62369a705c20b1b3a0372704c3f3041602cc60b416782ce0832703c3cd02c61b2c1a1425184a23202702c3bf07d5380e2bf8d329be316046f84e0187ce042c1114b95879e2e52637c0d518dd37fe2c8857b0b6136ce0d38db29bfb0e0c1d14dfb879608226fcc59502fe084a6fbc0fb024d37d628e854c9be7168407d8be89be303140fe4def805e0a2c62f42c7806a0b1c1234ded990612026f5c01b0bca1fb26f4c12f1575122e023848a9bcf303461184ce81d300ec0744de588b2357a6edc059025a073c0d747e185761f844c7437380ce141c1b94323864608ba6e3cddb05ee371a1b9c50306e5355e6ab824a997f1a4431c434d869a35b23e1c5ed00521f0a406c05510191f0e2e483230f8530c601485ed045926663ff81c3197e1d32406c61518611ffe2f689988ff71fec3ff814110191fee0a381430ff506263a287290311378e0a1822e9baf00d46eb4de1807a317a6efc6a30605377607e8033024d26764c5899d04e626a26edc1f903ea0b5c0864dd9839e02826ebc5fb058e090a1b6c61d06d9268e4c689a308ee2692325c6a10bde192a62fc2c118bd1e263c48d36952b17fc54a414b8bd60c8c0a547478e8e311a5f7cbef0459103e216840e9bab13643664dd38ae215ac0fc81f5021a0b7c2484dd183e6037a6e3c2d700c234b46e34dcf84ca01fa6e6c36104ad372e31284229b93177c13686349b8f15c42b58a21092137165f183ee944301a45104dc3889617941398a909b83)))) (q (q (ReplayFast.packedGroup 6 0x9fc144816501be26845148855094a2b646b98b31165e0ab422689228e4b1c947984a1f8d461a941cf82f9079a0c2416d82d305ae0eec6e8898c90ab368c403883a8aeb3c6c42a43f5879a3b0a0b2cc071b3a1b7a01fc03f05e600fc1e686a30aea171437786c90c8a11a428a846705da098437886871542101c0748165006e15e45d1833f060a0fd22abc3c1077e224a1fac55707ea287a2abc8950aae22625d1c261062e09fc514877187ea22f22bac03f05da1bc42d18575198e33d42bc892f1296213c5ee88bc8aeb00fc20a82ed0d4619142358771072e07b42ba832d0612304414c477190da2cb459e84791b06037c51a46e39676276c59e8aef15b6177c2a8801b12dd15d61cb83cd1cc61dc437185748ee30f3455083408db700f4714423d91de1dc4460403f847a00fc2e286a508ce15d61e68ce90dde1b242034565930a145c4bf423d807e168c0038565079208e411e846708d200dc01d8d5b076e0ecc621833f0b42397c2a28d89073d159601f8165000e08f42338037007600f434383170aca0d1437082f905ae3b2451589eb104515961e685c50d46374c17c86ef05b63402152cd3d103508f601f85c50d3e18f411e82a5047508f62e2810d0b422f4411dc3cd1b261bba0b2c5c502ca362a01fc5a3091a018c20b84150d461a9479980e5079a00fc2b28a2105f208f428a8cc718d608ec6ae82c91bda0ecc240423b879a1a9435186f104760ad433486c51b621bbc71685610aea0f5472186db17e60e4c7648db7118108f603186a30d4a3ccc20a83cd007e159411e846a8acb040c16d82e905a60b5c643898d1e4508f61e6806314422a846ae86a50d4608f46f689f703c908f6080886d01b6268201fc3cd082e12342d18edd08d6331c01f82db05d20b4c1528e7101be15945d18e2d047a176a01fc15f079a0be40868239007e0adc71f8d931cb60d1c1d88e5e9dbb0f3401b83fd007a3cd417c82db05a60b5c152898d1db93cd61e680371c520b241508d929e670f2c3518417091216343778d931ce2197415082f89bdb04043a04ce98cda101a639c69f19d22cf423a8b108c4f189c6398dec9017209c6d3880a90f3031443c4f31893a210a403c527100d3c5e11a803e9e1333044b88b1f13b62cb459f869314693ad677880e09a731f1c3c183a282af0c2c0ab485986162162108c5931a720842722c3db07e1388e57e89d3160e1a4c5164bcb93b2111458749719e2e14742938970977b3ad456949eb93d638dc08b89ce821b0024003810c83a3074440349eb818a031c440488593d62214062881c941f145479789ad98fe07b24d5c7231b4d26a65de8bcb0872283a4d0cb3b13b625e41368aee931b26ac4d689a5135226844c5898d0bbe011c1368a409c3b17e471148d1805a391405348bf91a222fa5d1c15f007d2e4e1ec8f109387270c5c98ba314652ea651589c302262e8e08889d89727044c08a89ba94bf017401780a4943b1cec10949c394be287408b89c296db2cf4596847914691fde5308aef009a1fda5afc5931a72084a5aec8550746164c1ed8e4896af0cc470e49fd83ca0cd40f549ef8eb23c2423549eb8e4a20724f4c9ef13fa27ac133827313d127f64f7827504d627a24f5c9eb04da2d5a4f7c9ef13fa098c13789e893fb2e8c13289fc93df2db45af826913dd27de0af814f190927b65c989ed04ce09cc4fb49ed93da09b45ae4b93972628641328ba89e5f217429389029d2307d41e482b504723a42714c3c9006e00ec71449799e5e28d2436c97910e2145c4364f2f96762cb459f8aef167a276c2ef804714813cb65888a3508ee2cb273fcbe11cfd3cae21185d7096d3ca6185814f026d3c9e0cb853b0a153c9624e882a8fef2cb45888aef16022cec5a0843d0fed3c8e71e83ba9e3f3c7c20a8f219b46211278fc5a305c1215642a852311b13c7646e851711b11c9625287249e37164c1ed85b30e7607c2468c38311a1155e1ec83bf05363b442ab8c3a8ee30f846db45598c1e1d5a2abc7790aae15643b84f198ac204da69ec59307b634f278bc8710a3621aa4bcc51d0a4625e26b9cd73074538860068e209e2b03ec6bb4f1381f635f2788cda70e623b42787c3e51be53c362c48c370dd53c2e2c68176933300744cc4f078b16082a0d4cf0703510da606b8159040904ce1b481329e1300bc0504f078022003c08646b5891e118a099c1330d6a0c52782c2571c3e01940f14efb831e3bea0b3c58b079e035c0b34bd7818a2f5c6f84769817e301a183c3070ed13c0e2ec8674864b0ef41924ec1858a0bfa116c5eb045939ae6428ec1002535ae6688d9d02e528de1e883ba8ed30f143b48ef68d6f1adc25a83149463157c6b54a1f947226ec5168a371462287c2ef8ab48317004406d4187878239aa001c18b0006061a780c589095e14d452d850a9dff0e247638b748ed3051c3b446d98056036a356c6ad0db13bf63568d870db12f8e5f18e149df70c3c1284ef98bea091277bc3c50afe051c0fd4ef587ae0fba70ac3df1c291da63b483249d6b3ad45814ef3821e0c0a778c03500660cfa777cb2d13b604545304eed8546382a158c3bf05613bae1df82b29dd3001c0b74ee780760cfa772c00d000e0372731c2351cc53b8e1e686cb0b121bba49cc02b12713b8631e841708cd3b7e341802f067d3b7671685da9db7) (q (ReplayFast.packedGroup 6 0x150c42c83331d9208f242ccee3079a1714233898d154222120e8c5a31dc60f3418b84951462049c510898d1de23ad476686c9048602d44778e3f1b26074442c810c91db1bc44768d211e2a241c47e80f303d233d4009815f03da07941be817907461de43bd8be10e4616dc4618da710f923f624a8a311522107447e49078de2168c78a85790a2a14ec48380e51a7a22fc69c88d7093a1532483cee314622a4442c88fd88de08ea476ccf51dc60f3418b88ed0b4203ec6f98df71986125c24a8a31076211c4608898d1d6a0cdc0ec8565021923b637888ec91df27a4778824291db33d477185790aca03642d887c70f0634e445f88fd11de23b41f08ed091fb22fc6fe83db11463c4448e48df9d8e07f2442c0e9067d0b6e69c85b083d3053c16d40d98b26164446f403f8b4600fc06c869d0d4612540f4882b9dc6331a0f4c69d007e28c45fd85a3007e036434e86a31dc62164518898d0d8a1b240f486f10cd220aa42cc4951d4a10742a1482b8a2a037c4e1882a90ab17f4203484387b637e2415c579103220ac2c98d429057209c6d38812867b039c69a40d99056036401f8687062e1a7435186a505e60ba424a8a31144221545fa81ed03d6057c0a7806718d23b244218e3f03a3263419e885903a2107411d4859882e08ea42ac0d905d20bcc34e803f092a288435286a310561a1c18b8ec910863cbc11c841510d9210e4d082bf021920ae06c81e9007e1a1c34e86a30d4a0bcc174849514622884415839307d208e44c6884306563c7c4e18dbf19b9210e18b89a713720432415c0d90d3a00fc24a82e905e6288451886a50d461a1c18b8239131a0cdc36486c5021a21b4392c59d1709142e2ce850a81b31a7406c41d19982074206cc03f0e4a03640f6815b092a2fd435188588cbb019c2114645943a16ca0e8c2991055036606c89eb007e1c9406c8b7303a2191442184b08c8b00fc77789db165a1a9432e41d1892a105420c864503a2210e06f89c28c8b10944ed8a6116022cb459f80430c8a2cec13a80df146a370c5228adb15de09dc4f746458c8a31ca06cc69d01b1197659d844b10850a9e19e898c81b30a9c06c45278a4e25da153c03f10da125478f841d082a270c06f83cb1462082c24a8ed71dca2a4421140d98d4a1c9401f8b3b13b629845808b2d0896045413a884314c2276c0218b2d167612545188ea5083211ac06c86e110a9036659f83cd131a2cf46c985df08de197452082a7146a036c06c47258e4a1a7401f86a3092a0f34761885981be2db44e18f1e90ab3a9442c846a83d31a740f4482b905623f428b88fe9057148428d89068fef1b6c20046698bb60a8433441e9807e07a42d189f70fee08e442a47f783d208e401f8495007e16844fb882b145207a434386a505e60ba424b888508e2330c76480670a0e283c3fb482b807e12540f4867113ee00fc2d084970ada158c4c683370d4a0bcc5f48cc307ca141c1cf8ca10aca20aa4fbc03f0b4207a475284970ac611bc338823a93d71a5477141e98e4a07a24bcc5cf084507a635181e890b30f346748aa1007638ac6cb41e9807e168434e849708de158c2d1898d0d921b140f48d93170a3a942a141e9807e168434e84970ac6263436286c908de125435288590d0e25e45148cc30442141c44281e9170a25c43fb41e985f2221414c8be503d126361e686ee92f33a9411d492388e2124a442cc111b6633020f4c3cd0ac611c43778741067a07a242cc03f0d0e0c5c2d183f504421a7435282f9092a09841cb827f0512037c663897917523c7a42ac54b1aee150a412cd390a99205e008800b01b900fe34e803e900f1634377478d8eda2a0a01fc03f0e4b1a8c77146e38796386a258c8071085055e25881568aeb105c31542d383ea385a152c3c71c1908e63388ee2821b27b437140db9ca20fca01fc2a50b4619c401f80e50de20ba406d810d080208e428a854b19ea15e476282d318d508e6086840101ca08e467a8ec518d6129479842398af208e43c6857484730b4c59640db854a0ba417986a50b460f2401f80e50de2168408088170a2a152c2a18bf319ea35bc66283b30472356c05f80db006e1c9459789d91c6e2c3c22288848473041c080823913ee0b6c0094817820e040440b882510aa20ac4fb81e5032e159242ac2390e8227f2412c82510561e347978b2f1c5e2762415c9db16762cb456d8273174520960728a931d220f941cf8cc51cb23cbc50f48179ca233423c6c4a510a91b8e59689db1676112c37142d3894a127469e8816854b248c1528397007e1bc45148cf501be1a8c1768c6b094a0b4a197c04916dd0b6e25a885885a70b4c16d849d10490b6e24e8b9310550b4e24e880e854b248c01f80e50de20f341528a290d461a9417c82db05a60b5c67a80df131a287c28a832f03d90a961e680e50de21a1c18b86a30d4a0be408582db05a60b5c3c6857901be26345ab83bb14560cac4f586ef0b8a3c7c152478d879a07cc2c683bb06561bba197cec907762e8c196832f15fe2cbc58789d9166a2b64226878c943f3b245d1888517962cba491c03f12461a8c2d1854b1452287c06f8f2d10aa1294635cb0f166211ec5194c439e5e25e25d1c49d094a2072514cc2507fe1bfc2fe8344943f0f2c2c68e329247168c01f854b01ca1bc4343831706fa287c13086a30d4a) (ReplayFast.packedGroup 6 0x2b362918e2a9483163410349cf9482273c578826515b92a7e2ca817f1c6d29de1e28efe871f0c6c62381c7071d0c1e1bf8306939b0ef41c383ea90cb1b2c43249c780be019c6b141bd837a273456681c314ed06f674889c7037a2a7a748c1b9036e27ea738c3df12cd37166e28212973700340038b9a88d71604062846a9c9711fc2ad84c4867b0f6c725833c9cc715e42528a349cbf03ec661457d87ce03e410d447d8afa11f25cdc59b0e8203d410e455d9736157272ec5911c55396e28e8dfe9cb3164c19e4e4f81863a8c6bf4c7b882a142a081c29d019e040c63d4e3787b63b3c10944c78afe051c263436186c2387a5f7c01b04ca011c5f7824c9c6b1dbc35587450fd61b42045c0950116004a562c5e3008e09b45628a9a9c6302cc0198b5884172fa41d5820a823f015c08f8d169bc738c46994d998b0a166c1e983f313e636746b8848101662d620bbc61f0dda195c0bb4ba9804a30346118de317511a6e01286351b321f3c0a1869a897b17b425e8ba89bf306dc6fc4e338cae18842ed4e2f966e298c08a89e49c5715dc2d84d75895a164427c4d4f8b2e35d250ec593143a16ba12cc62305b20d5412c4a71806e3874203896f8bfa1bba1c0c60b008e1794137801b1a9e09345388081070225bc5614a718bca29c26a7c60b0bca09bc6a74e29858a1b7a11ec047047a283a360c5e10d823512712c11518b11e2e01c878a9c37019410b836b18391dae13b876a8f131e242214e1780a60b0a706c03108010806100837504ad37e600d80450101379e09681cf005a379a6f6c37f1de937ae17282e70149283e0238a0e9bb7313c2054dcd85ae3732522c2cd009a29126ecc12519c1374e3048aa69ba3173c36b4d7987b60f042bd8aa39c9e07f2479c3b7075e0cfa068c0d11af1220e55189d3036e29f242ec85d071223ca42bc88310ad32be0058cae87db0ef41f64dcf8cea1bba6e3c0f91af91e7e3d5879e904b12a441248fd894a23f26dfcc4104721bda6d8c3bd07120fba4ccc26f1331368e57b8b4f059a298a6d0c6f1195111ce256814108e615726c5ce25108536165d78bab08562eb26c1c4a51671317607c8c5c947311dc23a8a389ae70f6c7684d5d87b20fc2127c24f0f3535066a08da69a6b15ec69a4d5b8af60f0451a4d57934e3bda420c4a310811e763ce87c09a87147439d8842890b12141f74d358b5e1ec42b8473b8e7616ba0e5c13f0395344e1e886710dd12dee1e88b7a8e730f641f544c79dee1ce42634d0187ee2c3a674c3cd0685333657e89d308722c0a655c42d13b932862cf8f268e631cc40fd49ef9d2e27ba64ac4a51851321e2af83f298e717ac18e8c638e961fa435f46458b260f7c3224c5d87ce2fa2629c5990ae5311623c8b1486ab0d6c1aa48f18b9e175433a4883828604fc443485791e2220c0a088569887016c6924c2f80860454225807e89eb011427a454997da313c2a4824c92031a3c4804aa78bca18d227ac01b037a09bc04044f38d9624e2278c4f1154e13d459444f189e613c45584c098256314a5e5c5830b792ea601483f8974701646ec4b85999a30246224b81809e34ea5b7c34b09da376a207c609081d2db6024801903860202528c03914a12d763c38b57989e103a127c75b049d2cfe02281bd15351bf62f18445185d05ee0bd86fc92bb0e144ae4b3d9b0a27da577c035057e1b7e09086de95b7005c08b807e9537111454d4a918bc610ac6464a618bea0a341608240948b182c6ab4a41939e09cc1368ad0946b0f6c2c98c288fc3098c3f04a2b80b200b468946c18b961b0250fc057014527f614689fc941f006c6e74759857e1d624fec2bf1c6927de30a8c6293e30d2c74349ef95a62ba413289d293d700a411849c39c9e2f52420c4a5093a21024d6c00f1dd1269e3d885ae82fb05f41ef8b5e93433174109497196ea31746fc493986120e4c5c048fd890a153246fc3d11d7920ae1398dea876b006c1da4751872a3bea32ec125127116fe0a88e5c8aeb160c2df4323804a0c8a2b8c3c51b41152e0818ed8859f006c56c423d84da0b3a0e8c0550ea104360338c94807f00fc17a823d06fa074401f86f10d0e168c34e86a30d4a0bdc177865d06120f34771810d01ca03ec07b81210a962d744d089a706b61fe41dd85d50171152e77183cd061220ac2a585450b8a167474e8bd10ae227c411d835f06b615d2086c5a31dc61254518882b1442263419b810d11fa21b2086c3170219197601f82f7047a07441cf446b8782237a11ec03f05ea1a7411e42498a06197211ec6a31dc600fc17782f70d4a07443788687049211ac24a846908ce039407d85150eb232742bc823c88d70c5c2d18a2110561054235886d0eb20432124cee305de0bdc34383170b46152c4b884951462049c510898d1d921b247978249021925c677185a30a960bbc17b80f7024225c47648c4292e33b8c2d1854b1b8e32ac5108cc504b617142e785d5131a02e43b2836b1c7225c47848b3b13b609d458048ef91de0382483c3d907ae24da477c01102dd23b624b847101c122161e381fc83a31a740e848598b262302199c00d000e03820e8c03f0d0e1a8c35282f705de0bd4476830907260ccc690819d03d233d40f181d102be03cc009433391da0e4c1848cf503a203dc07989ad01ca168c771857907263c4c18486f10a2a))) (q (ReplayFast.packedGroup 6 0x169458485c70f321f4c31b863104ce2bdc417864b969e183e3468b368b8f01ec5a3860900620aec558871b02462cdc5c08a628b4b09c4380455984c20a4c2ac450d96820cd4572852900f62d1c546850d04c20a041498af70e062c22286cb41066a2b9403d8b47006214a4229850d161209c4481450d80ba029409180a71206099c57b882f1cee330409a850c8ab31c04584452980f62d1c24cc447166d0cd66f78b4d0c020a2c3a1833488a31364549431b88962cda11ec4391ba5045616f8ae480f708f42f9845108b601ec4f28de5093101ee546823d08a22cdc531807b022a363c5244185936e2d3a08ac5f308a901ee08a80190086098414a828d05062c245728af70a520c6c03d8713030a308c558822f1962171c594845f88663892228c23d08a227946f285f308be1262228cb41047a298c546806d008600640e285590956098414a828d161207b4572831b166e38bc224807d0b4a1c4c5948c2308a208bc40085e71e26049a255ca63008601b459b8e2f089201f438a87730b4a2ca43fa86870d4a12ac2d58b548b4b010c03e8711189e31944db8af719c62d3a2acca8d1682071400c823d14c6010c03685591562019c0328b2915ee10dc7178c668ab32a345a081c5003208f4531804300da05e40f2855904c20a541418b0915ee0614717807a8ab301b45a0848d15ca134457b806b04ca1144784885a89a3298c021806d00d22ca42788e2f086e346a246c00700da2d0453189fd14760444512850f09e2049c402423d951a08f402f805700c6018455889e516522bdc0db801909a22b942d28b411dde10dc24687f113ed08f611e8ae50ab22d042d2c45b184915664d8823d15ca0b7c5948a6915ee2a346af89e50032071421b8a4b091b27f451d804700fa045c59b42df807a289211eca8d047a336457b423d847a279413285591652114465a848f09da2d3c59b860f05be048451d8479169a192c14a8b09091a1d5c224871d156115660128b370aa3185411e89e504ca0b7c2198ac889a308f44f28265003617cc003805f00c62ac45948dbd1682116c6778cdf080a2a345a984b9036e04ac0a542df823e2d1c11e89e504ca0b7c14a8b0909a21094219844916522d0465a848f19de140c2768b4f151a156455844d1823e2d1c11e89e505be0a54584852904ca006c02380810e261c44611876f16a615445468a6708a213422a8c11f168e0b7c14a8b09047a279400d804704ca14a404087110e26308c18d822f0bce2d34350872b09a31384594448d847a279400d8265008e14a4040871318461dbc5a98711189e17cc4d884ed13ee2ca4228848d091213441ff45298392070c5a08cef15190b7e08f8b47047a2794132801b0a52116c5a082df008e15443888adb01023ba451d4551823e2d1c11e89e50a52114459482df09c114a608f8b47047a279413282df0be6207408b8d0314750b7e2f9843308922ca422a8b40847b015c09182970b49047e11e8a3b006e02cc0908cd5169a1a3c16f89e500ae14a42128447014a2d041498c571336047c7978b088a53015c090803704ce182c2f286350f9e1f346118bed09c22ca422980a501460a4c5848c47131e3c8a16fc23d147604840598cd5169a1a3c01b82670036112c2a887cf184629ac038423d81ca26bc4d982df13ca011c22581171b8608f216fc2670c16179402b812300623c9c5948055058610c45a782df1e6211745a085290f4e2c243f0870115622a3409681d08a532d041338b2900aa17941618b4f0862027c7968b0903aa14a428784f116aa170c2d589089e6300c405280a305262c247968b4118ae266c68b8f2f96a62ac43b68a8c9e5b099c30587e10e023c8a793c03108a611e46c68b4c9e472a340e78ab09e3f123c5314f139ac22d32784c449166d2dbe21f8b368f0b2c6c3acc427166d1d4e2188b36849b185402a8de70ea61e4c1268b6f13ed1c762818b4089772c241388ae51bde2d3425d845d0e0b2c6c23a8b36897709c45728def169a0a040dd8759066b2cdc23c8a3a83772d043168b1b0f0a118a055c60904c2099c1358ae5161200bc6f780ab0e362d345a98ab109761c740dd8a8d08f60cd451d82bf0e091e162128b370f0a2bdc1338ae51bde3c0623a8b4c8f0b01742f18261105e28845a782cb0d1a181423b863114761f3c3e681c1181a1f743c28679151a19540ed8b4d1612375c77fc27115c92b062f1829305160a045848ae515ee0d343e28ac115622a346f387ce9df711dc4cc8ef594763bc67188a8c9ddf017c03184f09dd307140df8a8d1c622ac2403c3d3100d06be0058007035d3b76017899e9cb715c43d88e5a9aeb0f0461d4ab584ea2ad21a6c0510699353e28b8d7490cb14d44324bfd83ea2ff259fc275167d272e2c989ca974700b45d14c438a62353a279c3cd09e50a161428c42970310c45c049eb8bda27aa737c59d1e010d36135834c8fef0f6473746b998561fda06dc3cb01b519a633d866886230c4435c4ed9895e14cc63d4485890a16c276bc3ab1be5392621184949a03127c680411387820f6c2c98d5b07e2044c7244ecf86fe383a4e1c3c1138537c61e28df09d9b14dc6254ec786720e6a762c0c71a153b0e1de8e628e173964073870a8a1b07540f0850c9d7b0f042c081fa9d2f128c6ad44c7895a131a5cbc0fb172d3a461e08ec71d71) (q (ReplayFast.packedGroup 6 0x1b020c4c01914ce2d4c3b780210cba28ea0c2c6ff003105ee537801880f700645378b4109320104316801914ce2bdc3058b53004a178401d8d45069a240c3e787d31562308c38b807b13ca01640e780a3051604945728a3b00421dba03dc37d0032240c5a0806d03920a64037886b152628ec0b182bf1915010600c8b0900822b94026c28900790106584804d15ee09fc020404d961201ec02080250032299c5a985e1135e26cc305829313ca006c023804d16822b0c6b687cf0f9a1f4c6118bed0e2e01c4117824b01020c6419083dd053606fc1a9404d80820a4c03d80190076136c5cc804d169901ee020829306ad010602089e506360094481404d93ca011c305801b004a00645338b530bc22cdc08f868f1c5e13fa020c025003200ec142883f1a4a076c57b8ab10082015c02e80a914c62ca40928b37147610c45c080af0042216c3c9817b19cd009600c8261004a2c2401e8ae504e6099c4f2828515ed00f63008a50804b098400c803b04ea09c413589e515ca2bdc76e86011526058c122401980f62d1c19a801916120134012826104ea09c413589e515ca2bdc0188c571dba18045498243048a016c15e8deb1272387a012c0251652013401e8ab100a6061400c8b0900f62d1c546818916a62ad43b689e515ee20bc5a782c3166d0626026802516520064584833500f62d1c5468c5709b22794549843916da1d1c572404d804a2ca400c8b09066a01ec5a38a8d084a11744f282750092143201ec019161201ec5a38185009a3bfc01e4185866a01ec5a385e50bc22b942288b52807b0094594801916120cd403d8b47151a01345728c470e9a1c5c01e8b5318ae279421c8b6c807b0064584807b168e2a340268ae5188e308c3e78025165200f43a98d44809b0094594801916120cd403d8b47151a2ad44f2828b1aa9009601e801916120cd403d8b47151a26c4227802515ca1dac5498af709b21354266826b16a617843b68ab10492188452d8b4f1b46298c0268b3704961a343ea4025866a113c01e8019161201ec5a38a8d004a1794623827118461f3c0c289e518ae2d4c319818915621db40dc8af716c218a414089f083130924310864a830b0064584807b168e061457b84bf0701061600c8b09151a01ec5a38c470e9a1c5c19a8a9715620c6c27a403d80322c2419a807b168e2a344d886090c1618145948af7169e113c3b58a97198220bc16c8ae5156213b44f28c11188e01140db812b0696062200cc07b168e006400fc6090ab22ca200cc33500f62d1c54689b1003e2bdc13f840513ca06a400c8ae5007a180451f876b04f21d0c1218b2900c2019451d82b50872298c5588259022206dc0c241a9866a007c57b827f080a279403d8b470bca09cc2948d2d169e0c8c0d4844f16522cdc02482c2864701ec5a3833504fe10141ab41a9803e2bdc13f8335080a27942948d2d169e01ec5a38273035228ec6b08b4d0caa1a242f28a8d004a2a9c3e78c230f920c8c11786a916a60c5c2fe8dd48a5301ec5a38273151a0094030806914c62ca422f8b36880b00c422e81e1133d06a600f8af704fe0cd454681a916a6315c4f284bf0a5237e454c8ab114c629646e641a9803e2bdc13f833500f62d1c54683230e8a1ca4202852d13ca00c40d4452d884a09fc21c8b291a62302c6608cf715611016546832318461f3c03d852d168d007e03d8b47151a007c57282670b4a171c4f28047080a00dc51d86fb0d222d4a37dc405006e28ec00f8ae500f62d1c13385a50b8e279402386310a5301ec5a385e50e261c5c61187d318f214a431a469186461d3438b863195b62cda202c01f15ca01ec5a382670b4a171c4f285e5151a10145a98c270645101603d8b4704ce2a3401283350bfa1364202844f166e2ca408f845f14c5171e5468025066a00c422e8c570526359c0f08d55014e37645a98a631562010451d8323015e30222d2c33500f62d1c25f89e500620a4c0d444bf80f60c6c5a3401f866a01ec5a3803d0512007c0d48357863627920d4c42503c2029c02e8b3708622ca200fc33500f62d1c00f826d13ca1174612401f807a18041448243136209144dc8c5f169a1d0c51d8a9516a60cd403d8b47151a007c4f2845d19c20bd44808b36803f1784023801f0c6e35b43e687d306962fb438b824b010201fc54c82cb036a06dc0878a631562085c0d4433580f62d1c54689b116820cd44f2844d097e2ca41ab8b090ab21694572803d152a1dac5a98af70bc209b469545a580f62d1c25f8b2906ae2c242ac8b41066a27942268a8d0bca09cc2d28d2b15ed169603d8b47066a279413985e5097e2ca41ab8b090ab22a345a0844d003234c4034827f156234b45108045169e0b5c59b8e2f14e91566305860515ee2d3c034838f84fe34b21abc4bf165201ec5a38b41066a27942268a8d04ea0d5c57283810e020e3c57b860506962d3c16c8c1086af01ec5a38b41066a279413a84bf1652113454689b10ed62bdc30583570e2e1f4c6a28cd30c722d4c294cb4d166e1a443708b54897f2a345a0833513ca01ec5a3844d009212fc58482750a1b1bec5b644bf80f62d1c3048a8d16820cd44f281c5089a00644d8850d15ca00f454a8b530bc212fc3f6872704da2ac457b806504f114360e2882a866b2d0419a8ae50a1a2ca403d8b470c1214a42f28a8d0ab2) (ReplayFast.packedGroup 6 0x1a403d8461197a020e47b8ab080fb006457b804115ca01a403d804d13ca005c58d80831612098c3ff87c50e8a2d04627846100fa01ba041c01915ee01045728069009a279400b8b1b01062d0425e8787189e028422c806e8143005c58d807b0c9e1a8404bcf01166d020e03d804d13ca005c58d84611bb2193c59b86a1147101a603d8017163601a45a0843b166d01ee026829713c901a6212806915ca17d403d88f9165101ee00b878480d301ec5848425002e2c6c034807d802e2c6c014801915ee098c02689e500ba186c6588d27196e2ac45468b53037204ac260814a80f7109402689e5002e2c6c6ec803c80d31d64594404d802e2c6c5b7804d169a018600b8704809b01840268b0900322bdc023801716360074034826104ca2b9414886a114c20b045468337038a2d4c2e4878f0e323bcc03e406980c20134584801915ee011c00b8b1b00d22b941488a8d0f1217a45a9833714c101a659b806100322bdc0238017163617b43c48a8d08ee28ec162806880c30134584801915ee005c58d801d168201045728265052a2cdc23b8a3b00c22d3c5238a63024201ec22a8b29101a11d41658b4d0d420b1417e407b802e2c6c2f78f0080c301345848b37052a005c58d80971e0101360268ae50083005c58d8041166d013600c8af704d2011c00b8b1b009a266454680610e26308c61882ab00d22cda037cc65165101a600b8b1b00322bdc00e847708ea28ec5a680331a3a38a45a78a4714c5018600c8af7008e005c58d804d04d2007403684f500fe2ac459b8efb1c5d013600b8b6f163501064fe8477147500f651d802588ee2cda00ccb37002e2c6c23a836d1699005e00c8b47002e357c4f24019809a2ca400b89e500320094212803d15ca01040308795196601a4531804f00f601640e78ba30382043c51d80af01d6083c5b48c1d09da0d2c0378af704ce2cf2037c04d16521824012842500d2298c00b89e50082006403d8ba3021e2cdc02c803d15ca073c0e08a3b015e343c165804f0bca20bc1b0806e80f7005c4f2804d00d201ec3aa8af680f7013400b89e5004a11745a084f1156201843cc87d30f361d6c020803d15ca1094594801904ce02c459e87a316120d2c5a981db06720e72037cb4f09760b0a034c03d15ca0134594801713ca009459b80410bca006401d8057023e048c57b80a1174620bc0ed8ab1169e12ec70b40618082005c4f28025166e11745a08425009a2ca4304801905762e045588a6302462e8a020c03d15ca005c4f28b37009a2ca402087cd189e2e04531811f05022bda020c261007a2b942f28025084a01346468b28807b00640208025084a01345948609002e279422e8b41007a2ac415d87990fa62cdc3d182dd04c237845a6403d8c02005c4f28025084a01345948609003200ec4d8812d00b2073c61680ad007a2bdc13d80a10486091455c810f18d20cb41dd836b1c36387c53182cb1a1d00f600b89e5004a006409681cf00c22d4c2f08059084a013459481d104c209ac01e8b0880c3138c60f404d802e27946f28453004a2d1a00bc04d168e01a4572801705be2ca200bc019009a2d1c0348ae505222c244d8803b00c22ac413e8af704d204b46778b41039210dc03d8a6300be38c45ac8a3b0176005c03784110e2213b45f68cf1069606cc10c84d3154101ee0348ae5009a2d1c4d8801900760184558827d15ee18541488b0904d227f451d8b37002e117a030c019009a2d1c6778b4100d22b941488b09039201b44d8817903d601ec59487b915ee1e2c030848c80f701345a3811500d3006c00c804d168e33bc5a0803b144a2ca459b806915ee09946de86151562117c531805f0aa101a600c804d168e33bc5a0803b144a2ca40748b5300d22c2400d828709ba2ac40df8cd909a212aa034c5eb00360ed418e826f157901360268af700d20094316806d00322cdc234807b09b62a84572407b809a2bdc0348b290c1209cc00d845f14c601840bd404d809a1c5c3e9826d004a109400c80e916a61784561404d804a1094036804d15ca283c59b811f1c5d013603d804d003101ee136860b004a109400c8b0907022b940c4807b14760afc6828b530bc235141a687cd1562313c718842500da38bc6328083165207242278b408313182c012842500321c5c3e98d45008101ee02384250c6101a6034807a82f7006401d89b102f609d41398b0904f22b920bdc07b165218240128425003226c40bd8b4f0c460b64696827715ca006c59b845f14c606240878117147638c410f8c8318e9062600d8da882f701ec594806d004a18b423480490032136c59b82c30d26177c51d8e1d169901ee0128425003226c42278b41166e01ec5a786050d1a1dac572827300362a9c3e98717185e298c16b8a2104fe2c240e484f500de2ac47188a3a80f701ec1308d2c80f701ec1c78b0880f700942278b41003226c40e4876b05b22b94608801b06962d84020c0e916a5009600c803b14ce2d4c012804100f627946128ae500361dbc61187cf02f62e645a6831b0c7206163478b3682f7309457280410032299c5a9802500f6279400d876f18461f3c3a587e9063a12e426d86c1089a2d0203dc07b003200ec02d817b15ca1804549827b048a058c053417b82f62d0403d8041004a00645338b53063a061425c81890e96308c3f487cf0932))))) (q (q (q (ReplayFast.packedGroup 6 0x5640a6824081eb167c257858b03e608741058d2f1b3501be0cb8d6f1aee01bc1d883ab01ea0fcc78c80d084ef00ec5338b99100d09c60f987df1a4211c460b42598b3e095a0b4c4af0b1609643658ee302d21b8c6b084ea84db05e428942699c3a201a132ca410b1a3b5440342598b1a12bc36581690a6613a212bc58d01f608741058d9d0196366a127c4b50342054c675424d831e0664068424399a2301c0658d9d0381090607a80f10025086e1f380ff0435087e10c83e50b16086c5f4819f0ad203440238214843303d46ac4215982e3432101c3d30b1a29c4520803b01d2101c2fc880682971aec0a541d188fe1e7c26241c99b3636b20e2c40107fe001c4bc41c1829a39aa0dfc3c1071235245ba41bb8b0a3b320d4c41517f1062e2c383cf17be38c41f94189882a142c71c8e89096612d434c86b50cf60ff46424185882a32820bdc59b0b0e17020b7c59f1711052e264854f099505263798d5a82570c24674411f8f6237c208acafb160610ac57e40eb870a0dfc43140dd8b0a1bba023c0d10a5602f2013c027008d02ee0a680d0810b098c04240b18066062c0b740af8b36068c24040ad8b6602ae2c988e6814b06546be81e301e203d40b040a18b021f2a04bc2a30179020e009816d02e6033c783407f8762300202ac055049e319203eca7d00f701ec03e8851028e21a203ec13f0286229a03dc89b10c205044a7405180a233ca038ccf90dd501be10282070756157c2404069863e151a030c59b1921016e35286a117e101360bc8dc4809719d44034047947228ba022c3871c1d01060648e571b4d00f60708126804f31ac51c8c44804b085424a401f8c162fba00cc5411895001602580af0009005e00c8b47002e2c6c00f843d166d007e00b8b1b00322d1c2f1803d004e279400e8b37003e2c2401287130e2e308c3f387d308ea11dc65f8b4d14762d543708b530ede351457285cb0d7e0c5c1634025803e2c2400c8017004e00942338b371636279400e803d168e178c6178b3f14c62ac4022804715ee18a416b8e53008209dc5a78ae50c0a1a3423b863514761f3c7188c23188e2a32022c019002e009c4f2801f16122c6c5a38b3f1562007401e8b37185e298c0408adb03863bd200fc019004a005c0138467166e2c6c4f2801d007a007c022804d0fa61c5c23a847700fe2d3451d84a7010638ba026c019002e007c58d803d16ca2d1a021cc87090101060218f1e804f005c58d8097166e37bc5728027169e20bc57b804d00322d1c3058017163600a401e802500822d4c5c28b4108ae01ba020c6970cae17dc00b8b1b08ee28ec1628674804f005c58d8def15ca00a401e802500322d1c2f18605008218d43e787cd181a308c62787dd18620aac59b8477147600ac092852f1dca298c67f8a4516522bdc22b862905023a1c36e8b4104b60f8c5c2802705962d4c54686790bee076c6f386530bb61ac41ba40418032183c5a3403d80c22d34020803d13c901060208af704c200645a389b104ea09cc584807115c900f60308b4d00822bdc0128019168e005c58d805b00d22b941388b09007a06ea034c0611bde2d32020c019168e09b4133807b13c900f60f087b70079009602089e5004a01a459b40718bf60b0462f82410012001c19883270ff20b542ea82a906aa095a034c017163611dc51d80711e01009600b8b1b00322d1c2f1806900fa2ca401285590c6d009603e8b2900d2005c58d804113ca007400c8b470fa61c5c0128a3b166e11d46178b4d14c6123c5a786050d1a020e00b8b1b00322d1c2f1804515de38a454d8ae500661a6c5464025802e009458d407d802e2c6c02089e500320cbc5a340698082279400c8b47002e2c6c034807d065e2ca2034cb37002e2c6c02089e500322d1c2f187110e2e2fb43e98475158618dc31c8b4d15ee18143438b4f0cae01a4759407d966e2c2400b8b1b0082279400e8019168e178c6178b3f14c62ac42478b4f0c0a18dc23b87cf1476303403e8b4108863bc203ec04113ca00645a380171636140c6608af71c622b140e18a8c80e300645a3826104e6375c5724045808e011457b8d31156101a600c8b4705960b642458af6803f006400f8b468083010457b80171636197401e4041802e2c6c0208ae51bde2d34034847b147501a60208ae500322d1c034826b1612098400b8b1b00e237640928b2901562d02034c069169a010403dcdef15c901a60208ae5002e2c6c23d8a3b00d22ca41458071824a297a034c017163600645a3860b0bc61acc00c8185168d010600c8b4704ce01043e7806880830104594805d002e2c6c0148019168e099c4d88c2300e20aac03d8061169a23c42118b3708ee28ec015812501ba037c05280b719a2080c56084fb168101ee00b8b1b012e1a1c00c8b4704ce182c00b8b1b0bc61a5c5a78b3708ee291451d852f14c501a600b84d71635013600b8b1b00322d1c13384ee8083005c58d8019168e099c02087990fa62a42020c019168e015469d4019809a279403e8a8d0032076c03d801716362cdc23a8b4d08ee28ec0928148803301f4546804115ca01a402689e500322bdc00b8b1b1612098c0508b410106116459487e1049a2ac2041c04115ca006457b8b0904c601f4546806900f601344f28a2b010502860208ae500322bdc5848263009a279403e8a8d005a) (q (ReplayFast.packedGroup 6 0xc1c06287350e16259c39088e708b33afc6d9445381d60e6c52e44438af614846ab43258d760c9220fc003081b1bcc4c4431583420c521c7c4a316710d9e2528b2c82df162443240038006213a071c6250c3211a2026c3ff0bfa1ae2001c0e305d2168c0b780e3009a044c00186f7136a2ffc0c3819187ae234a071c04d022605bc1e080e31aba23220c4cd9b199d05be1108d89009a0f04071890707e1038e0268e670ef5013602688bc815b22ac29088b0813f0394071404f92b210344bf4003800602b404f8533009a013c257816f18f5013e29984af18f6105465081a708860e741cd80eb009e00241fd8e6d08c62bec36c869f147105be338858907a21bbc36386c302dd02b642780ad013e000c252859d0ce20f442c486ef0d8e1b0c33d8669083a12bc392816f134a144c73786d5073905be334841d0cf6167439282e900be323a056c0ad013e000c338858907a21bbc36386c30cd219ec20e849502de36241ce83dd073603ac26c8185960a11d457d416f83ea065c73740ad8a2a07d404f84af0b3a02b425881971712107420f8190815b145404f80030ce216241e886ef0d8e1b0c334841d071e05ba04fc84f009a000c04f82e90af20d9c056409f909e000c0c48b7b0ac2110c0c2809e888736241cd80eb1615062600182e9009a027c221851503120e3e0d38197071d027e00182e9009a027c221c4a50a9a0d9e3de872308b20d9c206cef71179027e04f847a86df12941b54367913e09dc4994055963a2cbc2158439161e00c44ec404f882a16740c48d9b0202248a001c4ed000612e4257836700aa06d429a848d084a105463d819d16862cac3d9804e832316240c8857284bf00c46c64055895e168c221848d0a66105459584250696329463d836f15f2185402a8ce7059611fa0c8c58908de11c461b816109d1013e2068c650816013c57c860d14ca097c5a84003809a114c00184a90956065c29d8191093112ae2bc88190b2612ac09485b28953000c79088410a9a21143de8723009a12a225dc48709f512ae3de8723108a12a64098ef7106512364208b388917122c246842b19551236590844513ad122e5868b1308722752001c453000614ec245409f8a4225fa04ac1f71da5000e22981b5009a13b42bc848b084a10541b3809f0696067463d84b516862cac5598053000610343cb8ca71a522a3c0ba8033012a28f44f3811702223c6a0c8c59d17e5000e00180530a21027e1b3848b082a114c02684ed032231ec25a8b431656027c1cc848c893331ec25984150a1e300c71c4191882a15e427681790322065c5a18b2b013e0e6458588bf094a19144b3409f884a06d4130809f13ce0124206879b0e32020469b801502ea2a3a246c1eb03ce02540ba448b90820d9c59c447f84c20c0223dc93d04ee22b222cc8b308ab09dc4a04453809a168c0b8845308221bdc54744538b46114637b8d8288870e6c0758e78883733340188114876b16741da44118ff62044401813f106110165498b99059108361de82ba819f0f3c00980cf02b208321fecc250be627a2132cc3704c90f761cd80eb16010ed64988512873b03ac1cd8afe871f03ac1cd84a515fd0dee2e8880681d703ac433838912990136026884e85bf0c241bd416785420b2207ac41f1d11039e1de8dec81af066c1c740cf819e035a026c1f301ea0e740268b730af2055469e80e710ee252c0be8bff12cd055643b852312fd01362bc83db0b260134041c5b10f8e1e0c43b8db112b101361ed83cf0a2a0b7c2c5815502ce0fcc04183db0b2621dc4ac859d083e0ef41c4804d17110b7e16f8876873b33d407a8ec312b102b625280ac83830c3c51b40f591ce03d40e042df92b225fc6d8852311f907060e082df1b12167c0f985a30b1a35ac25a81a1043a296c2898efd1a32201c33886f681eb0f3c0aa8167190a03d20e0c1c111cd0e3e0c880128703106c23240f582ce03d216fc24f1d3e3a9c64281a51b3631a416f41c1864635bc1d88d77032e040473581c1199d0dd66b783b1032e16fc753436b8b261c3c72c43698ba63c0a097c00f000e05ca008c011025e2a721b0c5a1149a39ea1abc6c51b2619ec7708ea5082e32e402b849114820d4e2388e50869b0f9c6cc428f8af214841fb85af0f3a0a3a161c86d05850cd61e08aa281af035c00942d999a2056416c8c0684a70efc2548579018e198c19a8e110aaa120c3d287830ec6094a19ac3bf0f7a1f1c3ae878304a7094c1d28ed084a7031c33182b2843719cc33585da81ff0e44119830905a623cc1298e8d053e054c009404387ce0a741e783230086086c07f87411d562fa2021c18d029a010a0fec3c503f90cc63d88e60865f14fc5e5432d8b0e0c8c1e78b9507e600340e04323879e0da215ec2b5057a0eea190c6630fed0c7e05489e8863704dc0094027804e31aa18ccab70dfe354217ec3d912850b7e2388ea885bb0e147134113822635e2057c3e5015e02cc6b842d9819e0702163cf110cc603246d383a51caa3baa161c54516850aee1ec8c288553344c3388eb10d8a19ec334863d0d4d0a461e883ff185617f437442898dee3102143c3c1030616546e242858966390a13bc3d9030d088e2cf8d9b044509a613b8cc904d22902140c0d1180d09f62f885ef100d09ee20f850a84f300dc63842419dae0822037c06f1aee) (ReplayFast.packedGroup 6 0x1d66ce8c7719a1004660380cb19a20f4c2c681f307ca08640688c1701b60044333837a80af015c110807510ed02ae1df8e6280eb239c055840d02d202d4055805705da000c49780c7094a164c37885791222290c03a872118821f040aa85ae80eb0e8403a838b13a62a1451641738dc22cd2055c0ab0b46114405ac169109d02ae0b480ab11ce05a43dd8be10b2630e40dc81f30006015c2c683d3180e36746688e0b102e02d405b817312ce13361f18c6082e713340b941b982d206e4055c0ab0af216cc252884e837305a400187bd0e4606e44058e6110f906e602b87bd0e461f1c3c187bb17c216dc0dc82ed07460e34445416982d21524206416991ce14bc2bc85930a92138c2a78e1112ca0f7c0b4454f89c6164c3dd8be118721f1c3c18d730a9e2472271c5490a5e015c2d183e303e60b9c271452f8a92103447380570a9e168c2a486f70aa21ef43e387230f0614bc62082eb0a660f6c1d18ed1071a22022a8c5931c2226222a7c2e700ad14be175852e8a9b3844471454985de015a299cda71d72249a297c3a11616126642e838b8716325a109cda7093a269a0bbc41507c207c410980e502f2125424c8177076914b66d380c91d45110e24e84428a57031c43c4529893a128c4ba452798fa1e42258c03b096103fe1e780fe8253129409445238de62092143c3df050d0b762f68ba880a7014c16e428b989a0a2a19dc33b1d25144628b8e5c847b09cc11e419187b6064227fc587003113d6001898489cf178c34d44d587b6371216ec6150a9109b61e38e4e84cb06d442b42598b2a350a123c57b0b5d06fe36186c70521015e02b849d12ee015c25284a305ba16a42d58259131205f43788579109e239c43b824704ca31040df88bc848f10542ce897f09aa22f41e982471a322fc44ac85d11b0e365c1c481431e161abc1368e3689ab3ae43978be10b6e07c40bc80e50932139c1e681bf837e256212cc2dd00ae128c25286f110ee2624427894b01f609641ec8db3093222f44b38b7b070a135216ec057093a25dc02b84a5109e13fc27a817d10ee15e4473859312960b7445e826502aa16c43e38783170e11f626b892e85bb15e41e08a77172611f44ac892f071a0aa4488809d007d05f61ec83db119505a62c9817d05ba148c1de897d02d2255a287c3d907b6231a27fc4f510ee015c25284ff109d14361ec882c89ff15e407d82591b66241c4b388bd070a29dc1528e9112b224bc11c897e89eb015c251898888fb0f6c2c98dc5090a05e476c815484e315ec1e0848484cb0f4c2c681f313a209c41e98d211c120992123cbf10cce19b42c68b7b1a3216740b4820306ad015e4a5824700ae239c2c983d90de221dc2bc847d188225641c483bd07d61de43c08be10f42084c2d781791db2149a23ec57910ee164c1ec86f112fe055450e85af02f21eec3de8be10e461dd43d481f11d72039445e858d07a634645f884e70d76197c23e897689cf167420a8e3b126205dc2894247848e252a0dcc3c117aa06e46d742478af2015c123887686d70bd4497424787b2239c2c9836b09ce000c12344e78b661f1c3c18e1309ae24bc22cc2f1122109c633e8f0d186e1a54403426583e616344e8849504e2107413242918cf61c9212bc3bf0575015e4a5845900ae21dc1ec859f01f6095c6d988bd12ce0e1414884d59c1e24ba148c5790de6262437885a316f613542c48d630932169c4bf8cc705222ed44bb445989ce000c49784d70efe1c8422c884e89cf167c12b84e709e322f4277cb93125d139e07d8db30b3e095c43b88bd07b215ec53b84e712b2259c11c83851d2225fa273c3d90af629dc2d186f709ce0504275c97f18822562273c3d91385015e6c48057109d138e2c686f717e234642fb86750bb219644e8876488b3015c063845889bb0efc74244d590ee22f44c48b7b0b1205544bf84d50b5d135e1ec8ed089ab1ec475c44d3879a1b243744497877e3142246c67b14610be606f8a3280af015c001890712ce252c43b892f018e0e147028e0f0ef60be445e445380060bfa17cc75d17e2197c685424798520efc4134035848e00e401a8a40859b16742668b76851731f4719405780060bfc17c86a30d3a0b34229803f19720a2c02b82931dc6125c2e2898d091a009a24bc415083a028c016834511e638fc6c94453873603ac00182ff0d46114c06f839d160a11e45164453859a000c0b242cd80060bfc34e8495083a167424b846f14621a8c11d800305fe1a7424a8c111c7603ac1cd845315d22bfc58382cd094a3c92111ccc51b663ab4111427d84fa191a268cbf10b1a134223dc0d708f51346038821a899b16243ef44cb876e04dc63444c988d211942f98c54897f174c32842239b663a2c11144ab905e27e2254c4af095612a405144bd89ce1b1c20144b3853e02f2258cd8d14ce1bba255c031005a139a254c05900ba2e22188c4b30621126620a8d6286231b4c18844638c3e1a12135c463091a11a2131cbbd04c609ac747426395ba098c578448d806221520e3cb2f15fe09ac57641b1836227144e981c713b50c1e2b7830688ff164c39d8e58883f140c6b143078d6e0eea001c84f00061bc4183841f16f63ac468986c50cf619a420e85c488f714ec63d4307883e0ba4001841f0de22dec2c48d130d7619c45f888bd12fe013c4ac894b094a))) (q (ReplayFast.packedGroup 6 0x36c67a82771179036e13680030b4608e414486f701b508e62d182390a8a21b41b3426d89f2147420683cd19ea1bc449788bd04da129432f80a109a61ba437680e50d8a123228ec4f919ea155c6ae877b0e46138c2bc855707b205bc4c28591192914364928521124113e6008887689c725fc45e8e03125d13763d0851084db0a6c13644cd8af635d218dc3db1b15076e04781db063513260c98126892f0eb43da44738016001c0d94435942226a421a8a0486e3048c6b28494840308041b841cb9856072a1c0c53b070111460478740881f0c246be819504320e4c0788c7f0813078c04c8ede82a30c3c0a887ac87bb02645fb43b7878e32b2025c5d900950a16362828485630a6c26b8dc1056109ae1df826a806b0f4c2c68c210069064e07b8012831b37cc72f83b3031a064c3a08b9f17390d5e37b8356866b160419a438b810e004a0a9c09b0a761054683815286f716345fd8beb06af2fc455f8d18853f0a7c5ce43538a763b6a1a2c3450dc23722157c4150b8a3b32151ce5f01f6271c5188d911ac509ae60a8dc1092d09661d78eec843f03241578da682a7132474e408d8d8a054c0f9808d096e11bc2b941cb95420b220e0c3d10ce617c4377408d83e6364c3628153082e18fc25b84670ae602341a94047853a0f8c0e04011808e004420641a387120ef41f540d99c1e24a2008c0470de2072c5f886670cda197c2c68b7b1a32096402b85a3130a24bc28e876901b212742528977109e16840d18011040615141ab83dc81b316442bc85af0f761ef43d7875d0eea342c241894b08da156c2d08e010cfe042c0bc80d90935072e12c80470de215e402b85a3117a26142c8851d04d612744bb837b125e03246d387330e461cb43bd81cb12b231044bf85450282087c4ca8991006623ba0e5c38903960a8c0bc8e0112950dee5bd8d130552162435d89590587131c4bf426b8b5e34d43de89590e46310475c897e84b3011c37882c31a322fc42bc80570b4626144738259108605fc24e84a50e7e25dc4278709034625fc2a28d4f08121a8413542c380ae011c161849d0de215e445e898511ce25dc1ed884312e21cf44ac872318820aa429942c380ae15e412cc98504b2239a151c3bf0e71072e1c481ca843f1cbc39987ab03de11ca0d1cbf10cce19b468c86c3186e19ec75280f301ee048410a419f85ea13d20aac4a3146903fe0908c0681b7168c16140d9881213e2041c2b511e5011e02b8047094a26146fa87c70f0603fc06c8047021e020c0aa80db079607cc2c68e0b02d30a8c26640db81b6011c02b8985094a34e46fa415581b2015c0238985094a37d43e38783125e135c4a540d9808e015c06c8985094a37d43e3878301ff0edc1d140d9808e015c4c284a51bea1f1c3c18e130a3a020c0f980d917fe0b9447a80ff0712148a07fc2e9121d0366041804700ae26142528df50f8e1e0c70987bd0f5215e412c80d902aa03fc4884155879e0e2c207815481b70e244ac40d980ae011c4c28579094a09646fa87c70f0603640b4808281b3233c0be8db0808f020c2bc8057008e03644c285910a3a16c43dd87c717c21e0c42180db0442231426e88d281b7164428e85b10f8e1e0c48380f9070a036a07cc91f09ae24da06dc5910a3a16c43df872d090a0efc48f81810a4903665c3884e808f020c2bc8057043e0f2c06c89850b2214742d887bb0f8e2f843c18843008e206c16982a303461142023c8e701f2317410c857d0abe15a40cf804701b5036606c8579130a164428e85b10f761f1c5f0878310860dec271882909ae20b2271c2190b1a301c06580da843f015c04180d90af226142c8851d0b621eec3e38be10f06210c42784e311ce03e42be821f033e35aa271cf0f06f7231426b88ca81b315e41e780d90b2214742d887bd0f8e1ea43c1837b170e2dcc423840f08a3384c411440f86120e44119833f1a222e2a1c5ce1311810dee06c85790b2214742d887c70f060dec5c38e1305ca208a1bdc0d90af2164428e85b10f8e1e0c5c388350a1a36c206cc84901aa03641c5837b12aa1b8c4bd8acd0f8e1e0c1788e1312150e2e17382fc81b33c3c06c437b9b621e043d08e1105ea260a041c57900ae0dec25289851bea14743de87c70e461e0c7308e13111a0e2c04188a508a20e1444c852305d222ea1c5c89509ae094c44c82ed1175020e4c284a51bea1ef43918e610af2096443f851d0b22088444c838b01050dee45e805706f626142bc85910a3a16c43de87231b4e24ba1bdc57906f626142c8851d08a2103c40a82e71131103e20783d7120e0b9c41c440f878216c43e38783081d11462c8851d08a20f0445e44518b621f1c3c183d9081f0fbc1dbc38512cd0dee2bc837b061226142c8851d0b621eec3de8be10e46210c1c583b710fe2ff444c43b78612168c1e08eb7076e2ff46df8940876f206c17388ca871716c43e3878307b2384c45e85b10f7a1c8c18483c907822f54242813906fa0cfc119891086f7020c2bc837b0b2214742d887bd0e460e2c17388350ae220521c5c9330ae222621bdc84905ce250a041c57907b20dec2c8851d01050dee4aa8a77116d09461db83af068506e6550802683470c241c88e69034609420b4c3e51b3a0d84668415596e6236a068c40f19b61bf205ac4a50a5628ca008cc071b3a004406581a30af9) (q (ReplayFast.packedGroup 6 0x2944c28535095e065c13d80051aee04040b08d8903ca079c1ba8093073102960528beb01f1029605284a501e1029609e81290b2202942bd80051052246408fc11f0b6504f644981298b2222f42bd8d4081e3213c052cf15014a04a47878962814b04f42c8812901f2259c6be8dc704320654078815102c2004c04780a503ca0df428a82711bfe0f643de89ab122504a61eb8005027a2564094892e827b03e412088bc81f303e409e81651aee301c1e9858d1c1602dc668814d1b3a07d400285a30b423a9c6a3838b16b60d5c68c8695026904f612180f9828a04f42bd822101f2249c5ee894081f3051407c8844828b04f411080db1dee1c8c3bd83c11aba252a09ec22101b604f41de80f907e21dec3918290827b0f6444c40f99e1e051411080f9027a036a0a2c0f9116504f6493896107ae04a61bf82a481f3088406d88bd1dee0f14391877b0f7a144406d857701f20bf409483ef17e606541be83870b1e16c428a8521027903e66c480db01ce03e209ec3dd03d6026c47f412981ce24d426b891a807f11cc1998c1901c1001601f84f91bf604a418b800501b614744a54129862e00144a583e1007e038c27c86cb1dc613cc32f8dfb125e135c1588779044a2f8473a8e1506fa0a944514105825216ca01fc579062e001407184ed007e13e467a814f129616442d887c70f06135c01f84f919ea224a01fc317000a038c27680db020a3c746ff87c70f06252c26b803e820b00144a58b93062e001407184ed015a252c1f08591099900fe18b800501b6230a002c03f05de168c1448004807f001436584f902c600fc1cb83491c0e39d412883b1061a0c2c11b8681020a0b8a002c4f919ea24bc002819a82570b1c4714005917a001408982ef109d001600288b1077e15dc0aa88b8800b0014163897c800b0b2c08983db0af6164c76889c30ef21dec0a2813d17c21c8c2db81f1000a2212045c19107e100fe0ad803f09f2168c0458cf502563c840b782e08257022c27c803f079a04ac11082cb0af220642c985b10f7a1c8c4228813104e20dc0fd888507be04f40a28168811713e467a808a829f0d9c45a40ad830624a2045c4f9007e053c0cd81ad03d2044c04580ac835b2614089836683370884473414f89f233d40cd859309f200fc1e6812b035a354c2bc88a311160f7c1c1814e835b066c0898892833713e401f83cd0256088412b88bf118a378c43f412b86120e4c09541838a2e24920b7c1e9011706b4045416996be00146db412b82d23b7a01fc12b0b2613e467a803f07260df41ed816f0a2a060c41383bf07de13543bd81790e46079409c8bd51025060e095811309f233d445e416f8b260f6c2bc814f84e216c424287c7077e1e0c4758dfd112104ae27c812b02de33d401f837d0442095c0a7412b89f200fc1c9837d0442261467a812b0306056c28b8367050e257a0c1c87d0af6053a095c4f919ea26141c9837d0256056e6208ddf1dc504ae2c8815b0b220f6c09583a304e21e0426e88a082b7095c16d414f90fa20646f188c2825739fc70a41118306135201fc22109f200fc0f581ed029e057c08883cd02d204ac0cd840f04ba173c30e8e411939044627c803f03da2fd40f584f902b6057c11081110aca035c0d6c0df0a9505a6184866f02d231fa095c1b309c601941c7411190b2044471587bd0e4607e201fc03f0605044640f88871aa623a201fc515044213e40958cf5035a05e401f89e71616037c2bc88bf147a2d7c10883df022220e20d6c4f9044214540958cf503c6057c01f89e7161615e445f85930b621ef439181ad03f311f447541ad84ea09bc5a487fd15cd04ae2d182cb09f206d41f183090cde0f34279816918fe078c09585ff0d06067436280150a86109401f89b513ce2c2c16a81ad15f2180c3f9416983f205a2271cc9d1d9201940d9825d001625b2269c51b0a2e25aa23ec88b1afe208223dc017155213dc58e445393de1184131440f871e3b22123c40f048d10562198bc883f70f1c2bd81fa871716346a388068523138c427419f878e14b20bbc08f0715038e4c280e31296148c0bb84f1117a067c1e083cd0de20f842c9892f0536369c296872f0cbe2f8426986e903e21b14072829082ef148c4a5805701c613c40cf816f0af20dbc427841502ee02b45c9850c82ef0f342c9809b007e05dc5f0877908f910562bc855719310aa601f82a884af15ec2bb887a81c7103407189811296114c06d82570a46038c29288b487f712bc2ce8415013611941fd847b08e2054e079849281c7148c06d894b08a6095c295852f0a2a22e402b816f12fa2e4c290892d12e6105404d846908ca17cc178815301c61922297c3e10b26133445c452b917a149625181488a47036c473451d91862e4c43e425784ae1474637801110e1095e29184f10b2633d4008885f10de15e425182568a4713c446e451d98de015a278ccf500ad114e2298984851f1274147448d81ca0d4a228c17d07e1103e3d88d7e871f1ff44f743678a2e22c206dc0db12b108e66f983b31cbe37dc5ce845081b7252c06d8239081a168c11c86f7071e262211cc2f509f20d9c206823886cf13e467a88bd079a13e420783d9125e259c707838304db0bdc488423999ea13c206dc94b12b2213c136800309ea164406d86f109f233d462088bd0aca1294198824681b7) (ReplayFast.packedGroup 6 0x2f8470a89670082024c14e85a307c6011c2e786f701e1011e081858d053a0f3c0f983e3008e30cc51b80cf0d020954084807e8143000c02082e90125015e020809301aa13d2001c94b0022015c05080db0082035c2bc8003012613d42c880ad013f010406b884e800715e402080d70006214c40480c301f1015e0508057013e036c02080d7000626142c888090af202b625280410419015e02080d7000626142c885790142036c1de805707b201044368c3a81430114050409f8082027a050c8e7109e252c020811e813f306c049405785b2024a001c04100ae000c04940718b220104082404581ae01062068071019203b427c86f1008a010417483e7188225fc45e892f094a02b4050809f1309010602088e6808b010402285228083168c0958041094a0322020c6f100e2310406480410af2038c49780030aca11fc174894a81c7038c076c07119ea13e2071c0c9018e0aac02082f880e32564022c5a3008a04aa02dc0b71a8d011602086f1008a24bc27a8d130ce22dec35d8bf10b1222f402d897e808b01c41768041109e129415583171222089c022803515b1011648880451179030e2c8887280e3010403884f500061bc4689867116f61aec5f885890aca0b0c45e40ad8b2202b2038c94b125e0f0c06486f1053601c45f880110cbe19b42528579018e272c15987610eee1c34241811908da039443b86f11a320f4c2c681f3062e239c16685a1198608246a3407189f2032449788bd018615ec699872f17c23964252807101ca239c6be896707b23b3a064c041109d02b628b824680e32f640fe406f993608fc1034041808226142d1812b0de2015c03788bd01c602b478a858911ce2dec1ed892f1b4e1cbc5f085b700e207c2056c041130a015c07185a3025602b4064895881c7164c78a88e6815b1bc4020898500ae01bc45e897f1dee1cbc5f0844312ee038c47383db015a12340f840e38082261478a805680df015c0378bf117d6060c60388e70cbe25fc4bb80bf0b260a3a064c2ef01c501c607281790a6a12bc2c48353037e2b2c3734045808a089c1d281448083168c020812a80b7145c26340418de201c4620805b0af2164427688bd12fe1594256836b0de231044bf83cd1b4e1c8c3de85af019203d4374855f0ac6197c5f380408193369c39987ab0e5e07bc35d84c30aba11d41d3819e80e3032402d88bd0b1204a43788b7b125e1644038851b01da25da094c6f116f603d449740718de216245bd892f00e225dc07a80ed81da1b1c361867b0b121bb435383af0c7a38fc61b40f58dce03b632f82ef008301044a540c980b622f42bd89590b2213b4378897f0aca013c25684c7028e1cd439987230d761d7c3d587bd1a2613142d7892f019211d4685812880e315ec109405b89f2016c3788b8706f5016e008887702b6083c3788bf10b1a2dec68c85f707a603d40f984ed0b462fac67a8c0719a209e401a86cd1b0e03b405d8071010e0fa412682f700b6150c32681eb06b6134c4f6891082b7004443b824311cd053e0c78da481eb0bbc20640d7802221dc06ac09305ce03540b180d71d2e262206bc09302ea232406a857b0782035c071859101ea056c47140f5812603d404d82a881af024c07a817511920f6406a83c101ae058c22889c30f02051c3d088d9029e05bc46e4175831a034c11c40d781ae233207ac09305ce03d20a4c58909d212c427240f582c603542bd8529129626241e0814901ea239c2c88f151309058e17a8092819b03340c940d5917a024c06a83cf040a05341918b6b019a13220adc4a301e9055655b81ca828b0f1c10f40f1879e03c2095c40d130d011e0fb804681c70c5c07140cd819a0a7a008c1b5002103d637982ba81e307cc26840d785ce036a032c065186902d623981e2815b05e40ce8e710b26268477b40ab825a06ca02dc41900b6119a049c0ad01e2164c0498579015605142d984a5104d02b605a80f101262fac2bc80ab077a02b40c1850d193102b61de80ad193102ae095809381e2024c055884e819706745fb4093816a15e40b183bf000a2fac6688d9d180e04e405f80cb0176035c04981550306065407a815b093a25aa07ac3db0b2615e40ba8973032e36bc24287790a2a2f840f880e501e9065e1c382f7120506564a9817512a1024e05a8cd1180e058c05f813917d6024c0c188d902ea235a0c1ccd1180e02ec0438beb04060e020bac579093a0fdc29081750f7a16b42aa855303a105d63ba87a91c9505be2c8854c82c702d45f585790126239c1df85651931047e2bc836e81f3129408f40b5812602d407c811302c62314049800502dd058e07c8093016a058c089825311c505be089857b0e6e378c0be88cf05da0e1c46041638226230a07cc0f9104e058c05a816987b63c420b1c09301f2206205ac0f90126058c06f80b5000a02ac761888e82c7204c07cc0f9117a13bc4a5415b877e28d207cc2ef01f104d609a828b126105460c7801281f3054449680f902a222e45c9894681f303e40a8815b125a00144ab83db008a0bac486415b9172054607c8e970b2600140a8888f028a38420a8c5931ae61e043d08e10829f14d41fd4145877a0f6c609413d83fe39541db412b800a245a088c37f022103e607c80930256230a094c2ef129503e6049887c81e3024c47340a582ea07dc26f409381f2)))) (q (q (ReplayFast.packedGroup 6 0xb42041c0f906120f240028b8d008e0df408f8ca902123b8c08b82d101d2020c0138057135a0bc417380d3024230fc082837681070bd47718b8d00ae0f2416889ad061204242dd859905e20464094823b1a3e11bc0418095173d04a636a861f0c4a151c752812308cd047e07c83090792001416083410dc232a2059caa1068e17e405941199d323422082ca211a7d03e600282f112220bc417a8057008e0b9c5c880f919da04141cf854708a6045e15f82c10371041629b864f073e098c15f82c1022d03e61788047020a044c02b839f05ce2e441318105008e0bc402b82e717220e7c09281130232117407c411984c637bc08bcc25004d044e2308d9e820b0bc402b839f05ce2e444f782f1008e0b9c5c88057073e041408189e900e301c4612411189f63caa081c45b1b3d03c66f983d5000a2e346d080f1017e0cd445e40ad9b3e070405640f1800a36841788f0f00ae21dc0818b8d073e37cc1ea8e5f01f6011c0938d5501e1040e1c6838511f503c645e833515f6023e23b8afe810b1664071405b8b0a2e0a02bc00519fa0bc4488808f01e218bc17380050a820bd4178864f00ae016c042408f811e0b9c002854101e200941f4858505ea0bc43278b8d00b62414001810302220cdc19589cf133a3374662812682230f4417882e701ba0b141608127198a273a081cec9193a3c1416082a6811f0bc40028b8d0a820f44047890505ea193c02b805b00060e4c1848c9d0206041615f82c1004d023e07882f1011e18bc488408f800a15041e8810507260c2402b810305ea023a084c3d11d5e0372082c005171a000a078c005171a015c02d82f505e20b9c0ba80f082072a4c773840081e322e42a08539000625cc1e0850f0c9e238c486898101e20df41c983eb17c62592078cec9193a2884549848a811f0bc4327805b13ba2cbc21f8b12810b27745978433087e2c845898a211526273a041c3d10cd6059a02dc087011e026c0928123000a16141e8805b0a7e0cbc07a8567096605240b084bc80b72dac00180f10136023c042805b03ba020a02dc085000a161402d83d10246049404d808f010e0bc417380d701ea159c2b584b302ee38f44688f29031e0cfc1f482bc810b0014091812503c2021407a84b280b7016c636408387a204940418345080a03e66f7802681eb158c56340f1800a170c29f81d703ba048c092858507a2170437686eb0ace15a433982b9017a05dc09b8f2906261b32042c08f010e38f404281e101db15842b380e78b7a0012071c54101ad036e66b887681ab255c0a188ae804b0094002405b810e023c0eb81dd024a048c31d40259e2a05d45cd8b710b3607d43438df301f6397c06a824304720cbc15183b10756074c0ec85c100b6009437788f119123922012cd870ba2108c01240d78b0a16f206ac2a31895033e2cd8c9280c301842e140c996e2252a02dceb500b60d0a063c5190712050c54f40659df201944f740c3894e2f5a05bc993131606dc4cb40b38076101a056c64918aa3a92042c1d503b500061a786ab1c6a1b4400087ef0eb60212050c4bf1809027e1d0885d04ca29f2049cb27161a1f0c540408195062a1c2188a8080ff2cd43e18a8280e314f455040618b2e397c07d841f0b8101261e08d491d7100de4e98b0308962bfa00dc9d315a6006c1308ae90c2a012457d803700c2297201bcad313a62bfc30a801b0866319462c8793021e045c6118a2d006e02cc66a8b050bce29b2030c45f15fd0126130807114ba18545ab842d0bda012400d87110e8a1e1c5078081186208bc1fc80c70556050c516806114f901c621685ed0092006c03883f900fe1c443a28a0f01022a64618822f021e06d451682ab0286205c53e8033099d01fe21684e080e318545ae406180661b7a001c003130e013e027807116f22dc403088bd12b2252c4b3898900fe039c3788575027a25fa03fc94b13121dec3ae83b680e3013c45e88e719521bc40b4404f925e256400189870b0a2df40ba88e707b6013c391877b139a116202bc00316fe261a023c00319fa261a022c0031742261a021c1df19a1010677e88de802300142c3801117062612008ccf512b201040028ba100860014008834d11ce0ef42ca811112cd010e5f5800500862de44734043800a011460380430009011600883e30b0e0f3c1f982e502720a741ed81f3122228dc1c383ed060a1dec3b3832511bd010e18180110ea20f4c1f1858709da07cc12c8e0b186602dc25b8c528023001466b801112b101063788c3d00090046002801119a205340208c0717d60f4c2c3859b09da07cc19681651c1636b405b857307160da425b40418dea05ea008c04100062514008804197420102008c0410022000c470858d077a165419e8e190de21cf45f88b7b0eba197c0018ec512550106020804317d625244a084ff04d2340449e404380062512020c00511ce0ef42ca884f0b1a339419e40118006212a002c9870007000c1108041008a001400182e9002213e402b859100820354021881b11ca0cc470840438022010427c80d5008501164ac8045008e00440208967109e0f5c1bf846a808f010400880711cb626146c4804711cd01c6038800311ce393443b40718022011e02080438226213a008c8bd002221dc02380030082024c02188e6808f027c2bc80a1021e015c00180710f76) (q (ReplayFast.packedGroup 6 0x171403f8ca300361bc408580b901f6040403e8c85005e03bc05981a70b8a167c5e88495021602e4002849101ea141415c827f00420e6a077c2b905e63994426841b01dd00be1be887705e603ac4ae8a29005e3454245401b892a03ec08580b910ee367c15a8cd9052e0a5400d80d112ba128403b89d881df22a413b893a8127256c454896907ae012203fcc9f000901f62c3818b1c15006e00d8afc8003088400281f5077601f4157800119fa14c45148c2b06560372011c90708d622aa000c07d03ea0eec73e800517420abc2cf8ea1090237cc1698d990b0a02cc2768c4b19462f6c5e88505000201fc01184a1093e2132011c017060209840118329016234547114023802a0c5c130823500460cac37081848047008c0498ad515ae2b8c308840b189e29e43c385c88127024c11786111bb61d1203fc3bb01de2bfc587839f064e0ca4195826100fe2b62077ce2d10ee03bc07880a9052e0a4c6c240f1802a0c5c245864f04c23c5c11a80df15b20aac0e082290bb61d14301861d189e03c45028e8113e903c60398413163903be1948d1517562eb421689fa800321dc1c680d112ba01dc250802f067637a468a8ad9131a122c50b8a05142a0db4308800113e900be43b80d112ba128403b837d13b23a6c017834505fd034e130831e81a30e1441b407d83ea0eec03e80050b0a167c6c48481174206840698abb0ba617646e7407d81de00146cc80b30b3e03440b88b8f0752069c09980d301d60e6c18385d30a1214dc0aa8647022a01f2077c59f0bae1204069c1a7062903462988c4302662e22059c0b3019b14e400240b3800a167c06b40ad8afe0f043988d5c813f2ec45d7847914a502560368431143101b602b8065088e10bc50440658896112420a4057886a26a42268437177d00de2b087d0804318ac11d401d80ae21dc00e85cf00420bc402b83a1000a2e3407c80f1008e0bd4173849900ca14f4036803704b6394c007800702da220a01bc64f09320e8401b406d874201b2032c01d00420bc402b83a101f203c402382f505ce0194036c123095602b463e849480cb01940108005171a015c178809f02e2126400e85cf07420b9c4418e531d9101960108005171a015c178809f02e2126400e85cf0742011c17a82e70c9e11842fa88831ca627ba018c5850381007601082f100ae0e840028b8d01f203c402382f505ce007432784610c9236ec29e85370c3221dc1bb809f195e019200ec02105e2015c1d08005171a011c0878031012a21dc24c80b308ce00740368afb15fa274c25c80d081670bc402b8021000a21dc24c82e7008e03c45c6803107422884059853d006f3b2401b8904816712641d08171013e220c4f48503195e091204fc171013d02561788057008e03c40028b8d004200c41d08877012a126429e853702e2101c6578882812b0e8443b8a6f07fe100c24c88830a6232ba018c125012a00c422e8402815b115c6b2805d06ee029c2818cae812b21dc24c83a1011f2bec0478a2c80db21dc24c83a1160500760b8848b00f629fc54389c5150200743048c5904e6045c53c4021804201b404a82b7004d025617a80f9000a02540748021016601b402b8877008e16ec378830907920c5c5c682f105560b2405f81250242033419c80d306b20d541dd801707aa0d7405689cf020603bc33083351111040e556810913bd03be0778ad908ea2b52077c5e704561d143a48bed0fb219940778aed00a22aa2077c4750d1e2c4a069c0ef077202da066c3c901b902ce1e4833701b901b6002804700e2001402380e90b7603e418483c900da034c059834709b22152059c4db14e101b601083c905ea0b9c16482a10166118c07c809501660d8c178804701d2040c010834b05560dc40368b4b15c22d1457989e10bbe007a036c0470166008409380f70226033403641138a02113c6e540cd800a049c07b80f9012a02cc1b182f1008e03a408189cf01e20d9401083c905920a8402b88770b32043c248856d019a132c19c80dc819b0c5c15580150db600ec26c8ccb020a0134301842518b2033459140b380420f2416482a107660bc402380e90206015c0028877012a16ec07c831701e20aac77186ef0476013419c8c5710aa109429b8417000e005465782df1a5a01b40598105019a2ab4084c1b71511041655581b7150d033632a85df010619943eb87db189e1c1c67d823115ad02ce55781b71515020e3478689166501b64dd89df08f22762010c2c101f20c241e48005008e015c010853d0a6201b45378d23068d01b6023802100ae21dc16082b9058a025407486f1010603e418483c90a2a268c1dd86e106ba0d1c0ab813902d60334093806d039a1cb43be83a280430ae416280e901f20c241e486e1016600844d183ba80430b0407486e1079203e418480b30046025418b82ab06b60d7c00b802115ea2b4457586ab18c627aa011c02315c617a456a40238bda17ac58c402181d203e404a835f002e0d740028b8d00ae0b041e483090dc20d1c4d680b3058a011c18b834b05e20aac08281230226349c22b84250a6e008c08481190e8a08c44f58021145d04665f68c4f00a231941338b2082132aa455284771445041608288d515b104163098bef1376275423b89d881d332a40024095810603e4002811f160a2bfc18483c902123b8c08b84751d76) (ReplayFast.packedGroup 6 0x1e201fc02510ee00cc036806b01d2001400080990a7e018402a828d0de2000c00e8001079a01bc09c81e3007e3a0c09380f7036501be000801d0aae022c3bd88bd0e463af2035ccd110ee0014036803301320004012853f00c2015414181d3029a0a0407f806a80db009443b80330132001400081eb00fe04b40d9805f17f100ce0028877004a00cc5d080050b0a312c002809b0c9e021c00e853f1c1a244406f8cc10846098c2e78b668067011443b8025000a00cc2a0853f00da193c000806100a901b6022809110ee00940368ddd008a024443b8005004a00cc2a0801d00de166407e8c3d00f101be43b80250066011404880050a82330400e85b901fa01bc03cc127029223b2037c033000a16ec43b8541008a193c00e80db00de27a4488406d800200740f180fd024e334401f401380c603cc2448c7f00260534052406188021bfc05a402995b20b3c0148a0080b7016c5d981011405016e0878152806700940028877000207ac03f812d0366019c02d85c30d4a00ca02dc87703d60094000807f025a06cc033805b10ee01fc0ae80610c9e00ca030c20308c9016e0f5800100fe04b40d9805f003a00fc093402590ee016c0024001800a166c05380011311006e08389d88003009400288771e1e03ec050859b1b42000409b801b0546259c1c28663058e09ac45e80bf0415006e0028e5f004a000403686870442006c63e8c4d0b36035c07d809103ea033c04e815709fa101c2c3865b00f21a12000c687000a06ec000401b800a166c34380d71e1e03ec72f80250442024424a850300ce32c46c08cd1026a055c0708547024e3b8c14980eb1cc900060028e5f034201846518df3075603ec11080910b36035c28185bb0002124c00d80b908e2020402a41578d0e001478780fb1cbe0884048809d02ae049c01280e1803a01b471080e0826b1a1c00280fb1cbe0884048859b03ea00744788135191216142b984951a9611c41248503004a0274036803c82c7045c4ec4065836a30ac0b1807700ae1044132801d02ce019417b8e730041059e02b8265036a01dc208807d05ee00820b1c3ff0b9e10040038e0d036a0584089807d0822008417b82ef04ca0e8412d83fc80cb019444941619c1a27620a2cbcd17820924567412b828a286a064c0c90255037e06f81611626034c5904161821603e4586415b87260c240f1840901320eac10040df963a2c3c06f8b2e82af14dc0d4415597762f1c0778a16822f2cbc08b8b0e82a728340698a1481c733041bb4025800a166c0718024829318842478423028f0ccc0934145942211e44e041438722391a09ec2ef027a262209fcf11117104f609b82c7117904de00e892e8267078c0f68055007e13f41b98a5b024d030e1e080c2822b00140f08cfc8193032408581151659032658880c9161d04ae59d8b1301262cba094c59902a5047e017883c823318bc4bb4117888a25da08ac44112ed044e2508976821f10fc4bb410b887a25da039c07312ed042628f8976820f10e44bb4101886625da07cc43112ed03c6217897681df10b44bb40df885625da06ac42912ed034e213897681a3112c4bb40c9888e25da05cc6990a4d022622d808880c3018400240a799220012050c0c900090256011898c811b008c046402d8b0e354401687e2812710ec4bb409185f60074180408990ee14fc3a7407780ee25da040c0910112004a03fc1ed036221da007c00b001e029a03ec49f12ed01ee4be8141117101e620b8ea50c2e0152036c00700162e5c0d54065827e050448a405780f225da019c469006625da02ac46700a7122c4bb404987ee25da020c173166100ee3b4826a8023043c008403380ae01b40328095140d00be2e98dd0804716140024001892a00bc00a800700020f941f383d507560ec4059800510ee167c27680fb042e0abc01180330a6217142488c9f07e615b42898627097e0ffc01d895d00820154130804914fa29cc5408a7f14f60e6c0298317046a1d1453c85ed045d012643b895d097e0ffc03d823500920d1c58b86e117422c54345809280ab02a41cf88828093098411a83470dc21ab4301861900922c945908ad70d1a139a024c40b0f260b7423a8ade80832a0c58e8b33161e2bfc03d860d08160e7c11a879304c20b7456c403b8b8a0fcc07d887700762e8405084a100a900ee2e28c9f01a21bc44098e91108900ce00082171c71008e00082171c72001400083ab005e00cc4f9803b005a0abc10b80fb07ca0f9c1ea80b310ee167c29885c50922327c2b686f10a2612fc5d08c0509162574011402f80020ec40248041005d0126002859f093611c40e4404180020f941d580050b3e03ec0808217190a12d428585130a62012412785870082382a024c59f0002085c64284b50a260f94002850b097e041c1f382af14de14c405980fb01460f5443b8585174230142458c9f12ba1bc4011c023101e012441d402f820206246424001800200bc002404d81be1dc4519402f9be608841d783ad03ea28dc5d082fe8043255c09f80d480370ffc615896e80030ea40d380010166001443b859f092a17142488bd101f6040408580f5017201f4157807f1946006c01080a9044600bc077848b14de2a4c02680d304ca0202077c2b501a6240a017c0b3073d0086059800500020ea40d381a1034a167c5e88495055e))) (q (q (ReplayFast.packedGroup 6 0x17e29f800480b714f400240598b32001202bc5830009014e2a08004809f1bd4002404b8b760012024c049163a0354587404981e2024c5864047803a23c2004cc4b0009000e32780030c8d001e00480070056085201dc07d0226213201cc69f019100de3278003180900c602c8030806b353400187908063160c05181af0a6212a2001c0030bde17c41a88004800717bc0018b31052a000c2fa85ef0be2190401a8ad90dee00c404a8039006e2bfa01cc663122d00d601a829500062bfa01ac6410bde17c401a85f10bea000c56c8037863a2cd201ac09512ad00ce0078b0e80430084509402f97562eb414b802e804f009c4fa402f81de27ea013cba501de2e9a010c02f176d005624384bb00d1003e4ec80ef1639000e32086430006044c000884c801b27540808b0c8007190c03e4001801a261400285851896000c000838d0065000600285310a6e00ec01080270de20004149800f008d00060028537003a00040108db9002a004e0b1801313aa042c4ee4027806a0012010c001000a1a8c01a40018076008400181b507ea00041d0401381a2004a010c039002a00ec002803700960a5402a85030a020bdc2c285310a6e000c0da8021073602541428ec70d92009c05b812109761c92010c1b5072205c401080488097000c0da80050742303c37886f5008f04f40484039802a04940134015800a14dc29883ff185600ec0238a9314de0c5c18c85cf0bba100400a8ab71c1a1d3c01b8003003a012c01c8ad902c2015c03981b7045e1d1461187cf00a608f452b804f179d014e28a8145009e289c2818a54809f0ab444980c102761be201cc0050a6e000c01c80d101f2013c28189bb08f2040a027c9bf08f2282a01cc0050a6e000c01c812a8097001429b804995062a1c06889c4808f001429b853106320ffc2fe8a6f152638343a78037000606d41d082f712ae01940238a8701a2278a023c06514de2a0a01dc0050a6214dc001803b0e9e38345378c2b156e027c02489fb037a041c023404981a226f423c89fe8077001429b804913a600ec57f4049824a023a01bc687006e0244000c2610001011e2818bac8077043c57d4039965e04140808503164100de0028537006e0002007c003036a0014092800f005900de34382eb0c9e046403e8b2e806b008c5ed4001800209b44c44001807a00d4019801d125e00040be8e0f0cc6252c01d88bc806700cc01ac2eb122100ce001838912b20114006898501d200140dd80051946166406b837d14521bc4000817d003a001401a80331ad200dc09f892c806f01f4587804912fd00d64a38035127d00ce09280bf0a2a0df451486f100060074019892d12fa135c3fb8f1100921dec32f88b913aa1ea440381c3029500ce05f801d0066249401ac07d00922c3a019c6f1064100be077810f1785004e589810f022d003600088e700060f6c421873d17c21c8c3bc81a3001a0f0475c8e450de213aa006c01d125e000c4218be10ef21cf43ae83bf1ae60c6c1c688bd0de20efc5f88c070cbe02fc4888c1505d6252a001c04710ee0034009802f000a00d4001402f90ee00340198013006e001429f8541007203a42dc85bb1b3e01541ff8ab7185617f409380050a721bbc053802f01220b5c24b404380b62f1450a80ef177100e601c80050a721504660801d19a2077c1bb86251a3e00bc36b8ba1009500e600285410a7214fc6608037003a010c21186251b0e125c5d088f101b900de00285390a7e150408a808703ae383401b803901be32ec07140399b6a047c1bb4037824a00dc187854b02ed00de00285410a72048c0eb811500721d546404013806600340028877003a0c241c980130136021c01b853f0a72075c0ee8e0d02b60bbc01c803f8c9e037a01bc087024a048c002801d006e03d401f817718fe053a01fc393061202f404b83b3075e3b7c0e78e94802721dc006800501b600fc1c9800503d6066403f8c7f01ea04a41c981eb00fe057c0ce8013009d00fe43b800d0726001401985410a7e14e45d08a290612193c048805300730f8c660810d190100ce006800510ee007417b8099072a00e401980db0612011c2a0853f145200fc02a8283051a36e41e68095067e36ac0e98376807f00142a0809900720e54660803f17ca013e6608005003a010c211859900f21894079815106ed010e0318146807f00740028cb50b3201aa01cc539019500d60e9824d1aa100ce43b800d072a0264002801d0072150429f8539009e0c640198055006a330414c4033800a21dc00680390a7e150429c839505ee00741418db9006500e60028c49000500ce01c86191b0e00ca01cc647149e00bc019c0dd075a35ea006c877001a011c01980050a720df4000801d032200e406c88b4807300741be8001032200e4473403d8de203a201cc557117a0fac3bc8be11c2a383c48e403390ee00340218046804b1b845654013810a0012006c00510ee000400e80330132009400985410b6a07ac09684730366003402f8c490079004e012887700660264002803f00c200e406d8c3d003a0bdc04c8cc1000a0184000803900ce33442c3853f0b72004c09380bb084200d413e829880cf11cc0ac81e280c300040f5807f00ce02aa01cc001000a026429f8061198200742c280e90b7201ac65a84230532175c0998039002601e2035c00701ee) (ReplayFast.packedGroup 5 0x36000805f001e0074006400f80a603340228b63006e00ec017400d80a6037c0298001008a00ec07481e100a603340078b0f15522cc459785e30019004e01b80de801b26940258b63198232ec0108b2f15da071c00b80830051000e00680030025006e0da801b003e004a019c05b001100c61c4889c804b0f6c473401b804a006a006c00d006500be066898503ae11ea014c6070c66316c0284025804a04040688b2080372c7400d8b2e804f04bc68b402593ba03e44eb400d801a043c06989d68043017425d8d90803f21dc02f80cd0389007622e8e0c8007186c00140158c2e000a007c015009e007c024800f1b1a0094023801c803f003c6c6804f002a009401d899b003e32c40b1401f801e0054012899b009e00ec6c680550bde30146dc864f02aa0aac37080430d56098402a828d052a00bc56c8c73003d003e000800e803b092406f400f8016013c00a80250cbe00ec00e800f049232c428185071d96180c5978547002e0d2c02084b90bc21aac35e87e50fd61b3a007c025002a013c01d801d001e097c01380a8801f2c7400e89d9001e041c5878b2f00de30ac26c8db90006187456c8061166a0aac3018aed0bd606bc1a58bee803b017c0eb8c2b02c62c3c658800e802b013c01280150042097c000803b003a2aa2010c0150042012406f4021802a00846dc80de8043005401f82c1055609840108015004f0a5c06f402180762b6400a80550bde301401a80030c3a055401086031392009c37080430d56007c2f587450e0e17345f6824b0cee262200fc029045a2b6200ecb1d001e2764587810714de2cbc54181b700e1005601280630096197c00a80470842107401d801d03ea330c2408a5b09120f9400f8c2b022204c40208b0f150613044bf401f930a017c43b8aa90302259a00ec015008e10744c2803b004a186c314801d00be21dc554817f11cd007601d80250cbe30ac2a38b2f00822aa40b18aed03c207743c68afe802b0094031804b003a1b94000801f006207cc1f981651c1600546ca40318076013200fc03b000600c200ec003004a007401d801f0063033402f83790061007e43b801d00760aac00180250cbe1b8410d8039003e0de456c806f02c5007e0208b2f1552178401c898519820de40c08aed003e276201cc501050a0c441ce40319856058a012c0250072015c001861b0061015e01280c8807300e4012cc2b00ae03b401240498d3e011c001403180922c4458f80d316590016018800480e30224002402d805a0012037c071000901b6197800480330064002406b815e0012034cecd0009019e4f9800480cb328c00240638b720012030c5310009)) (q (ReplayFast.packedGroup 4 0x84012818680030164001806d008a008402c8001000600cc43b8077000e00ec1108009112e00343bf87210236039410e8be907ca00144ec400d9c260e8c6ae8bd3111600c42ab88a304661b2c00d40098002011401080770076031408e8e670e3d000e0108221000e002c0078003016621dc00480770019003e000802100160884003801910ee002425380c5146602c4541814108a90036061802080070164001400b800e22f2004c04512fa003445c80ad128d001e0058033001e000401080450022002c00380a300ba287c004801701be005424a400f8042004443b800b00ca2614084807713b6005c007400b80b2039c0108001003a01a413480110016019c52083cb004e003a005c021000201141348011001e002c50f899b003e004c1da401d92fe016400e80038006039a00ec021008a00040148985002221dc0158cd1180e3674473836100d6129c1f3896703020e147608aa9003a2bfa015c045131100a602c89850052031c4218be10ef2384c6b98cd1040624bc4888959011a237a014c021002221da010c001109d002e003800a803f000402e8e9a803b0fd403a401b879a050c16940038006151a005c00b005600b200bc4db19a1003603d88748007014c02f8017008a1d3c0068002802f014c00d800d83ae0032007c0450005) (ReplayFast.packedGroup 0 0xf4011800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24020 : (runProg 6 (evenMask 217) (s24020,get4 s24020 0) p24020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h38 h60 h63 h80 h88 h96 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u32 := (R (R (R (R (R Z5751 u60 60) u63 63) u96 96) u124 124) u127 127)
  have good : Claims4 f s24020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4741,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z714,(R Z6840 u104 104),Z714,Z714⟩,(R (R Z1760 u97 97) u102 102),(R u113 Z2558 113)⟩,⟨⟨Z165,Z5073,Z165,Z165⟩,⟨(R u88 Z1021 88),(R (R Z7193 u16 16) u80 80),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u38 Z1947 38),(R u103 Z2829 103)⟩,⟨⟨(R u103 Z341 103),Z5378,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R u88 Z1252 88) u96 96),(R (R Z7437 u16 16) u80 80),(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,Z2223,Z3321⟩,⟨⟨Z522,(R (R Z5857 u60 60) u124 124),Z522,Z522⟩,⟨Z1416,Z7528,Z1416,Z1416⟩,(R u45 (R u38 Z2338 38) 45),Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4796 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),Z6903,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u103 Z1810 103),(R u113 Z2613 113)⟩,⟨⟨Z188,Z5131,Z188,Z188⟩,⟨(R u93 Z1077 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u38 Z2043 38),(R u88 Z2879 88)⟩,⟨⟨(R u88 Z382 88),(R (R Z5470 u60 60) u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1325,(R (R Z7455 u16 16) u80 80),Z1325,Z1325⟩,Z2253,Z3395⟩,⟨⟨Z551,(R (R Z6298 u16 16) u80 80),Z551,Z551⟩,⟨(R (R Z1465 u96 96) u124 124),Z7559,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u109 (R u103 Z2423 103) 109),Z3675⟩⟩,⟨⟨⟨Z88,Z4864,Z88,Z88⟩,⟨(R Z931 u81 81),Z6948,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1832,Z2667⟩,⟨⟨(R u38 Z256 38),(R (R Z5207 u63 63) u127 127),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u88 Z1134 88),Z7315,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2156,(R Z2970 u60 60)⟩,⟨⟨Z472,(R (R Z5571 u63 63) u127 127),Z472,Z472⟩,⟨Z1355,(R (R Z7472 u16 16) u80 80),Z1355,Z1355⟩,Z2286,Z3464⟩,⟨⟨Z575,Z6725,Z575,Z575⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z7771 u104 104),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,(R (R Z2485 u80 80) u104 104),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4981,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R (R Z7075 u16 16) u80 80),Z989,Z989⟩,Z1864,(R u38 Z2737 38)⟩,⟨⟨(R Z298 u102 102),(R (R Z5304 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1193,(R (R Z7407 u16 16) u80 80),Z1193,Z1193⟩,Z2181,(R u126 Z3195 126)⟩,⟨⟨Z500,(R (R Z5692 u63 63) u127 127),Z500,Z500⟩,⟨Z1394,Z7496,Z1394,Z1394⟩,(R u109 Z2314 109),Z3533⟩,⟨⟨Z611,(R (R Z6789 u16 16) u80 80),Z611,Z611⟩,(R u29 Z1567 29),(R u49 Z2524 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4750 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z720 u80 80),Z6850,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1765,(R u49 Z2578 49)⟩,⟨⟨Z173,Z5084,Z173,Z173⟩,⟨(R u88 Z1026 88),(R (R Z7197 u16 16) u80 80),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u103 Z2016 103),Z2841⟩,⟨⟨(R u103 Z345 103),Z5403,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2236,Z3333⟩,⟨⟨Z536,(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127),Z536,Z536⟩,⟨(R u32 Z1425 32),Z7534,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u126 (R u109 Z2361 109) 126),Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4812 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z904 u17 17),(R (R Z6932 u16 16) u80 80),(R Z904 u17 17),(R Z904 u17 17)⟩,Z1820,(R u113 Z2617 113)⟩,⟨⟨Z192,Z5153,Z192,Z192⟩,⟨(R Z1091 u81 81),(R (R (R Z7299 u16 16) u80 80) u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2050,Z2893⟩,⟨⟨Z406,(R (R Z5496 u60 60) u124 124),Z406,Z406⟩,⟨Z1336,(R (R Z7459 u16 16) u80 80),Z1336,Z1336⟩,(R Z2263 u60 60),Z3422⟩,⟨⟨Z559,(R (R Z6326 u16 16) u80 80),Z559,Z559⟩,⟨(R u29 Z1483 29),Z7612,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2443,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4891 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z957 u17 17),Z6953,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1836,(R Z2676 u124 124)⟩,⟨⟨(R u38 Z267 38),(R (R Z5232 u60 60) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1146,Z7319,Z1146,Z1146⟩,Z2160,(R u126 Z2990 126)⟩,⟨⟨Z481,(R (R Z5583 u63 63) u127 127),Z481,Z481⟩,⟨Z1359,(R (R Z7478 u16 16) u80 80),Z1359,Z1359⟩,(R Z2293 u124 124),Z3491⟩,⟨⟨Z585,Z6766,Z585,Z585⟩,⟨(R u93 Z1531 93),Z7776,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2491 49),Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5014,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,Z7084,Z997,Z997⟩,(R Z1869 u104 104),Z2764⟩,⟨⟨Z314,Z5320,Z314,Z314⟩,⟨(R u88 Z1231 88),(R (R Z7412 u16 16) u80 80),(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2185,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z504,Z5770,Z504,Z504⟩,⟨Z1402,Z7513,Z1402,Z1402⟩,(R u109 Z2319 109),Z3566⟩,⟨⟨Z615,Z6793,Z615,Z615⟩,(R (R Z1604 u96 96) u127 127),(R u49 Z2530 49),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),(R Z6857 u104 104),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1789 u33 33),(R u49 Z2589 49)⟩,⟨⟨Z179,Z5090,Z179,Z179⟩,⟨Z1030,Z7202,Z1030,Z1030⟩,(R (R u103 Z2024 103) u104 104),Z2857⟩,⟨⟨Z354,(R (R (R (R Z5416 u60 60) u63 63) u124 124) u127 127),Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2240,Z3351⟩,⟨⟨Z542,Z6075,Z542,Z542⟩,⟨Z1441,Z7538,Z1441,Z1441⟩,(R u45 Z2383 45),Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z908 u17 17),(R (R Z6937 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1824,(R Z2649 u60 60)⟩,⟨⟨(R u1 Z207 1),(R (R Z5175 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1117 u24 24),(R (R Z7305 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2116 109),(R u113 Z2928 113)⟩,⟨⟨(R u65 Z441 65),Z5517,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,(R (R (R Z7463 u16 16) u80 80) u104 104),Z1344,Z1344⟩,Z2269,Z3452⟩,⟨⟨Z563,(R (R Z6342 u16 16) u80 80),Z563,Z563⟩,⟨(R u93 Z1489 93),Z7718,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2458 u16 16),Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4911,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z967,Z6957,Z967,Z967⟩,Z1847,(R Z2680 u124 124)⟩,⟨⟨Z284,(R (R Z5255 u60 60) u124 124),Z284,Z284⟩,⟨(R u88 Z1175 88),(R (R Z7398 u16 16) u80 80),(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2170,(R Z3023 u60 60)⟩,⟨⟨Z489,(R (R Z5614 u60 60) u124 124),Z489,Z489⟩,⟨Z1380,(R (R Z7485 u16 16) u80 80),Z1380,Z1380⟩,(R u45 Z2299 45),Z3498⟩,⟨⟨Z594,(R (R Z6780 u16 16) u80 80),Z594,Z594⟩,(R u126 (R u93 Z1535 93) 126),(R u113 Z2507 113),Z3797⟩⟩,⟨⟨⟨Z148,(R (R Z5044 u60 60) u124 124),Z148,Z148⟩,⟨Z1004,Z7092,Z1004,Z1004⟩,(R u109 (R u103 Z1912 103) 109),(R u126 Z2775 126)⟩,⟨⟨Z328,Z5345,Z328,Z328⟩,⟨(R u88 Z1239 88),(R (R Z7417 u16 16) u80 80),(R u88 Z1239 88),(R u88 Z1239 88)⟩,Z2197,Z3264⟩,⟨⟨Z508,(R (R Z5776 u60 60) u124 124),Z508,Z508⟩,⟨Z1407,Z7518,Z1407,Z1407⟩,(R u109 Z2326 109),Z3589⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6807,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u32 (R (R Z1630 u16 16) u24 24) 32),(R u113 Z2550 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4781 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z768,Z6863,Z768,Z768⟩,(R u103 Z1798 103),(R u113 Z2603 113)⟩,⟨⟨Z184,(R (R Z5114 u63 63) u127 127),Z184,Z184⟩,⟨Z1039,Z7209,Z1039,Z1039⟩,(R (R u103 Z2028 103) u104 104),Z2871⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5442 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1316,(R (R Z7450 u16 16) u80 80),Z1316,Z1316⟩,Z2246,Z3359⟩,⟨⟨Z546,Z6238,Z546,Z546⟩,⟨(R (R Z1461 u96 96) u124 124),Z7550,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u109 (R u103 Z2410 103) 109),Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4848 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,(R (R Z6941 u16 16) u80 80),Z926,Z926⟩,Z1828,(R Z2653 u60 60)⟩,⟨⟨(R u65 Z232 65),(R (R Z5187 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1125 88),Z7310,(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z2136,(R Z2942 u125 125)⟩,⟨⟨Z459,Z5545,Z459,Z459⟩,⟨Z1349,(R (R (R Z7467 u16 16) u80 80) u104 104),Z1349,Z1349⟩,Z2275,Z3458⟩,⟨⟨Z568,Z6378,Z568,Z568⟩,⟨(R u93 Z1494 93),(R Z7745 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2467,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4940,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z984 u81 81),(R (R Z7053 u16 16) u80 80),(R Z984 u81 81),(R Z984 u81 81)⟩,Z1854,(R u113 Z2714 113)⟩,⟨⟨Z294,(R (R Z5295 u60 60) u124 124),Z294,Z294⟩,⟨(R u88 Z1181 88),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2176,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z496,(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127),Z496,Z496⟩,⟨Z1390,Z7491,Z1390,Z1390⟩,(R u45 Z2305 45),Z3505⟩,⟨⟨Z601,(R (R (R Z6785 u16 16) u80 80) u104 104),Z601,Z601⟩,(R u32 (R u29 Z1555 29) 32),(R u113 Z2515 113),Z3813⟩⟩,⟨⟨⟨Z161,Z5058,Z161,Z161⟩,⟨Z1017,(R (R Z7188 u16 16) u80 80),Z1017,Z1017⟩,(R u38 Z1940 38),(R Z2810 u39 39)⟩,⟨⟨Z334,Z5357,Z334,Z334⟩,⟨(R (R u88 Z1248 88) u96 96),(R (R Z7422 u16 16) u80 80),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,Z2211,Z3317⟩,⟨⟨Z512,(R (R Z5840 u60 60) u124 124),Z512,Z512⟩,⟨Z1411,Z7524,Z1411,Z1411⟩,(R u45 (R u38 Z2331 38) 45),Z3614⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6812,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1736 u33 33),(R u113 Z2554 113),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4744,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z715,Z6845,Z715,Z715⟩,(R (R Z1761 u97 97) u102 102),Z2575⟩,⟨⟨Z166,Z5075,Z166,Z166⟩,⟨(R u88 Z1022 88),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u38 Z1948 38),(R u103 Z2832 103)⟩,⟨⟨(R u103 Z342 103),(R (R Z5379 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z7438 u16 16) u80 80),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,Z2224,Z3325⟩,⟨⟨Z531,(R (R Z5859 u63 63) u127 127),Z531,Z531⟩,⟨(R u32 Z1418 32),Z7529,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u109 Z2356 109),Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4798 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z776,(R (R Z6917 u16 16) u80 80),Z776,Z776⟩,(R Z1815 u97 97),(R u113 Z2614 113)⟩,⟨⟨Z189,(R (R Z5135 u60 60) u124 124),Z189,Z189⟩,⟨(R u93 Z1082 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u38 Z2044 38),(R u88 Z2881 88)⟩,⟨⟨(R u88 Z385 88),(R (R Z5472 u63 63) u127 127),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1327,(R (R Z7456 u16 16) u80 80),Z1327,Z1327⟩,Z2255,Z3397⟩,⟨⟨Z555,(R (R Z6310 u16 16) u80 80),Z555,Z555⟩,⟨(R u29 Z1468 29),Z7582,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2435,Z3677⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4865 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z932 u81 81),Z6949,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1833,Z2670⟩,⟨⟨Z261,(R (R Z5219 u60 60) u124 124),Z261,Z261⟩,⟨(R u88 Z1135 88),Z7316,(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2157,(R u126 Z2978 126)⟩,⟨⟨Z475,(R (R Z5576 u63 63) u127 127),Z475,Z475⟩,⟨Z1356,(R (R Z7473 u16 16) u80 80),Z1356,Z1356⟩,(R Z2289 u124 124),Z3467⟩,⟨⟨Z579,(R (R Z6733 u16 16) u80 80),Z579,Z579⟩,⟨(R u29 Z1505 29),(R Z7772 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2486 u80 80) u104 104),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4988 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z991,(R (R Z7080 u16 16) u80 80),Z991,Z991⟩,(R Z1865 u104 104),(R u38 Z2750 38)⟩,⟨⟨(R Z299 u102 102),(R (R Z5307 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1200,(R (R Z7408 u16 16) u80 80),Z1200,Z1200⟩,Z2182,(R u126 Z3196 126)⟩,⟨⟨Z501,(R (R Z5695 u60 60) u124 124),Z501,Z501⟩,⟨Z1395,Z7498,Z1395,Z1395⟩,(R u109 Z2315 109),Z3534⟩,⟨⟨(R Z612 u80 80),(R (R Z6790 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u93 Z1590 93),(R u49 Z2525 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4751,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z721 u80 80),Z6851,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1786 u33 33) u39 39),(R u49 Z2579 49)⟩,⟨⟨Z176,(R (R Z5085 u60 60) u124 124),Z176,Z176⟩,⟨(R u88 Z1027 88),(R (R Z7198 u16 16) u80 80),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u103 Z2020 103),Z2843⟩,⟨⟨(R u103 Z346 103),(R (R Z5407 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),(R (R Z7443 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2237,Z3335⟩,⟨⟨Z537,(R (R Z5970 u16 16) u80 80),Z537,Z537⟩,⟨Z1427,Z7535,Z1427,Z1427⟩,(R u109 Z2362 109),Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z905 u17 17),(R (R Z6933 u16 16) u80 80),(R Z905 u17 17),(R Z905 u17 17)⟩,Z1821,Z2626⟩,⟨⟨Z193,(R (R Z5154 u60 60) u124 124),Z193,Z193⟩,⟨Z1095,(R (R Z7301 u16 16) u80 80),Z1095,Z1095⟩,(R Z2055 u39 39),(R u49 Z2895 49)⟩,⟨⟨(R u1 Z408 1),(R (R Z5500 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,(R (R Z7460 u16 16) u80 80),Z1337,Z1337⟩,(R Z2266 u60 60),Z3427⟩,⟨⟨Z560,(R (R Z6330 u16 16) u80 80),Z560,Z560⟩,⟨(R u93 Z1484 93),(R Z7689 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2452,Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4895 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z959 u17 17),Z6954,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1837,Z2677⟩,⟨⟨Z275,(R (R Z5234 u63 63) u127 127),Z275,Z275⟩,⟨Z1148,Z7323,Z1148,Z1148⟩,Z2162,(R u126 Z2991 126)⟩,⟨⟨Z483,(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127),Z483,Z483⟩,⟨Z1360,(R (R Z7479 u16 16) u80 80),Z1360,Z1360⟩,(R Z2294 u124 124),Z3493⟩,⟨⟨(R Z588 u16 16),Z6770,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1532 93),(R Z7797 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2496 49),Z3774⟩⟩,⟨⟨⟨Z139,(R (R Z5018 u60 60) u124 124),Z139,Z139⟩,⟨Z998,Z7085,Z998,Z998⟩,(R Z1870 u104 104),(R u126 Z2769 126)⟩,⟨⟨(R Z322 u39 39),(R (R Z5324 u60 60) u124 124),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1233 88),(R (R Z7413 u16 16) u80 80),(R u88 Z1233 88),(R u88 Z1233 88)⟩,Z2187,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z505,(R (R Z5771 u60 60) u124 124),Z505,Z505⟩,⟨Z1403,Z7515,Z1403,Z1403⟩,(R u109 Z2321 109),Z3574⟩,⟨⟨(R Z616 u80 80),Z6795,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u32 (R (R Z1627 u16 16) u24 24) 32),(R u49 Z2531 49),Z3850⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4765 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z747 u16 16),(R Z6859 u104 104),(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1791 u33 33) u39 39),(R u49 Z2590 49)⟩,⟨⟨Z181,(R (R Z5099 u60 60) u124 124),Z181,Z181⟩,⟨(R u88 Z1032 88),Z7204,(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R (R u103 Z2025 103) u104 104),Z2867⟩,⟨⟨Z357,(R (R Z5430 u63 63) u127 127),Z357,Z357⟩,⟨(R u93 Z1299 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2241,Z3352⟩,⟨⟨Z543,(R (R Z6174 u16 16) u80 80),Z543,Z543⟩,⟨Z1442,Z7546,Z1442,Z1442⟩,(R u45 Z2386 45),Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4835 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,(R (R (R Z6938 u16 16) u80 80) u104 104),Z920,Z920⟩,Z1825,(R Z2650 u60 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z5177 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),(R (R Z7306 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2121 109),(R u113 Z2933 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z5520 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,(R (R (R Z7464 u16 16) u80 80) u104 104),Z1345,Z1345⟩,Z2270,Z3454⟩,⟨⟨Z564,(R (R Z6343 u16 16) u80 80),Z564,Z564⟩,⟨(R u93 Z1490 93),Z7738,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2459 u16 16),Z3725⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4920 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z970,Z6986,Z970,Z970⟩,Z1848,Z2681⟩,⟨⟨Z285,(R (R Z5257 u63 63) u127 127),Z285,Z285⟩,⟨(R u88 Z1177 88),(R (R Z7400 u16 16) u80 80),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2171,Z3041⟩,⟨⟨Z491,(R (R Z5635 u60 60) u124 124),Z491,Z491⟩,⟨Z1383,(R (R Z7486 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2302 45),Z3500⟩,⟨⟨Z595,(R (R Z6782 u16 16) u80 80),Z595,Z595⟩,(R u126 (R u93 Z1536 93) 126),(R u113 Z2508 113),Z3799⟩⟩,⟨⟨⟨Z150,(R (R Z5046 u63 63) u127 127),Z150,Z150⟩,⟨Z1005,(R (R Z7173 u16 16) u80 80),Z1005,Z1005⟩,(R u38 Z1925 38),(R u126 Z2778 126)⟩,⟨⟨(R u103 Z330 103),(R (R Z5349 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1240 88),(R (R Z7419 u16 16) u80 80),(R u88 Z1240 88),(R u88 Z1240 88)⟩,Z2198,(R u32 Z3284 32)⟩,⟨⟨Z509,(R (R Z5783 u60 60) u124 124),Z509,Z509⟩,⟨Z1408,Z7519,Z1408,Z1408⟩,(R (R u109 Z2328 109) u125 125),Z3591⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6809,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R u113 Z2551 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4783 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),Z6869,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1800,(R u113 Z2604 113)⟩,⟨⟨Z185,Z5117,Z185,Z185⟩,⟨(R u29 Z1044 29),Z7212,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u103 Z2029 103),(R u88 Z2873 88)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5448,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1321,(R (R Z7451 u16 16) u80 80),Z1321,Z1321⟩,Z2247,Z3382⟩,⟨⟨Z547,(R (R Z6293 u16 16) u80 80),Z547,Z547⟩,⟨(R (R Z1462 u96 96) u124 124),Z7553,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u109 Z2412 109),Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,(R (R Z6944 u16 16) u80 80),Z927,Z927⟩,Z1829,(R Z2654 u60 60)⟩,⟨⟨(R u65 Z233 65),(R (R Z5189 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z7311,Z1131,Z1131⟩,Z2150,Z2946⟩,⟨⟨Z460,Z5547,Z460,Z460⟩,⟨Z1350,(R (R Z7468 u16 16) u80 80),Z1350,Z1350⟩,Z2277,Z3460⟩,⟨⟨Z569,(R (R Z6716 u16 16) u80 80),Z569,Z569⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7746 u104 104),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2473,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4942,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z985 u81 81),(R (R Z7068 u16 16) u80 80),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1858,(R u113 Z2719 113)⟩,⟨⟨(R Z295 u102 102),(R (R Z5297 u63 63) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1182 88),(R (R Z7404 u16 16) u80 80),(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2177,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z497,Z5668,Z497,Z497⟩,⟨Z1391,Z7492,Z1391,Z1391⟩,(R u45 Z2306 45),Z3506⟩,⟨⟨Z605,(R (R Z6786 u16 16) u80 80),Z605,Z605⟩,(R u32 (R u29 Z1556 29) 32),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3817⟩⟩,⟨⟨⟨Z162,Z5066,Z162,Z162⟩,⟨Z1018,(R (R Z7189 u16 16) u80 80),Z1018,Z1018⟩,(R u38 Z1943 38),(R u103 Z2816 103)⟩,⟨⟨(R u103 Z335 103),(R (R Z5360 u60 60) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R u88 Z1249 88) u96 96),(R (R Z7434 u16 16) u80 80),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,Z2217,Z3318⟩,⟨⟨Z515,(R (R Z5842 u63 63) u127 127),Z515,Z515⟩,⟨Z1412,Z7525,Z1412,Z1412⟩,(R u45 Z2333 45),Z3615⟩,⟨⟨(R Z694 u16 16),(R Z6831 u104 104),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1753,(R u113 Z2555 113),Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4745,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z718 u80 80),(R Z6848 u104 104),(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1762 u97 97),(R u49 Z2576 49)⟩,⟨⟨Z167,Z5078,Z167,Z167⟩,⟨Z1023,(R (R Z7195 u16 16) u80 80),Z1023,Z1023⟩,(R u38 Z1950 38),(R Z2835 u127 127)⟩,⟨⟨Z343,(R (R Z5381 u63 63) u127 127),Z343,Z343⟩,⟨Z1254,(R (R Z7439 u16 16) u80 80),Z1254,Z1254⟩,Z2225,Z3327⟩,⟨⟨Z533,(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),Z533,Z533⟩,⟨(R u32 Z1419 32),Z7532,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u126 (R u109 Z2358 109) 126),Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4803,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z6918,Z883,Z883⟩,Z1818,(R u113 Z2615 113)⟩,⟨⟨Z190,(R (R Z5137 u63 63) u127 127),Z190,Z190⟩,⟨(R u93 Z1083 93),(R (R Z7297 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u38 Z2045 38),(R u88 Z2884 88)⟩,⟨⟨(R u88 Z391 88),(R (R Z5491 u60 60) u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1330,(R (R Z7457 u16 16) u80 80),Z1330,Z1330⟩,Z2257,Z3399⟩,⟨⟨Z556,(R (R (R Z6318 u16 16) u80 80) u104 104),Z556,Z556⟩,⟨(R u29 Z1474 29),(R Z7589 u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2440,Z3679⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4886 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z933 u81 81),Z6950,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1834,Z2673⟩,⟨⟨(R u38 Z262 38),(R (R Z5221 u63 63) u127 127),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 Z1137 88),Z7317,(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2158,(R u126 Z2979 126)⟩,⟨⟨Z477,(R (R Z5578 u60 60) u124 124),Z477,Z477⟩,⟨Z1357,(R (R Z7475 u16 16) u80 80),Z1357,Z1357⟩,(R Z2291 u124 124),Z3488⟩,⟨⟨Z580,(R (R Z6749 u16 16) u80 80),Z580,Z580⟩,⟨(R u29 Z1506 29),(R Z7773 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2487 u80 80) u104 104),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4996,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,(R (R Z7081 u16 16) u80 80),Z992,Z992⟩,(R Z1866 u104 104),(R Z2756 u62 62)⟩,⟨⟨Z300,(R (R Z5309 u63 63) u127 127),Z300,Z300⟩,⟨(R u88 Z1228 88),(R (R Z7409 u16 16) u80 80),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2183,(R u126 Z3199 126)⟩,⟨⟨Z502,(R (R Z5702 u60 60) u124 124),Z502,Z502⟩,⟨Z1396,Z7500,Z1396,Z1396⟩,(R u109 Z2317 109),Z3540⟩,⟨⟨(R Z613 u80 80),(R (R Z6791 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u93 Z1591 93),(R u49 Z2526 49),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4755,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z722,Z6853,Z722,Z722⟩,(R (R Z1787 u33 33) u39 39),(R u49 Z2587 49)⟩,⟨⟨Z177,(R (R Z5087 u63 63) u127 127),Z177,Z177⟩,⟨(R u88 Z1028 88),(R (R Z7200 u16 16) u80 80),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u103 Z2021 103),Z2846⟩,⟨⟨Z347,(R (R Z5412 u60 60) u124 124),Z347,Z347⟩,⟨(R u93 Z1287 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2238,Z3337⟩,⟨⟨Z539,(R (R Z6042 u16 16) u80 80),Z539,Z539⟩,⟨(R u32 Z1430 32),Z7536,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u126 (R u109 Z2365 109) 126),Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4825 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z906 u17 17),(R (R Z6935 u16 16) u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1822,Z2628⟩,⟨⟨Z194,(R (R Z5156 u63 63) u127 127),Z194,Z194⟩,⟨Z1114,(R (R Z7302 u16 16) u80 80),Z1114,Z1114⟩,(R u45 Z2084 45),(R u113 Z2921 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z5503 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1341,Z1341⟩,(R Z2267 u60 60),Z3434⟩,⟨⟨Z561,(R (R Z6334 u16 16) u80 80),Z561,Z561⟩,⟨(R u93 Z1485 93),(R Z7697 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2456,Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4898 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z960 u17 17),Z6955,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1838,(R Z2678 u124 124)⟩,⟨⟨Z276,(R (R Z5244 u60 60) u124 124),Z276,Z276⟩,⟨Z1167,(R Z7345 u104 104),Z1167,Z1167⟩,Z2164,(R Z2996 u124 124)⟩,⟨⟨Z486,(R (R Z5595 u60 60) u124 124),Z486,Z486⟩,⟨Z1368,(R (R Z7481 u16 16) u80 80),Z1368,Z1368⟩,(R u45 Z2297 45),Z3495⟩,⟨⟨(R Z591 u16 16),(R Z6771 u104 104),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z7798 u104 104),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3793⟩⟩,⟨⟨⟨Z141,(R (R Z5039 u60 60) u124 124),Z141,Z141⟩,⟨Z999,Z7086,Z999,Z999⟩,Z1871,(R u126 Z2771 126)⟩,⟨⟨(R Z323 u39 39),(R (R Z5326 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1234 88),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u88 Z1234 88),(R u88 Z1234 88)⟩,Z2189,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z506,Z5774,Z506,Z506⟩,⟨Z1404,Z7516,Z1404,Z1404⟩,(R u109 Z2322 109),Z3581⟩,⟨⟨(R Z617 u80 80),Z6799,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u32 (R Z1628 u24 24) 32),(R u49 Z2532 49),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4767 u63 63) u127 127),Z35,Z35⟩,⟨(R Z748 u16 16),(R Z6860 u104 104),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u103 Z1796 103),(R u49 Z2591 49)⟩,⟨⟨Z182,(R (R Z5101 u63 63) u127 127),Z182,Z182⟩,⟨(R u88 Z1033 88),Z7205,(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R (R u103 Z2026 103) u104 104),Z2868⟩,⟨⟨Z360,Z5436,Z360,Z360⟩,⟨(R Z1304 u81 81),(R (R Z7448 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2242,Z3353⟩,⟨⟨Z544,Z6207,Z544,Z544⟩,⟨Z1447,Z7547,Z1447,Z1447⟩,(R u45 Z2395 45),Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4837 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,(R (R Z6939 u16 16) u80 80),Z923,Z923⟩,Z1826,Z2651⟩,⟨⟨(R u65 Z226 65),(R (R Z5180 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1122 88),Z7307,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u109 Z2122 109),(R u113 Z2934 113)⟩,⟨⟨(R u65 Z447 65),Z5526,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1347,Z1347⟩,Z2272,Z3455⟩,⟨⟨Z565,(R (R Z6346 u16 16) u80 80),Z565,Z565⟩,⟨(R u93 Z1491 93),(R Z7741 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2460 u16 16),Z3729⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4934 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R Z7001 u104 104),Z979,Z979⟩,Z1852,(R u49 Z2682 49)⟩,⟨⟨Z287,Z5271,Z287,Z287⟩,⟨(R u88 Z1179 88),(R (R Z7401 u16 16) u80 80),(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2173,Z3045⟩,⟨⟨Z492,(R (R Z5642 u63 63) u127 127),Z492,Z492⟩,⟨Z1388,(R (R Z7488 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2303 45),Z3501⟩,⟨⟨Z599,(R (R Z6783 u16 16) u80 80),Z599,Z599⟩,Z1553,(R u113 Z2511 113),Z3800⟩⟩,⟨⟨⟨Z158,(R (R Z5051 u60 60) u124 124),Z158,Z158⟩,⟨Z1009,Z7174,Z1009,Z1009⟩,(R u38 Z1936 38),(R Z2783 u102 102)⟩,⟨⟨Z331,(R (R Z5351 u63 63) u127 127),Z331,Z331⟩,⟨(R u88 Z1243 88),(R (R Z7420 u16 16) u80 80),(R u88 Z1243 88),(R u88 Z1243 88)⟩,Z2199,(R u126 Z3304 126)⟩,⟨⟨Z510,(R (R Z5785 u63 63) u127 127),Z510,Z510⟩,⟨Z1409,Z7520,Z1409,Z1409⟩,Z2329,Z3594⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6810 u104 104),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u32 (R (R Z1632 u16 16) u24 24) 32),(R u113 Z2552 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),(R (R Z6886 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u103 Z1808 103),(R u113 Z2605 113)⟩,⟨⟨Z186,(R (R Z5124 u60 60) u124 124),Z186,Z186⟩,⟨(R u93 Z1070 93),Z7213,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u38 Z2041 38),(R u88 Z2875 88)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5451 u60 60) u124 124),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1322,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1322,Z1322⟩,Z2249,Z3385⟩,⟨⟨Z548,(R (R Z6294 u16 16) u80 80),Z548,Z548⟩,⟨(R Z1463 u124 124),Z7555,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 (R u103 Z2419 103) 109),Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z929,(R (R Z6945 u16 16) u80 80),Z929,Z929⟩,Z1830,Z2660⟩,⟨⟨Z244,(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127),Z244,Z244⟩,⟨(R u88 Z1132 88),Z7313,(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2151,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z466,(R (R Z5550 u63 63) u127 127),Z466,Z466⟩,⟨Z1353,(R (R Z7469 u16 16) u80 80),Z1353,Z1353⟩,Z2279,Z3462⟩,⟨⟨Z573,Z6720,Z573,Z573⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z7769 u104 104),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,(R (R Z2483 u80 80) u104 104),Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4949 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z986 u81 81),(R (R Z7071 u16 16) u80 80),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1859,(R Z2731 u125 125)⟩,⟨⟨(R Z296 u102 102),(R (R Z5300 u60 60) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u88 Z1183 88),(R (R Z7405 u16 16) u80 80),(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2179,(R Z3049 u124 124)⟩,⟨⟨Z498,(R (R Z5669 u60 60) u124 124),Z498,Z498⟩,⟨Z1392,Z7494,Z1392,Z1392⟩,(R u45 Z2312 45),Z3528⟩,⟨⟨Z606,(R (R Z6787 u16 16) u80 80),Z606,Z606⟩,(R u29 Z1564 29),Z2522,Z3818⟩⟩,⟨⟨⟨Z163,(R (R Z5070 u60 60) u124 124),Z163,Z163⟩,⟨Z1019,(R (R Z7191 u16 16) u80 80),Z1019,Z1019⟩,(R u38 Z1945 38),(R u103 Z2819 103)⟩,⟨⟨(R u103 Z336 103),Z5375,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1250 88),(R (R Z7435 u16 16) u80 80),(R u88 Z1250 88),(R u88 Z1250 88)⟩,Z2219,Z3319⟩,⟨⟨Z518,(R (R Z5847 u60 60) u124 124),Z518,Z518⟩,⟨Z1413,Z7526,Z1413,Z1413⟩,(R u45 (R u38 Z2334 38) 45),Z3616⟩,⟨⟨(R Z695 u16 16),Z6833,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1754,(R u113 Z2556 113),Z4735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4748 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),Z6849,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R Z1763 u97 97) u102 102),(R u49 Z2577 49)⟩,⟨⟨Z172,Z5081,Z172,Z172⟩,⟨Z1024,(R (R Z7196 u16 16) u80 80),Z1024,Z1024⟩,(R u103 Z2015 103),Z2840⟩,⟨⟨(R u103 Z344 103),Z5397,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1255 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2235,Z3328⟩,⟨⟨Z535,(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),Z535,Z535⟩,⟨(R u32 Z1424 32),Z7533,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u109 Z2359 109),Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4810 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,(R Z6924 u104 104),Z894,Z894⟩,Z1819,(R u113 Z2616 113)⟩,⟨⟨Z191,Z5150,Z191,Z191⟩,⟨(R u93 Z1088 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u38 Z2046 38),(R Z2887 u104 104)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5493 u63 63) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1335,(R (R Z7458 u16 16) u80 80),Z1335,Z1335⟩,Z2260,Z3417⟩,⟨⟨Z557,(R (R Z6322 u16 16) u80 80),Z557,Z557⟩,⟨(R u29 Z1481 29),(R Z7597 u104 104),(R u29 Z1481 29),(R u29 Z1481 29)⟩,Z2441,Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4888 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z934 u81 81),Z6952,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1835,(R Z2675 u124 124)⟩,⟨⟨(R u38 Z263 38),Z5231,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1140,Z7318,Z1140,Z1140⟩,Z2159,(R u126 Z2989 126)⟩,⟨⟨Z478,(R (R Z5581 u60 60) u124 124),Z478,Z478⟩,⟨Z1358,(R (R Z7477 u16 16) u80 80),Z1358,Z1358⟩,(R Z2292 u124 124),Z3489⟩,⟨⟨Z581,(R Z6756 u104 104),Z581,Z581⟩,⟨(R u29 Z1508 29),(R Z7774 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2490 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4999 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z993,Z7082,Z993,Z993⟩,(R Z1867 u104 104),(R u126 Z2762 126)⟩,⟨⟨Z308,(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127),Z308,Z308⟩,⟨(R u88 Z1230 88),(R (R Z7410 u16 16) u80 80),(R u88 Z1230 88),(R u88 Z1230 88)⟩,Z2184,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z503,(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127),Z503,Z503⟩,⟨Z1401,Z7512,Z1401,Z1401⟩,(R u109 Z2318 109),Z3564⟩,⟨⟨(R Z614 u80 80),(R (R Z6792 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u93 Z1593 93),(R u49 Z2529 49),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,(R Z6856 u104 104),Z724,Z724⟩,(R (R Z1788 u33 33) u39 39),(R u49 Z2588 49)⟩,⟨⟨Z178,Z5089,Z178,Z178⟩,⟨Z1029,(R (R Z7201 u16 16) u80 80),Z1029,Z1029⟩,(R u103 Z2022 103),Z2852⟩,⟨⟨Z353,(R (R Z5414 u63 63) u127 127),Z353,Z353⟩,⟨(R u93 Z1292 93),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2239,Z3339⟩,⟨⟨Z541,Z6046,Z541,Z541⟩,⟨(R Z1437 u60 60),Z7537,(R Z1437 u60 60),(R Z1437 u60 60)⟩,Z2382,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z907 u17 17),(R (R Z6936 u16 16) u80 80),(R Z907 u17 17),(R Z907 u17 17)⟩,Z1823,Z2647⟩,⟨⟨(R u1 Z195 1),Z5174,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),(R (R Z7303 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u109 Z2110 109),(R u113 Z2927 113)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R (R (R Z7462 u16 16) u80 80) u104 104),Z1343,Z1343⟩,(R Z2268 u60 60),Z3451⟩,⟨⟨Z562,(R (R Z6341 u16 16) u80 80),Z562,Z562⟩,⟨(R u93 Z1486 93),(R Z7706 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2457 u16 16),Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z4902 u60 60) u63 63) u124 124) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z962 u17 17),Z6956,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1846,(R Z2679 u124 124)⟩,⟨⟨Z281,(R (R Z5246 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1172 u24 24),(R Z7372 u104 104),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2166,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z488,Z5610,Z488,Z488⟩,⟨Z1369,(R (R Z7484 u16 16) u80 80),Z1369,Z1369⟩,(R u45 Z2298 45),Z3496⟩,⟨⟨Z593,(R (R Z6779 u16 16) u80 80),Z593,Z593⟩,⟨(R u93 Z1534 93),(R Z7803 u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2506 113),Z3794⟩⟩,⟨⟨⟨Z147,Z5043,Z147,Z147⟩,⟨Z1003,Z7088,Z1003,Z1003⟩,(R u109 (R u103 Z1911 103) 109),Z2773⟩,⟨⟨(R Z325 u39 39),(R (R Z5339 u63 63) u127 127),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1237 88),(R (R Z7416 u16 16) u80 80),(R u88 Z1237 88),(R u88 Z1237 88)⟩,Z2193,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z507,Z5775,Z507,Z507⟩,⟨Z1406,Z7517,Z1406,Z1406⟩,(R u109 Z2324 109),Z3582⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6800,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u32 (R Z1629 u16 16) 32),(R u113 Z2549 113),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z767,(R Z6861 u104 104),Z767,Z767⟩,(R u103 Z1797 103),(R u113 Z2602 113)⟩,⟨⟨Z183,(R (R Z5112 u60 60) u124 124),Z183,Z183⟩,⟨(R u88 Z1034 88),Z7206,(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R (R u103 Z2027 103) u104 104),(R u88 Z2870 88)⟩,⟨⟨Z366,(R (R Z5440 u60 60) u124 124),Z366,Z366⟩,⟨Z1307,(R (R Z7449 u16 16) u80 80),Z1307,Z1307⟩,Z2243,Z3357⟩,⟨⟨Z545,(R (R Z6234 u16 16) u80 80),Z545,Z545⟩,⟨Z1453,Z7548,Z1453,Z1453⟩,(R u109 Z2409 109),Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4846 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z924,(R (R Z6940 u16 16) u80 80),Z924,Z924⟩,Z1827,(R Z2652 u60 60)⟩,⟨⟨(R u65 Z227 65),(R (R Z5182 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1124 88),Z7309,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R Z2133 u97 97),(R u113 Z2939 113)⟩,⟨⟨Z455,(R (R Z5531 u63 63) u127 127),Z455,Z455⟩,⟨Z1348,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1348,Z1348⟩,Z2273,Z3456⟩,⟨⟨Z567,Z6358,Z567,Z567⟩,⟨(R u93 Z1493 93),(R Z7744 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2461 u16 16),Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4939,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z983 u81 81),(R Z7010 u104 104),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1853,(R u113 Z2708 113)⟩,⟨⟨Z290,(R (R Z5274 u60 60) u124 124),Z290,Z290⟩,⟨(R u88 Z1180 88),(R (R Z7402 u16 16) u80 80),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2175,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z495,(R (R Z5647 u60 60) u124 124),Z495,Z495⟩,⟨Z1389,Z7490,Z1389,Z1389⟩,(R u45 Z2304 45),Z3503⟩,⟨⟨Z600,(R (R Z6784 u16 16) u80 80),Z600,Z600⟩,(R u32 (R u29 Z1554 29) 32),(R u113 Z2512 113),Z3810⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127),Z159,Z159⟩,⟨(R u88 Z1016 88),(R Z7180 u104 104),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u38 Z1937 38),Z2791⟩,⟨⟨(R u103 Z333 103),Z5353,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1246 88),(R (R Z7421 u16 16) u80 80),(R u88 Z1246 88),(R u88 Z1246 88)⟩,Z2209,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨Z511,(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127),Z511,Z511⟩,⟨Z1410,Z7522,Z1410,Z1410⟩,(R u45 Z2330 45),Z3613⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6811,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u38 Z1723 38),(R u113 Z2553 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4792,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),(R (R Z6902 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u103 Z1809 103),(R u113 Z2612 113)⟩,⟨⟨Z187,(R (R Z5126 u63 63) u127 127),Z187,Z187⟩,⟨(R u93 Z1076 93),(R Z7240 u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u38 Z2042 38),Z2877⟩,⟨⟨Z380,(R (R Z5453 u63 63) u127 127),Z380,Z380⟩,⟨Z1323,(R (R Z7454 u16 16) u80 80),Z1323,Z1323⟩,Z2251,Z3393⟩,⟨⟨Z550,(R (R Z6295 u16 16) u80 80),Z550,Z550⟩,⟨(R (R Z1464 u96 96) u124 124),Z7557,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u109 Z2421 109),Z3674⟩⟩,⟨⟨⟨Z87,Z4863,Z87,Z87⟩,⟨(R Z930 u81 81),Z6946,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1831,Z2664⟩,⟨⟨Z247,(R (R Z5205 u60 60) u124 124),Z247,Z247⟩,⟨(R u88 Z1133 88),Z7314,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2152,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z471,(R (R Z5569 u60 60) u124 124),Z471,Z471⟩,⟨Z1354,(R (R Z7470 u16 16) u80 80),Z1354,Z1354⟩,Z2281,Z3463⟩,⟨⟨Z574,Z6722,Z574,Z574⟩,⟨(R u32 (R u29 Z1502 29) 32),(R Z7770 u104 104),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,(R Z2484 u80 80),Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4960,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z988 u81 81),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1860,Z2734⟩,⟨⟨(R Z297 u102 102),(R (R Z5302 u63 63) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 Z1184 88),(R (R Z7406 u16 16) u80 80),(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2180,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z499,(R (R Z5690 u60 60) u124 124),Z499,Z499⟩,⟨Z1393,Z7495,Z1393,Z1393⟩,(R u109 Z2313 109),Z3531⟩,⟨⟨Z607,(R (R Z6788 u16 16) u80 80),Z607,Z607⟩,(R u29 Z1565 29),(R u49 Z2523 49),Z3821⟩⟩,⟨⟨⟨Z164,(R (R Z5072 u63 63) u127 127),Z164,Z164⟩,⟨(R u88 Z1020 88),(R (R Z7192 u16 16) u80 80),(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R u38 Z1946 38),(R u103 Z2823 103)⟩,⟨⟨Z340,Z5376,Z340,Z340⟩,⟨(R (R u88 Z1251 88) u96 96),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,Z2220,Z3320⟩,⟨⟨Z519,(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),Z519,Z519⟩,⟨(R u32 Z1414 32),Z7527,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u45 Z2336 45),Z3617⟩,⟨⟨Z696,Z6834,Z696,Z696⟩,(R (R Z1759 u97 97) u102 102),(R u113 Z2557 113),Z4738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24020 ok24020)
