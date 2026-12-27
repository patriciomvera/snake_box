import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s39327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783975) (lf 9076626836764408348708) (lf 57349)) (node (lf 105563720745104) (lf 13087653934) (lf 105563720745104) (lf 105563720745104)) (node (lf 4362575901) (lf 109964048269376) (lf 4362575901) (lf 4362575901)) (node (lf 103366625961301253300994070) (lf 1130531060959739942) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 110510650499205) (lf 3482023) (lf 9076734934150581715000) (lf 110510650499205)) (node (lf 57728185999369) (lf 810742501865848876) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 7527091324072197799966) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338079) (lf 138005219033176) (lf 6510338079) (lf 6510338079))) (node (node (lf 43433863536651) (lf 3522875) (lf 43433863536651) (lf 43433863536651)) (node (lf 105015105872015) (lf 1144037463741677664) (lf 105015105872015) (lf 105015105872015)) (node (lf 936859236700815496) (lf 9371954891426951331886) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9003074085041038983332) (lf 81373255860236) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 810733704834072708) (lf 3260777) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730988573316399126) (lf 123155772080156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53331750412305) (lf 1130537656016338952) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960527) (lf 82473304375316) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 1597579) (lf 16577896633) (lf 9002839861568947552294) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 13691543628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 123158993305676) (lf 4362592311) (lf 4362592311)) (node (lf 53332287332425) (lf 15838961772) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 13624270987) (lf 3457297) (lf 1071964470836396100) (lf 13624270987)) (node (lf 1044936279962468488) (lf 900818886352863267) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 56630151028807) (lf 774711500119310376) (lf 56630151028807) (lf 56630151028807)) (node (lf 1585320401457348688) (lf 7674485120582419595272) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95668115996815) (lf 3211591) (lf 95668115996815) (lf 95668115996815)) (node (lf 16308953267) (lf 6346382602065745772560) (lf 16308953267) (lf 16308953267)) (node (lf 59928551710733) (lf 8265060179407863906358) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 130851279847436) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782210711) (lf 3277175) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 95668786282536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229187940496) (lf 16845488142) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144045712696983726) (lf 129752305074196) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 9463472261) (lf 1711431637323710524) (lf 13154058308) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 15033983072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 8264898035527627112476) (lf 12819226783) (lf 12819226783)) (node (lf 1827027) (lf 1130538758749208632) (lf 1827027) (lf 1827027))) (node (node (lf 81000834017453136398098442) (lf 3490079) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403964965) (lf 1008913531129298998) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964805) (lf 9371846801737359360040) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 129751499767816) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059465) (lf 3178833) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573477) (lf 783705505234534416) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724033677) (lf 9371909869724328706120) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241449) (lf 7674512145478718750734) (lf 15638241449) (lf 15638241449))) (node (node (lf 10478164998020038606860) (lf 3441023) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526455) (lf 11543363628) (lf 12953526455) (lf 12953526455)) (node (lf 64327135158341) (lf 738675561106538518) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 9076536757075279380502) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617368583) (lf 1843393) (lf 16375513176) (lf 2617368583)) (node (lf 127005875364007) (lf 774708756708950046) (lf 127005875364007) (lf 127005875364007)) (node (lf 1597507) (lf 963856087936253980) (lf 1597507) (lf 1597507)) (node (lf 761941) (lf 1130533262130511942) (lf 761941) (lf 761941))) (node (node (lf 112711552835717) (lf 3391789) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 954875284275494988) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933703852041) (lf 963864884029276204) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 8560226073697495678984) (lf 7852630117) (lf 7852630117))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 900799095546380304) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 43435743043599) (lf 10402988040) (lf 43435743043599) (lf 43435743043599)) (node (lf 893029) (lf 134149948997646) (lf 893029) (lf 893029))) (node (node (lf 12819095703) (lf 918841536031588368) (lf 12819095703) (lf 12819095703)) (node (lf 1548459) (lf 105565196386356) (lf 1548459) (lf 1548459)) (node (lf 990909030104334484) (lf 16845668388) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443547829) (lf 91270471270436) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 155655) (lf 16577781943) (lf 1107975676206186532) (lf 155655)) (node (lf 123158188507280) (lf 12214255651) (lf 123158188507280) (lf 123158188507280)) (node (lf 499765) (lf 117660629778496) (lf 499765) (lf 499765)) (node (lf 135804653068487) (lf 13154607172) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 109960827576452) (lf 3178761) (lf 7674737355146901635140) (lf 109960827576452)) (node (lf 128104447402149) (lf 918841537910636588) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 7896071241543333707806) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523604047) (lf 1130538761970434152) (lf 8523604047) (lf 8523604047))) (node (node (lf 43433863667727) (lf 3440961) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176664260774) (lf 94567664025616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1044949476249731208) (lf 7896107282434980642868) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047274567) (lf 6051207673089068548108) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957683957892) (lf 3375473) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 95668115193886) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223437) (lf 10403020812) (lf 6510223437) (lf 6510223437)) (node (lf 8523735087) (lf 6125057704176870785044) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1089541) (lf 2007273) (lf 882796792335859750) (lf 1089541)) (node (lf 95119098552453) (lf 639043) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 15033172046) (lf 4228309039) (lf 4228309039)) (node (lf 1549291054346960968) (lf 16375832692) (lf 1549291054346960968) (lf 1549291054346960968))) (node (node (lf 15944059559947) (lf 3277077) (lf 8781587036667273412678) (lf 15944059559947)) (node (lf 3154468875) (lf 107214463942708) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821735768226848834) (lf 783718699374067752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101321425) (lf 666607517547266056) (lf 15101321425) (lf 15101321425))) (node (node (lf 44531361898509) (lf 3342663) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579237) (lf 6641539514444890226704) (lf 31339638579237) (lf 31339638579237)) (node (lf 59928551661581) (lf 8265042170506912530496) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 7674728317161321299980) (lf 16577781959) (lf 16577781959))) (node (node (lf 117659959279767) (lf 3187075) (lf 117659959279767) (lf 117659959279767)) (node (lf 1515577) (lf 109962437656616) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 747682760227078164) (lf 1728595) (lf 1728595)) (node (lf 7315726417) (lf 9076626827968315326484) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 10000375941) (lf 1720444884563509310) (lf 127556637229126) (lf 10000375941)) (node (lf 25841275035655) (lf 17047249022) (lf 25841275035655) (lf 25841275035655)) (node (lf 1441187619047702584) (lf 8264925057125391384604) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728715) (lf 1130517868833275972) (lf 1728715) (lf 1728715))) (node (node (lf 112709673787531) (lf 3260709) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068532865973856059428) (lf 963877535526600768) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874311) (lf 8265096200508301541416) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 7305739390291907379208) (lf 1892547) (lf 1892547))) (node (node (lf 14026940553) (lf 3424597) (lf 14026940553) (lf 14026940553)) (node (lf 101716973625493) (lf 7084360451406527102992) (lf 101716973625493) (lf 101716973625493)) (node (lf 121509793800333) (lf 1008922871206674510) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 6125057700878335901710) (lf 7449976939) (lf 7449976939))) (node (node (lf 14832345237) (lf 13086867491) (lf 14832345237) (lf 14832345237)) (node (lf 12416622761) (lf 139649520484396) (lf 12416622761) (lf 12416622761)) (node (lf 64327403610133) (lf 828747553654112278) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 108861718052886) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4765048839) (lf 3195139) (lf 134155988795496) (lf 4765048839)) (node (lf 1035927981128999074) (lf 900827138461597726) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 680003) (lf 9371954881531346681884) (lf 680003) (lf 680003)) (node (lf 761885) (lf 114359611883600) (lf 761885) (lf 761885))) (node (node (lf 7527046280383705464964) (lf 3506479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 116561319460942) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485861384) (lf 9371954890327439704108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 9076734907762302648328) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004465157) (lf 3473761) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 86871887822876) (lf 31339772698647) (lf 31339772698647)) (node (lf 100948774286038799349235726) (lf 1130511267736879112) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315693645) (lf 882783598196326414) (lf 7315693645) (lf 7315693645))) (node (node (lf 105014031999119) (lf 10940022812) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564843) (lf 116560312827956) (lf 1564843) (lf 1564843)) (node (lf 1098999269653250196) (lf 1130512369127571492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 9002758795676143108132) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 286739) (lf 135805995245751) (lf 114360350015526) (lf 286739)) (node (lf 352291) (lf 12885426211) (lf 352291) (lf 352291)) (node (lf 12953559221) (lf 13422411848) (lf 12953559221) (lf 12953559221)) (node (lf 999917328870719638) (lf 16845946950) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1006739467) (lf 3293449) (lf 8781541999571487998020) (lf 1006739467)) (node (lf 101716168319113) (lf 963877534184423468) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907840311429) (lf 9371864810638310735902) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114603743) (lf 6789032397843495747592) (lf 17114603743) (lf 17114603743))) (node (node (lf 81605370723245044590043142) (lf 3547567) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959233624260750) (lf 105562780467216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302214667) (lf 8265096207105371308084) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 7231862344203410636812) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836371463) (lf 3506545) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418983) (lf 109961766567966) (lf 135801968418983) (lf 135801968418983)) (node (lf 53331750363153) (lf 137998105247756) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438094895) (lf 91269397528596) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 4630585349) (lf 135256306679992) (lf 12348751928) (lf 4630585349)) (node (lf 125905424130181) (lf 14227767363) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 139652204838996) (lf 8523341871) (lf 8523341871)) (node (lf 778315) (lf 1130511270958104632) (lf 778315) (lf 778315))) (node (node (lf 24740152582149) (lf 3375389) (lf 1062963868517204048) (lf 24740152582149)) (node (lf 11611234443) (lf 1008905283517022260) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 7084360464600666636328) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843409) (lf 91268592222216) (lf 1843409) (lf 1843409))) (node (node (lf 10035389073414974177288) (lf 3342667) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 6346436645261274316816) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082885) (lf 1008911876090347584) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 936825694213242892) (lf 1908841) (lf 1908841))) (node (node (lf 253979) (lf 3416479) (lf 253979) (lf 253979)) (node (lf 35737953542185) (lf 123156577386536) (lf 35737953542185) (lf 35737953542185)) (node (lf 16309199059) (lf 828747553519894548) (lf 16309199059) (lf 16309199059)) (node (lf 202317522337872) (lf 9002947938064399990804) (lf 202317522337872) (lf 202317522337872)))) (node (node (node (lf 13221666949) (lf 17114783967) (lf 127557308317776) (lf 13221666949)) (node (lf 56628003266567) (lf 878307490923020316) (lf 56628003266567) (lf 56628003266567)) (node (lf 175926223028280) (lf 7379517370382741323804) (lf 175926223028280) (lf 175926223028280)) (node (lf 1663131) (lf 1130534361507938372) (lf 1663131) (lf 1663131))) (node (node (lf 86321394720901) (lf 3211559) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 109962102161480) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 7379508371979579588652) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 882780299661443080) (lf 1925283) (lf 1925283))) (node (node (lf 5570207763) (lf 3211609) (lf 5570207763) (lf 5570207763)) (node (lf 134702859460773) (lf 819734302253563920) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707800064226900869260) (lf 1144037459110920270) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 91268994875406) (lf 15906726059) (lf 15906726059))) (node (node (lf 8117414155484147122316) (lf 10939924496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499755) (lf 109962840309806) (lf 499755) (lf 499755)) (node (lf 134704470319301) (lf 137998776336406) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679221) (lf 129752439291926) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 134156391448686) (lf 40134926016521)) (node (lf 22542605918217) (lf 1144021518340046878) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 8264898036627138740254) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 1071971070926241872) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 3424567) (lf 1171471) (lf 1171471)) (node (lf 11142112669538808283150) (lf 123158389325902) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035271) (lf 8265006131814288850990) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 1098953083654438920) (lf 15638241477) (lf 15638241477))) (node (node (lf 83418980840616371454885892) (lf 3162467) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 65424633258023) (lf 98966515908636) (lf 65424633258023) (lf 65424633258023)) (node (lf 1712209) (lf 1130517864806744072) (lf 1712209) (lf 1712209)) (node (lf 130307833233612) (lf 8781587005880947834894) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 15100797085) (lf 10603749406) (lf 15100797085) (lf 15100797085)) (node (lf 1466523) (lf 105565330604086) (lf 1466523) (lf 1466523)) (node (lf 52232775720983) (lf 1130537657895387172) (lf 52232775720983) (lf 52232775720983)) (node (lf 13798732086116386390102) (lf 108862657576996) (lf 13798732086116386390102) (lf 13798732086116386390102))))) (node (node (node (node (lf 1335429) (lf 135805189939383) (lf 130853024677926) (lf 1335429)) (node (lf 1400995) (lf 13423108168) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 139651399532616) (lf 12685058205) (lf 12685058205)) (node (lf 9076798001593970114710) (lf 2056280) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9597722763) (lf 3162383) (lf 8560226106682844512324) (lf 9597722763)) (node (lf 828755251310133384) (lf 107214061289518) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412670170696942895236) (lf 8265096195010743402526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587295) (lf 9076428662987640897544) (lf 17114587295) (lf 17114587295))) (node (node (lf 96217938911371) (lf 3260741) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 116557896908816) (lf 12282405043) (lf 12282405043)) (node (lf 15772246155) (lf 900819986267308086) (lf 15772246155) (lf 15772246155)) (node (lf 108203214782563847118569510) (lf 114358605185036) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10256777044238822162438) (lf 3309941) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 117658348077086) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709085556937) (lf 1130485979371716622) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 9076545763175022510100) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 2483200005) (lf 208914994790492) (lf 134152767569976) (lf 2483200005)) (node (lf 125906229436549) (lf 14362894422) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 8264852999531353325596) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 1130533261190987832) (lf 1810643) (lf 1810643))) (node (node (lf 24740957888517) (lf 3522845) (lf 9003056057440805912656) (lf 24740957888517)) (node (lf 15771984011) (lf 900819991971561526) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789314) (lf 7822284270745919422504) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 106994141370981130044981282) (lf 108860778528776) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79724190736521) (lf 3359055) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 7822176171160722800656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 112713566560397) (lf 1008916274136858696) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257865) (lf 9076734909961325903884) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269899) (lf 3539325) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 100067101294636) (lf 106115288719541) (lf 106115288719541)) (node (lf 16309182611) (lf 137998642118676) (lf 16309182611) (lf 16309182611)) (node (lf 7852679251) (lf 90170020102166) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1543577607) (lf 9408965512754617893054) (lf 135253889826896) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 954870333855924252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581247) (lf 7822338307344378200092) (lf 1581247) (lf 1581247)) (node (lf 6510321741) (lf 1130517868967493702) (lf 6510321741) (lf 6510321741))) (node (node (lf 112710479126669) (lf 3457321) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 1008916278633300040) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745221) (lf 864785691690139692) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 8560181037701221892104) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161191059) (lf 3359067) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 864770298527350800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61028331806791) (lf 1130484879457419272) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 114358739402766) (lf 1941613) (lf 1941613))) (node (node (lf 10551960982613777399830) (lf 756694357259911184) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 417835) (lf 117659421818926) (lf 417835) (lf 417835)) (node (lf 121510330671253) (lf 747687708499165220) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 882787996242837526) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 8560226100085774745656) (lf 9740205152082650513412)) (node (lf 57727112241161) (lf 900827139132686376) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926090784102505085681668) (lf 7896017198347805163550) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 138004279394392) (lf 1826911) (lf 1826911))) (node (node (lf 43432789811215) (lf 3326265) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142328850567594819598) (lf 1144030866671910996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912455598217) (lf 8265060175009817395246) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 78074720927756) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626117) (lf 3342691) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 112160655638556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750412361) (lf 1044920334828765192) (lf 53331750412361) (lf 53331750412361)) (node (lf 1067481769849749676) (lf 1062927584633487374) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12953297041) (lf 13087637548) (lf 12953297041) (lf 12953297041)) (node (lf 2056347) (lf 116560447045686) (lf 2056347) (lf 2056347)) (node (lf 47834326425623) (lf 828753601303609382) (lf 47834326425623) (lf 47834326425623)) (node (lf 13798732086115580952630) (lf 129753378816036) (lf 13798732086115580952630) (lf 13798732086115580952630)))))) (node (node (node (node (node (lf 90117) (lf 17114783959) (lf 7305793448880598712356) (lf 90117)) (node (lf 123155906789520) (lf 12080021539) (lf 123155906789520) (lf 123155906789520)) (node (lf 532541) (lf 112163071557696) (lf 532541) (lf 532541)) (node (lf 135804116164807) (lf 1130538757541249062) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110512261111941) (lf 3514795) (lf 8707908139066776682552) (lf 110512261111941)) (node (lf 10920940896786378440712) (lf 819749701120606252) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125907840344261) (lf 8264961087021922041886) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054863) (lf 1130533264412213352) (lf 6376054863) (lf 6376054863))) (node (node (lf 25840603750407) (lf 3350935) (lf 25840603750407) (lf 25840603750407)) (node (lf 131404458746023) (lf 85771570872336) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 7379517383576880857140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455))) (node (node (lf 954848892909928580) (lf 3309929) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 139648446742556) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436465169) (lf 1130538755527983112) (lf 5436465169) (lf 5436465169)) (node (lf 7449927759) (lf 6789077440436839301140) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1335443) (lf 2023657) (lf 9076626837863919976486) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 13690830915) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 139651667968076) (lf 4362592303) (lf 4362592303)) (node (lf 12691792317210438565960) (lf 16846258284) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 13624500363) (lf 3490065) (lf 1107993268392230980) (lf 13624500363)) (node (lf 1044936279962452104) (lf 918833290969448500) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 56630687948871) (lf 8264916056523206393896) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401457315920) (lf 9076437670186895654920) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95668115988618) (lf 3227975) (lf 95668115988618) (lf 95668115988618)) (node (lf 16308920467) (lf 7379400270195359711248) (lf 16308920467) (lf 16308920467)) (node (lf 59928820162629) (lf 1008906378532208694) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 134149814779916) (lf 16577847527) (lf 16577847527))) (node (node (lf 100066162565266) (lf 3309943) (lf 100066162565266) (lf 100066162565266)) (node (lf 9076626847213796245654) (lf 98967321215016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159329734800) (lf 698140415546802196) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449976937) (lf 134150351650836) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 10000343173) (lf 2089087) (lf 127556503011396) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 17046683683) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 7895981168451274506268) (lf 17114325167) (lf 17114325167)) (node (lf 1827019) (lf 891820488761327684) (lf 1827019) (lf 1827019))) (node (node (lf 81000834017453136398098436) (lf 3522847) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403964941) (lf 107215269249088) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259987013) (lf 7822338313941447966760) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 130851011411976) (lf 1876131) (lf 1876131))) (node (node (lf 14026940559) (lf 3244369) (lf 14026940559) (lf 14026940559)) (node (lf 134702322573461) (lf 7822203192758487072784) (lf 134702322573461) (lf 134702322573461)) (node (lf 130306960662733) (lf 9371954905720602493000) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638012073) (lf 8559955861018387841038) (lf 15638012073) (lf 15638012073))) (node (node (lf 85837127663780156267462668) (lf 3473791) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639145) (lf 116559775957036) (lf 12416639145) (lf 12416639145)) (node (lf 64327135158293) (lf 1130493676490096662) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 91269531746326) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764852231) (lf 17047486656) (lf 16509747288) (lf 4764852231)) (node (lf 819750800968704162) (lf 878297595452440606) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 565315) (lf 1008892084881047580) (lf 565315) (lf 565315)) (node (lf 6241820701) (lf 1071965573368102982) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552966797) (lf 3457325) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 963882483530252364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 1008900880974069804) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 8707800026287440527368) (lf 7315693637) (lf 7315693637))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 8265042144118633463824) (lf 1499191) (lf 1499191)) (node (lf 61028197556239) (lf 16845438984) (lf 61028197556239) (lf 61028197556239)) (node (lf 893005) (lf 135249460641806) (lf 893005) (lf 893005))) (node (node (lf 14966579351) (lf 107212048023568) (lf 14966579351) (lf 14966579351)) (node (lf 1548443) (lf 109963242962996) (lf 1548443) (lf 1548443)) (node (lf 1098999269653364884) (lf 828752501791981604) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 6789149506826970382372) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 286727) (lf 16577650871) (lf 101166210285606) (lf 286727)) (node (lf 123158188490896) (lf 12215148598) (lf 123158188490896) (lf 123158188490896)) (node (lf 4094009373) (lf 123158187999296) (lf 4094009373) (lf 4094009373)) (node (lf 122609976533143) (lf 16845930564) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 900812294115631236) (lf 3211529) (lf 891820484265033796) (lf 900812294115631236)) (node (lf 101716168335497) (lf 94568939372588) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907571875973) (lf 8265006123018195828766) (lf 125907571875973) (lf 125907571875973)) (node (lf 6375989279) (lf 1130534364192292972) (lf 6375989279) (lf 6375989279))) (node (node (lf 81605370651179753903570950) (lf 3473729) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071952929991475342) (lf 95667175669776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663051) (lf 8265042163909842763828) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 82472767504396) (lf 7047274535) (lf 7047274535))) (node (node (lf 954862087519248516) (lf 3408241) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669479) (lf 98966650126366) (lf 135802102669479) (lf 135802102669479)) (node (lf 53331750395921) (lf 16845471756) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449731119) (lf 90169885884436) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 872488965) (lf 2007225) (lf 107764488110136) (lf 872488965)) (node (lf 125905692598437) (lf 1597518) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 17046683726) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 16846323828) (lf 778333) (lf 778333))) (node (node (lf 42332338626571) (lf 3162391) (lf 9076734941847163109446) (lf 42332338626571)) (node (lf 7181033515) (lf 954870335466537012) (lf 7181033515) (lf 7181033515)) (node (lf 98530627489893313900199942) (lf 7822203205952626606120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843423) (lf 8781316786604770230280) (lf 1843423) (lf 1843423))) (node (node (lf 44531361898505) (lf 3457353) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864371) (lf 711647911196475408) (lf 64325255864371) (lf 64325255864371)) (node (lf 100344827939109294114947140) (lf 8265060184905422045248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 882782498684698636) (lf 16577781927) (lf 16577781927))) (node (node (lf 963870386419851410) (lf 3219847) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737953558581) (lf 112161460944936) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167571) (lf 1130494775867523092) (lf 5839167571) (lf 5839167571)) (node (lf 1657385143260479568) (lf 936830092259754004) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 11074117765) (lf 1720444884026638398) (lf 129755660517446) (lf 11074117765)) (node (lf 56628003282983) (lf 756694358065217564) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441187619047702584) (lf 810733700068573212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 107762542116932) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049483) (lf 3309861) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532857727317475340) (lf 1008911876090232867) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120453641) (lf 9371954888128416448552) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 7674674271766769500168) (lf 1892515) (lf 1892515))) (node (node (lf 936828446616682632) (lf 3359063) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025317) (lf 7527082309176361648144) (lf 134702591025317) (lf 134702591025317)) (node (lf 130305886822541) (lf 1144030862041055310) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 90169483231246) (lf 7315742795) (lf 7315742795))) (node (node (lf 12684861581) (lf 116561319460899) (lf 12684861581) (lf 12684861581)) (node (lf 12953526441) (lf 98967723868206) (lf 12953526441) (lf 12953526441)) (node (lf 64327672045637) (lf 1130504671606538262) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 114359276273686) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1122313) (lf 3219847) (lf 130857722298476) (lf 1122313)) (node (lf 1035927981531652258) (lf 107212987547678) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1614019) (lf 6346436652957855711262) (lf 1614019) (lf 1614019)) (node (lf 15101305045) (lf 138002668650576) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046286980976582794) (lf 3522863) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026049810471) (lf 117653516173379) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614661) (lf 8264952088618760306734) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 1044909887320686600) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 92369446043676) (lf 65424767508519) (lf 65424767508519)) (node (lf 100949364581849158054887438) (lf 891797947497889800) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315497005) (lf 7674737325460087685134) (lf 7315497005) (lf 7315497005))) (node (node (lf 8191210140077751713934) (lf 10469531676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564827) (lf 117659824472116) (lf 1564827) (lf 1564827)) (node (lf 1761367) (lf 137999715860516) (lf 1761367) (lf 1761367)) (node (lf 65428660084791) (lf 9076545771971115532324) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310323415) (lf 11140792358) (lf 77978150488493595035746308)) (node (lf 417827) (lf 12886237248) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 116561655005256) (lf 12953559213) (lf 12953559213)) (node (lf 1108007568553951382) (lf 13959913552) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 2885787659) (lf 3326217) (lf 9002902928456405270596) (lf 2885787659)) (node (lf 128105521160357) (lf 1008900885470511148) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172896167502018) (lf 963857187447881758) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321375) (lf 7674476113383164837896) (lf 15101321375) (lf 15101321375))) (node (node (lf 87420906365067) (lf 3178821) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 109960827043856) (lf 1466419) (lf 1466419)) (node (lf 99740291179273090748661770) (lf 9371954894725486215220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798663) (lf 738667310608580620) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447049751) (lf 3539313) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 112160789856286) (lf 135801968418967) (lf 135801968418967)) (node (lf 5436416017) (lf 1130531059214909452) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485231) (lf 6789149498030877360148) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1409392645) (lf 2089211) (lf 127555697705016) (lf 1409392645)) (node (lf 99517413499013) (lf 14228676692) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 123159664394326) (lf 8523341855) (lf 8523341855)) (node (lf 778267) (lf 1130512370469748792) (lf 778267) (lf 778267))) (node (node (lf 24740957921293) (lf 3391773) (lf 1071971067906162768) (lf 24740957921293)) (node (lf 15772000427) (lf 1008913530995081268) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789314) (lf 7379508369780556333096) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 843877) (lf 7674593206973476683784) (lf 843877) (lf 843877))) (node (node (lf 1225023080250851340) (lf 3391821) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864357) (lf 6420223621556246741008) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323595) (lf 1144019866924728384) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047274537) (lf 8560226075896518934540) (lf 7047274537) (lf 7047274537))) (node (node (lf 1286299) (lf 3441021) (lf 1286299) (lf 1286299)) (node (lf 11511056563710617616424) (lf 139649252048936) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14295916691) (lf 1130504671472320532) (lf 14295916691) (lf 14295916691)) (node (lf 202317388120144) (lf 8781695095570539806740) (lf 202317388120144) (lf 202317388120144)))) (node (node (node (lf 13221798021) (lf 17114783935) (lf 129756331606096) (lf 13221798021)) (node (lf 88859811120685952419553314) (lf 900827138327379996) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223011896) (lf 8264961085922410414108) (lf 175926223011896) (lf 175926223011896)) (node (lf 9224371956932425629850) (lf 1130537660042870852) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95117487743109) (lf 3227943) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 109964249645128) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852101) (lf 8264952087519248678956) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990819) (lf 8560172030501967134728) (lf 1990819) (lf 1990819))) (node (node (lf 5570224147) (lf 3277145) (lf 5570224147) (lf 5570224147)) (node (lf 134702859460757) (lf 7822239221555506102288) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854109071898132620) (lf 9371954912317672259668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 101164599672846) (lf 16040943819) (lf 16040943819))) (node (node (lf 1302559) (lf 9664225296) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 112161863598126) (lf 516147) (lf 516147)) (node (lf 117112149942421) (lf 1130531059885998102) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564533) (lf 130851950936086) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 9740061023700435124228) (lf 3293443) (lf 7305793459875714990136) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 774711505823563816) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 8264916051025648255006) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 1130534362313244752) (lf 14832803997) (lf 14832803997))) (node (node (lf 25839664226315) (lf 3506487) (lf 25839664226315) (lf 25839664226315)) (node (lf 11142328850567594852390) (lf 139651063988302) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455614601) (lf 900815588220796974) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 1107960283043397640) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626131) (lf 3195235) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258007) (lf 100066027552796) (lf 65424633258007) (lf 65424633258007)) (node (lf 53331750412365) (lf 74772696489992) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307833233580) (lf 9002947934765865107470) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12953313425) (lf 13087522846) (lf 12953313425) (lf 12953313425)) (node (lf 2056371) (lf 109963377180726) (lf 2056371) (lf 2056371)) (node (lf 65426915254343) (lf 1130538757407031332) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386390070) (lf 114360215797796) (lf 13798732086116386390070) (lf 13798732086116386390070))))) (node (node (node (node (lf 1597573) (lf 9372058511608756486326) (lf 134151559610406) (lf 1597573)) (node (lf 1466531) (lf 13422362691) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 13690847308) (lf 12684992669) (lf 12684992669)) (node (lf 53332287348821) (lf 15570526312) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 11476770955) (lf 3211535) (lf 8781587035567761784900) (lf 11476770955)) (node (lf 1044936279962468516) (lf 954870335063883822) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8412670172895966150788) (lf 8265105202209998159902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 5460875831733246869512) (lf 1843297) (lf 1843297))) (node (node (lf 783713206245908618) (lf 3293509) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12148170899) (lf 117657408552976) (lf 12148170899) (lf 12148170899)) (node (lf 1053954476615417994) (lf 7822320307239519846454) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040927463) (lf 9395961868) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985488019) (lf 3162487) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 123155906297886) (lf 135801968320663) (lf 135801968320663)) (node (lf 114912724066449) (lf 1130493675953225742) (lf 114912724066449) (lf 114912724066449)) (node (lf 131407344877742) (lf 101165002326036) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630683653) (lf 208914994790460) (lf 135252279214136) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 15033172003) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 6346436651858344083484) (lf 12819292335) (lf 12819292335)) (node (lf 1810635) (lf 1098979474550980664) (lf 1810635) (lf 1810635))) (node (node (lf 42333143932933) (lf 3359007) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 900827140072210486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126458200121538) (lf 8265006128515753967656) (lf 126458200121538) (lf 126458200121538)) (node (lf 1892581) (lf 114358336749576) (lf 1892581) (lf 1892581))) (node (node (lf 9731956877) (lf 3408207) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 9371702673355143708688) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886871693) (lf 1144024264971239496) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257833) (lf 1044912086343942156) (lf 15638257833) (lf 15638257833))) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (node (lf 101717107974313) (lf 105564659515436) (lf 101717107974313) (lf 101717107974313)) (node (lf 8929188018558074372242) (lf 1130531059751780372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 7231862349700968775702) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617319431) (lf 2089185) (lf 15570108504) (lf 2617319431)) (node (lf 100617059377319) (lf 1008895937198424092) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559225) (lf 8265060165114212745244) (lf 12953559225) (lf 12953559225)) (node (lf 794717) (lf 108862053744710) (lf 794717) (lf 794717))) (node (node (lf 112711552868493) (lf 3162411) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 1144024269602144328) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933166948361) (lf 7822284272944942678060) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 8707754990291166740488) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013723795) (lf 3391835) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 7822284257551779889168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535523106831) (lf 1130485978969063432) (lf 44535523106831) (lf 44535523106831)) (node (lf 893035) (lf 9530179598) (lf 893035) (lf 893035))) (node (node (lf 10551960982613777399822) (lf 878297594512916496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11584834534455200006170) (lf 123156980039726) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 134705007206549) (lf 1130494776941264932) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662517) (lf 7674737329858134196246) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 9740205152083120300038) (lf 3375365) (lf 8707800052675719594040) (lf 9740205152083120300038)) (node (lf 31338833158153) (lf 954870334661230632) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 8264952079822667284510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338135) (lf 138004547862616) (lf 6510338135) (lf 6510338135))) (node (node (lf 43433863553039) (lf 3359035) (lf 43433863553039) (lf 43433863553039)) (node (lf 96218744414351) (lf 1008923977362178134) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595131529) (lf 963865983540903982) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 6789041407241773760524) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670533) (lf 3424615) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 10469621788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436465225) (lf 1130531058946473992) (lf 5436465225) (lf 5436465225)) (node (lf 130307430383788) (lf 1098956382189322254) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 15100780689) (lf 11677319203) (lf 15100780689) (lf 15100780689)) (node (lf 9224227824150015983770) (lf 117659958689846) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 65426781003799) (lf 1130504672680280102) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783987) (lf 130852890460196) (lf 17114783987) (lf 17114783987)))))) (node (node (node (node (node (lf 155653) (lf 17114783927) (lf 882795692824231972) (lf 155653)) (node (lf 123158188507292) (lf 12080930868) (lf 123158188507292) (lf 123158188507292)) (node (lf 4094074925) (lf 12885540928) (lf 4094074925) (lf 4094074925)) (node (lf 118211661586583) (lf 12349300792) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110512261177481) (lf 3547567) (lf 8781695115361749106744) (lf 110512261177481)) (node (lf 101716168335525) (lf 900827139401121836) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713432342661) (lf 9371765731446508404766) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604055) (lf 1130534363923857512) (lf 8523604055) (lf 8523604055))) (node (node (lf 43432789794823) (lf 3375425) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403384938639) (lf 86871082516496) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 8265006135112823734324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449944167) (lf 7674512144379207122956) (lf 7449944167) (lf 7449944167))) (node (node (lf 954862087519248530) (lf 3342697) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091751) (lf 92369580261406) (lf 105015777091751) (lf 105015777091751)) (node (lf 53331750395977) (lf 1130484879725854732) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927727) (lf 9002686729286012026900) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1597587) (lf 2023609) (lf 7305793449980110340134) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 13691805772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 14227767374) (lf 4362592287) (lf 4362592287)) (node (lf 1549287205854937160) (lf 15973179502) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 7453250302387237781643) (lf 3522833) (lf 936857580050448454) (lf 7453250302387237781643)) (node (lf 1400875) (lf 918841538447507508) (lf 1400875) (lf 1400875)) (node (lf 47834057990151) (lf 9371720700947792756776) (lf 47834057990151) (lf 47834057990151)) (node (lf 1585320401323098192) (lf 81372987424776) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1187857) (lf 3260743) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 702640711941718032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388872717) (lf 8265096208204882935862) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 135249326424076) (lf 16040911047) (lf 16040911047))) (node (node (lf 117658348609682) (lf 3342711) (lf 117658348609682) (lf 117658348609682)) (node (lf 9076653869361651826838) (lf 100066832859176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159329702032) (lf 1130485979774369812) (lf 123159329702032) (lf 123159329702032)) (node (lf 7449976913) (lf 7674674278363839266836) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 11074084997) (lf 1720444884563640414) (lf 114362497499206) (lf 11074084997)) (node (lf 1368103) (lf 17046986878) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 8264916049926136627228) (lf 17114325151) (lf 17114325151)) (node (lf 2056415) (lf 1130512371275055172) (lf 2056415) (lf 2056415))) (node (node (lf 86321394720907) (lf 3178789) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 954868679756505152) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 8265060171711282511912) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 134149546344456) (lf 1925351) (lf 1925351))) (node (node (lf 9731940489) (lf 3293523) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447589) (lf 9371729694952907980816) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306155323533) (lf 1008918473160114252) (lf 130306155323533) (lf 130306155323533)) (node (lf 1049465172316979368) (lf 6051207674188580175886) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10537312397) (lf 3506559) (lf 10537312397) (lf 10537312397)) (node (lf 106115288703145) (lf 117659287601196) (lf 106115288703145) (lf 106115288703145)) (node (lf 64327403610181) (lf 10403102742) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 101165136543766) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617434119) (lf 3162371) (lf 129757942218856) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 819744752982736926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 8265096193911231774748) (lf 581699) (lf 581699)) (node (lf 761933) (lf 1130537660177088582) (lf 761933) (lf 761933))) (node (node (lf 6346382602072256233604) (lf 3359023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 1008918477656555596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57730333745161) (lf 8265096202707324796972) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 8781587002582412951560) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004465171) (lf 3375457) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508531) (lf 7822338300747308433424) (lf 65424767508531) (lf 65424767508531)) (node (lf 61028197523471) (lf 1130504670667014152) (lf 61028197523471) (lf 61028197523471)) (node (lf 892973) (lf 7674674275065304383502) (lf 892973) (lf 892973))) (node (node (lf 12819095695) (lf 954870333050617872) (lf 12819095695) (lf 12819095695)) (node (lf 2056381) (lf 112162266251316) (lf 2056381) (lf 2056381)) (node (lf 1098995421161226388) (lf 1130504672546062372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134705544077493) (lf 7231871364596804927524) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 548871) (lf 140204310421719) (lf 107763280150566) (lf 548871)) (node (lf 303139) (lf 12214362166) (lf 303139) (lf 303139)) (node (lf 499757) (lf 139650862661696) (lf 499757) (lf 499757)) (node (lf 135804116066455) (lf 13288128539) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 109962438189188) (lf 3227913) (lf 8560181070686570725444) (lf 109962438189188)) (node (lf 128105521160359) (lf 107213927071788) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377247941) (lf 7896125284738862252062) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 1130537662727225452) (lf 8523603999) (lf 8523603999))) (node (node (lf 81605370723237347941498886) (lf 3506497) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071961176664260750) (lf 98965710602256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5302231115) (lf 9371846808334429126708) (lf 5302231115) (lf 5302231115)) (node (lf 7986864231) (lf 6125057699778824273932) (lf 7986864231) (lf 7986864231))) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 100066161770526) (lf 135802102669463) (lf 135802102669463)) (node (lf 5436448785) (lf 1130504670935449612) (lf 5436448785) (lf 5436448785)) (node (lf 69826438324303) (lf 8707601874500905631764) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 1409359877) (lf 16443580601) (lf 108863999754296) (lf 1409359877)) (node (lf 99517145063557) (lf 14227767331) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341879) (lf 117661971955796) (lf 8523341879) (lf 8523341879)) (node (lf 761931) (lf 16510050422) (lf 761931) (lf 761931))) (node (node (lf 42333143932939) (lf 3277079) (lf 1044943972181147718) (lf 42333143932939)) (node (lf 90068884478223274941366282) (lf 963877534721294388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 8264925063722461151272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305041) (lf 82472499068936) (lf 15101305041) (lf 15101305041))) (node (node (lf 44531361882121) (lf 3244363) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 7822131135164449013776) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344237589254090412032012) (lf 954868679756595264) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 8560172032700990390284) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 11274928168) (lf 31339772813353) (lf 31339772813353)) (node (lf 102158438002440724053245970) (lf 10403086356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 202317522370664) (lf 8560226080294565445652) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 13221601413) (lf 14093884494345342271550) (lf 135253218738246) (lf 13221601413)) (node (lf 30239724199943) (lf 878300893853155356) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 8264952078723155656732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728667) (lf 138001863344196) (lf 1728667) (lf 1728667))) (node (node (lf 112710479093899) (lf 3326245) (lf 112710479093899) (lf 112710479093899)) (node (lf 11068532865973856059404) (lf 1144021520621748288) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745223) (lf 7822203208151649861676) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 7305793433487435923464) (lf 1990891) (lf 1990891))) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 8264952072126085890064) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898132676) (lf 1008923970718318670) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 7231862345302922264590) (lf 16040960235) (lf 16040960235))) (node (node (lf 14832345229) (lf 117660831105059) (lf 14832345229) (lf 14832345229)) (node (lf 864792845495992488) (lf 100067235512366) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 64327135043605) (lf 1130511268676403222) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 10067050518) (lf 2007157) (lf 2007157)))) (node (node (node (lf 22541129293831) (lf 3227907) (lf 134156257230956) (lf 22541129293831)) (node (lf 1384489) (lf 954870333990141982) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 6420223629252828135454) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 1044949473161969744) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046286980775231620) (lf 3391797) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810447) (lf 117660831105102) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595147973) (lf 8264961095818015064110) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1062924286098604040) (lf 15906709733) (lf 15906709733))) (node (node (lf 10182981046450943836164) (lf 3514795) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424767508503) (lf 94568469331996) (lf 65424767508503) (lf 65424767508503)) (node (lf 100949364644900102929465358) (lf 1130512367248523272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307900154029) (lf 936826793724870670) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671595665) (lf 13087506460) (lf 10671595665) (lf 10671595665)) (node (lf 2056383) (lf 123157382692916) (lf 2056383) (lf 2056383)) (node (lf 48934106587207) (lf 1130533259848810532) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975031351) (lf 101166076067876) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1138821) (lf 140204310323383) (lf 127554489745446) (lf 1138821)) (node (lf 1351843) (lf 12885450816) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 117661166649416) (lf 12953559197) (lf 12953559197)) (node (lf 1108003719927611542) (lf 16846028880) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 2885804043) (lf 3178765) (lf 9076689904751377694788) (lf 2885804043)) (node (lf 128104447385737) (lf 1008913530458210348) (lf 128104447385737) (lf 128104447385737)) (node (lf 7822338331541218279556) (lf 1008893184392675358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587351) (lf 630578720528236552) (lf 17114587351) (lf 17114587351))) (node (node (lf 96216999387275) (lf 3195205) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691421747) (lf 112159850332176) (lf 3691421747) (lf 3691421747)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 9076536751577721241612) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832446984199) (lf 3195253) (lf 47832446984199) (lf 47832446984199)) (node (lf 105015642742935) (lf 10603839518) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223377) (lf 1130537656284774412) (lf 6510223377) (lf 6510223377)) (node (lf 140203773452463) (lf 8560036929110215540756) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 2483134469) (lf 2056435) (lf 129754720993336) (lf 2483134469)) (node (lf 125906229502117) (lf 14362632278) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 139652339056726) (lf 12953575607) (lf 12953575607)) (node (lf 12765570287955020955674) (lf 138001058037816) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 42333143965709) (lf 3473693) (lf 1098992666073038928) (lf 42333143965709)) (node (lf 11745452171) (lf 1144013272338382900) (lf 11745452171) (lf 11745452171)) (node (lf 117661167575234) (lf 7896017203845363302440) (lf 117661167575234) (lf 117661167575234)) (node (lf 942181) (lf 101164197019656) (lf 942181) (lf 942181))) (node (node (lf 1225023080250851336) (lf 3457357) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64325255864341) (lf 7379454313390888255504) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724082829) (lf 8265096213702441074752) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047028777) (lf 8707800028486463782924) (lf 7047028777) (lf 7047028777))) (node (node (lf 1302683) (lf 3473789) (lf 1302683) (lf 1302683)) (node (lf 1405154423445291048) (lf 95669054717996) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 16309215443) (lf 1130511268542185492) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 9003074038853966594068) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7231862348606289805445) (lf 17114718431) (lf 130855843250256) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 918841536836894748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575609) (lf 8265006121918684200988) (lf 12953575609) (lf 12953575609)) (node (lf 1810525) (lf 1130538759554515012) (lf 1810525) (lf 1810525))) (node (node (lf 112709673787525) (lf 3309863) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460010125) (lf 954873077803057187) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874309) (lf 7379517379178834346028) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 7674737322161552801800) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 3293529) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 8264961079325340647440) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854107422429315212) (lf 2056219) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 107761669537806) (lf 16040943787) (lf 16040943787))) (node (node (lf 10551816850382935736334) (lf 878287698908119056) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516139) (lf 11677581358) (lf 516139) (lf 516139)) (node (lf 134704470319253) (lf 1130533258909286422) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852433461) (lf 134150485868566) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 7674728341350577111096) (lf 9740205138888510980100)) (node (lf 31338833174537) (lf 878301994170105896) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 7895990176750040891422) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 1130537660848177232) (lf 14832738461) (lf 14832738461))) (node (node (lf 43431850270727) (lf 3277113) (lf 43431850270727) (lf 43431850270727)) (node (lf 11142328842320922066958) (lf 963886881576763476) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128106595147913) (lf 7896107279136445759534) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 9003056017858387312648) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670547) (lf 3228003) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 105563585773596) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436465229) (lf 85221278679048) (lf 5436465229) (lf 5436465229)) (node (lf 1067481769849749676) (lf 9076734911060837531662) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15100797073) (lf 11275624488) (lf 15100797073) (lf 15100797073)) (node (lf 1400987) (lf 112162400469046) (lf 1400987) (lf 1400987)) (node (lf 48934106488855) (lf 11141341222) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386258998) (lf 11006574628) (lf 13798732086116386258998) (lf 13798732086116386258998))))) (node (node (node (node (lf 1204363) (lf 2023669) (lf 135251071254566) (lf 1204363)) (node (lf 1351717) (lf 13423370312) (lf 1351717) (lf 1351717)) (node (lf 864795044384964764) (lf 116561923440716) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 48934106603593) (lf 16846225512) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 13624254603) (lf 3244303) (lf 9076734940747651481668) (lf 13624254603)) (node (lf 1044928033423917192) (lf 1008913530592428078) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630279) (lf 9371954882630858309662) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 78074452492296) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 86871083442314) (lf 3342661) (lf 86871083442314) (lf 86871083442314)) (node (lf 16308936883) (lf 123154966773776) (lf 16308936883) (lf 16308936883)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 127552744914956) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171532435) (lf 3211639) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 139648580960286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556881) (lf 747682759824424974) (lf 123709085556881) (lf 123709085556881)) (node (lf 139654017663150) (lf 114359142055956) (lf 139654017663150) (lf 139654017663150)))) (node (node (node (lf 4630814725) (lf 208914994659388) (lf 108864805060676) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 15033720928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 7084306414808068325404) (lf 12819292319) (lf 12819292319)) (node (lf 2056413) (lf 1130537659237564472) (lf 2056413) (lf 2056413))) (node (node (lf 42334217805837) (lf 3408159) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 954870335600754742) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7822320299542938452008) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 9127526408) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059469) (lf 3457359) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740181) (lf 7084324422609508073488) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510062301381) (lf 7896161336625625464904) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608430249) (lf 6051198666989325418510) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10478164980977407000588) (lf 3383707) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12416639157) (lf 109962706092076) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 1130537656821645332) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 7305649325995941199894) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 4764803079) (lf 2089153) (lf 15838576728) (lf 4764803079)) (node (lf 127005338443943) (lf 1008913529384468508) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581245) (lf 9371864809538799108124) (lf 1581245) (lf 1581245)) (node (lf 6510321693) (lf 138001997561926) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049477) (lf 3244331) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 112163272900684) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259970569) (lf 8265006130714777223212) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 9002902895471056437256) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161207443) (lf 3473755) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 8265006115321614434320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 61028331806735) (lf 1130493675550572552) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742797) (lf 127552879132686) (lf 7315742797) (lf 7315742797))) (node (node (lf 86441664369572064459407374) (lf 900809545336029200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 139649654702126) (lf 1564861) (lf 1564861)) (node (lf 134704470204565) (lf 11006148635) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 936831191771381782) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 9740205152083120300036) (lf 3416479) (lf 8781587028970692018232) (lf 9740205152083120300036)) (node (lf 57728185999397) (lf 963877533915988008) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 9371756724247253647390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338127) (lf 138004682096728) (lf 6510338127) (lf 6510338127))) (node (node (lf 25840603750411) (lf 3391803) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971431) (lf 1144031966183538774) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 1008901980485697582) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 9076437672385918910476) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136348821) (lf 3178857) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 116558702215196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 44535523123217) (lf 1130533257969762312) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 6051207677487115059220) (lf 1957999) (lf 1957999))) (node (node (lf 15101075613) (lf 11678277678) (lf 15101075613) (lf 15101075613)) (node (lf 4362575925) (lf 123157516910646) (lf 4362575925) (lf 4362575925)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 134151425392676) (lf 16577880279) (lf 16577880279)))))) (node (node (node (node (node (lf 90119) (lf 16577781975) (lf 9076680879959936892964) (lf 90119)) (node (lf 1008911880251736208) (lf 12080144436) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4094074909) (lf 116561118134336) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164759) (lf 16845832248) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 92368641532036) (lf 3383707) (lf 8781713129760258621496) (lf 92368641532036)) (node (lf 92919941079177) (lf 918828892922937388) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 864777995108745246) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376054815) (lf 1130537662458789992) (lf 6376054815) (lf 6376054815))) (node (node (lf 43433863536647) (lf 3408193) (lf 43433863536647) (lf 43433863536647)) (node (lf 855780147877691534) (lf 92368640737296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1044949476249747592) (lf 7822320306140008218676) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986815079) (lf 8559955859918876213260) (lf 7986815079) (lf 7986815079))) (node (node (lf 954862087049461892) (lf 3285391) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 94568603549726) (lf 105015777091735) (lf 105015777091735)) (node (lf 5436448841) (lf 1130485979237498892) (lf 5436448841) (lf 5436448841)) (node (lf 8523735119) (lf 9076473705580984451092) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 873787397950750852) (lf 16577798329) (lf 7674728331454972461094) (lf 873787397950750852)) (node (lf 99517413531813) (lf 1335374) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 14362001486) (lf 8523358271) (lf 8523358271)) (node (lf 1549291054346977352) (lf 16846274670) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 1155085) (lf 3195157) (lf 8560226107782356140102) (lf 1155085)) (node (lf 3154485291) (lf 98966985883700) (lf 3154485291) (lf 3154485291)) (node (lf 56630151012359) (lf 7379481348182792060968) (lf 56630151012359) (lf 56630151012359)) (node (lf 15101321425) (lf 7674512142180183867400) (lf 15101321425) (lf 15101321425))) (node (node (lf 9346855575561) (lf 3293511) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 6420178585559972954128) (lf 1482805) (lf 1482805)) (node (lf 59928820162573) (lf 9371954895824997842998) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 7674674273965792755724) (lf 16040911015) (lf 16040911015))) (node (node (lf 117659959222418) (lf 3449251) (lf 117659959222418) (lf 117659959222418)) (node (lf 9076653868811560468630) (lf 105564391079976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008921229187940496) (lf 1130493676355878932) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449944145) (lf 8707691946493453205524) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 13221568645) (lf 1720444884563640382) (lf 13288276038) (lf 13221568645)) (node (lf 30239724216359) (lf 17046683715) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 7822203199355556839452) (lf 1581121) (lf 1581121)) (node (lf 1826971) (lf 936856485035114564) (lf 1826971) (lf 1826971))) (node (node (lf 95117487743115) (lf 3195173) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068316684945203691532) (lf 954870336271843392) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933703852103) (lf 1008898681950814248) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 135249057988616) (lf 1990887) (lf 1990887))) (node (node (lf 114908697043081) (lf 3342675) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447573) (lf 6715425569931664982032) (lf 103916265447573) (lf 103916265447573)) (node (lf 130306960629957) (lf 8265096220299510841420) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 82472901722126) (lf 1925227) (lf 1925227))) (node (node (lf 12684861589) (lf 3539327) (lf 12684861589) (lf 12684861589)) (node (lf 12953526453) (lf 123156845821996) (lf 12953526453) (lf 12953526453)) (node (lf 48933972254741) (lf 16845553686) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 107762206408726) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 130857453863016) (lf 4764917767)) (node (lf 1035923583082487970) (lf 878307491057238046) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 614467) (lf 9371900838335818137628) (lf 614467) (lf 614467)) (node (lf 6241755165) (lf 1130538759688732742) (lf 6241755165) (lf 6241755165))) (node (node (lf 7526974222789667537028) (lf 3457327) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1008918479804039244) (lf 1433647) (lf 1433647)) (node (lf 99135164195684672269221896) (lf 9371900847131911159852) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 9002947931467330224136) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 3408225) (lf 46731190509587) (lf 46731190509587)) (node (lf 65425170178103) (lf 1143993478645661712) (lf 65425170178103) (lf 65425170178103)) (node (lf 100949364644900102929465414) (lf 882790748243132424) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 7674728318260832927758) (lf 7315497005) (lf 7315497005))) (node (node (lf 14966579343) (lf 1008913528579162128) (lf 14966579343) (lf 14966579343)) (node (lf 1564851) (lf 12080234548) (lf 1564851) (lf 1564851)) (node (lf 9003002017000365523092) (lf 891802896575283236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 747687704002871332) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 155659) (lf 140204310421687) (lf 108862791794726) (lf 155659)) (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 499741) (lf 112163608428616) (lf 499741) (lf 499741)) (node (lf 1108007568553951430) (lf 13288824902) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 109962438246537) (lf 3260681) (lf 8707755023276515573828) (lf 109962438246537)) (node (lf 128104447402121) (lf 954870334929666092) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747289221) (lf 8265060166213724373022) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321431) (lf 76974940848136) (lf 15101321431) (lf 15101321431))) (node (node (lf 81605370723245044590043146) (lf 3522881) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1071961176664227982) (lf 100065222246416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7181295691) (lf 1008905279020580916) (lf 7181295691) (lf 7181295691)) (node (lf 7449927751) (lf 90169349013516) (lf 7449927751) (lf 7449927751))) (node (node (lf 47830836371475) (lf 3482023) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 105563719991326) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510223433) (lf 85221547114508) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291535) (lf 9076536755975767752724) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 2483101701) (lf 1908921) (lf 114361557975096) (lf 2483101701)) (node (lf 125906229469349) (lf 14228414548) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 123159530176596) (lf 4228243487) (lf 4228243487)) (node (lf 761883) (lf 16846340214) (lf 761883) (lf 761883))) (node (node (lf 15944059559941) (lf 3326231) (lf 1044949469739286608) (lf 15944059559941)) (node (lf 11745468587) (lf 1008905279020367907) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 6715425583125804515368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843421) (lf 90169080578056) (lf 1843421) (lf 1843421))) (node (node (lf 1224988445433233416) (lf 3293515) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412501) (lf 9371657637358869921808) (lf 64324987412501) (lf 64324987412501)) (node (lf 100344827939109294114947084) (lf 963875879145553984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 7674737324360576057356) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 237595) (lf 3391869) (lf 237595) (lf 237595)) (node (lf 35737953558569) (lf 116559507521576) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430150867) (lf 16845537300) (lf 14430150867) (lf 14430150867)) (node (lf 202317522370640) (lf 8781587009179482718228) (lf 202317522370640) (lf 202317522370640)))) (node (node (node (lf 11074183301) (lf 17114783983) (lf 13959364688) (lf 11074183301)) (node (lf 56628540203047) (lf 819744752848519196) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028284) (lf 7084369465202851627036) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056395) (lf 1130531062973005892) (lf 2056395) (lf 2056395))) (node (node (lf 112711552835723) (lf 3162407) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532865973856010252) (lf 918844288233209928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933166964745) (lf 8264925065921484406828) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315))) (node (node (lf 1543675923) (lf 3178841) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 7527091316375616405520) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117504253868195217548) (lf 1144031961552699470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 738668410120208398) (lf 15906726091) (lf 15906726091))) (node (node (lf 14832607389) (lf 139651063988259) (lf 14832607389) (lf 14832607389)) (node (lf 516157) (lf 105564793733166) (lf 516157) (lf 516157)) (node (lf 102762974726248130400632852) (lf 1130517865746268182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679253) (lf 127553416003606) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 40133315338247) (lf 3260675) (lf 135255768875116) (lf 40133315338247)) (node (lf 31338833174565) (lf 1008913529518686238) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 756691604051656734) (lf 1663171) (lf 1663171)) (node (lf 15101304989) (lf 1130533262801600592) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980976582788) (lf 3359031) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 123156241842254) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 7822284274044454305838) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1071931485487562760) (lf 16443580645) (lf 16443580645))) (node (node (lf 10182981059645083369476) (lf 3539297) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 100949364644900102929432590) (lf 936833943771676680) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 8560226076996030562318) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12953313437) (lf 10940039198) (lf 12953313437) (lf 12953313437)) (node (lf 1466539) (lf 139650057355316) (lf 1466539) (lf 1466539)) (node (lf 48934106587159) (lf 1130534359360454692) (lf 48934106587159) (lf 48934106587159)) (node (lf 65427854778423) (lf 107763145932836) (lf 65427854778423) (lf 65427854778423))))) (node (node (node (node (lf 1204357) (lf 140204310192311) (lf 129753513033766) (lf 1204357)) (node (lf 1368227) (lf 13087801408) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 123158724870216) (lf 12685058221) (lf 12685058221)) (node (lf 1108007568553853078) (lf 1269848) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 5033287691) (lf 3326221) (lf 936856480538820676) (lf 5033287691)) (node (lf 128105521160329) (lf 819750800632234030) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412634141899923931268) (lf 1144001175227056158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038111) (lf 8559919828922833928200) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938927759) (lf 3227973) (lf 96217938927759) (lf 96217938927759)) (node (lf 7717969971) (lf 9664315408) (lf 7717969971) (lf 7717969971)) (node (lf 13758980235) (lf 7527172402059630149686) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 101164465455116) (lf 6912794663) (lf 6912794663))) (node (node (lf 10256632915856606773254) (lf 3277173) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 116558836432926) (lf 135802505322663) (lf 135802505322663)) (node (lf 101553310987325458780586000) (lf 1130484879860072462) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 139654017663206) (lf 9002758786880050085908) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 4630618117) (lf 2056427) (lf 130854232637496) (lf 4630618117)) (node (lf 125905692565637) (lf 14362001475) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 139653010145376) (lf 12953575599) (lf 12953575599)) (node (lf 1827037) (lf 1130531062167699512) (lf 1827037) (lf 1827037))) (node (node (lf 42334217707533) (lf 3490077) (lf 1107999865461997648) (lf 42334217707533)) (node (lf 15772016811) (lf 864791194952532022) (lf 15772016811) (lf 15772016811)) (node (lf 126457260597442) (lf 8264961092519480180776) (lf 126457260597442) (lf 126457260597442)) (node (lf 942183) (lf 107761266884616) (lf 942183) (lf 942183))) (node (node (lf 1225023080250834952) (lf 3490125) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 756683907470262288) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886871749) (lf 7822338331533634011208) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282128667113555558440) (lf 9002947933666353479692) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1269907) (lf 3506557) (lf 1269907) (lf 1269907)) (node (lf 1405158271937331240) (lf 98967589650476) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 14430134419) (lf 1130512368053829652) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 6125057705276382412822) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1006706695) (lf 17114718399) (lf 134154378182736) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 107212853329948) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 8265042150715703230492) (lf 12953575609) (lf 12953575609)) (node (lf 6510321749) (lf 936857584546742342) (lf 6510321749) (lf 6510321749))) (node (node (lf 95118293082253) (lf 3326247) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 963880284506996808) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 8264961094718503436332) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 891787498916200456) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3342681) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 7379562399781945344016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707854109071898083468) (lf 1130480481410842632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 108861181181966) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10551960965571011592206) (lf 878288798419763216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516123) (lf 116559910174766) (lf 516123) (lf 516123)) (node (lf 134705007206597) (lf 1130537656955863062) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 135249997512726) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 79791760605864921497911300) (lf 3326211) (lf 891813887195267128) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 900812295390167080) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943860034904130) (lf 8264925058224903012382) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1008927826794610844) (lf 127553751547992) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 25840603766799) (lf 3309881) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594852366) (lf 1008922877850550356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 9371846805035894243374) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 5460875833932270125068) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283283) (lf 3309923) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 109961632350236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 44535523155985) (lf 137997836812296) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307833036972) (lf 1044913185855569934) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 15101075615) (lf 11544059948) (lf 15101075615) (lf 15101075615)) (node (lf 2056363) (lf 12214452278) (lf 2056363) (lf 2056363)) (node (lf 65426915254295) (lf 16845684774) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798700558169410289718) (lf 127554355527716) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1335435) (lf 16577896681) (lf 7674674288259443916838) (lf 1335435)) (node (lf 29140078370853) (lf 13690830883) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 53332287348809) (lf 15838576667) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 11476787339) (lf 3408145) (lf 1044942872669519940) (lf 11476787339)) (node (lf 8560118005452542083208) (lf 878307492533633076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 47834058006599) (lf 6641602578033813061672) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457348696) (lf 6789041405042750504968) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95667176464522) (lf 3162439) (lf 95667176464522) (lf 95667176464522)) (node (lf 12282388627) (lf 139647641436176) (lf 12282388627) (lf 12282388627)) (node (lf 42336231399437) (lf 9371846809433940754486) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 129751768203276) (lf 15638257863) (lf 15638257863))) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 94569274638376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159329734856) (lf 10403037198) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017630382) (lf 127553281785876) (lf 139654017630382) (lf 139654017630382)))) (node (node (node (lf 78582687194285503361908741) (lf 208914457788476) (lf 114362363281476) (lf 78582687194285503361908741)) (node (lf 8412490009117514285188) (lf 15033172035) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 7822176177757792567324) (lf 17114325175) (lf 17114325175)) (node (lf 1810587) (lf 1107986673805738040) (lf 1810587) (lf 1810587))) (node (node (lf 81000834017446539126980612) (lf 3473695) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1008906383028650038) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 7896107275837910876200) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 127552476479496) (lf 1990885) (lf 1990885))) (node (node (lf 9731956873) (lf 3539279) (lf 9731956873) (lf 9731956873)) (node (lf 99517816152213) (lf 7084333429808762830864) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306155323589) (lf 8265096218100487585864) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241481) (lf 81373390077966) (lf 15638241481) (lf 15638241481))) (node (node (lf 10478164998020038606868) (lf 3408255) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288719529) (lf 112161729380396) (lf 106115288719529) (lf 106115288719529)) (node (lf 64327403610195) (lf 1130538756333289492) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 9002749780780306956310) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1543626759) (lf 17114603713) (lf 15972810840) (lf 1543626759)) (node (lf 127005875314855) (lf 1144021518205829148) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581241) (lf 954848888547295260) (lf 1581241) (lf 1581241)) (node (lf 6241820749) (lf 1130531063107223622) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093893) (lf 3375405) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 954875276826345507) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333810761) (lf 8265060173910305767468) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258149) (lf 936823495189987336) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161436819) (lf 3490139) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 7527172381168909221904) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 61028197556295) (lf 1130494775062216712) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742765) (lf 129751902421006) (lf 7315742765) (lf 7315742765))) (node (node (lf 10671546511) (lf 900827137522073616) (lf 10671546511) (lf 10671546511)) (node (lf 1548467) (lf 100067638165556) (lf 1548467) (lf 1548467)) (node (lf 1098999269653364932) (lf 11007123492) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 9076734915458884042774) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 9002947957855609290808) (lf 92918464454789)) (node (lf 57727112224777) (lf 783720904101576748) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 7379517371482252951582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523620447) (lf 138005084799064) (lf 8523620447) (lf 8523620447))) (node (node (lf 43432789794827) (lf 3473723) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403384971407) (lf 1144037461594194016) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747652) (lf 8265096203806836424750) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15369543845) (lf 6051198665889813790732) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283269) (lf 3211625) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 117658213859356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223439) (lf 1130534357481406472) (lf 6510223439) (lf 6510223439)) (node (lf 8523735147) (lf 6124994653782087483412) (lf 8523735147) (lf 8523735147))) (node (node (lf 15101075601) (lf 11677491246) (lf 15101075601) (lf 15101075601)) (node (lf 4362575917) (lf 139650191573046) (lf 4362575917) (lf 4362575917)) (node (lf 103367511432038939215151174) (lf 137999850078246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 135250937036836) (lf 16577880247) (lf 16577880247)))))))
set_option maxRecDepth 524288 in
private def p39327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82420a8202a35b1fdc35a8736801704b402d800b235a40428e4c1df034a471e00e811ca35b002c02d8057238e3d42006c00d000246b28e3c00b024a016c0ef9137023a469c00e81a50c1618146fb86532026077c092811d003a06942f5800b00de016c02b86ad040607247c8816d2391467e19083faa33b19c42a9518d8fc620c27b1c319073d3d860288186929b100c227400b801604b4036812500ae3d644a691b9072a0e6c396830504b63d824a9c9a912f921c643889530c493d8682a846d09762eb43058787039e2eca4a6c00b025a015c8e348598366253228fc155034d12d61ff90c6839f20cc42c400b824a015c0e78da11b3e002c25a8f548017015c0e7872d00da01bc23691a3097618340058f62839f1cb4236812500ae077c8dc91a7233a468c25d82fb060213ac30586050a3e382c32986ad22c20e3c0e7820291eb261c47a451f8e5a11b425d860d234613ac09291b9236a077c8d3812d00da01bc053805900ba015c7b0825b175a2e140d8868b03ae22fc440893d0ad2147c5d591630406467c8c651cd88d6085402980268b4316bc32944b589d611b48d184b50d761b1430586050b42194c298851b002a125a2d0c6ad0a7a16828e5c4ed23654726236900d1bea3d446fb84eb03be04748d391a3096a005435d860b0c0a125c24c86710ca5471e09291611eb144fe15782da93330024000913e914f26ac453487590ea26628e2c8c712fd470e37f8053092d470633a820aa37f258c48d51bd83be46ee0d1801d023505b62e38009000205b289fc16f227e1892463c9ab118d46e60ef8120839f073c1fd51b787562e8a8dac4f123671c7c8d151b18b8e304a8a1c0591f9e016c7e182171b8e01ac1519143009e16f42e28fd506aa1bf412181870316106c8d7c15707f546262e391429ec304b4036806f024a016c02e805722c23d5c7a8846d0e5a468c25d860d1ec63d64005c00d001600042788f5b1eba1b743839189016e1cdc4bf886b118e2454110847d1e9616f42e385c51e7e3d840aa9191809e0d540c3516183be4642466c7050dba002c00091610e6e02dc4c2822110f321e446640a5837202928a1c00d00021b743829142a35b1b748a1c737227211f20b6c625228625444d580b5114e05b28d5c98712a546a63e18324a34f028408e494d8ca60f940e848bb929a22ea8d2c46d0969468e23684b6a31b19d40d9851d08da13c425d860b0c1a18143298517023a46328c2cfc908da46128d0c7250e5a0c228cbc217232d460e2369182a33f38748c48e2ea33b44dc6cf519b86821bf43e187e6a33308a4013519784d21c843968504a2ef45dc45d51958efa0c328c9d153117d221e44388baa32304748c7c01d034543a6874893ca31b3d748c48f62a3171d343cb51898e0e44ea8c3c83304d61c9c3958858a30b3f247e191838e5a12da8c0c72b04d145fe10b826aa2fb056c0d1517b82aa068a8bccb8f03e22dd249cc93922ef26f44b2517582f605d40135173855e0c328b8c6710bc145be394916d88da12ea8b5c1f703fa2da28b4d1510d41459e236872d0975459610b872d04d5458e33685990a9d4586382913aa2bf0f2c5d9515d937a24e2454c9871151456e336854ea27f44fc4535159935624528abc72d04d1252e4de894aa2ab22cc4b35153910224f2470c9b111c1221e44389650d41454686f8966929b26f44d6487f90fe25328a7cb9d229b30340f78b82a297246c4b188caa293104c88b51478eb21eca8a2c7430a11450e006800108f218948a0c915227f26ac4a8513d855e443289dc00d00021b7423d8737227324544d5897ea26f06d40dc811ca26b1d343b949bb93761eba899c7230f2d44c61578308a25f0abc3b7822b05b917562ea8652a25b1b1c3668796a2571aec35e8796a25322dc4db5127814e44963ac9116a2471ec44ddc9bb137a2622890c17f091e17a288fd1050eca26d43d7898d91022632882c40b2209447686989aca2371a243c38844a233086410d83faa22f0abc17050c78f0e431a88ac5170ca543de21090f6a22722044508132a223241c459c9b11165443e87d844a9147243409988839106228a46dc417055e089c886854505b9219e43388db05594436113841705b523b64d888ec93bf11bc238865293bb277c4ee8026a21714d4329510982c61f342f151078eca0b32882c66922071d9441f5101863243fe157841707f543f60d78669037d43ee86f8906a19710343b287af1312262c443887d127226bc41f862b219543e620b82e0a1ef0c541bd50f58cd220f2879c6fb093143c6462879f9352233a3cec79d0d8a1e7a877c0f921ad43b64e3890f88962216442890e91d72214475497190ce25c435c50eba1ce212a874c98f1385439e4e188e7931e239a472c9bd11c943960aa8026a1c716bc2f150e18f5e20fc4c590df936226ba86ec1b1084a113c0ed90db920a43664de88baa1af1a2c0d887870866212c0ed90d5938a23064b688c0a1a726f44dd50d1814e0b82867c3df073d43364dd89c3110e22044d6893d107e432e316856ca193105c16e50c7884e1a2442590c5889e430e4dd89bd120922de44188b6913f06bc05981c1026622cc4d8889ea18315fc229c67d0d41114622983cf08a142fe0d7865d080206fa85ec1b10d0210940ec50bb8f161ec2352c5150a991a8e352862b0d45) (ReplayFast.packedGroup 6 0x159425652c986d249ea963c043011112de236871f09ea12da962c21722ad4b0e03e87b70fee4a1c46b52c190160e8a2f4c043010d17962f286390bd14a9603492a4a57f104c16d52bd915e240c4ab52bb9016185224cc46b09314ae625692b7821a4ad644e8922a5671af43cd52b18c92190c30752af80824ab60a28086a55701040a28088915726a445552a986d2095a94ac46b009a4a5248dc92712361fda953c347067a0fea952d27324d601f6107807c922b24542e389ab12a218a2951c14f03314a860e28200a53f077c08e529d8d921b2c013529b88ca0dd492c927b24d749ac493529983be483a94bc46d0dda013427692958a96125a949c5490a72194a948c6030ca54a3e173811ea51b071402480e6a5171fec36a439780ba49ca1c8c391072e0fea944c4ed0e894a1e48189a4934726ac4b986b89237258c4d14269842e09a243ac8751235266e4d4899aa417083c02d807d8e2a482a03dc07b000201f2942c38b04d14a0e231803108f94a063a6879aa4ff1c6c3cd51fd8bd60d8c0d347f9856e0fea3fad1fd12291ade3fc86b70fe949f60189264a4f7083c38b825682db1c840b65279924e49ac12a5277829a069a93ac1c5009203ba939c4650e2617cc2575271853e2ea2937c1c5041549b68ac8920a4d7258c46a52698db21cda3d0c72310361b343d052678e6e479c4be526588c61b9c2e2847c935f077c0d4461788da13bc4d746158c2a190430b52638b5e184a930c7bf0df61b5292fc5c708f943ce23590f2a4bb01240e29214a4a30dd4928525b8bea305292cc7130bfa12ba92bd23f00ba260c03c889192c622421d2c72909710e8e1d183e7074949560208139244d475610691d4a4a3083c92848d391a622764cf889ca4a7005c0d152518e16019412b44b388da12ca456c98711590d86116817f06bb0d841ef835ca49f1a5c309524d8d721fc44b989ab1339492e10a804b0475492621286812285491e1d683b117e13c8607c80fb18d93c760aa81808ef73c7478c87a71e411dde3bd86bd0eed49162cc866d0aad490e33280b723521dac1669241936a238e4c788e2a47f1c2439b523d854e0bda91dc6ff048548e61cd838d0535174e2e98652a46f0264072426b887a1104135523588d61bfc121817302fa009c066849aa46710ec1ce523182aa0692917c583245d41e683c907d0f4641ea917c0fb0f163dc2859c5830b2a16346a250b1a16642bc3d190b0a1d743ac17b522d8dee44d2110c20d006a0b14110522b82aa061a914c17d06b5489e04c80e8a44b414c82a87a320a1488e10b92218e5609aa90fc43722e5487608f82b101320b8a90dc46b0cd619b424d490187b62444480437b86f648664e088f1934e23c290bc2dd05ca0ac407352158132039a909c1b90366039a908c5b10f95265649089ab1329483e04c811ca41b08641588026a3f301748fc520b86d6095a904c717095b1194256520788ca01a425749979192261c4cb520586320fea901c0510305480610b87270da947fe3cf8888a3fb26ac44551fb8f3e25f24a0d1e7128147e623284ad23ef01dc8fac91f135222228f9c2af060d38f62ad8b60966f15fc2ca8b369b7b38f41988dbc9293269c4a449af808e12623e2c6d5106a1f14329487d935e21f48f8c9670d3d47be200844ca3db100c41d51eb8cb620e223dc46308f53c0e01a803d1e0547a623284a8a3cf26a448f51e58c7e19442a751e3841a08828f0c0890545477e58d8b0f03262c128eec40910751f0641a87c0a3b7118c36e84d508f547663cd91d7855e0fea3e0c7c10ca5475619886df0072088a8e9c6dd09b21cda077c155030503ae075801501dd450e8a1869ea3a319c4240854ea39f06c4217810903b52536211894ca35310343b5883ea313100c32d867b230b1a848a1c44f227725ac4b6890c9fab195c310869c9f9f19943b190e0831706bc34f85c9037d06160c2801703153f1e10a80450dfa0d2c148824090d7007434b811c90d3004c43588689f031d4c28d4f578d423d1e4258e0da1a6259225dc46d0c1a1ca425d48cd8886073a20ac6f109250a3637982890e8905b610b8389051a09a2036c6df0441002e02c805d00163f24005812d00b23f2c005805900b601b47e1406f8f361d34171406d80da1cb410b846d001601bc092805900b6017402b8f47230a3f4c25d84eb060a17ac7e68fc722ca099c090811f02da079c00a801d1f0210541c583bb119a184a20ac00b00b201bc7e685eb02da3e0402b8f47024a0c1408f809f003a005409081e703ca371c6e28415038e38341c883fa882b105440b879c9c1b0e843098319119b16bc0c344158742184c18c85af031101b6396821708da002c092805900b6017402b8f47230a46d425d84eb1f9e17ac7e68fc7082a048408f8267013e002c02c806f00da3f3c8c48f8100ae3d1c0f28dc5119a3ee41429142882b002c02c80571e8e01b403782fb06021c146e38dc5042e44ec00688cd02da14a42e28fb91f023f447ea804f06aa1bd4120824304b60b5c1fd81572351002e096805d00161054822493d8ba2175c329441580b60174005900f0016017402b8f57024a002c096806d00de016402e80571c1e384470684149103027c17d811a882b077c8dc916105f60c041c7825b07f62ea45c28bad0d16075c45f8881127a15a42868bab0b32)) (q (ReplayFast.packedGroup 6 0x3fcc79e91869e933ffc7a2c81d1ff93cf614d826d097a3cf47a58fb91fc201843858ff10ab64b2c4c7923523ce3fec4be873724d21b5c36e8ff91fde1d349724f3d810609b425e84ef263a3d147a48f4f1e9a1c2c36e92871e7a055428f83630776095c0c385bd00194c761368fe11fea3fbc38580610dba4a1c12b83631f72147c7c54bfb86da17dc5fd531b8cda15327f5c81d1fd52266086889908f13ef67de8fbb1e12156c03180910a4a4a6e94d810ca63305dc0b053178db61cda8d6c03723594c56373847ca6273fd42fb8ffea6230f741d3486d90da0432987c0470de2125a985c31906b14c2618d8160a1ef43dc7f6486d913a21b297cc67125931784954c6490a9d49661478744a1e73c242fa8f129f8317748794de98d3207aa6f3c5170149226e6f38de90ca51ace1b4836b1f81042e2ad806324d6042c8c0872104ce0b9c088889b113a456449184ad0d661c4c8038f151e1b149423d410b80c6156c7868fe524b20244085929b913622748ac892308f649de35984aca4d7018c9658923113a042c930c0911e1d496e0948f0ea4b33c342928fe4a46b3f8492c92351f160d8c28f5259a61611947a58fe11e1e083c9049235012200cc494836324ee21da92bd0d903b1490e38484aca46b4824935923aa30f3fcc8d291871fe63fc42638ff4a35b14948ed5187a34a30447f8855b1e9545e60fa8beca2d700cc4345121818a009a883c3631035234e08688d304a943de7fb82771fc126f63938266936322a400949a98e3e12ca0c5c65d0315269e4ef92a89343134492b499f842a48d244fc40b113d263e38791ac930f133c92d497b881a490a4bcc217230d25de206910692eb11ac984496d899a4ba238ac36b0e2925ae235926092c701a494d496188ca4962106c069259101b6106806c92bf45ac8bc495d8ce244820dfc1af037d07560d881d483b706c40ed4225841a0892111c20d044507060d781c0838706bc0e141bd835e06f223bc46308ed11e6231847888ff118c23f495b875643da0eec1b103b907660d881d883af06c40eb4259841e0962257c465095d0956107825484a7083c12944ab88ca12aa488c4d925f1230e48888c29173244445c48a592222292496c96d125924de4b6896a920725b449b4877920621da47cc90311f1225e48188969127240c44948fd92c623f243dc96310f521ce4b1887292ab258c4aa492792c6249a49ac98f126924ae4c7892a91b3263c46c48a1931e228238cc9a70e3123fe4d888fe90df26c44374933936224ca497c9bd125d23be4de88ee92b3261c4d048dd933e2372156c99f0559250e4cf894290cb26a4432471992f61c6235cc9790d71251e4bb86b8928b25d435c463592c218d2498c95d0c6924be4ac8634925b257c31a48ff92b618d22d6c9470b5923f64a285ac8a2724c428948dd925a144a43dc92f0a250f6e47f83da90df23f41ed42ad91ba0ab201fc87b007d004e437801290db21b4009486590ca004a439c873002521de43b8012a61b1b343b952cb8e2e01a42ad84aca4f7018c965523b80d249ea1d2c46d07490e5e267839684d7085c1355211842a48ea372c835242108863728220a41301a49044f0380723c0a7c0c46f1f01473e34591cea3ab09f48ea441588d61052146c721051905860db81608f9720d43e542bb84320aea133c21704cd099610b82648a3711bc28d41d183660742121c2150485090610a8240847b085411e423f842a08fa131c21704c512562358494893711ac24d4757906e1d5a192c21b064916ee23885ba8477085411d41eb836a07aa87ac40f21e9125e2358496892711ac24944b98e5212e28e1c46b23854c2e03180691e914c262a08496a4cf0fbc1f4839e89531c24232926709514c1e2d7860ea60b07242ed80ee913322644895303827e46e2943c4d9250d47ee14592e084af1c2c10791fb04ad0b961a183fa85bf0b7c1f082e4a60313bc8d1525f89b2497a97fc72923454bf602384ef01194bee048810ca5f300ec92f49538e4a468a1ccc70723f649420f0c39903c2068a467c709119e254c91f52958dee4a52880c43b220148861938186a3fb0a2c94248d79206235a48fc2772441233e1078465119e247c12b91fd095d4bde28b855287070e0c1fd52f588be0822457c7b70bfa0dd445752f3802a047a978c69511994bbe3a686d4a50f00ec8e9913924bd22be0cc87f7250e22ba8fdd1fb0e6d460610b839b2301472609f91c8a57b4af40cc5285842e4a1292fc4630dba497a976d11108914b8e23292e2a5531f04329815d0b7517660ac86528ba717642e949858e0e261223ec46308f949e61078256a443083c38592a8a35b083c96582ef24f1269610b839b244126164c289a523594bae0e28180a5d31b6c91f52e1842e4b82973c02d00f14b962a58770a5c717d42575157842e0e2c8ab52e18712455a942c72b25094b0e3a6884f0f2d4a463a786529eaf44e491f49ab8e9a1dc2304c609252112e6236860d0971267633885e28e2b09d402d8715258525ce33f8f5680231c343a487f7133a26944d5890312e622bc35c801103314b7e0f68f1ca5bb1b9c2e687d6913326a444c52db803a048a96cc04301194b5e0ef81a491f726f447d83daa5ab1d0436a52d3882e0d7a968c0e303054b3e20c83faa59b159495b92ca92371edc48d52cb8e1e) (q (ReplayFast.packedGroup 6 0x21cc4a353eb8f9a43d29f4c42710914f0634493c0a7cf10243ea883ca7bb034c9ee53e5855e110c18653e38d1610cc9e053e18762112a9efc78910954f760638026a7b7089c14c53d986320d6a9ebc6430aa54f5637b8498a7a7443c41e53d1a1f620fa9e7c5e3279b19242a949038ec6143441f852b920614aa9e5d21910914f26286852aa78f1bec24b53c58e4e09929e1c27120294f063c3884aa77f0b6c9dec6f904814eee20786690eb220fa9dcc22706b14ede2d78610a76b1f341ad53b3848e0de29d8c50d0ad926ee3c489baa75f16347e7469d936e24dc34e49bb9376212a98ec72326394eb692082c8a75710cc42493a9a1aa076a9d3c79110954e9642590e90ad94e8e1f782dc8387029c0e153a1925a27129cfc43706194e763f688488a5b24d4296465f880a197c05e816b03854e6e08b830ca73344ac9cbc71b0e894e56475893e926b24d445a4903920626da9c9c6fd04794e464da89350a5d4e3e16d938d85661dc211dc04f04754e2e0c687e907414e2612d8306a70f1bcc11e5385962e2c2c0848b04a7071bcc9c0c045047d4dfe27a89a8a5131bc4944537d807a47e48a59264a6f7056401353798e2e09529bbc15706494b6e0ef92db0355062620d8188a6eb232c448800b801601e21edc70b00b6248c93c831508520bdc47383daa4bf026409d811e8feb00b497387f524bd4c562e69314a6e71c2c8e9537191f6237c166536f809608fa9adc6ff26b525b6375896ca6db0a24120536b87f61f0e3e18324a6d31bfc0298fbaa6cf099c8808268a6cb0e241345363809e1bf41aa8240a6c3182c8b6535f8dfe014c24d4f81813a3e029aec7550575002e005807aa6b7014c24c53598a62194a94cc13b253149de02481c524ea3c742de832724ee11f29abc2ef12454d56275897492631b744984fc180a23f024bac04d12e924c623e847b0cbe16ac297893512614a7e0a1929e9f7b0a247de53438de24d0a9a9c1c5027648da9a8c349048147e619991f8a69f1bac23d51ff8e2200ac09391fea3f31ba41114f0d8dd63c32387c70f23f14d3627b8744a3f300ac096855923f14d2e28a8756a6931c7c3a2534786320e828ffc2ef00ee47fc12a534589e2468a9a1c4ed092d4d063968266a67f00ac093805724f647d68fa8074a67b0514047533ba5e6022299cc865266f225405f533580760cc41115333807a130c11191c5247d4ca618c843b07414c8e31b8612a5c71aec8d152b9808a023295bc6bb047d4ad620b9116a5371bcc11f528f807a1bac930833124ef247443c8222a4c3171c23e52218ae62c5a8c3c041011143ce2fa84c7095d40260228088a00f011416f50058dd6478c8a5847c9f7b1c843798fbb84d2099c1209101047d3e3e37f82409eaf0fa41704f158dfe08fa789c87112493c46022823a9e1301140434eff803a061a4b6c03d08fa088c2de922092471c2c13c82548aaf016c13c92e68aa3154431d8556913b00ec99148998e2e01a43cf928f04a91ad636e8f5723591756182872722fd0e6618289bc821b10f41d0410ba63e47a2007c06725c5001e7a583991fe625b414792af24b60e644b6828f255e1c8413382e7230e13ec27a84bd1fe640142ad8063000e042c0078f130122149401b929a801f0a3c390826705ce4abc2ad810b00c609a41b185d521e63c242558923124a2274456810d001e06622eac0630ab6024401b810d1f7a22742fa89230955042e0318fbb0baa4ad42554007a00a018c7f9855b073225b414792af0e4209a41b1826705ce461c27d84bd2302001c789900901221c4c95c400780c6156c78886b52462074c003810b113a00dc49192731e291ad6031855b11323bfc78a86b524ed2266031855b012200dc0868899113a171c49192731f1d3c460318f11200e024495b9272a00b25b48c384f51fe13eee80285f51f752266048852511313d2634f88ff12cd25b699480631fe6156c24e9187097a13fc0239261024a496c7fb8ff50e1212b449291e7235625f43d48ff90dee152c24d85bd010e09b44b685951e9217cc31152619fee4ca424e918709fe018c7f9855b073212f438484ad124622747fa93330e4e4cd4042814504ce0b9c930810ca66b3fcc994855b00c6461c25e8709095a479c4be8047010e09b44b68f490be62c6a999cff326631e9c7fd532f86320d5a996c72b04cd4c1610581c506b94bee19086e48bab3eec788805f25f5044615b86d4821f4c142ea89a6800f0444003810ea65717dc3fb52e5871206a2965c5dd09351ad6031855b0e2649cc2f98921124624948ac889d12b204343fb80030d6a162423d526b8d8a1dc204dc75501360aea1cccf4b07323f828b5c7e30bbd20b64168ffc87333fd48c384bd26523fcc1cc916b1f72156c972516ba596248410780630ab61194957925b24d63c3c0e98091246206947c5814d22d54ca68c38ff3264f3fc427a8ff70f4e247c7fd53258d36081293bc03b0b8e18a44a8894f22b2479c93b847ca647171c23c5321887e0fea98fd1ab124948d693985f324694c76896881aa5cb17d46135235924a46ac313491f8e4a45b2032c065123d3d361a685de9e7b24bc4584915922a24421ccd1870e863fdc8c3829b1e7a09b425e83991fc23fc44b18f4c873309b425e84ef07323f827a7c45f04150e667f786dd07323d364128ffe9e7b) (ReplayFast.packedGroup 6 0x1bb41f8864d13c21d14278859b1c1e44dc02e8d9f0122049c530874d0f2e1b543fd88290f9529866cf83f507d6389418692cd04ce0bbc6fa49e187ea0fac38d87210e3e38946fa83091c1e016ca328a611b3e024417792cc93574a8c704889d1ac2385c26d80290032006c12a86ed1b12384c8f2852513c226ac70b8e0908c61bb431f83f10c9a389441488231c52177c3e58e2d0dce171493287b70daa1c3456f89130e8e25c24f0c89d25461c7c4f08e0f0a0238f24f0c3f507d606e40da871b0e420c24091489d88fe09b495182551c2e382402280431b5a0f8c1fa82db1b1206cc31f864d0b8e178444e8e1323ca14942698bbf18b234dc059808116c9227637686470c9a13f43a2871f0e3a383c716860f098217cc69e447fa546382401482550dda19441fa83e30c7e385c44e874d0e3627846b0804500860b6c6ef8dad0eea1bac2e3851d0a9e11fc27e891d0e8a21e414b93351c09278644e871b04aa1bb400c801b0e9a1b5470b92a31c1200a46c484db13c246d4707800b00ba136c445888922b2479c93e92731c521efc71649e180d6385c7048d890c7e193470991e50a4a2d2c3ba8dad00aa178411485c71985227670b92a31c1200a46c48b431ac2136c4f08e130a4a2d2c6d68b3911392d2e26d8029009e377c7868b39923a224c00549e1a546382470b8b431ac2136c01482551b120fd41f189e1009e0b6c6ef86eb0016222c8ac847b0a3a1dda4f0c2552546382470b8b431ac2136c71280290dda36241fa83eb0c7e19346d680550bc2171c005888b22b2227428e8b39051208a46fa83090eea278436293451c1d2ce60d98c3f197a02d42788b391c1e050c99f8d9e9687385c9518e0904aa1bb46c483f507c618fc326804500860b6c6d685e10b8e2d2c27e8b430e4249625a1ce2507ea06cc1f58df50612515c6cf82ef19563334623807f01662d0a5a5d2a31c12385c0218dad0b8e193431f85e1008a362470991e50a4a2d2c66149e180d206e40da84c523fe27825a5cddf1b5a0fd41f183eb07e206e40da807f051e0a5c1848e0506ae046c1988d9f02522d2a951c2551b120fd41f18053008e014416d8ddf1ac236b4951934c9c7b384c6b084cb1b1204b46cf814b1c7951960dc81b5024a049c08d8d9ea6eb0dac657534d808e35840298ddf269a14fc3bb534d9c2e00a4709812d09c201ec44588c7105220bc71491f91c094a8e323864d04da09ec1388e051bea4a140b6872104d238b46e2836300b2385c30985f7254622b449283971c1e13b44d4425587ea0f8c17082551c4236249a68e09008e358470b9375097a133c2729468a6eb011c6b08e1700a6377c16280290c8e19349ba826d04fe09ec1388e1b1c0a37d4942816d1c5a184ca328dc4a6eb4dd4110534d9b12388412a86510c7e193423985290aaa4d341628ddf009e36b470b85e10b8e3072a34d4691c354d3631f865108e615546c48e2107c60fd4170934ca8d346cc7075467897a01eaa32c5f71789518e1c49252a8c31a04a10545980b24a8aa2bc1b9036a51629a6c529177d2a1e390826694c306e40da812293c3048c6cf425587c60fd41708651036e18fc0dc81b51c4236244f08ddf058a2a1c2a9855508d6009c10b86cb14c237d49a6826d28b6088470788c50e2e01a43cf825505ce048c54581091b3d4d3610b8df50d961b0c5398273269a386a543cddf058a06dc0dc8a870a4e14a47098e0908d6009c10b86c31bea125c27c84f71ac20a741388a7293c3362471083e307ea0b8432881b7036618fc0dc8215239a517c01385551c1209b423685290dc600dc7078a8914aa02cc4f09461159e11ec042891d1ac2224ca2b54618986131470d82951ac1517e0db81b9047e08543608026a8bb10942264a87836e06e45438a89004d516e8d184ef09da0a72a2cc1410235515e02e8076a8ab049489b4f138be63c4c93953698e5a4da2a29c25d22d9514605e81c0926b15cc32c80bd038224d4a1b544f8dee1bd42ef544d8d2e202c0d08612a89710841bb9449889a24264788908a88f20dc3a98652a88b086410b8306a88705fc3f185e4a8830674013543f8cfe06bc32e88fea87b16bc2f0543b856a0c32a1cc46b08de1532a1bc6590a5d50ce15380fb286550d628485010e3e45b2a19c4310f2243aaa18c65d283d50be32e941f22aa1a7aa16c5810cfa50ae32e941f2853455435048a5914a25baa13c6fb1f821264a12c0df03a1508e32486430c2550860ed82cfa2ee1a7a165c2cf07a20b2aa0fc40b01660702a0ec5a50aa1506e84c8ee1098a429aa0cc25b06153e067c08652a7fb10cc9fe430f8dea1dcc36687e686170c3c1f4830aa353196434e91a8a82f16ac497541584b60e8aa09c25b2823499c18450c3a1862122a07d03927263fb2a06c8e505e1502e10e82c8a8130a9c4bd53ff8b6e0582866c68d086603e42c190cc93671a3421987ed27fd173e2e789b2a80f1e24a02c4330d1a212a866c787219a4f029cac2f7272a15b29dac1632769197e205865f0faa22e44dc93f0a807199441f5371854e4dc2a00c7c726ed486690c884ca7ff064c42693fda1aa07728cac0f123294fee47d88df05914fe647482f6a7ef1be411e48e9918223a29fac8e505ed4fce15382cca7e31dac3328840a7df434c9e049498cca46a2297c50d0a5d173e4a485cea7db)))) (q (q (ReplayFast.packedGroup 6 0x11b42ae8c3f006a4a140d981b901da484c15e81251c2601b4465889100ee016c02b813b1b39384e71081b9036603b416c8dde987f00d42568e20835b00d49428e21036606e4707805d035a12b403b888b11224564463898310f224c40768c3f247d24c628e85450a96384c8ed8e0890f34a1471082bd05b201b46ef44ad836606e49a641ad80ba38840d981b9024a06b4014803101ce152c70441ad824a4a1471081b3037206b407392c301ca14742a58e13057a0b6470491db1bbe247443c806c835b049438480a7250a06b40d9804d009630fc7048ddf28ae03ac15e806d118a232c8f391bf095a12bc23d850d0d0615dc4985457809a382461f87091c4214742a2847b1c26244c8f385830959515615e80eca69b00a4018802f1c12377c2a582d901d94d1636e847aa67f386c26e8e08a66b13ac9775169a2d220fa977c53f23854a16710826d25de4a1499a8e1b04fe377a942d2851ac14bbe13692ef266b00d4966c04b25994bbe9428d611bbe09ec4178e04a5bb37d46ef82711ac121d643a92dca59b1be416c823ea58715149095285a50a4a8e0208034a53b06dc0dc86cf0da2009a942c26d010e49fe0a28034a4b31c8c3cd51ff84da021a8fed463010d47de021818291a7039c01a471187ea0f8c0d981b901ce03ac02582dc8abb06dc0dc8217004d0bbe17787110aba234a03ac4bd00e947d634681daa3cb049409051c5809e517a89bc669081e20fa7a6d0db08993c3648384489c7b19a441f4e25917226e441f470f89961c3a4d8c9b102dd371629f82e09a7b200c3074d378d62169a4eec6f7008e13e44ee4ccd88be0802655c4ef12a531663a6927e94ef04fc1834a19836606d410149e1877a0d6a4c2c985099e131472549859c86136c72d491180ba47dc1cb4073911601ca438c72325851efe0288f1c801700ac005447fa38a2d2a12bc05d095d09560db81b3009e060a0d5c74d240100d612a8d8908fe386c70b82571c0a00d46b0802b05021394005888b112245644638983035611ac2368e091c1e1c248e941ab8356382436e926526e6474c5a58e291bea1c0c3828e2d0dea1efc10b92ef1c4906ae0db81b9239a27846ef80270dbe085c39b870b1be900d623f8e1b1c2e095c7028d8904aa0fd41f18911130a085410b82db1bbe37d414d80350dbe09f4385887114ee1cdc539897f12fa02f48ac81ab08f6383c2778e08930b11fc70d8e1704ae381412a8911130a06dc0d981b9036a009c235846d143213fc525c1490d62080a50cc46b1c1211fc70d8e1704ae381412a8911130a3624328863f143209b404581491c26153c2928ace943311b4707846b1c121ad47098987829202224c2c047008a010c7048ddf1b5a09f4947491189b2316466648718366085452582731bbd0e36235846d0a09095e70b847f1c3609540db81b510e206940d1836307120e346fa8e2d130a32ac4c38c3f04ae2d2c02d897f1ac2456448849858c9a191c307846d1c5a1c2c2f581b7037206d46668027042a377c36f827304ae261402d806111ae35846cf825305ce04fc08d48719c2e06dc0dc88711a6e11ac50c8027042e37d269bc1b70c7e19340dc8e091a6e36b42f085c7146628bc0134d37836e06cc31f864d03063d340c04a1988fe386c12282551c2e21c46668d8907ea06dc1f181b3037211ac8e6802705b6377c1398a1913ee27d44f480b3053a02144e84ccd897a136426f8cc39c12384c623c6f713b921c670b847f1c3636244388df5188e32ae27284d91ac231660238e08988f261c3858c3f1b121cdc014897f130645644488911001635824c3c27304f2377c0228d6090e3371470d8987008e010c8fe89111c1236b4716891909b2171c2fb8870930f261c707872d1c3600a46e286470c9a35842728c471c123164309916c98b34a14136800b1116456493288211c51311e02c84e5187e00a402980511bbe36b413f92e711162244463898304460cdc7148b4b103a38b24c3c0291b8a386c0d986470c9a127438484cd0bea003c0338611124224a48ac8893122235844c38b7f00ea141424280b5183d244602380431c1224446d64c3f8dba1b7c70480531bbd2d2e383873694c308cc16d49e180a601446ef91d51b59277629f849688ff095432881b70c7e06e423f89e1004e11ac4ee854f0d9e1bb43b849dd9b1206e40db847f13c2009c2358e09006e11b470786cf113a095437683f507c6385c2608a6105b6377c3ba86eb0a3a11ec489891d23ce224c4ee8d61072e2d0c71688271c0927760db81b3037213f45298a85016605244ee4b4380ba09ec03c4a6188da383c2358e091c2e00dc530846d1c1e13f46b0805d08d6382470b84c1006e06e40da8adf00ea0494093811d1b3d2ce613a807894c313043a2828d04da0a546fa8d6100d22b7c03c49e184aa08541f183f505b61b444d5c6ed0ee506ae10b8df500d21c5c10a8ddf036e06d43cf91e7001e49cc2578dc51c5a17ac0d5838d06c63814137923a913b06dc0dc929c88ff09546c483f507d6006c00c80292546382423f826d113a358470b84db1356278438d87210e3e1c746fa83091c1e38b402d946523ea0e5a4f0cd611c12385c26d89e10dda1d1427887711c1e1d3402e8a6115be515403a4adf89b6222c444915923ce49f41cb8e29103e38b2530c05d1b3e02440938a6093c3) (q (ReplayFast.packedGroup 6 0x34946648cff067a1a642228421048e0feca5481cea993105c3ac883f0cc2199432a8d4702fa53240e854cb9066110ca64820b082e06cc0e8833d21fd5326a5680e3041552d6a5a820aa98f074410554c581f21a2c0ed54818ce25202a61c2b30f35530616e94b786760feaa58c403075252c4228890721be52daa5fc77d297b1a6422281cea977332465191038cc2440aa5cc17d03a152dea568bc70eca4cfc41f8b8110561984a5ad47d185d52c61d494b1041652ce20b867501c607441a482dea963114448390df295f100ca56d403184152ae3ca86d4a9531df415282f2a94f0cec17154a5901e1b52a51c5770a5d51ae3b5946aa9430acc9a5549f8842443aa4ed0f502c61f342f2549b8d0e076aa4cc42503b5525e2c187aea92b03e486e54938416524620d80e305c1523e3c9934aa91b082ca45c41b01c6445a4bdc403129225ec4dc83d5291322142275487887a0feaa42c1930d0e0762a41c6490a995206105947f882e05f407181d0a8071d8ca01547d82fa5192a3dc22f054551e6334941ea8ef120c38054658902179299fd1050cd244a4a0f441f88062c0457f87e30fc21f6ca328d53136e26e445b8885129a113c680841f084a108464e8d27036a0c64a3a88370ea244041fd8ce908324cfc63454758daa51b4130839ea8e70fbc1715471867e0b8aa32c7cd0fc6519441e546f86ae0874165546d8ffe202436a546b816e0b32a34d2cf0415043618c810ca8cb19846a95333844e0a8a8d8c2af05b926ee21889ba85df136c8d8406180c20bba49ac40b12692ce602d8b389687133c5a146eb8dd64cca35ac4c90d69245626c8914933f01444cf49e18fc627829a6c6fb26994f7e21893dea54719cc95154378db62d2a56fc6e915bd47f614591fca86715cca1b53b98d1250ca9d5c68d27554dce13b9372a6af105c9dc455789ca155a879c06721e5498602d9356a00b00f4802403b8076498247ec46911f916b623485ac90cf084443342ad84220ab246ec46711b9144e233851290f7119c43d5451881651429dac68d27694e76216939c9c53103c714534f807a4d3a9bcc06926f14f9e33093e6a5131c7c944527d89b649f298ac03b26294d863929360a7e310349f8536d8de64db24b0c06712c1477688791dc9beb1be46fa4d9d868636726c4c6fb1b111576236855c9e2b014c78a5383852a4e0a987c4fb261d48460299210a8c710cc86c90d328c538369f18e0d2181518e34693b503b21fa40c68612a8bf07447e0941ca8af19642c486a0a8a3199ca28545582f607424f0c31902fa2782a13c88512994ed62198848a747103c33488b321be06fc9da90f4a467096c919539d8d0a4e729c4c3ff08914d362498675284d4cfe331941ea5971a3486c90d303b20db44244e138cce384a259c7290c0612ca961c67f0d3d4a8e0be92978fc6178a94ac31b1c95364620b81b301ae440431e81d09b1f19ec32e869e8c6736446c7865286e3434c42588470c660dc447d528b87d20f7416e527f875e11424d8c091006626c292ec6810d4225cc4b2877d21b2487c07881daa4271a7c8f1ce0d1091452e21d93889cb744ec3504e5787de0f7c11382dc9c970c3404c80269c87105c9d183589c5b105c1e4822727464ee2714c6690381386e2c681329c2f01442e993d49c2702d40e04e0f90024a2a704c35702e648326f4c4451bd137d602582d9048536b629b85470ca5367e37a81aa87a700c436e89a086ff04ec92e437d86fe0f4c1be4d9d82ae1f0a491c05b124525b68ac88c712d9362602892ca9ac313ec8d94cc3807a1bac23e47f5836e06e43fa4c478e9a30fe392879695bf0cdc11148d38a7e1dc20d6c1ad11a635824c7c98f1cb6395c2698e42931f263c72584c71c8d263e26084bf1cd1234e93f92a31c422b7c25e80352426152c710898f11a52b7e951808893b3036c3b8498f836606e416c80e491a7377c704803d11a52446034898e911700f437591e2895b0c3413341ad806a38840d6888b095a276461f8e0f19864a1494a8e0911a6049456f48d3a50a38840d981b901ce039428e82bd05b2377c37588d2895b00ac2568d8891a711ec8a591e29117234c61f806b1c2e140401a8e2113b230fc7078cc300ba06b494281b3037212b42a580ed24260af416c81251bbe01dc488888b1c5a231c8f186e9103e38a2469ce2111a6151401a4adf95be385a469ce2113b230fc7078cc3035a311c7049285036606e470b8adf024a234a56fc03100ba2b7c03b4c4789ee311a661c4bd098a132c6614c3f88da27642ae8df500b606b49428e21036e06cc0dc8035004e12b494b82151c12377c3758c3f00f2222c8ac88c7269e478c28e945493b300d40268e0913b230fe26d8e1693b300d40248dad0096377c0268e09035a4a144178e05251e385a498c13b241d21e6586816b160506b67108035035a12f494a933e835b06b470d47f5842a012c01341ad806a06b40268049250a38246d688791b3e015c3fa8e1690f304ec0da920e835b30fc0d6846d006a4a14710855d1c2621e449889d91b3a01da4ecc1b70372016c01382151bb124c601a8c3f1c2621e40d6846d0aba01ac942821d053a4b0c03b805713b121e671081b3037204940728879229624c24ecc9d900ed4b0e7108d9d9116456449849d9836e06e402d80271b3a04ec4ec4e13835a) (ReplayFast.packedGroup 6 0x214440e882329d2201466b841708065344227890721be500c4198209036a44641324cd7844e25e414d426588062014a68844f120e437c400826519f2335c7219493046608d41598e0f010e0e3266bc8330eb21dbc3b694ba90af52f42018319087e0e7c0e782450cf233f486e8c77192a108c4a6878b120a239417c410f840e043c42ac6bb25651c461228f62821f30dc5f68cc9040e215c427877d080620cc087913510aa5344227890b131a348439887430f5a4f143b28ccf19ae1c446514d2188065344227890721be49bc418485586320e7c10b872704ce1d0c42a883084ab0d6c1ac825507f5337ea018cdf2206537a42ac4030fb649bc4dc8885129a333c54e8765267e1b547108c490eaa4b3a087c85510ae213c3be84031066043ca68844f12162634a7a87310e721eb43ac94c299f3348467c87111989530e20194d1089e241c86f94af2986524aa7ac4030efa5344227890522ba241c86f94f5106153e641f87af0cc2160c6a452d18ee2012496854f7814e38a2a7ac7cd0fc620f4316862b0cc233fc6a480fb0b0615b2087c41706320e841cf872704ce089c9ab83570fc605543a182a30106060c0d983fb241a11c4237846d0c1e043aa79c2a507f51c4612383af2015081e3888c3717da332410394e8a97720fc707865513bd081e1038208a92b0fbc1f083f50221081e402880110462074978820729765252a71c3ef07c20d62a70c119004d52ee36186c1088652ec117835d0546020c28f8de90232538c10554bba9ba0fbc1f0835b06b2013c78a916d010e1412a4ac1b5040e110c41988db292952d6283853f0a09525652087fb1002208c40e885125e2110c4198e0f292a383c15b934b29c2082aa4ac7770e9e52542a185471a4952560da865304161064a3e8111063616eaa46d0b3244949be3e687e324dd51a618e87caa4df20ec41e87650cc23392388cc3717da33243c98207109e1c44560c7730dea1bb44184a93907e19846174711986e2fb4664884f0e2221d639f87e110611fce43a93148e2330dc5f68cc910aa213c38887930f2a1df41038443106612f49378a9315822f1c3b28e2120de236ca34826d1c4240d4836906504161edc3839437083219d44be89df13361b543f9831d06d60fec17e9016a8d3388410584190cea277c36a831d260b0d641ad927f809e08fa560c7430e62100c5e387650f5a262c4c9820b21be2214a3e94bb24fe2ff2549c4030f9a1f6c54987651c4220ec46d89b90daa22145608421089d2a4e5498a950da949be427844306320e7c17e820710662f1c3b28e2128d1296e00d808691b72a4c88c933f0832296a388c77d040e100c3bb85a321663f3c66f876520a5191e3b28cde840f49bc10384170e224c143b7876d0eb2100c41988db10022334323910129aa113c48390df107e20ec33087cd29694c163b7876d25e2110c41981b50d3252f488c88231002383c23589df0a863492388d48d08061c44157948f1066110ca7788db0e722004466864722025354227890721be20c47ddc7cd0fc620f487a866118c9236e7dd84431066236c466881d26093eee5378fbb0d162bc2982c417088620cca768e0f07e208541ac48db8c8e19e47dd94ec8e230abca4792f1082e110c41981b5297a440488c88231002383c2358ac1071a2bc4692842100d6160c46d844f26ce242c18888a101e204d2103d26f0e22081c35d86f70dda4bc42d18d24840f49bc38887710d8a1d3c1034c8f8cca19a462d4207a9e6081c9788833036644046478679119a207441193052929323ea6a8403089e241c86f8c8f2806437407c8d44a9e74bc41578443106606d434c94bd2202207441185a31a4a52542e9835d044e5372982c41702fa19cc0e882d906b91c4615784170e2208d417187e126094bc640192f08e2349bc41984430e21538641188011006383c3ab8649254652562d18d2529c2126a647d403191d3eee2018af1292a29ba388c2af082e44c418692b505ba085c04c8711044e08cc7dd90ff0d9253c618d8026a91b08d439f87e128ed49be9378443106652343b794f0a91b1e4c3ca877d291953c610594ef855e105c0d9867501c643fc171833f03a152362218403106652343ac81ad220253b45788ac10b061ebc2109489132553b620b90ff22320c7436a526f8f261e543be82af082e110c41994ed0ee21bd411a835d24de0b6aa76c2af082e100c95a82dd0e22085411a90ff063a1b545788ae70b063f3aa75c6710902520c2ef53f9a39e10bc9fc436f85e20dbc0ea4e25881a19a47129478a9d352f410454e78cea0742a72c0a703a152963e6835e902b2054a5254e382e6009aa70cd25008e45b4283488391062432a6fcd4712923392a6ec2690611536e28a85170575536602685088223446408883faa9af348c07c8c82a9ab10942108c82a9a7012c91b54d188465342664cc3719922fb2a68c42119d9533e18e83faa99b03dc0ed54cb83260752a64d47306bd530620b94c099fb532467e80f918ed532607b80fb19293c867908cc6a963013424d54a9803a069a664ccc9181534968b684fe999352c43ac84030752114448390df107620fc3e686690cc233243bb8c2f28fa2e02664c20b0eb20f2420183a908a2241c86f883f0caa209441d87cd0cc2532c0d68417120a23941de88332992038ca3e81d10412))) (q (ReplayFast.packedGroup 6 0x8cc0288eaf1d6e09f4375557d9ac636840958e14aaf70a047ae5501844e105c207950126ae0d5c3e6816321ea44a487e55018cd2103c1f78e57221a1d64a80556790524d5a7e9c3ef221a0714414835c93232644113829905360494aa08a5d8e8602224c8cbdb13220c641ce839f14ba3d427ddce071bee09d46b14f518632105c405881d24620d6a52ec319073a105c0da81ef034253f418c839f0fd2105cab0881d06b2297410a9566932355ec4c88bda999719a42078417116226b487e8e291f7620fc0b180a706b61d641f782e09323264442e8c372aca2e6a65bc71d039d26465ed81ef196e2ff442e8bb1048e2e0461b8eb120163d443c48281024e04ac3d88e29116e264265bc1df17fa217465b82471d62402c7e1828106da4054411901c996f332c3c4879d196e40dc1b48fd2aaf70494abcc4170bd24abc043823306ae55de1f782daaa83089c20b804300825502a3fc67328fd559e18c9566aadb0fec32780a4996f32b465b8ccb198e10a4ab6557182c60d5a676d57119d952b65cd94ad186d55d646089c5276955ce3438433273a064ca8455719906349cab2c42f295929765808afb14ba10c43429564aadf0cfc1fd55398f221a24a9c90e7109955b6a9c90e7274d55ae32181eaaad322dc7145567a9f651b2ab2c849274626faab1c417046605e41ab5561863220141cf554b81ba552aaafc41f18155576478837caab7010416d5295855e0c1c89880f10efa4a548fa5559846a390aaabc017034d553618c8eb51c0e55341ce9555a65a0e82aa6c319036a066caa65553861a5546183954f8e4e09a2aa6c5e9298d552e20b81c5019653c41ab553f897a1cdaa9bd223053549de01e9276aa374b1c1ae54ef80860d72a56c789299a4a5686a9404a3c3168c817441f888e107a8a3c4432a352bfe2e4883c90af52244dc441f8806107c8638c28883f107c1e4841f07520494193810f10ae100ca9b8451120e242c86f9146883f0494193810f10ae0abca9b81b3082e2bfc11382dd221a038c06e91e10dda1dc441b86cf0da21d3494a90ff26ae110c20f4aff90ae54dc0d994ad1372221457f8450a95b215ca9b81b3295a2bfea9a8a41220254844198afea95b54dc0928327021e215c20184511216451e4c68bb1186e52b460b8833088653bc39a8593228d517e34293de90af215c87cc84310c5215ea9b8417064e04940878857044e43e418c83bb26ae0d5c0be8403024a54fc3e6883d1076195433286610eb2351c071945ea1f3215c11384032a6e5344aa583a9089e241c86f90f8aa97215c1e494d10806112448390df10ae089c87c9536a6cf049410450f9a95a038c33a947f185e198441f883d0eb21f34a7190f890af0494193810f26ce0ea4a9a831929f60c64092808f176230dc60b843f100a01c439a8857073e3afc3938744a6cf0494a9b81b32a960ef418c8e0710c6082421f88050d32073c1cf872726cd552e228890b11b20494193810f05072f6c5d88bfd182e091c03887350505552622090feaa8f037416d55398f2254e2aa2c80b2a8706841d05541a21a0fbc1ab553f937222144a68bdaa97319cca5c553d8cca149c41f52a38b5e4a8aa9dcc1700e230a407d857d026954e607d82f8aa6f04941055521863253ec88088352a4152960b194a4a79f19c49e7553597fa0ebc5d8553380e2305a4cbc9970fad54c6483894caa5f0c6c0aa8356aa5b100c41e552b902e073aa94c287060d549e9e08c94aa4b1fa49da42eb85d6211aa91c6891091548618c9101087620dca3a5473882e51cc1ab551f844e0b7aa8ec7951199546e3ca879329d954663f0822f06b90dbe07b836eaa2f08741ac551588861e54184872b2979544e222869912f14e9e34493a6aa231094a62550fa3061852a86d2c50c294a561f383ef2529542e9da9509a1aa07629c5d3b527160762a83c6390c921552a82c21d06b9540e10d94f0a9d3109ca745195a80a46548fa5501814e53fe41f91291c514f5e31b93d6a9cb1954a7254fd906e0acc1fd54fb882e08d4a7ac7e106b10dbe0d890d911ca0dbc47d54cd8d1a53321b8c37105e5220e4418134a9d326b44dc94e7a596243aa6fc765054e0b22a6dc0e329cd531e20b83fb06ae08cc9065113a22622faa61cccf28f23122a5dc0a723390bae1ec82eb06f152be21781daa927437c41f54258e621ec2967c1b7063643fa959c669081e38840df522982f250928e0c313043a0d5a7c0c0f7085e526a710d12921e9348647188b499f307340718f8099af19dc32948db82e605e40134853a1be4faa428d111089d200686d844e8ff7106491445358eae1b52132c423084a31da103c41707de0cfc16d410f840e33245f68c37021e0994a74885310a2200c40e8823100a100ca68844f1216228448390df0ff620cc10481b512f2236c29a829b054208bc0358801295e47044ef8e0f0a2a194c105841928fa0d6c0b985ba90030f7c18d833f034e37a4078820b025e029c0e886730cea337a29ac833036a236c402897908065344227890721be500c67c91c10a6a082c20c83591e2a4c141fd86bd0df2082c15d94db019a155229ac833036a277c3fd880110060c6c29a835d19ae194c2dd817d0415335e40088030a2a383c24194770a66349229ac31b07be06d478a833f0bca16ec3298d250a6a531a132d4e910a6) (q (ReplayFast.packedGroup 6 0x107c18680f122fa0754151806b026a04bc05381d10cea42ca0eac30929ba4b1436286150ee6417481a906f17f63f42058c437088e10640d9832703aa1fe43b98e1f1c463c7c81a906f20ca0fec05882a5059209f436f8223119223d41d9836506ce2402a68c85d03de33b620f8ced18e5533e12e830aa95b1df44225487aa32554a426c7ed109951be18c87e10fb651d23fcc8370ff1506617e839ea7e7561499f8b80a6df16bc33884810bbd444e07c858322263a3a9aec6c50ee54bd68699509085606c486c90d323ea0dcc07888fb054a0c32914c19b004d3d3e12d950a9d3b48cc0ef94189d1f10aca624e1b8ce2438a1b9c42d0d1a4ed41b981d89a2b20d4a674d018092012c1ae4ced99d243bc6714c77856a5544a1d45a18ce21682572c125199254ca4bbc09f26b90a0e7478e9d024e04ac78c40b3824a25dc57281ef01660a0c1dd83a9064e31dc4218cc919da114448588a117b654ec5d84ced92ee2b940f78c0a91b319d420c9228850704944bb8ae503de02cc1e48c7710860ea41938cc91816100ca688449121623641414ccf8bd233f40e84c77883e2f6c5e39543186d2b96059812525e925de0928f4f016523a62db865291cf0ffc22741d58832029c0e2946e816702cc5ed81d52b0a1d9420682a7083223a4a5c82f711ce029c41f89770c5e237c47095311a2923a65ed81d52b0a1d942068a9311cf26e4442894d1815075642e81d4916b02dc70d41d583aa30da388c43d2a890dc65728ae7004d07565ed954303a90dbe0d989df0cea2b9a17bc7e30ff50bc6abf936f06ad07565ed841f19d210c40ea80b303de521c66e41d58166106420f8863199e31dc474840d05ee0c6421a89e105e232746a987650cc220fc4d689b521b2238c0ea94df0f9a545a178c2f7081a0a9c47482f119321d943c486610e2226b441f42f7816633b415388e90832103417b8c9d06de1d9446f89ad27e620fc05386612972354a17bc40d054e1d943c48371116a26b417b883f11ce18ac4e193de98ef340463b843329590bc607b82f0a7171a3421990d921a64e2aabfc3570dfa0d6aaa1d3b91851521e4a695811209503618c9486a7f30a9c9fc484786b20fec10e82a505911c4647490d311ca0dc442382f319da1fa438848418cca1d8c42041d5881a03dc15381db03aa18ac0c6876529e62104122940d1359333eabf8ccea8d745fc14d53eda1a64ed2622c22f06b122d63b288df131251aa1b8c43111ca0dc2059c0b317010b1e213844e81670494059820a849b093c12693ec81672f6c2088c45081e561405982a728f222d447182c7043a0d6418c954285d710a486988ef05d623eaaa1c1af081e561405982a728f222c445a88e3058e08741ac831311f610a45fe550582c65412a61c69703d5432e40283a09a2b0c4c18c88fb08523452790d0fb21e9388618c9542988b107ca618e21188a3c8463185830f16432a710ce212b0b107c5e3546b92ee04a43d753f1881a4fc4920946aab071a5c0d081ea9c431f347105581a1a64e9c67153f98f164fe21b7d0d906de5334693557f99d2559463942f1aa16533412282f09c433884a3c54c38f9a107ca61557d84fa4052a61cc491c42530a474c42f08623272178c8e905e155ee325863d0bc13a7e0968e9eaaf31a644ef4cb78e3632daab8c0fb026555a6238846b0bcd557e3db87f2a787557c7fb93c31d7d557eaaf827904fe3f829d2c6892749559e10e9570a95b52b45ed4fd3824e3ad219dc41706763f4aaafceaf04e63ac2aaac4170466551aaa5c6c90d9e1e5aaa0c4170466556aa85c68d08660c641cf94f30fd20634a85536788824d9aa9cc40f1c2554263be94049323103c87e441f883e264460555018b6a1ff43ed9468932311644c854ff904a52f2a6bc4330d1a5424a024f5189fa023a4c8d55f08be264442e8c37173643bc6144ccb9906348ca6b90d6932326447a881ef036a085c42e94ff19954fbe21693eea9ff2904a9054c789863b527a8c45f1322531c42e8f5129fe30da94ac433252953fe5fe94ff17353d4618c839f1ea253caa7fc42b2529531e22f8991055e0c1c0ef94c729e70c641ce54c783de2174665cbfd186e10b45c08c2927de332a4c8c41f1322302a90bc0a72ad1264622f8990a3cb103c33494fe9fa70b4c1fd4e09935a434c9ce4cfd8082021a54ec4312a71264620f8c0b082e04944c88cfd044e4794704831926ae0d5c3e682030366558c0e2817d039205cc88682df07ee48343ac881d153a29bc4ef8af7074203dc33c8661031a075c45d88389c13089c70482a32ace089c70482a31fa6485a704c227042e105caa0917f0d92485caa5910d07de382290bc1250405479667e950103de2e02790c0fb18c53be63b8921699fb26445438cfc9d3b3a7477c812d1eb133f6a63899117b6049410184172af2098c18c81b304ce1cac1d08f212a9a0fec4408cfc9e4306340928203036609147908c71085e075445f88e723ca3684a7982f099fb33f474e957b1ea555366b18e0705023872a63c991150e531a747ce9d1d1e04a475d54c79322098c18c9555024a2644abc82632682085c0ef819b04ce1b2418c81b5082e0494a63954d04660d5c02885052a6754cc5d8554d824a009c90683fb0c9e55f405280cf0b45531e18c81b5082e0c9c75f8d632a9a3ae4a6383fb241a) (ReplayFast.packedGroup 6 0x56964019262ab4720140e75259a88e4962ad0c4810b49567e33886530a72179aacec75905bd49062079240ab371e6ca5e559981c20b6aacbc7c90b6e0c9217cc43708260be2acac321073d564e12d843b25290ce618a833891bf109c46f55918b721f2a90cc42d24320e02a25c3152895563e4e3884a94bb297414c544b8756512aac6c83506460feaac5c6cb0da21e5aac4c01d01cd561e86c90d323292136342884caa2f43f487a81632a2d56162049402ab074d9c89493e6ab031a5c93149c7881e26fc4e3890fa1da243aab6c215042e0a6a2bbc50d0aee15b2ab4c22901c20b7aaa8c04101cd551618f83a0aa8726b4458840721fa0cbc87a5487a90e2412451c8a308a154ee16188faaa5710fca9555358e3e1b52a99c78b0ad954c621e95828a6b0fbc29a55278e860a82a85d50b2295545e3e690e2aa2b09140788306aa170fbc91950ed881e43b29c4c421271125de17f897686f710b43f6837b273954260b2816910ed20ee48089b9107553e616d94858df25212a72c38f060d5346157911705ba52ae025948d8de60902372c3210fb21b92a43d0d9131109fe13f9032a90b01141205449a1b2434c9c583ef23290be61579127137e22f48ca42f585f20f5417a54258f4a20faa0cc7590aa14fce087864923a14fc62d28ff292b751244ad53ed8fbe1f6467653a9866e43d29b3c4070cc605ac0df52cb919a20c43be9424a4df10842265127881e19a445990df224d46562199194a48354e48949402a3eb10aca4251279c52449c41f51d5885a4f028b8c8b3037d3e3e0298f8ea1db22cc86f90fd21af0cd487a4fd3802e021a7e8c7df0da93d3e238846b0bbd3a76025804906ad3a3e9f689049c3f3c9c76581271ec9354621393c09a730ffc1644d279e2e3f4c7a94ced8f2652aa66fc7270f2d0b361ff82cc99973db479881271dbd3326077812e98ef0d6c027835897f7010c14c4ae58d1a10cc0ec4a9588664b2a4c4c43323e925ee247817f22e122d633885550c92179a3fdcb010f0e2bc23d6c0470aa1107e097804506ad0dbea9a8c0a863b12c428342c1856a03346f340b3858220ea058c0b1077a02c418e83c907520c9c1b78ae5108602ca1b7c0b1105e0c741e48125064e0dbc4218cc9011e169475e8ebf1d76137c2c18d3886df02c418e83c9075202ce20f80b3024a0824220820b18162f1c5208a3d17fa30dc213938912f6241461090d311b24e74619836f2882077c63b436f88821a5c0f5811911b22fec013817327fd0c7622f80b085e31df4078830a83c716bc087c48122e102c69f980b1021e02cc21d8319083206cc20f8125063a08240f187cd05e220cc34c83fb054a1eb454a93f106dd1eb609282090632078c3d687fa83c71eb418c843b083206cc1ad817902e607240e288b50d824c1491981df03c6452c1fb89de916b009ca7082b52ad90bc618c87ad08061f3445a8b01084e0b1c482890721a6437c41e862b0cc2212c57b877d1d3a0bc245ac3190ff7106421d81b30ff251ba3d6c43b042e51140ef94f2863b02c4605410f8f5a02c49f980b3064e04943fd821b07de0fcc18e831b041222d460595851312210c34c9515021e332c3c985a512f60dbc36a8a930112538414181c5290d332e34c841f07de02cc09294bd061a208c5fd85a50eee52324c4c0b110c522d618e83f307de086c059841f18162f1c43186992a2a332c3c987e113121b523fdc7ad01624fcc20c81b30166107c19381250ff2082460588b50ff60d6c1ac817902e607240e28215178e075464e886310861a6408789df26b60224a70941d0b4e0a0a45ac41f016610640d987f90f9a32645e38c9d07f60a949f888630d320dbc66587950fc21f6c45a4ccb903a52f264ec7651c45326637a877297f70c6c1f9821b0a3a23641b794e0952705e4537c23906b926264bd836e91bf43b442548b58ff228f436a47ad81624d9c0594535909e506212ac219042e0c22058c0b327e6106421b81b301620c643fc81ef10ba278429a835b02f205cc20f80b30f5a0c641ac82150ff233b43b28027056a345412a9475108f1be471147ad86321b045378b011e9e4c1229ac319103a0e7c10b8a4128dd11fe4c687ac8767490441d42f1883252e40be82f086cf5014219868d27510d96907830c843b09fc75a412f86ae55fc11f40b1816610dc9f981ef10ba534420680b1025e1df43b2821d02fa11fc4c489ad29f108763b2840d083202cc1ae821d08fe103446f89ad0596539441f412fa7e602c4a68840d016610dc42e81ef083e04bc10d83ef07e60c7418d830d061203c48be876506ca53741b3817d0766198441f89ad08ff436423f8d27193a3a3c6a8447fa1a6332c21692f52a4d0ece64c8d5321ae35221b3c765016610dc18680f1081a106420f835d2a32087411683b3136a20fc1b38655297255a472543b39142238c45a82cb014e074431b863b0cea0dbc3bb853486cf337c41f86750cc2074457b8e4a86cb1aec362872b0ee641bc81a8fd106da2ff2097d3f3016253440598437083206cc20f82f70ff20d6409781d58df21dca097c765081a388c42388e3136a2a4a058d3f329a21034059843703de107c3f0881d105249bc4da89b91142238c4c6876501620d0c1a0812f0efa44d43d687af206a41bc7d08ff90b26475413e86df08fd04be1f784190166))))) (q (q (q (ReplayFast.packedGroup 6 0x1946e3883326f248ec83b82e706c617ac3d08e27122247246d049dd842a277298bc291050e0a54136821512fa38746fb8e0713bb5a847178e190e164c5c715883726e6382c934896b1c461c8c4ee96a59c4e5a8e3d38e14ad431c2c39b92690dba388c705969b13ba386470a92a52d3f1e9c708969d8e4a389ab4dc837106a085423586ff0da9148e37085c50a4611dab4cc6dd0db6394ab4bd35b0b324d7ab4ac5890ec645a23fbc5f30e261fda9bbc33f26ed5a4e3858736ad230cd43f952a98ce24aa42f354e587de5392b47c78912e55a362ca80f72d0d5a2e212868123094fe608493f8ad1310343b29168a28f20cc8a356878d02196caf256858d0245a2b41c413224d5a06483890d2cff22cc86f8937031643d2b3ec41721fe53f43cd567b8a2a154a903c5f50c4941de38b9206a0e70b9c9bc4ec9a0ee41cc26d8ec8acf340e42e2902aacef214485f50c3884e1a148619616abd719fcaf593e8aceb19ac2ef4eb384de3acab39ceb709823ae2b38c6490c76177a8f1c67f23c559be33885deacdb163c2ca8b5eacd7202c962566981b60b7a8eec3fd0eca4772b33c66f03a1532633590e2a94f105c11394c8a89f105c1f794a6a833259c45990df1c5244dc0539418a523513c3b888372521521ea438450accb19fc20184270d4225944b3896f21a6437c44293e9107a11343f487cd075220c2b31c4030eca4f4447356618f5e26344b4565f8cba2c0a2e7d3e70faa173ab2ec407037d58ee21981dcab2358ec26e84d1207956364428450aac30ef4ab0547d8fc651f25a1c02f1685532e21594caa91f0adca474c8f8cb6323a9d3c431274d278620c89e095bf00e456f43f5864656421f1c3f5035a1d641f182e087b709e41ed48cf80d2233a92ec43324b9392e12a8e4a915f01a445751698cb645a2aacc41911b6540c1af52ed88024bb29bdc1b72b191bbe37795589e8f19fc7a3869ea2d71f8c7a7944322d64dec2f2565b9832187c61a5659975e18845d456579da2135477556559f820d5ab29c40d1079594600e81828e03102c0e0423984721c02a49c4032925593e30f862115e94bb697681c0ac9b3aec1389010ac471bc4b11564b9d6e403413a902aac931bec24d51f18d0247c2b23d129129159164598e29014e105c17083ef274543469d18e2907de43428f7c42523dd52be07b94aeac87259c3505177a2ee1a82b20c72d0da952c62a594b0ac27584c5895615ac2a2c4ab1fd1810c1d58f615c8756ac77410c2629048ac3b416c75e82812061586eb0d8ed12c3a3baab1ccebf1d6e130c75c56378c9218ec2f155ebabd627128f1d1e30d4158d68178ebb2022416438a9056ac670f9c1ee8358ac6319fc2139184ac5f007400b80e882b305640c15621842a5882b16d3c3068a38746b182791bed58ae2138972ac530fbc18c94dca9731064a5c53198b664c62b13c4dd212d50360da940cac4b197444f5623809a1262b0dd61b213e1314856562184320b72b0fd61b1da258762618ed6ac37134426e908aac3340c475e827b1fe9585e20182c6ac2b188458c52279a02489ab09c61f163558463ac81aca65b098c996934696cb196432b8b64ac1f3aecb06c2752021582e37786f306b158263788498ac0f01441ae53cba7960e02b02cc070c363022b01c435086e4592909c67f24255806415835eabff1064a81835b06b2085446d55fd8cea1532af9c2152be5035606a8026a6330c6c98c55fb8df24e02afcc425089d046e00a811aabef105c1ad55f587ba073aaf9c217053152de85290af09a23b7aa58c6f72961203e21f880f2b29022e022808aa2ef45dc0ec42cf8d020b3c0ec4345868a52da990c83306324c82af8c3ef07c20d7a80ad5f1201640541408eb0abe357c475f82771d6957c613c8275206557be34d820aabdb10640d994f1a23253c41fd55eb926e1a82af4d0fb08a1215e20188572a59417682e8f1b058a3fd2af3c681084a5796350917703b54ece21493b2abc7035c10454218d021094a10559d926e1a8a441c88308a1465686990d9055e10ec8ca4fd18fb23f429fbd4512222239a1c9c1b5072607aa23fc47f1385492e78a93f72496154271ec40f1166437c7148e3d014e5672af0d3df223a500aaefd11d107d57763769134abb722041c855d98786096c933914aaba74164808836b205d0e4e1c983faa1bb0ff486e551987925462aa3c2292a8d0e4e1c995d292b710844ad55d780824852aeac21b004606941d355d382b61f1e3e38324aba306bc0d88c38a1cf439c17a437b83260deaa6dc41b29b5573e0d092baa8ab19cc20d80dd28a957362428554909b10b442654cd886253322bbd1930aed20ee21d944884774e4c9fb924b242208ec45a42bf880a0afc19983291075572e40581a4ab93013c16d55c7a7ce3522adac31f2b695716ae087e6ab87100c41f55c18ffa16d430755bf9d7a3afc2668eb8ab7b16dc0b083f30ca51f1639487c4ab770a9c202886eab731aec37c946aab6f012c0e855b5878648ca77fc0151dfd56ce06e81d0ab632384437832d059156be3b2840d21be56bc317883eab5f0a9c20688e110de0ca4a6f49098f821f9a323c7630c8d0de618a842124de24241bc559984525662ad6c3c3073d56ae0ae8652a1fb4ea487e495b8756256aad0c6710aaa56842a955a98df21dc2ad3c01d023d) (ReplayFast.packedGroup 6 0x3852177c0371bf5095e6c592cd1c45051e46980ab106a0f941f98e1905de329c38482570dfa4d8cabd87e706960d241e992871ab2011420f8147103a36fa0a3c49d0c8a192c3f485f30c1e051c65f434984ae1bf441a8e1901564d8cabd87e706960fcc1f2821511a627741778db50692107c0228987028f021c41b859b0ee2051a1a4c49d0a0a35a402e92e71112479c53c83971ca9095e653870905de38644ee849d11a602ac41a863d1066192c10a85df2d322b54729873712fa26048f388f5123217246da8cc10a0a35a4941839704ae0c9c1a48e550bd638c453c83b50d76441a48cc64b0c7a177c48c4ad5994e0bbc70c83d315aa17146608d8095ab192c31e85df05de277424e891991a602ac65e8cc10a090bbe70c89dd093a02ac660850515aa393c6bd891926c655ec1778dba9233277456a8e4f198235ec0188e1911a602ac74385c524fa244c48c891d23ce46ac4498397240e3a246e991811c022ce44128e3695ab382c4ee8cc1015620d4aa68ad50dfa4d8c1a5957b0fcd2b564ee8e1919821274282954d015618f432585df15aa1be473e8d6305de36ba56ace190c9618f42ef89dd1982127428287092a9a11944698e2b1c46171456a8d630dba49f43ad8913104a25c43db8e2e933317cc4cc8f129bfb37dc13b8e06998301140558149010d29e68f3879f106e20d44198a7919821b5439587231bfa3944904879126f14a0e65e87d519654996419845f0d62218a8b5c1f90b4539f60279350994f38744eec9dd194e191424e864b0fd2183c37980ab106e20d431e82150e721b54010801b291a45ac7058e190be62bd42e385c51b5e4d8c7154ca7904638ba4eec9dd1cfa02ac379939700d6234c1fb83ed10660a341848ca71ea320bc7dd4ca799821e246534e7d81561bcc9cb8e269cbf1e2c3c48d3a93bb358c0a480ab1ea2358a0a3c3f707ca051a469ce7d097a27748e188d31221277673e88d3097a27749ad89109ae302ac327863d0a9e4b342a649dd9cfa234c4888e5f13ba02ac02786f3047e39f446984bd07ee0f946b892ef24c315041704d719c2249846b884c71aed498626584cf1cd5397e73e88d30156397c7c789109cbf18f4325929693bb498473e88d31af6397c26789dca4c3234c73e92611ada13346bb526191a613442728e5c828f051c1704e7d897a482a72cce7d1cb2397425f8e6a9cb3134c2608e589cfb391472484c71c99234e25e92611cea499427184e51c165a6c3928e7d0dfe1e8c46952659cea137425e92619ac6482e05592b8a0ef02ac0464e759c3a094e10a86f31cf102ae1298e1101560a2410a872d0f8a1be470e8e23181f20dc41987a30f2e389a4b0c7b72d212266607876b17791f1641b883508da5902129c2531ac602ac1448e1d015609b441b88350e1213443e2846b0dfe480444c88d5a4d22344469c8371c46234c70a48d18f4e389a44cc0ab0f8a5a6c395825f04ba20dc41a86ff08d64804268870912fa479c12b85eb1c5e389c4b0927b1b8e4b6c6d047c59c161b74018826d13410a4e41a88330e560e6c40d40ab9bee094c0558d6281e735c426f8d768157482c07984d101561e7c4be88d504da20ac9748e2a81e702ac3cf897d11a2456490588d504da03cc3e282932d3503ce07987c59056382c70c927d1c55118e36e84dd250503ce2b88463105603ca231c82b0e161f1423184eb1c211f16a9f92ee88c71bfc1fb83e50c7a192c9ad89750bc60b8483b4293ad3e3852055d20b0156139470c40f38db21b6c7468e75266a3992055c26d11aa482c149870b00b6248c1078e0b00621b743e28e2b0e6e1b74018846312fe260c8ac8891268a4a0c98a80770a3a16f46d7804f0692061c0a6886901e602ac6d0837f1b151f1636e883506961bf43f385bd08fa44e4b494293a4162354149826d106e193c1fc86450c7a085423586ff113249843e28e2f286e20ac715526191325a6c49182e71c224ba4715882124ca1cba44cd69b12fa479c44c8e270e4a1c8c7088e2f072e386244cd2611b425a8c005c983112225f402d9373024a22640058d8a91331bfc9aa8099113238429b9c077005600b46c58daf0a820dfa98bc099023d4996419879ca41723541498e1ca0ef0d249084ad7828645824d7c5eb135d235612982a10e76235255dc6b11cd5235610a86f31cf241dc7038837106a5a6c36a88d51c21249e34693fc91ab19141f6883307e6192c46a84c510460e7c717874315b62aec3f6860f15ad235646a88231ca923566fe826d2416235449383971c9941de1298d629cf320dc41a846d2a6933de3c38cf69bf714a423d4d19906e32ae4198c3e93bb39e42688d7692c737ec6e58e3312c63902488c9111aee39742628e4c922324446b484cf1c89244626084db1ad9148e2918e4d09aa39aa291c4d909be3922030c09100c1094e70c8253097a011429184df130e38523d0c97505c1148e14a8e1c84a70a5470e931705220a1c136800d8f3e0fb41f98df71c0e1c2c0328dc713ba25fc8ac8523073e38bc1b5807d2476094c70888331c32003470584ef1956347c71387911a3100360008045250e00349328daf0b7a38ac1aa922a8a471e7c70389dd12fe45640328dc723ce20dc32783f90c8a18f410a8e190f423844236872909721f14b4d84f30df21bf47058e151c46148c71547a19c0e)) (q (ReplayFast.packedGroup 6 0x129c2b7452186e214844b3852b9166437c7148529226d14866da86691ae10dc62f68db51ba628742078669004a006c235802113ba213c2908d1912ce22bc4818af106e2279c2868e13016a14b2290c84f0a4236d46e9852b15ed213e29089dd1b6a374c50e866908e2213c87a89b7116e24dc4c88163021e2bdc457cdfb0d41213e29087cd14661d763388f4e8a4327742f68db51ba6287433481af2b0614842cd8ab31bf61a844b289671166437c4c890f50b8617240b3892f1456157e236846b21161b3c36480210abe15848508f690f2e1e6c94f884f060a3f6485190290e2622ba290c5bd13ba36d46e98669037606bc33b875d1bf61a844b289671166437c4c88e2921ea148489b49dd9b6a19a40d7846f08d618dc33c875d0d4225944b388b321be264471490f5226e029c3ac855513ba14862e1892f0a4228924eec46f08d619e46da86690c6e1d74350896721be44dc3ac88b31c52029c2aa8d190a5714ac570475d8bda36d46e98a1d08d611c44818ab32b062bdc6538f4e8bdb36d46e98a1d08da11ac23890890bda425c27f8823213a17cc57d860f0d2a2c04aa58af10f0e426a2f6cdb508d619a43ae85ed13ba18dc6fd94190d4137ee23684710cf619f433f8aed1a7a2bca3aecdb5143a19a4236846b08e2346427f896710461a8433c867b0cfa183c57645ed88da36d423590891c8e39246e98669037606bc230867713be19e4350896512ce22cc86f89911c5243d489b80330dc22894056875d0a4224bc0a887b90bda170c47e85ad15d2272c4a384a710ed17b62f690969ae335c4350452b881e19a4b4a94030ec618c42954dd38d6211ac7248e471afd37160b1899092072bc42078669004a006c010859b12060dc26d0c5991b4136ee213844c9b6b33042b88a411b26368633689dc9b2728942ba8a2a9567279c0588ab29aff1aac35789de9af738a489b80a70eb215445124d718cfa28aa56ec57f0b122b7268cc8b321be52744c84cc18afe28aa65ed129226d32ae45990df1322173487a4a7988d611c43358a79194f1784607c7cd02c64aca53cc46b08e259d24eec46f08d650e42a789958eb2246605391e491ab17142e392b291a711b423584e1099e42223d0c04129b10e1683185fd1f990e0e1c283828dc71d343a8830c8d4f071494680eb003a0af40c185bd2009175e02b812b09c601da2e8d19708762a1a2a0d5912c710d2620687650cb620fa177d4bd237509de37182ee84af17849e385e284a7414413e902e815714fc37a84930bae174494886a70b3d022e01e847c801b014c005855d26d1002e0068e150016022c29f89dc801702ac0458f8f00163c541fb83e50fc649849af4147900e183a005c0ab01163c5400586ff1cfa18f432585e326be150429f81468017022c0558f1507ee0f94005935f0a823712005c08b04a613dc70e808b04a613e427b954d2d36095c395872309d61c0c37f88d31ac62354708897d23ce022c4698e271bee49ec0058da084af022c12984f71231094e055808b07ca1bfc78a83f725de1e82006c25701165a6c1a482770e5637f41a48257011609dcb4d872b0e46094c38186ff11a62354006897c84ef0d2413b82570e62022c48cc0ab231a3e3a3ebc40f221e44da1a4c27704a6022c37f80ab0c7a192c7e383488e1f39842f9906e8e0b0ef48c6427784ae022c37f8277106e11ac41a920111a11bf67088e2f0be6386213bc25711a2386404586ff04a6185cb4d872304ae02ac46986fd0e1e36bc73e82768dfb022c37f82530c2e5a6c391825701563e3c19388d30e0a1bf2387c08b0dfe094c30b825711a6172471587059f8e09de7088e071bee09dc71746fd9c561b6c7088df71c5e01a43db9273132a1f5a12bc2530116095c27d8e1c84af482c129c25304ae094c708808b2d361c94468434b8376081212bce751c21094e24e857101165a6c0558f8f0dfe11ac41b88350c7a192c12987212402095c283935b0dfa55341a583488dfb234437e80ab1d063a14966870f1b25095e41b808b08d620d437f825324025a6c39088d11af5094e6b1825700ba1bf4045969b01563e3c46988331c4637dc9668d8b00561c1470e88d104a601dc444879f20e61e72382c71b1c4e3d4438742578dfa02ac096825684ef09dc95246fd81165a6c3d487a51c3a1c6c71343499cfa178a129c06b07ee0fe41f6962d2a99051e1fb83e505c1022e0a3808b04a63842045c7050692387404586fd106e32ac745484790661e5a37ec46d106e20d410a86f92d3a1b52045c7a701150d2670e87a901171c141298e1d028e211c0458e451a323942045c8471c2a022c0a38e11106e20cc1a48c3f1afd022e3828e1524ca211c70a808b0dfa1c0c60746fd8e6201acaa6808b11a61bf48ac897f24d11bf62368837106a08547138e190e4a49f436a86fd1c55211e70a87a301151c160a38e108693011427990768117051c70882531c3a20dc4198c3f042a0d2404588470f89022e0558df704f2358c279814901150d2670583490dba234c71387050e6d0d2646980ab12fe456471192cd1b1600dc9a2851d13b9051e1a48837106629e448c8146967304e467e41479c3a051c6b889dd0f52388a56ac83707ee0fb441987970f3a1c9c1834a799c4e1e940a38d711c46277641b95a892331c6c3cb48f580c6156c9214349828e) (q (ReplayFast.packedGroup 6 0x29a633d969493cf106c4f34a5f8b1259b252dc4d11d9d295e89d844c94a715cc35049dd836a2772526c0f514ad28ce33e868114d5277e0d9867513bd28ae33885e693cf035c88b49dd906655e2297c5750a5d273e06c94b8939b19d406c81d09223104448849cb863210fc86549c988064f4a4c7c409221e4f9a4c2d111037d244618c83b906b5240e18c83b9120310d41ce48d58792089c1ae487b88623d1a427c0f513d91fee14582688fe7109c9094783831a1fa430a478193ae278c8e789da8ebb259c86f93e68e9710fcab047138b161a8230ec2950481170613785c084f3216c13c43718b1a3cd213cc6cf0d921e5c03e86b106e209e45698adb159e1e1c2ba8e730c3909e61b8807d0e261ac4236846b0a0209e436786c10ee21b243cb874314b607ec52f8a5714aa1e1c3b1906a8e2b1d0c043437180fa1ac41b887590d821b3c3b9846b0cda11bc2a781ad01c6036c36487970d521c546d08a5e8e2b36844ea8a570b061e1c7398d7e8e2711ac23686af0d6213fa357c07d14391ab6347860e8d5303d4529461d9afe11b40da8e710d5a398a2e6c7630eca2a221c2c385208d172e34786108b830dac53a452b8292169204bc43723e501f603e852b098e025c2e6846b207d14ae2e6809708da11ac84486af0a55025e03e84c109a61734480407d8b96025c2e08297051e0a5446a826d08d620a4411904120623fd4809906120c600f403487f300f9170623585c111a9173604b8149003612f404480968b97025c25e801b0119170682d84c320811286ace89b688c341042629046812f118404b84a1098a213a250c46d208e1186235846d012e564435484bd0d9e1b2436084cf09b61d142508ec9104620a484a90930b82172c30e875d0ee2118484745cb8d9e1b24236846b04ee1fec3cb90908b831edc13684db099e11b4235861f0c421c548128289200600bc37491f90666265a250c46b08da025c417959088eb1a54329409788da11ac04b84752c3e20a47754475812e244423684c109b220a476c44618ec62b9a04bc9110d521b3c360846d012e17ac23084c10c3e18743ae8ae70ee21d8c76d446188da3b5c04b8461093e11d43ae8ae888eb12f44e586a90b3d118623680971dae127c3548af112223bc42e684750d821b2425e846b08da587c7758745012e3b5c24f89cb0ae21aa4367867b1faa20bc4b390df08c21dc43ea8349154a38b454444619d523bc42d287d506922aa454680db1205025e48886a908da261476b8ef10dce1e0c04b8afb15ea17042e58aed0cfa128442186a915f6195c4e689cb0ae211ac236961f1dd635cc23088231faa2174779896512ce2b243db924d125e437c201874b107d172e57e86cf0d922bb43cb89dc812f1e0c364898508da272c2b88ef11dae35cc48886a90d9e11c44c7851d13ce3bcc30786150cf21a5434b818d0f2e3bbc3fd809715d21e1c57c40978f6e1c4c37385c10b96118404b89cf249a1e04579409788c21e1c3bf8fd5139229ac4a3896521b224bcb1d809710f5279e4c2846b08da587c4118eea931f12f42cf47838d822614235846d2c3e3bac36784710eba177c31b87711dda263c3c1498592221aa436786c108da13044c2861d0eba1dc43c18eda930b11b448884c109b23b6476e846b08e226142ef8637131f208c307498592221714519491188d63ada30ed64f15f6187457b47838ec62b8a13bc69504ed1aa6235846d1222263c3c189850982133c6b386a8930b263c3c1846b08da24444c28d6b0d5126164c7878308d611b448889850d51263e235846d1222263c35489ca93bb1e1c77749cb88da11ac4e58ed11dae12fc76f49cb88da11ac4e584cb09ae422a4e5c46d08d6425c26290a4931f11b423589851ae924769f38a4c92271a0421591768c7f0ef418c863f0c7a006c4118829073e3ef41ae4903840e4d5a356cadb15a629a42ad855906cd0dc6336943881eb03d435683708d5311bc23886a88d5b11b423586ad1afe1ac44c746ad88da11ac3588e588d531ab435486528d5f11b4237846b08e2374c2b886af0d5639644c786528fe743c48fc452b8b1e29021b8c46b08da0dc429587f301ea2404269903c920311b482247f381ea11ac26384c1207d1e0e3c1846d08d61fca295c84f01ea14ac25f88d588da411a295c84f06e214ac52048d389ba531a457c697040914ae23586a312ce22cc86f852b1af5213e23590408fe71eec76684c71d9d1eee26984c11da91e0e26d88d28bdb32f44c8437186e229022afd64728a10dc61b885710cd211ac5158a330cfa1a8468c89668a430844109886e894f10bcb464371945619a42b880f51482188435189671166264486f90f50b8625940d7867d125e059c2af8571195623544b386a3148103d607a8a4104f336d4357827915761484253427984f20dc446a8a328a5b03e44c445218d6239a2253c6ab13bd09e653c80f5148109de23684711a7903d66da86691ae2148451283711b6a2874230846f08d625944b3896912de23948ae88b321be32ac450898d132238a487a913702c6029c13b87cd0eb2244c48e88b50aa215544e5859b0c7a18fc4f28ae9267e1d6c054867d151e03d43e887bb1556529c53d84a701f61e2c17a813504f21ec2253ca8f081e06bc54d88672d0644044808ac708422af207ac6e70fe625c4a84878301ea) (ReplayFast.packedGroup 6 0x20dc41a86451066192c4ed80170032494c0d3860f1cf21d0443181f3011d276e00d808d01121cec3a088630daa07cc4b1c0230345197e41183db07da0fcc1d0865f10b31c8414782688cbf192c322861326fe0fdc1f2800b07b64aac16d88370c9e18f44ed813f011e02241368043008e197c69b85550e821dca32fc64b0c7a1784322864f10b2002c1f983e506ae0fb41d0854f1cb2197c4b18a410d66376a520ca4106d20db4701465f9a06314466a8d170cbe346a520cdd11b4a4a3c6e649db87da19140f5864b0c264aac327863d1482216452589da94834aac02180890292276e9bf8a410de2276a520d37f0c9e0fdc1f2800b05b620dc31e87730aa64c3c4edce5907ee0fb4183883315aa276c7134a338e764b52512c6b10aa5285e00583e507e6283e41483589403002c6f983311b7d27e602e84cf24690f6e93283da908f460c70845d7801637821edc5d7105e211c1ed96a48baf20bc70e43db9c3a38541ed84df1c310f6e70a8e1d0016378436f8df704e61c2c3be882b104a1cdc7158e2f12fe25f4463879f15be49446d78dc702aa0f6c02192d901120f241e192df03450f6e4c1889112fa1e7c4bf88c71c3a002c6f086df1bee09cc6aa8d63005e248c2eb806d04460a9c20683da81e703cc27184e51cd5211e4fc8727106e211a4fcc82f13e75a9470e49ed8cd24bb24f1d1830539277e0058df71bc209c46b149db9cbe33dc67949d7808e261a229c58108a5214642881c093ab16bc2ef484f8b2a46123c1c01b05c20b7404c91988f03006c21d831922024b3c0dc83e31d3a009a3bcc3ef07c20d5a06ac01b01920352068c01b01a24482062c0c503011c56b028c0a8d5f006c37c81aa88db006c3fa803488d7005c0d240f58036203c6764025a74e43548e7402187fa4f8200dcaa50042009452484270cfe1abc07a846d003611ac32d84030e2a1d0c04385010ae2461238ac46d08d613fc2b896648e271974961913b00f9195608b844122e509e686c90d3217a1e0c9f440218042285a07ac2790caa09e407a463f88824e6a07aca410c7e196c0108acd01ea29440f68a671c1a2b0a31fc63f03da213a31fca410042081438a840314490e36201924880fb10046dd4021909e07e4389802103de0e32010c71300fa09e4520863f0042275c53c89e3023a487c4ed8a63085e5a1a389c2791482009431f807d0042213c0f7811d243e1c4a09bc435026d1c4e52489f32aca2802387c3b91ec51b3e33f93de8d931654360c4312d1d173621b91308b83035c16d44ad8cfe1c4a03ec0f500fa27b209bc3b9268d01f62e0813704f2290403e89df0cf215c425645c184f245ac09b44adad1227e2253c45f1fee3afc13d903288e3117c151446fa1ee2aa4137957c871b03d44ea4137909e04dc36786c108de11ac3b995fc827b0b1482941378d9e1b043ba8d930b9a414a03ec279148201f431e86cf0d821dcca1c877880fb01f4419827914821b3c36085710ee61b2454c846f08d61b3c36087730c7a15540538279095a15c45208471071a166c507806b027a07bc0e28a330bc2129c32b86a112ca25a486c88a1026e1e0209ec13d07ee0fb431f830c827b09e436786c10ee618f4237846b0b82155409e8ab30b491b265428abb15b5170636786c10ee62a622b2c4310f2203ec9d244ad8d9e1b043b98e230e1e2af42e6859b0aca0fdc1f6863f0d921d0c25645658d9e1b043b9863d0b9a283c13c863f00160fdc1f283ed07e62904188882f1052208c3a18f4f260a2a3c54685c103de37bc2b28d9a8b830fcc1f6839f08e211b4322860f14fa186c7408dff0b8238d2547c765151d1c3e36786c10ee62af400583e50c8a18f41f9846d08e220bc41488230e864c143078ab30b9a37b473d870f14f92ace0a1802115652af62b8807d10662a1456d827914822aee33f9688956704740f78a0e953317347114a8d88da3842535c87d107d1de636786c10ef218f454685cd1cdd24761fb891c94c729ac4ed80f914c529ae08480fb13ad15962b28a6b153203dc4f14aadac9a3fca555c00b05b52aa6805827320652a9613c8a409523045ca984a7d94fa2ab410f8a90953f061c0e848458cfe211254dc77d2c5529c6216897294db090416e4a59abbe501252ac8b30e01293609d8034943b10944734a0f803611bc23580210a9a15542cd80e4894f129c53649e58ee246c24eec423089d24d6b3086a2923b002c16e47158cfe1a0453846a980160fdc1f282dc894f2a6c25389e48cab0094520463f84f22904012954a84ef1d9c49a402590ba285c03e8277141e111434c86cf0d9211b4012846b0caa18fc3cd94bd100a208c0d381eb03da04fc0a185030d51195613b869b041601f4507869910661a6c4ef85a3143a1b24236801b08d6349438a85008c7f01f450789dd0caa11143648025003611ac08b8de903da069c3548a4d2182259c86f8a550ce2166c0c180f51a4a296431f891c94ab03d452a8a398806500a507ca0f10ba2a244278a390806102454f4a399466289651c9695144928e6237846b01b219d42aa854f0eb215c48b44a0f804a283c01283bd139609dc0d24a0f8346283c23684710d2a200c30c4a0f998228cc32d86a112ca43644f98a3923ea283a546c46f08d615c42a68adc95131a6c53dc85d041129e62bf859513c529d632d84032d15)))) (q (q (ReplayFast.packedGroup 6 0x2b3e24f856e959b436c8e74a498cf62922564c5b7033a184a563c01d11b52036409880d02152b0e34094ae957b100c9e8844e90fb19fc32b887d27cd2aee1578307222e1abc16d49858802261403e4ab39166437ca8b47bf8bc61efc2ef4aa99166437c4c8910910792a9686c91ce954305b48fd84fe95330e241314a8f85a60b5c1fd46918d221e72546c36d06d24072542cfd706d63f0a254c6c5077a0c6436386bb095129f678a95fb0aa129e63b29105136a26dc47188b71a7254144c84a6b8e9a1c940854a678f8224f43f34a638aa248447f94a4b880657e2524c6570d3d26c64c889b11c5128ce2d5867b0c01285e1f983e500160d5c3f34a018d1e4c1a4bac6ed0e8925b63a788f5813a146a00dc01b21c9236e00d95fe918b006caac489b8036540a44cc01b29e1222e00d95ec908f006c46d481580363f423fac01b24511d7e00d946e8e6f006c67646fd80364fb2375c01b29c11b7e00d91468dab006ca7641118036044235ac01b2929197e00d95208c67006c40a46258036392a30ec01b1c1d173e00d87f48357006c0d545238036367a254c01b28e9125600d946c87db006ca2043db803645d21e9c01b27b90c5e00d920c8527006c900410b80361b52013c01b004d03ce8d186c50a35022e022861c80db196c33f8a6a807b01249a9402f8b5619842e7400f808e1252000c0010cbe0f6c703800b04fa3782000c02f2306006c70c803d01e600bc10b865f0e620f6c00588370c9e20d4322863d0c96000444d870900da022c193810b0e561b544b586d713b648fc028897d23ce003c2578dc300c626941cd81551b3653848bd410b8036192c327800b0c8a18f444d806d042e20dc41a88330c1e32fc6a088310df6480436a87e71bde09742de8cf50c4a1e44085408b805e3864000864b0c9e002c322863d113601b41ed865f007a03cc39883e507e6022c3f4860f1a125954418408b803600bc70c80010c96193c00586450c7a226c036865f0e1211941ed803d01e6085c1228837106a0f9441983f31be61cac36a896b0dae1bdc1ac923f095237b45508d0d1a1225f43448611101606344d28d03236210b466893cb0ebe0c5c4b8406d801617ac2f985f51be60a4c6e1400180360f6c32f802f007a03cc10b800b106e20d41f2864510660fcc32586df01161bec7e086d506ae1c0c39587370c1e25fc463800119663434684822304be00e468187ed1b7d000600d865f0dbe0f6c01780f3106a20dc10b803d01161bec36a87030e6e26048d5897d23ce25fc463800b07e60f947e083570fce16f432586450e56183c3e68e19106608841e992730be6000465f8d410952188c036825d0cb6594c67a89ad21a64e9a1e9ce33066236da110ca011c81022e00d865f07b600bc01e82170e6220dc41a808b0dee1b54055c72b1061022e1ed865f0dbe00bc70c80f30e62022c71c8e611d1a1c2491f833312fe25f446391e71062088c00780011baa12bc2f582928117002c1f983e507b60d6432f86df005e386401e80f3011628cc4ed8709247e01444bf897d1306231c8f388910442003c0558d8d1b9603160aa92ea8157006c10b8333168636546eb8d8102aa009c06280888117002c1f983e507b60d640798765123a334201ece1901e6197c1ed83ed0bae382c703827d26fa00f404583d31c21022e36f88351ada3604375923f064e25fc8ac88c701164d3c44585bd0fce1bd43b58d7c807b09f49be86df0156399401e897f16962074733403da6fa399401e883522b2231c045934f1116088c2de851d057a0c9c3f386f511323982055c27d251e1b7c384923f12fe25f48f3800f0a4636bc31980ab1b9d148e36f923f12fe231c44582bd22b24d3c28e897d23ce1ad447a85231b0e3614319c155008625b2291d2551b3249dc6cb43eda30600ba079c65f005e386426688468157010c4c3402f8cbe1cc41ed800b07ee0fe41f283f31bfa148c14f8a4b01e60fb437e802f0c6635746bb8d8109b235a437d8fc1015625d41ab8d591afa355c17188c48c67002c1fb864f07f20f94322863d07e6192c27284dd1bd639fc72686fb1f8202ac4ba83571b7239ec1718633118b0cc41628c9e8dfb38d42728d6487db357c2728dfe805f002c1f983e50f9a0d64398829f1bfa0fb40178d5d1aee0ccc2668a171ada12e41ce8d5b06d232ba017c00b07e60f943e683591bfa13942688deb1cba00bc52491f90dfa231425c879f00ca3742528d11d2769292e1ed865f1bfa1cc400592710a470f6c005865f0e620a6c6fe808f011a052402385231751292671a83331cfd28ce73283331c651bf61f983ed073e38d46ff86fd1d01285e6c1800b1aba35941f683f31abe0e7c37ec26f26e9197e70e865f07b6285c414863d0c961bf437885df1c3238ac5208d631c16171426d8d068dfb20d441b8a330dfa1b2c3a246fd803620d441b8a331046285c41486450c9639e436a860f0e42290437e8fbb196928ce00d95f3146529060058e071bc20ccc71549db8016276c6f28df1066a369a4edcdbd06660cdc6d94963801637846c582c51c45197e70e83f707da197c390828f04ce023c09f8ad50619197e1ed865f07da0fcc4b18823073d258e00d8823106e20d44ed8a41011a022439d874103ea258c36a4a418c8a192c00b801924a6069c0fa860f011e1d0473c49db9046) (q (ReplayFast.packedGroup 6 0x6400f814501c92a9e10c821b08ba0fec22f8215042e4b74af989f4944f045c1834a259fda3ad4138900a94433e9c7da83331f19277e00c801f0366039401a49018432086c20996212c220fea452ca0502d627a231ec8a515690dee3b8962083d318f44e881e907522404201837b15e251745788425154d0dee48081e90752006401181bb03020dec517866b0cd2100c22889071166437c714953921ea20fc0538a210f9a1d64b1b8a24920307a431e8a13042e006410a84550796116c4fa808725ba277c88c46d5875611420f4ca050c7a289c0fe81f715ea07a410b8023043610d436a890083d3085450581e9075a104c7f6821f13ed2bd652e89f4944f28142048a1310b629148638a2695e327bc0f889e8954f241486c94c5144d297610b8019042a2974ab64901842e086c48049fd87861d0c418463d83ea07fc0fd885b0c7922963c38aa68c7b28144f48a1313de291421289c727c6289a1bdca052b0627a2110c9ef03ea27420f4c221004600645768181114a08544f4863d142610840f491191b66379419b82eb8cd227220f4c63d142610844f48407035e0c54110802300322bb40c08af1148a0dec22089fd05d606340f4926f120a23bc47d837705d23d4a175c9fd042a2bd412389f505d6208ca9b42eb880e06bc18a821515ee3ea41759001135a4ea257bc7ed06ea28d47c1816b2b0228ba57ac217042a3e4c7f1816b066e28bc810881d204656043f68a3486f7284c4f48407062a008c0d189ef28ba0dec4828907146a434c45993b526ce1fa451785af040a1aac3094af1888a1b4e42d82048d671a54ad2463d84421164011801915da060445286c30da64464325863d0c8a276c50b8001021e4a4451087631c710886011801915da060445286b303462bcc21c911915ea28144ed8af106d620741104af5804600640c08a05042e36ac1b58dbf103a276a579ca050756284a359caed0d66281401180190302085c10a83ad13ea2bd47bf8f7d06d60ccc7c38af31f092bd61d689f5042e08541b4836d1f123e641998af31f2d2bc610b8219043608541d583311426376c21c83fa8d672bb410b82150d660da41b68a05066a0cc47f58fe88d672bb410b82150d663edc1988a048d67085457883ad066a0cc44fa8fbf0d662bce40f956c95e32bb450248a58032008c0d98aed03022bc45028023036a22940d18217042a2bcc6fc8de31b9236c41ba83371c7e207471d4af3842e085457983311b820da46ec4af39b520da46d14af1941622961f581b5042e008c10d88a495db0064011821b042a0d641ab87e303052ba6482862b24ad29368d18614914b0e7436ad5cb073d173e21d82af061a06cc20d83fb063e0c8455d80cb01ba009a2a2c57527610fc62c7857f16c106b612d8f62815706dc0dc8027149a511201ec411035a00f41f883e30b9e0d5a01ec03d086e0abc20880ab0a8a432402588a50da92b8e25386a0923b16542bf8b168dab247436a8ae18afe162460d46d5855e00f488080ab086e43fc2a28e572192012c5708235259e189436f877d123a1b540fc865b15c62ba45ce8c23081e1a04b4a4ae992e649742168b8c95c72e0c5b48e0d16f51b56157803d220202ac21b90ff0a8a395c864804b15c208d496786250dbe247405386d503761a6c2d18ae295cf10cc32d897295c7111c5718b951856196c92e4ae395c6453c5ff9113163d2b8e5718b050cb63832571d0ef20a61d8c5c94ae1886e07cc0f786d483570c340d58306923b1514055803d086e4b3c2089119123a0f4c0588b1c923b02ac15790c9009610dc01e90ff1cae440420881ff03fa1b54452c0cf11311b5690a95528a8b02ac21b82af082200f42a280cf01c222622a2c1ad01560b641ae86f5086e00f487f82af259e1dc4362874d2c521894aa088292665129eb4189668157104415782db007a4ad405582330df210dc7de85cd0e9a1c6c36a4135826a229435040ab886e104415782db221a08cc01e90ff11364404aa981151e1200f421b8411055e0b6c886910121fe0d0425380ab04d1129e01e84370822446415782db04664b3c88691012aa61bac95a86f90b9a405436f8544840f536c10141ad855e00f42088437035a081c1f183fa835b10dc15781ad2192104401e833f0b9e0fea0d6c1ad086e0abc024803d259e189442e912a843b129c48e827d0439247675782811fd906b621b803d0eb206b415784111a2a446402492cf0c4a0b643a686d50dbe0a4c38d809708de0a6c3758545886e2e1494a8bb2807b10441f983f7106e002c000835906ae2b8c01e891d05b61bd457394b110521dc4574854515c12b9e20883f300161f8c1ac403d88220fcc005835706b220dc1fb8835086e2b9c01e830d060e1f841494ae795c60fcc208800b06b21f341ab8837105232643f0896315d22b9c0f7817915d220cc043954d19422cc465290ef18d52ba60058837106a0a6cab6825d02152b9e0b18ae70bd25532573d2b31875095618682550dd52b8e20883f300160d643f18ae294e70a6c2378a7295c710dc20881f915c60fcc0058359106e0fdc414881d15ce24744ec82da95cf0fcc005835702c60d6441b83f719322b9c4b19275028a00f49a382a32aa52b9e3e692b316d92b8e1f9800b29e92b862f4850895bb3d340ec4adb8cc223fa569c425100252ba2bec6830afa) (ReplayFast.packedGroup 6 0x110c44543ff84f2282c509437b84f2085c10a8ff1201e09bc816427986f628bc4fa82790da21b0c10b80190432008c10d8215141e359c1028d71221a0b7c16d818107ba35cc14d82990e8604fc3b883ff1046218c4f495ad1bd212642a390e3034d27a64fa821904f235c4886837b0032008c0c083ff0bca27a26b9ca0f1ace0dec517820513be1b4436588252b36218a6b8ca0f13ea085c10a8145053220bc14e4d6793ea085c10a8d670796051414c4a0f86f628bc4fa8a0f04150dee4fa8279042a086420d837b05b535b61fe963095f31a3c8b6437b8da21b0c20d80e306f508861108a12945f27d413c86d10d860864011821b042a07a457c9357219228bc88687e325a135ae40194bc9ad310c48754d678432085495f83e4959b2b344a64d5d8eca35726b2c67d1ac715fc8c24d5f8afe1e2c0848b012bcd35762bf865b21c1356e3328abc9ab310344a4876b2759355e2c091849aab1d948704a458862196c5224d418da21b2c3cd4a0b875e282a69ec65b08a534de2ca96888d3b196c34e93e69a37186c8a14d19842e08545124d17902a2d525aec5af24c659ac3084b558ce60f6c8714b4d96ba2d5461d8b4c9a1b4b14b1f44e98e6a01c42744d09a9221d648b44d078232009c3fa95b49a070a84022829a99f30e541c783fa99ef085401382b5062e4adc133486d80be02444364cf5864e37d2679c31f27fd33b62ee919099ab1bfc73e43218ffe0c841d0439185aa0b441c84cd1829e0db40cc4cc1881a57a441f4ae9884a239c5749662997f06dc1e983e2997b109c33f958e84a7094c7f94cb5887620d44199173106e0abc183912b052532ce2018800827b04f478c437987fa0de229ac43f0a691d7e1de875e957f160455f4a17906a285a519c61b14652a3e0058a8e995f06d4aa447bb89b61eea469c4d511a532ae1f394e4994f002c7de4ac98d2e2b22563c017158d1c3e21a870e93ab19ac4ea40c5809203124e5c3bd13951ad61f486b492db14ec4b6408b8de6022a3e2c2170f8932963b694a0868f0d1c0e3818499431014ad842bf858a0afa64fc40f2a2d0936107824c993b06cc67c437987560de2635c40721f91d7e21d875e98a30f9cb14495b87fa256a61dc3fd28952d8637695b88677002c19d4b4b881a537a32fc3bd0cbd1bbe37686ee868b002c1a246b587ee1ad25a1d3e317592cc619087ca9603108c315862d0ada4e5449f83d12911295e52b869e95fb085caea4aa5954a259257dc44307f5170620d85c093b31b443618219042a0b6c4ec962095f30f240f4490192020f9257ac67d23092bce33f942895e319fc4dd4aef880259da576c3a908a12b661fe884e95a31604ab84abf81f6589253cc4071c2529162ca968e947b196c55e447f88fe501235cc7d30fa21ae2517c21b042a105c1ab4a05881e0ebc22649f78c3e363a4f4c9e9140a560c517422183d228f4576841713d219a44fb8a79267e10941104a3d93d2216c0f483bd147927be3e689ee947b0ea43348a0b148a108451e841714f12a5eaf4910494f3598c4fb41ad877606b252ec359181e0d5a51ec4270802086c10a8669150252944c249d1910a01f231ec3ab0806527c41e43ff905220acab642798c7a0ea413c87cd13a229e40f681fb07920f0c51e8a9714ba0ffc226890721be2a9e32d952c94f309e43e6863d07520f9450984030786282c53c89e895033c842264a799e4249ba178c98905e25012532c67d0d3d2976212842114c928d632d869e93df058ca64427987ca09e450949df842e08642208a2684f318f41e481e907860ea41f2802313be068c1028a3d07fe281450589ef084249bc3408905120e2b7486f8193146a09e49f38a2e84f31a043658217042a19cc2d786b30bbe2914a2d827887ff0ff41ff8a8093bf18f41e489d103da06d40f483e5083a2a9c43149d193a20f94509863d10562afc092863d07ca0f240f4820904160f0c4ef83a915a22a9c0e58403140a282c36886c3042a108418a89f7271224143b98a7914ba0cdc6ee8f0f2a763fe2568c63d079207a451e8a45080619fc213865b109d2afe09289df0c7a0f941e481e90412082c0e38aa707ca218a14bc501052e13fa55cc4192ccd2ade32d8856954f20cc2229118952f0f945094a8d9e363c942fb8f0a94f32bc483648a5914a28ba52ecf8b1e020b147d04a4f83960fea3ccce8f00f918f6ab687431052208caf98217004629740a4813f149e18f40d18a0b03ea29e4ae9463d94ba55b44118743105257cc0a4813f0da21b2c10b8219043608548a5839f2c6610fc0f487990c7a29e653c8ad90afe2b4253cc58f0af62bba31ec2151fe640bc82a9057066618f2527c3e5042e006410c8215003e0e8c1ba8ab715062ae454688db2c66293c1838a97054e29e2546c1e9151a2afc2c7902e951b2bcc5054a858d0229ce206969486eb29cc1ba8a851f890dd61ba8a8d201529ce81d8a8d1fad290620687650b1e45a2507c3cb14b90f9622c83e493671e4408489b287cb117c1f28aa70da21b0c3b98a0f193a29ca507c6d10d861dcc4148c9d14822a021f2caa707ca086c10a8af5078e283a57acaa715ea1b44361877319392bde10b82151c3a37841398df695eb0f1c5394ab590961e943504a73842e08545394aa7954e117410c821b07f606cc55a803495e33c8c1628ffc956b))) (q (ReplayFast.packedGroup 6 0x35de40387fd004d35ce1dc803c956b0f5c0d7846908ce2ad26b8c5b528d1359e20d80d703a10f5e1eb89e893d71a5c10b81ea87af0f5c4f544658afe119268bcd171461356e2db8a769a8312042cd96710a9d12263398217042a122268cc85d148d345e30d8a3699831d946604465a18224e423249d3880646121ebcd1713e207bc0f68a1513a628a4201865b08d2119c33e845312ca24bc1eb884e9a2f196c234846703621a04497890514961a0432d81b108ce11a449789651a2e274c69e8a289a2f07e450a4d078ce6438a661c2172b0132fe2108a56947f111440b8e2093d327a451f4aeb8cfa2baa5aac72507fe145c375446588ca119c33e856695fb16dc0ce81732611044e089802295ef27341044ab5932219a479e49efa1be22cc4c889ef21e92ac63479262940f4ca45034aa38bee4ed2545c0010ca5261633489849427011c0444a0b88d2119c3448a1289131224a1e49e994162a044f44a83916653da540c403218e28a248cc3190e211dfe240877f0f9a53acb3887591232474253fc0a727e526162138403130a27bc5404a798f9a20fc3ac94ea93d328540fb89e913e129de06680df004529ae201945c945f1d8c55e4a13a7424f02507c763226d27a64308a1510b6291c34681b1141e19a44f581fb13d2274a507c46908ce18d444296169417216c52349e9a1de28a24efc8bd239d276634b93b6933310449024997838a57240c3496b81f6108c2c0867d1602461422983d127ea25924acc37b03d524860dd914e9203354c63495831a250e2e1c4838b2845176629885d91ec12146256862d0ac9211e1cb880da2aa29e23fbc46708d223fa3f8c43b28251e0620791688eff19c495990f502c626dc90b92c88e070124ac481828ddf1cec11390c90dde390c15987db004d1ade1829316861310d4919941504b60fbc3f494ad06110b0e1ea82c310a112b621885810f2225ca1cbc65909590dae22f803c867f555c04642599f1e1f8c9ad420f856a0292045c20f120220a4417871d0e42022c80e901b2026402c19f8f90811720bc42387390e761c74045903b04de09d47ff92b91d8d022e480820f105220bc04580691f3640c481c85c91e25022e1078901105220bc423871b0e0609bc13a836b0f020e5c12c8ff501164e0c18c95f684b301a42f99273124a24a44ac88d70fee1adc12c87b70f1241c21cbcec51d7a3a9419fc5c9066a2662107c9011052211c39c873b0e0625ac0348997041e09d41b592d91d8a203475e420f932e24044b5820f08ca20a441788470e721cec38d86bb0e06276475a90371c0a40c481c8271072e17cc3db8fed1242249448d927f22b246ac4ac833f24fa1fc481588430efe4d6c4d185bd0dc2188c81a869b151e116443149d98e721cec96c499792d620bc423871d20761ce439d871d04ea4b64763496b8e3a1c8480e8901105220bc42387390e761c8435d900b25b23ac402e896b2036404c78985bd0b8a4d6cb25496b84f63f9c02e827b1e263fa42de85c51fca014424c491b809e5232480c71f0e42211c417891b12023ae248dc847105220bc39c873b0e3a1c8438f902d201e4134137836b1fe21e0404593830632105c96c835a920340b413a900e918b243449b890521a6109c33f865b156a28f2452c1170615211e39d8739175120563b18d5a901b17cc48d92728feb4f042c191228f071654a1547818e722fca3afc3372abd088e19b82228e6f1edc9954223932e088a37ec6f50e9e009a00cc0191a2d1bae00c8b548da7006468346d1803232fa365c01914d51b0e00c880c8b9f00642e744a9803212a232fc0190f0118ce00c878281a3006406840d58032035207ac01901e9006e00c801a8c3b006473c44958032231222bc019108d0ffe00c881487db00643fa43e580321d7a1edc0190e6d0f4e00c86fc86f7006437542798032197a110c0190c65086e00c861c8433006424a421780320fb210ac01907b507a600c83d2821700644b540278032042a011c019004d007e547823e803307a413c826d042a085c00c801f010e20bc9e1401f83d220bc00f81e908ae08840fd801f84f209b400c8215042e4f0c046801f03d2115c011813f0292282c10c82052a62001c4158a0f077a06044f488a5066e519455885891545086610c81ed03d2115c43181e9104a007c36886cb087e2bf434a879b039d086613c8215042e4f0c00f8219087629da00fc27903d209b422b882f079a085c00c8219042a4f0c043801f082e051416d401f86f607a413c882f003e086c10b8a7f1506091c80c878b15150dee0f482bd105e1b4436187730eca09e410b821520ca3fe413990168437006413c826d042a085c9e18087061609e410b8215027e4f0a00fc1e904f209b44178217003208549e180871a82277cac581e904f209b422b83cd003e1b4a0f4ca1304f209b410b8019043607a41cf837b07fe0f9448084131f76276404341e9842e09e410a846f105258cc1bd845907fe10fc0f4886286f7085c13c821508de20a4509826d003234648188fed201640ec04684fb09ea59e425e902b06f6330c034926d24e5284e10b8279042a208c237445784f2115c4178af6941f09e410b82151ffa406c139906888af115c4804a0b84f2085c10a89f5a0a23fcc139901093d309e410b82151f163e441398f9e803f006410c801f1066) (q (ReplayFast.packedGroup 6 0x2ca2715d22116292d265ad93e71691389e31c93229c471d5c0134e219ba6082270cc3ef28e1385e18c83a69c2b1dbc3b680269baf375c0114e13a9fa37ca708c22b004e1db4a484e0f8a2e0852705d48d1f1e1412703c1df04110b8ea6d817311b2106c0d982e3062e3452171c8d929b6038c33a841b0366115c18b851714b60b8c3b7876d004e12c400085a51c0b153c70b85529c07126c9af86f7243938068c882da9bff2074412835a94b7002cab748d3a836234c52d90889bfb0fbcaaa4dfb842e0c5c0524dd38196374a6fccbff07562fba6fbd3e718612a7e31c85b7153d37d67b080430a0937ce39c873f004d256622089588dc31b846f8c67d185537be19294fc9bdb208c30a40f381e6194a6f5c69b10c5379639e917f0531378e29982829bc356044ec87291bb53776a238ca49bb716bc1ff8d77091a59ba6ecc1df042e375e18b8de69bab1a5c56486131ec2541a6e9c0dd042d3746325860e9b9f16d43094aa7855e2a9a1cbc39708a6306a6e6d18312a644c26e5d2f3030d371e40e8ac88f9716d43e54aa78836551a456c0cb11591b8632d8c2317de30c42c58dc68023434c9da90d9217a2a9cae18a6b0f6e1b8454a80109b93100cb184dc78eba1a8234ec57f0d39370e16d82df0dda4e326e0c7e70dea48726dfc79121ce4e9a6dec599090214022bbc97112f914b607c868b0a5a1e1c2bb4db9994a009a456c0dd0045004e0cc88ad00251fde2d987f69b6f37a416083ec9b670eec11383191b6650326dac3fd156936ce3bc9563056205cc0114db1880643b4a2e49d192ce25bc87689d09b5f54e48aa83969b5755744e04da9880e07026d3c6bf261936963ac95069b4724dc2294da1890a1542439c873128d2b161ed8ac49b3f196c3509151129135fe45990d0855b0ab44a248878d02221c56144a7894e35fc42d8c35084e585c48290d32782309a6cdc6612b85366634488de9b2f20d48cf486da89e59f21ebc3d710d91ae61eb86b893630f5c4d84d9587ae5422126c3d70499004e1eb801290ef0f5c43b486587ae2192008c3d7002125161eb8944928f0f5c4a349a387ae268a4b8c3d712e121ce1eb887290d30f5c4344d9385620fb26bfc4a7163630246bf81fd16fe364c99f8bc49b2707f45bf81f717320be46c94d7f9636129c60481f7173235fc6c9c85f1869363628585529b171d64ab44d85881a440a6bdc4ff0e523492253c4a71865328686f95c3194247b2224c4030846112448396630eca0a9c8ee8ca18c5e3282253c4a7163635ec60484030b2a36145ec8c270cfa286cb4a9169178a307c6c3c759291536164b58c269b0718846164d81863e0dea4b5c78b12d535ee253820a9abb259c4b790ed2b19129e2538c329a130c549d94c758cfa309a253cd0918ea129c58d4d19881a3572253cd19184e50b469e84a71789342642e8d089a9b142c05395a09a4334f407d896511ca0bd2684cb1b17b2342461a4d1983de2dfa684c65b1a41326e204969490a316044284c7598ea082253cca7910793236893896698f30c649d149e9877227a263acc7510ba30d263acb1b18ea326c8778d4c98eb34641018b1b18ea0abc21b8c792b0e25946bd4c79855e19fc6bd859512ce437c646840906d631e2646d4031a12323263ac65b18ea35ec4b290d9299a14b467d4d7faaca2f626bdc65b1ae319fc2ca86a098eb1b2463a4d21895a309a68ccc330cfe2c6c69b8bc49a2f48c409b4cc3a1a65492575c68b0f1604248e791930a890b369fb8767017a51441ea8d2105992b1610d94bc94bb105c113831914b92ad621390c527bd291e0ad81a6918b23144a64a3788464612518c15b1956069a514c40f2c61288e2bf87872c55286e2bf9688942b017c506c0fd13e322cc86f89f0941710bc2bf81092d0d281e8a88a5293ff550cadd49f187ae103c33489910382500c0a7803326710dce21981b121b2434c1b988fa93d3104418c93a30a4d1fde0ba810e8d872314b0b4527917a26fc9da8ae50fd2063409b446988063f3a233c6c31985119605392ec87af27fc293846513e227a43fb83d713d219740d7846908ce345c7a449f193e20f5c20789e90cba06bc2348467146e19ec7a4892f156a187c4588965135a058c50d8e290d42029c2b8953d27e6288a4f8c52708cb0f5c4f4865d100652f43be846514511fde33d8aea8a4f149c4f846359ae2009a293c9e90d020f5c32e81af08d2119c293840f0c6a24b43fb88b9136e259c87a818b1416281c562452787ae06bc233846913d21974340892d136e28349f58526941b27a434081631569149e1eb840f07ae06bc233846913d21974340892d136e4eec1eb89e90cba1a042338469035e18d445c81c1014e58dc3fb89670d4215c449689b7233a44dc1eb89e90cba1a042338469035e18d445c81c10fee259c35085271445282e1eb81af08ce11a44f4865d0d0218d444295f893ff27fc5234a079a3227fe4f483d713fe19740d78a0b145127fe50a8d7b11720f5c4f4865d08d2119c0d7867f1e920f3c2198431085a27c44ff8a0d078235fc5188d1726ce06844058a069aff0f5c4f4865d1af622e40e080a7037e058c33f846908ce50fc4b386a10ae206bc49689b721ea20fca9e87cd0eb24f3c5114a818fc64dba50aca81142935f63f189109af70f5c4f4865d035e11a4233867f0c69) (ReplayFast.packedGroup 6 0xec1b5885d0f3a07bc29645cf85c21be416d40dd836600ec42e84130b9e07bc071867529b6116422f80dd055e452416d87590eda1dbc005804f151e4ef46bb8157132e16bc640914b1b2e504c8d38e110ca61c6c33c883990621f342ee854f0ae2196c350896721be20e2640c04f06ca44b49bb40dd8076173c22f845929b607bc209869b024232046ce880b0242536c6f7804f0086014470380dd0b4a38bc3a18a869c5f141415193409bdf061c5a795449903173c01d81ef0242117ca6d867501c632046ced45502ea0d0a640c91d007621743ce8ca51902367401d84131046201c3fe92231aee385411282df002e08ac04390150cb6221c5d04d9da2f6048434d94230c2a45946ce85a509e213cc15090151bb3196c6f78ba09b3b153c2a9828300a213bc9ea4c81973a196c3608b8898fb365c70a4ae7a6f638522e7c03b1c5e10dc1578dd903662174209845f190219cca2a8ae71016365c71b921f012e173c895883705252b9e2ca83650efa31f45738681192f2fbc648cc9b184531f663e865b079d0d9621b82af0366104c2e6836505b60b840e8936d151e3674a00883098fb324463e8c970cfa326a71cc67f173932062ca803b10ba196c370925d190138de157811d241e005416d82e1277a1be43b8874d282532065ce867f190138ce325959707f532065c98c9b17150f3e33f897314e20f3cb4a8c809c5f00ec6ec885d0d36168c3ce852d824214b42ca8e2f245e41543c48c969c5f03dc7ac4e2189e2183a709c5b52b2e53f4013452d97ba2e245ea852d17a51f1e6bb87c729f9293614d829910461d0c39d808924a6293208dc19f062e33e206ec0dd02360a0a703c80b24ce4b0416d819f115937f6ae288309bdf1b045d94ddb8e4245fa6ecc1ef0075375e27284d91d9d375660290ef171d2d7e2078b5e9b634554a9c4d8982121ed2642c5890d812d7e4df967f13892a9655290c096a713fc023850696a318e4a414b4f833e0d0a5a4c02716571e746524afb8e521c742834af5884e10846424af188422f3254fc59515e1258648389dc91d34dbc60781e2918f16bca264879900e376a23ec81708f921b62018af48daf259c4b788851b61150e0db88e88a6716d470a45298a86194a01dc03b2bdd0d0e6eb80cf00450cf643c8b1885c71a0433e8b2a80df20cc1578afa80771a6c6f588c70d36082401d8deb0d36200c037847c844b0b8416f804f062d00ee34d82091bd6200ca5e819d088a1a5441981b3044a00ec17185290e4a3d84276967d06860cf441845299bd6200ca5e8695088a089401d82e30e4a181434d85330342374c0ce8833083606cc6ec8e130e8619d46ee8d0d1c0e47cc3cd403b8076196c6f594bd1ba6067434a883303661a6cb0a83f10b4a4b1c4a98edf0d463cc48528e0703924ac44b38dfb1c0a437c0bc80511692425cae184c50a522d7a112cdeb100652f434a869b10da18e43078725033a18ec6e981a122c237ec2228833036608946fe967c844b37ac40194bd0d2a1a6c43686390c1e1c944a9819d0c76374c0d0841b22c237eca6d85a3088a20cc0d986d7044a1d0c27684f51a1a2a7c8f98e328daf1afc35e832523b1089620d81b3044a1b5c418403b9bd61a6c01d88c78d661a542d781b3106619cc3299455083621b40ba8215062e22b428b929105c121b620d8e2103a11ed634095e48ebf3ce477481271ee900ee34d82091bd6200c34a841b297a00ec23e8dd312a6183c31c81d103be1a6c2d28b5088fb2d3c30a403b9bd6200c56494bd088a1a54419841b03661a6c0378dd3034214cc1718d8929b607442ca863b03be37ec01d935f091613b4112883108fa1b5e3f387c323ae38ca23ed5010d9651ca112c725083606cc11283cd154e38cc6f7879a844b1c94a8086cb10d900ee40194bd0e4a18140d084bd1592111434a8833007620bc41484f5153e1ed45a98e2f1c62049c79b8f391e522584782403b805212f415e8509008a020c7f98d0d05be1d349408771055e1b5c35f86f507f60c9419382251196231c8df897f1baa11f43af8fb1007642d23afc5c50ebd3756813909904e65a4a3afd0b7212e1d7c7d54d899bd6200ca5e8695088a1a6c03782e30e4a14cc6e98ac91066106c0d98dd51c2636247b08051268620c419e967c9c27200c56494bd088a20cc6ec87430e7e13d454f86cd2a021dc448d82de9bb314240218317030e4a9c1fd83431061375634d8deb00de14cc6e98803159237640ef804305050b8e0d08dd31592106c0d9860f256218e40e881df1bf605e417145338342374c4018ac9297a111434a8833083606cc2d1867529b6376446c82e30c0a1c946ee86530f3614cca4542e3ab8237d41928e1280df200c56494bd088a1a5420d8e270c2618546f485b50e4a22b40e882e30b4601bc54f805112b2380a54fc5090e7e37cc36582b385660b82037c8ad083617a40218a9f062e2564113806e85c7106c71381d10c2616d430a82e31c2a375271acfa520ea42043af907e9c671b1c366879a9c633b9c7678ee912c23a9a717cecb024e3c9a5a9cf411ee63d94b488f6696a34b1c1414b4f92a652f23d1cee11dca1e8c771432386464ffa5a3c19f00452cb61cc8e169233288c58b42ed884e2594a73896e855b0ef448c409585da02541564a07969e2d4c5a38b51140e4f9a594cb2d27ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c238404b8076039c21b836b055e022c42e84130d2e12b402581df009a04c4070837b0b6e2b249bd944d100e537470a912b14d904c615784132292173c3b68d770c2a184c2588532809b00ec07384ad0096117c078808b0cb610dc157885d08261d0c026806b01060dec564937b100e38548a480a7123a04c445089690d42114c33f8c2a809b44bc15782a105460c1412e822904aa32949bd80268097039c256811900760abc06e8413009655448a485cf05b61dc4784874d050e1732025c4ad01ce00ec045869b0b46165422f81df01ba196c34b836b097a217420986f5072e0dfc90a87a10096013429487311052208ca688ff31ae21d6471a89691c62263413d87ab0f0e2eb21cbc59506d60abc42e84132292173c16d87590ee23e3c3a685090b9a1cc45ae86e1072e25a44c687b28deb12b4073803b01161a6c2d1845f01ba196c1b5885d0e86451423882a126be096c71d87e90a5219fc6b8896521a6446c424842d17ed14a66f88c96895b1a5c0da803b01ce10dc1b5885d0826487c04b953103d61c9c0ce912d1c221e5a073c529024214a407392f3010e14a4979803b10ba1e7406e808b0cb610e4073869b0dea329422f8dd9095a1f0c4118e4d1be51f0e80a821d26824cb470546f58a524bccad380dd0076022c32d80e7097a2174209869b0b46165422f86f51052208c5438e3b1c06060c256902f2c1a38c237ac03b10ba141c9a08de28a53037434d820301ce1a6c01d841301ba19dc131885d0f3a1bd4652852901161a5c22f85e9255e3c240f182db05be1de43b78d770eae11bc6fe84f30f851d5e41487391c9d1bd629480e7011600ec06e869b0b46080c20986970872117c0f58087255e3c240238e4305be1cfc37a84ff0c1a20c2294c03b0eae039c04580dd0d3619dc722820304c621743ce8ca5082606d434b843908be07ac0ce865b068612140708a5f0a5208cc11b8de30f8e38826f1d015095b2e845d984ad175914a616d82df07ee378c2944a5f8b6a18146f985048eaf00ec34d85a308b20a0c2ca885d0f3a039c04580dd0cee080c1318a5f05a20b6402589eb013a1d5c91294ab1b8354046f94a5f8b2a1e7455687c281cf00ec1e5808b01ba104c34d80e71bb2297c703880b086a04dc4fe92c1064238ec1438dc09c0f1a6c01d8a5f0106104c1e58dd90e862d8414d8227045611b409095a70d2e10e418b87c71c66184a52fc3cb1bb21d0c99982a1054608ac5b0880b086a27f41908e3b0fcd039e045874300760f2c06e84130d3619dc073808314be488c143917f16c220c436386bb0d8a3be41a1952f02aa078c3f34a5f8076022c34d80dd01ce020c33b874307960a6c0058227045611b410184130d2e10e40f5819d0f8e0c5c9b5883081cf19dc3a183cb054245940734677aa62080a073c7430a0a141c2d184810ced022e01d808b086e0dac073800101ba104c34d8e07055e104c04b8a191c9233e4296408b8d361694073808f0116037434d8e4714be37642ca8e509bb3077c1014a5f94be039c045859501ba00ec42e869b0406077c3ce8ca51bc259648274a5f81ce023c045803b01ba217434d85a714be391c10181df1bb23946728826326824aea728d015155a208c37993490c29391e22f803a8117039c01d80dd0d36023c72380e7011e00ec06e885d0d36169c52f828308be080ca9882631ca2405455691b3238652ac11a964b0e8a413c3dd808a9ca31e743e1cba1245e2eb2073c03b01ba104c34d80e706d610dc70387c29c230c943fc4e07855e2864101869703be37347034def855e44fc55d8de704524dec01149e5886e0abc20991490b9e1b8c3b847c3812e0abc8a583cb086e0dac00084131432080c72483fb1c661a5c1c9819d064a1f0c30786bf0d9a20c48da828f051a39144f240e79c224cec70880e70076104c6f7882910461cec14a8e4f01c20222727c2df05b638541f787ca9bdf3844073803b01ba1a6c6f78e2f9c5e39261018459298538be1e58413258e0224114956905360b6c3b789a50ef2080c34b91831c5e16bc6fe4e1181ce00ec06e869b1c922d2642e8e1110461d0439d8b491c9b16d410181df249d384670882029c9706dc8d74e4981ce00ec06e869b1c8f1694722c2831bdf038406789d9840611644f546779bde080a073c03b01ba104c4ec874101ce0a5433b95d71c874e3c16f467793b2039c98782950e761d04414803b0d3603741e580010826286410184590d2e54c496380890bca0d7402086771c260b7c329874f0ee1390611394e3221938ee10181df2b01039e34d803b01ba0f2c2d389d910521d0439d80e71046080c0ef8cd7a3661852073c00108260a0c50c820308b21a5ca9881eb22fe0a64113822923863c7470980e70bca027466b49d980761a6c06e89d896c34594911861493b3080c1e5843916c216bca268e4103be2764ac091652a6e38ec1504e418d2e07ac71782a11c7f0a6c71dc229011138be34b89a52306183a5b0cb612676384620983cb0872077c34b81b526660a8408f91830562381e30892bb1c652d861e595311bde0224020822905be51ac5b0926a9bdf10e434b81eb2a620f2c9998471054208ac8b289a51bf9367607b80fb172932065eb862117a114b621b82af2aa5037601d80dd06d614b40f794db11b2048433cc173068514b634d85a301ba) (ReplayFast.packedGroup 6 0xb8e5a0878916cd0b7633e8d9e84c754043f08026837b1464b1e4131904a185208dc29b20120a8206ec8250c25022e34a952b102e3932025c03b02360dac06e85af0076046c21b82af0096104c34d81310782202ca268a1904060b8c6cb867328aa22b44988e37234e452404581d10eb2385439d88388263037401d885d02361a6c09881bd0ce210dc157841308be2864101945529b6038ca48836505b644b49bb8a8e837b04c406e803b10ba046c02582e30cb638ac3508965086e0abc34d845f040619cca2a83650efa0f3c58f41318d2e06d406e85af0076046c34d81310ce237746f7887905b904c601d804b03de597c42e8e2b161e14a458b878714e1037601d811b06d600ec08d8437055e012c42e865b163e2c5c06e867721810376025803b162e217458f811b086e1a6c06e83c10e220684190880b03de20641f98e53067a06142bf87871f5e168c70a8d812291037634b81b5009600ec42e8b1f0cb6046c21b82af08261a6c71981ef067a098c6f7916105ba18443f48dcd01ba04c489780a71aee32943be8845137e27144598937037a430459242638cfe196c71582630d4229c44b3878711662644592467792ca259cac390df16510c5e4b38207a1be081a114c0450451098e32d8a068453010c3bc9540840f4eec6bf41578cb2321208dc2070b5e055c01d84130d362864114934104c6202c95d944d0c1e080c322811a845308a401d845f0096055c42e8317040e104c33b92af0bd23c240f18dc308dd19de34d901510524dbc2d18e2b0a590c5e5998b3b0cb62cdc36042298d36286401d845f040e21740ab804b0826023c1f885a5000208a42968e5104c646e433b811ba8aa046a114c65b062d081e0ab869b040e080c11493412b9e098a114c2290d36081c10186970076117c0258157160e104c37092af1e1211bc6e188230ead1b86025815700762174583879d0d364054370852d0b4613c465295c11be51b8602581570076217458390150f3a38ac6528df32a020cf40c286e0845300ec22f804b02ae2c1c34d808f2c2a0fc42d2852d150e5872103c03b08be012c0ab885d160e104c0f78121045239ac33a94db01c6081c3d9887b2682098c95d819f169e23646fa487b999e40523d9c8231be61d5ca80891a840f196c73782e32c2a0fc4351820712ca436486991cf27be2d9a1c9c78910f50c5e59a8b331676163c3604229965639aa103cb270d822cba0abc03b1cc6055c114820702ae00ec7088e068453104c21a83bf0242202c0ef871107460c841f7831f04be566418b4207840e4cec0ab42078076055c731869b1c222d220abce630076081c0ab8435077e08a4041880b1ae108a6731820702ae00ec1df84350e86202c23882291ae1055e1038e6300761a6c1c9808302ae0d0c00e845913b21f0ca6d917b16c1055e10383931cc600ec34d8083068616dc0db801d0826117c22c8a6d13b21f0ca6d917b02ae53f4526822b151e35dc30a861309e64f5a1c9ce63040e00ec34d87b312f21e74652845f1bb245946ed8471045629b46bb83931bfa18524bcc4590d2a25e23d9ce67040f398c01d869b0f66081ca988e210112080c02194da9c43104c1df843504be202c6b880e104520a8c4148e4e840f1ecc731803b0d36081c147808914da010ca6d8e2e840f1ecc6ed87b31cc600ec23882290076116434d83430f862d848bd82068f67398c01d84130f660efc7108299054208a44118b4f07451ece7238e6300761a6c3d98e730e76391c71f87b29ce7104c71f82951052208c5368e4e8f67391c150873b0076391c15082990456208c113804b0f6639c65828b0b14162c5a710c80b24ce38840444e6f964e2d047068b448e5f201c3974e6b9c56196c17186a112ca43645828b1f270a2622733ce472a4d39965758b169cc700ec025885d0cb638ac58f86c11615398635494c0879f561c1e74e5f9eb604ac75e4e5d8cfa4ec272cc4351b2d395e1579599055e44bc1ed937b068536060708437055e104c50c8a6d040636041fd48ad886e104c90f88ad1575206613088189cab43bc6084def886e0abc209921f14da37bcaa94e53aa620684726c305074531be07d8c6e9c931e1c5ea4475906611d2159d281056539162f48f0906b9390e34a952a9c774abc80380869c6b16446084e31aa0e59ba710c2292ab5206640c83a2862f385418b4e13844e1de48864e1183de04822f0c5af0bc20222705c2b10149178602380430bc10ace159879a9c0721445ca4d71969e35c26ecc2291bb137f60f7917b29b5379640880268f8f16d43e34de3934a18426eccde508e135c61d0831f068533ce5c480f917a929b60708a6c8727116420989d904060ac40528697221a193c1c992b0915b54c410188ad038a2d760cf8cf294db033c07189d88f8f20445984317862e18ca256d25309590b768b0861281bb104c157836b086e06d4719869710ba03748b086130c22201ca6e912b188e1f1c16e80170481297e7fa901304e6416a3e1c01d002e569c4f547b3882606d434b84391c260dfa3d5c69704051bd675e903104ea404a370cea51f3609d47c8452dac1e40ba256d5890345122e31c8637028d09c67f9848b1d9609c480f448b84f63aca1cbc5c91d4d0dfe8d9860e81cf122c01340ddaa6214b2025c0dd0d36012c101408b855e104c9df9148809b)) (q (ReplayFast.packedGroup 6 0x19f460d4a53a18e306a32fc0111846004416e8c030cb6197a161c42714a6100ca748373058644da529c90511cd197e5118c1a87f309e41fc865e915b163c35147b58cb6598a254c80b087606cc20c83bd09520c64a808b610ff2009c0cf83e52afe2a4c2c2c02306b20ad41a74573843e1d947fc42dd80220b741e7c04b177e286c60d42dd95c207e400882dd177e07cc5c986812d110b76008865b16f200ec0f98b930d02104c5708c8d0d4105465df8b1528562de2008c1511676004213bcb4f161d004600882dd002205441e78b168023054402580110cb22f04860867d12ce437c45681ef10722eea0a8c2770ae615c4008803b0882045ca61819d03da54c42c28b25055e07a40a8955284ef00440f681f304ee1ed433e8a5312ce437c45647b5980a2f041668b7a84ef00ec0088441022e54c40f981ed298606340ce82770cb20abc0639553060e44341228af3165219f43da8a5296532fdc61d8be695e700ec15780110882045ca9881f303da530c0c6819d04ee031caa9910d180a19f437042778cb234cc6c88af314462e0c13b8bc895e719646158af316513646157917303d2554c183877d221a0914b158bef18762ffa699c659181a2fc45ba8c051a6629c4529877d12ce45cc45994511775362621088149b03266417d89029aff08b41514d338cfa19fc6994309877e0c220a8c085029500460088151171e2e5433e8a9588065a520a8c85d00222e7433f815100962c146c08b8682a300ec0088151173a19fc32c86a11b3e259c5c381f90826449c5b441518ae62e52008c1510d36082442e801082a32a545708d7f0cb21a04350896721be20e40a84d7f8076004454a869b25e21e4c6a08204952b2b843408a950cb21a844b390df1b212a5601d8ae103f20dac32c86810d42259c209912719362dc2008ca950d0219640088c0d28ae1ed64b390df107100465708a950f6a259486986590bd64f8c0084a958d0219646d9804b0b121a8454a8967163e2f244998767016e362254acdb3009600ec34086590d361a844b285a321a61ddc9f187631afe117c83d8a9517ed36ce3408db328ae259c86f81f9141e2e0a6d9cae10f6a259401d896721be10dcac382af0d0236460fc88ad9b3e22b23dac6810cb22b84350401188661ed434086a112ca4364572805f12de22144b390df12e600446024d89a94630aa6c0c58b1b3d35fe22f883a85e3434c86c8ae505e20634a864d718876481220fc5e9083d350620d80d7222e1dc4643c41b055e035c2e745c1855e17020bdc17b02ea321608a802293cf10ec0d9841b055e035c4f38d970b9e06aa5b3cd91069e17025b0c3bd2651197e1de865e969f1084473429da4220a725a4c589235121b63c58d188cef150c011403b8cee2f4c32d803a89431654250834880772d240258677007621b460d8b15177e221c55f8b4e969319dc5e9865b0cee00ec5a481f317252d262178ae116912d3e5c981ef16f12d263da810918352d063c8857912e52cee2c58e2a891712c4245467795c22cec33b83cf816e19641e74677967619dc5a0803a96772cec33b804b17692cee01d86771676502459d804b0cb2221c5a481ef170d2d269208b6c96772cec5a0c55f1b3e1a0458281ef16052cee0258b08964b2f042af8b7a8df71bec41847b392922f0233bc03b0cee2c9401d867703f2196434086a112ce437c3d94b2583e62e2233bc03b10ba196433b86c1167519de32c81d30d021a844b290d90cee2c9259dc1f317392cde4a48b86966b434c9d38b949667254c3074a6f8fca05fc53748ad941e2db22c2c58511592cbe60c8621186119de21889730f2219da595cde30c1d2ca65bd945117812c9e5e4942d18552c966158bdd239e2e7257ac41b1b652b760db95bc956719c46a046ef87921bba274c59309d1007e37c801e8723002c1c84a538cb2294a10ec45f04392a662b98e5c87e316541f8447d834211f252dc5951c550d3e1a78a5a8c8b19146e84a6d882e3862524c61b1491286e33e8a1a933310d44cc4a67884a2bd2526c04b094d28662778a12940f0abc8a54a058aba329a4ecc28b153106b621d81ac895310ec25446a780921a9a37dc6fb14cd25e62078ab2928f109456e48fd881e5a021f5c421140902ae1f580aa84ab110412a465f882e197a456c573182121ee32d840314ad00ee570803a90db306c2c08b14908b19742008a5690731d8cae144698a522f5201dc46914ea00ea3c7c14f07ad00ee01d8b9300762e2423484230ed71d8c51e47698cfa2e52370cc9b17c111a65e7803b08d1170e33e8681190d11a66018c05171e19642178d8887e7598c51e8763177d0f3e6cf89490ed618c49c841519806367c5dd403b80762f4c01d83f30846306c32d886c807700ec0a88bb505ba2f520a8c03b07e6108c0a88bc10ed628f20a8c6590cfa294ca13896e80770fcc01d83cf0bd61b8432c8b6f13f62f545ee81af0cfa1434b1595eb14a61e343c7896512ce24bc45990df0f7a42fcae1952d02a21da42e184689033105c10346e18cb21b84211865910d91ece5078b6e8eaf108c47346e196f628a461546778d8230aa294cd5117b911a647e8946818f111406980c7027627aa1f9cc0307e6301433e8d9f177600ee0f6803a87e7301433e8c0316ea103cb4a43cf9ad61df42344365822637ea190c65b1b91) (q (ReplayFast.packedGroup 6 0x10944a68905120e43640ed8a1503b12b3e21283298cd2598a164c5150aa2326455942bf854e1d941648329057e4dc24ffc75929750ece07f805f13e10cae4df90d313fd0b269fd832b07660b22420c8c3108124fe1ef93109277208ca5e48eb883a0fea461c8c31bae0cc2461c4d309be138476948a59dc252dc2668ed49083595c76f449780a2125a1e8cc7307a231ea400c08100451ee60aa92028dcf555c78e466584e640622bac801239d151608a943a85570354155452f981e009a042c0850b36052a286c11704b6452caec88a5056e44ca1e8c21f18e10bc62bd8ace855715442a9848f0a2e008a124c4030756328478641dd99860bc20a9c78b0aea14343b1866503621a2c2178545272a24ec49f83d105520aac49990df11fe230c475852f279221040ee82f5006e1b9c3dc81530492092c43949bd887e568a434c43f1ec626f40e7407390d201ca19ac40f062a05943e883350fa621bc1bb82ab049922ee45d91f48427109464796628423084410988fa99e736746794ddb8f0e29626eccb6903262dca6eac40f081a2db26e8c6850d12309a6e6c409081e2dc26e1c683282d36ce3c48a589b132fdc3f68c2698432dcc3f68b7e981f10ec12d83c304325652592cb6b07622dc2575caeb075e46da575cba507622f7a554cb73075e2daa22cc4591819157e2af8c0c93f7103c55449e583e22e0a4c2cb6f004a2dea3c7c227221a390460787788dd3241486c95111855199e8fa8789164917e63c48e488ad30eac5b9455f979e11660128c0486e337545884331a13242bc26d8ee0859702b47248bdc85872dd40ebcc0702d62f8205ec72523060c2a05dc5090e3e1402056c78b015902de2588504815b1e246154013858602f4610876300261ddc5e3855f12922e044da88e303f2117c58e80b1016e2fb478f82cb206a07141988fa0802702f461082c3002602b458e80b117da56144d680bb186e07bc22c8b9b2aca2f6c15795868177217416140ad802607e41614013817a2e0405e82c31842490458e81f317360dc405e82c31842490458e81f31736117c50789b7116e26444d6915d21b21d8c8f280bb015a029c0d786651476279401e8c2901e22fb428685750d16075c2b48165125e076c03385f90856004a1b8cbdb15d630a205ec2c30cce02f45df876503fe2c5471286e8817b0b0c333877703fe07f43b180eb016a47943588371160502d605e80b7016a2db205ecb03017a2c22333c1ff0cce1e3c0fb8b928f1f2c5442f8c232aca2f4c17c86e983fa2de2333c1ff0f1e1ba40ff81fd130a199c5b795651605199e9208666930b261442f8b82930b49047328b0a8dd307fc374878f888e07dc4af924116091ba615784370dd20be4ac389ad2b0a07f41b58b708dd307fc42f8b1f248207f45c146678d1a1d8c2078a0f23ca57844d689b7017627ec86c90d3116e2b944c493e30f1e2642161c2c30cce100c4c28c210dd226e4442894d17b6362461485751b662c745258b9b03da045c5c0855f178e4f943be8fce9b671ba44d690d9080654449d78b9b100a52fa6c4cd8917f9294e0a789b0930b216c161406f8366106c03746678586216c60542c38586199c61b8c0d1846205421281f11739199e16181bb0cce294c605895f162243bc60246678586199c0fd8c0a8ccf0b0c33381fb18410b0e1618c37181a308c5c18a0f248226e458f888503ea292c5ce42c3858636cc52989851805294e201866714a536ce6d98c0b18062dd4507855f135a2eec6e18dc983ea2e3a6e1d0d3232a501c5e74db3884e199c6108b790cd2598c5df8db303ea2e4a6d9c4030d1a2ad45e99195120a292a517c18d15610b0e1618c031846100c52942c3858630346c48bfe85870b0c4c286678ec619942138abc85870b0c33381f51701199e33381f517f9199e5178a0f13722214333876323ca029c2af807d129a07d45e3836f227a2f6a333c667145f07d460546678daa45e2161c66705852616588924116e9199e4c28b8f173a2da43b184270ccd26164c28bff16e62fc43b184330ccf199c55e49858cca10ac4c28a2f181926164c28c0516ea4f8c88e8a0e930b199420194e910711ba651c8c0a858730846018c2316f22fd45c986690586103c213868d2ae62efc55a94e9183e2f4cae1952d0eb21f343748be5256a38b40538bab075e4bb2374d5830756261460e42238dd2088a6c9c65b2b85128e25184a510e5364640294bd0e961c9c18c81b5087e20ccb3e4d338cfe22c445988b921a6259c4dc9405284a1a82643c34f18f30ad40114b4f877a31e259dc0f113cd2cb622b81d0965307e4253465f882e06d421e83bd06324f6463b835929fa53ec1a782190cbd2c9646089c510992bd6419880515ea1d2c4de94bc95e7578ca5c4aab948e37a2549c445036a20cc96781172202069c6f44235882e5032118c23107b508861138220846705fc0bb83ed022637a2110c833082e5034158843f063206d4a7e8235046608841f694bd165a37a2473c2b51ae11b7e20b82af155632ba32fcd9302190f3e55386d3140d0b7633d867d1a9d00ee1dc8818802300441e7865b0cbe2b8400882dd180600ec5498b79036607b45c98681084a579c35080f112de22144738bbf190e279c9f28bf50dbe1b545f24a9395c2004416e8c0300761004b458b93022e54c45fa8421230a) (ReplayFast.packedGroup 6 0x16fc3ac8d8d15b5274e32d8e2c8ed31da42bf8b948ed3196c211876913a536c605683611b4b36945c747058d2a200c3598a810b5e375c307917b23661c126d2c65b154a30126c9c765081a36ca6c8c595110d054e08481529a5f19742178681059e518434f805f01fa259c86f910513e132065058d2e94a7357c6134317882e0c5c51a493b8806196c30d924891a7017c52981be86c32f2c1b080ad0cb62e2442e838d17b919e65da8a1b17a90d86056869b040a02b45c48681179e10941b0840319665a540ed8bd301e2236433c94da913f20040a5448b939e08221c6ce0d17a90d863da8bb48227196c1c640ad822602b41b081f3179d0d860568bcb091602b444f841116162f7432d867f0b2a07bc5b7933f0d422ed44b28967149a434c5a78360913f2174245c0ad02262f3a056c48b03e602b40898be084a3094417a43818cba0e02192c7c90649122e0568113091621745f0486da85a2f9a3f5c8d323060a82399c49f21491bbe2378f112029122e0568dfd161910a68b7891f29790e062ca889e815b02b4089838112750f665bd886d16d90e060f981ed16ea19745088125180a19f42458c0919020af42078d910dde43042bf878b17e22e9c4b2896712d21e04214824711ca23bc459898d0ec21d6c17a82f3037e07043d88101020e0f64019873313e20e043f589712d2a4cda640c1f31901122e0f98c050cfa07b45ba865d002235ac3be90c10afe21b44b48781177626343ac86ef09162e9c6908c008ddf36443774d218e6a1ec23d6c1490f592a0e32d85950f021a843ac89671506541a67dd695177d33667149137014e3692650d33f178512862508b6c927702b442e893a9643160407d856c95eb03c44f5493b815a044c590869b0416320457a86efaa26089c1e4829b127631643774c81980a21b45dd4b21815a1a64434811316422fc2434c3bd100a21a2590c113180a2e9c1238b110f16348257dcb591a6e336240dcafb103502b608980ad164207cc64047b38f66306a640c1ed16e92c8605681131641312e0ef931896432c846068b1110a23012590d14d03de2c8254fc765153d2e8630d8b7c9643196c3648b02957f0d2459040ad815a26860f98dea92d7197c3c7d39d17e118860f98c0488a70d245dd418b83e6303209ad0df14f102b631080ad026a1e3c58f41358cba21442298db1184502b632e80ad163e10c43c893a7137e271445990df126e103c41e840f0cfa19740c58973163215c42bc877f162502b632e845312d226344b390df116625948ae88e510a203ec2c08abf0cfa2f2420b840f169e38a441f8761015a2ffc057813505ea15bc3d8824713411e3e32e86c91c561b02310c65d185614a648e86c088d34cfc58f44678c3630c21b2c61f0efe3062089c36502262f2a1f5c48f091a119a1ccc65d080237d21b2c365022625ac32d840303da37d462543658226100432e8df517cd044e310896b02260d940f68b6e86cb00442008bd314d22f621b0d39d1799044e4b581ed0c422dbc310896b06ca11a40898399190225bc4428bd506c2364450d8bb486c3544c1f541138d321f8c29489cb0e9620141de89bd147e1c9c43480d50f360d843aa811307d914a6a898529190225bc4428bd507d72f341f58a1b17421e3c5da4c818cba1a7c6c7867d19f514a6640859b0a522f62234c65d08d243045ea4c8197b21dfc294c61f17a10e665eb861b17b10d96310896b0a520e644198697080219740da88031ad6385c1b28c8121be2f5433e869f12de22145e6926f1436364c1d48bb50eb25912640c65d12ce29945ea43659ad6200c6408ac90b36122c650928118b2036c2588b530c2a4ac41b2446988d22592294ce37217e058c5ea8dd70cfa14a45af8bd69c6f22c4234d0d308d138ce2bc96429acb51445e2462192d63594310865b084625343b5890d126e430460d478f87924f6c0a2878e8c43188432d81ed15df253448688ad926e43045bd46218cb6108c310894d15de2adc48681630f9a24dc86088ad18ea23f461248ada8ca309c4fb8c108c43196c34c8833084606d44018d6b1c2e253455e890d0eb224dc24590c11822309431088ac8f1f0f243c74e2f8b361dfa089c1131bcd38b6b318bc0891735ac401859b159236846f480d50aa2121410b85171bce0ae42a9848b0f3536862cd811301aa368270bc5a11502254c9584c758cf631d251fc19b26310e6622295311c8628fc40b81a11c2e0eec1cc4d6592d623146b281ed1705359646284010cba108c6b28c2a9c430ac46f34e1b8226069c0f54e198fc626762d98177133938463388c9e9c0f196c30d861f16fa29e45bb4dfd97ce21445f74df58cfa37be2bf8a369bc7010491b4af18fda478a372c7ff0dc925ae223869b12d62c2c58684230cb62534b31876b121a2c2458a8937149a2924a408b1892d716544b58bcb0d862f746f18bb5149a364457891889bc71b0c5ee865b2cc634dc66084210cf60ea45e68a3f094d25ae211859512d64624526496b92d62f043abc757120e437c1a44dd78fc6386a6cec7ed2185330e5fe8c370fda30ca476c405085e0afa407c25b08760f0c402880f2bb250543f895ad07b604540ad8741004601fc1504339a5e21e5400c40b3862a101448380b311da0ce2059c905120e23ec86f80b299434a0435d91348593120416491d0991f)))) (q (q (ReplayFast.packedGroup 6 0x46e08d93a31605046e9d184a08223186c5be8ca1163102de19381130d362934253820704160f1c05b81df123a04442d2825906262074411811b009a0a1ca8d4313878e335ca87811a84b303c434d820b0702023c29682690e421aec362821d0ee6534c78a941c8223077c08c80f10d36081c10583c7082211040da8111100e20744118259009a020c44d87f9174109661c082691c8a4052088d501040e1a5c22088750c2618547138ac90c9612c41bd86b5004e12140888743010628f2088c0f107024b14a6e91352a0e1a9467e91b5202902de34d83270226129c103820b078e1a5c5268441036a530c05b825900020d0440e8c430d360c9c0898a4d094e02dc22094c304b2081c10583c7036a1a5c00083411046046c12288070fd20634208950108e251ec1ab935b1aee1ad40889615165e1b8c9a583130cfe16543be85a524321fac5f94341878e54041a088310e761d0435a830703560a348c1835d0c1e1ee493a950684b31a6c1938113149a129c05b844129860674103820b078e1a5c0da87430c0e129c48e869b064e044c52680b70e861104103820b0cb60f1c208950110ea20c423a808313d650ec3be82590cfe29c4b448bb884b32f242348b82816f1104a61819d040e082c1e3841117f6096440e80b686af0c9c08982070d36082c32d83c7088211c4116935b13d61dac2d283f1014e1a8c3f5896716ee29545de4341878e1044a8087e1105226c408d825d04c61ad4088934b0682254c238860f0112461c023950684b3554c5af8bfb07de26c474e941d04b21ee41ab4c4381120114a774bfbaaa62d7c1f78c76974331146bb4607903a18343038ba1010627ac0c182b52a520d725d0c4710a0a141c005853d26b111d622081b508e211d4005841fa336044205bcac910ea5404220955316be0fbc15b86b5090a107c6f980b6825f10640974b5f98f2554a5a5c2b7061917f67ee85fd214904be22b812e969323644454afd881619740df4abf923a1a8c55f896695ef19d428f81a703a205748854af38776542a4e9d16713a60c2a56dcdd50cb62b84350896721be1ecca018a1b177d2afe55f8aab09412afe86f88b31c522afa555c967116638a254fc319155529861168bfb0ef11cf620888991332555a23ac25d0e7a0a821e2d557148e3322026c3c50822013451e43eb8b5e06d433884750a2a0faa529c3db2979291628b89ea947b046422081b505460a8417d822d11310e065b58b0707022e7a4e9c307225a44ac39286b48cab045c22081b5055e105c32a80db1a2a2aea4d8c6e3193125ee157841714c123f62bf8c2a8ed70ad46f345298b5e25ea103c44115fa23641bd82c113d5044e0568361040e044c42e83c70cf61dac0928529086a0c640fc865b11fa16f44e9842f136219ec35085710d3e10445529457147a149c5a78b7a947b308c1b28b8291fb196c47e8411147a149c1c98b4f174128f65218b8308ce34ba47ec67b173a2da45cb8b5f28bd199e33d8c2308ce2d245e445298cf607e432d852913a623f4333861f081e28f471796950b7d28f660c957317e5274e32d8b9d16d2055c3608b930ae2163c3bf8b908a5314a4524861b12ca23f4869945f17391dae42e83c7148a1dac21a831913a622c44b28a49147a35f44f081630cb626446c88b028ed7291433d876b21b2196c4b2891d0d4129165828a45173921164228b86936325944b390d9271622cc0ec949b14862e0c0c8818f136128f658c95651861274e86c938b1f022c7a49dccf3270914a62948b9691fb10bc33d869f059e25940c990d328be2ffa3b5d1f515862c3a1f9c7510ee50c5e20c8af68227081c1b080ad07e6369449d83170362108c33d81130c36196c201894d196629d43b58907293607642b888b321be14844698e0716f10c5e211867b16d2196c47e8401129a0c5c51b9695120e187c2b88b9321be29e45c8493b9b4a1a6c57988fd1abe044c30d8c2491fb108c33d865b172e100c68d4757971e47d45f843f3840e0d8405693250eae10bc33d85eb0d3622dc49d87b50916196c1f947b58f6a2f0a45bc69b17765a242ca85890cb60d245888c03136e273c49b87150d3d1d5e5c78757170d199e5c1866716e516fe5fa9573184514a65fc957318610f66a2b8c1c840f0d8405685bf07b214a45cc84111652196c552885d18c20f1c6a786cf040e26fa294c0ad06c216fc1ec8b990a52197447e8411078e197420582a7085e06c488289ad136a26dc47d88e3116e0c4c5a59567037d23f65528ce08a53129c0fc8c4327f231821ecc5bf11fa14a41b0801103f2217432d8a0b07b2274c2d7867114a62dea4e9c68113a610441e38a3c93a7274c5bd4a3d98be352c10389bf280d0f66505865b002228f42d7867107b2294e44389fb137d28f634083d9184a274e5af88878d9e30aa294c5bf06c2217432d88870a522c7a443c91d110d23f62df8361015a23f442e81f9078e2e7436789bf21be0d242088b87040e2da247ec85d00962e745c38a9f1609211650d8b948ed345945954317908a0ea418b47058132008a2dfc5bf06c202b43828a5319011c1632d8c89129a243449b90c1192516fe1b080ad1b6200443b485bf1abe231461545bf9abe108c38289d3149a036c6128d5f0d0216fc4a688fd16f516fe34081b1084619d44a6811314ea2adc51e89070ae2) (q (ReplayFast.packedGroup 6 0x12424a40e9809a004401e8a5b0d36168c0748743027903a61148833064e044c01e83c9009a0044074811b0d36168c52d82a1147a0c1420c84a70eee04448584229809a004434d8c7510c6013452d801103de129c0a88111016a2afa08dc327022606d4220804d002200f434d823f061a0c1c8a58ad5023637a4a54873d2aae222c105411b864e044c00894530efa1a6c2d18a5b079209b498e88310e861054144825906ba3fcc81f8283209e1eec35340e9864e044c0da8441009a00f434d85a3047e0f241f083f7056e10a4a71822f01d20dec08d8a3c81d30c9c089803d079208a415b81b508820134008823f29c608bc29782b5085203a41418239162a2c6c58c81ef016a186c55f423f879208a43f087db004e20dc20f8829054508a612e873b054102de00884a70cf6196c350896721be594a01ec04d00221a6c52d84a7007a169c05b403d809a004401e83270226110434d82290b46021c7848043047e57c41a0882f16a508fe415803c84530134008803d078e0c9c0898441036a1a6c11481190b4620ac11f8253068a125410542538d36004452d85a3105603c415782fb286a4d7c24a8aad070108fe11f8341105e141a11fd43507c20fbc9af8356845300f41de83c7009a0044193811308821a6c2d1882b0452554c11cc011094e19ec52d82af056a03a41418b6516222c2472d827684531104aab955303d60fbc1f08637041605e4adb835e807b013452d80110d3600f42d3813d816e129a01ec04d14b6004419381130d3608fc08c85a318ea00f4043889b027a236c90a86df02a202d478c413dac9250d201ec04d002208fc63a869b0b46296c01e8b391e1208a411c8ff30f9a196c3bb86a1027a259c5df90df0ec647aa01ec04d0d36168c008803d04a650d21a0d1a122d9094e9af9606807b01340088327022608fc63a869b0b46296c3ed865b0d4225944b3915d21be094c01e8829068100f601e955504150d063bb87b3244a03c43be8305153240545d54253855e0adc4bb87771be6489211fc23f010e0134008832702261104114804500861de463a95530dc64cba11fc04d14b60044193811308821a6c35185a3047e0f14186830722ce094c39f849b0a01094e3be869b0b46296c281935f0936094c37b90c906810f1615782b5078a538c074935f0506140c5839167202908fe3f087db2c9208fc18391670a0108fe15782b5056e08fc0748df30506094c58346a3809a296c0088327022611040da869b0b461a8c2148d01061a554c141877d04f22c5458d8b1916121d9c30d89348d470134008869b064e044c63a85a314b611040da865b094e1a844b290d30d4609e418c83e50ff21b8e20c8ada8d471f6c22095572aa637a41f783e1055e0adc4e982071d3a26c46f98503027a4d7c7f94639899642b220fc7db06a2107a303ce5f209d14d631c93cc8a5b1fe41f24475822e1104a61819d13d611c606a876a80ff01fc6bf43c587de0f841e2442987de0f8463b43c5ac164c12189c7e10fb6207452942399e1253ba026c32702261a6c026811703e6195411c82ad077a218c34c89cb0e9620144de819b04b61e4c29a80d507ca379c1f68313029629f4a7743138cb60c9c089857118ea1a844b4898d259508e611c83270226013408b84711bd219540f6844113621b8c3b981d513561aec37b83132aa60fbc1f094e306be53fc9b280ef24ea010c0a5859b12a60f1452f961b17510f169e1965884730c9c0898471291e013408b8de903da08e41e288290e761d0408d80272a02069a1e2c3c9022e37a4189821b297a0f6c3ed883086270f24a8c947b008603ba11cc3270226013408b84711bd219540f684412aa60f8411c83ef105e20a463b8cc884730c9c0898441009a045c2388de92aa60f840f6865b0caa07cc11c9557085252a454f80ef08ea0f141d4882b011a0d7c78a8313180233045de44758b36141c0a29553100229f41f096012a5d08e6a478de908825404978819d0f2a0f6c5af8263092208e2238c69b009a0fc60f9886286af01441af4313ac36187c6c1411b90461cec1fa8026809b0c9c089869b009a046c42e89cb0416077c46c8db68237046c1de82ad063206d413c8441041610443fc83e512220d6463b80ef0306002c0ea8b611b022bcc00e89d310463f4c78a80e50a0a5072103cbb9273a2f22097c78f1819013619381130d360134419885d0416081c1898a9f195e04ba189c8d9083220cc220811908ae2d2444d8dff05fe52f2097c32702261a6c026885d0416081c253867b11b20b0454f8429123a22dc09783130b4a02de05b904e825f0c9c0898441083206d441983fb010e04bc1d4882f29fe1df417e83412786114478a890d0a0a150449b8a4918250d065cf8d1917590c4e1038de9085210640da88330cea1a643a181a70a3e2bdc0ae81d1252613fa026c69b0236013212ccb1f16322c3c58986570b1e29c205bc61b0c3e304a026c04d0d3602dc193811304160dac088891d0b4a413a116c22d29dd013634d804d023707bc431404d816e19ec19381130d36082c1b58411078e044451a8abf12ce029c08d831b04b20dec48e83130e86020c026431383be03c434d820b078e0e0482783131c8a13cc40e83848627587437a873904d109661f7820b06d617ac220876b148e0c340f5912b226a18dc32195cd1135) (ReplayFast.packedGroup 6 0xcdc79b448b8bee3f2a238c81d07a652f2172c2e5167910a633885e30bca16cc2478958883f203435043f7a1da36ea1f2c59507b3197451443c79f96413c2fa9044878b3f7c85b85f521550e063c48d6886d71e1c171435fa7de26b2017c61b005d0d5e30f8c0886a74b840b68504868b36ac9ce4317881a355217bd0d90362076c10888d2859f436c50e41bf881e22cc86f8aff037d0246212840f0d0206c434f9421059e259c02f88b30a42070404889f085cb286c5ac42dd943634b2166ca67089d0adea80880325e221d41ed42959c1a2b941eb898884ef064c4a34259a58a09a4390850684ab27ec4b342538d0238e2116c1b911cd05ce1a982e4807b05cc1938113047200f434d822d1ae6081421d82af03662d9a116c22d02e60c9c0898239082e0abc01e82950426004432d8ae118ea1a844b2896721b2094c06b8d4100de4434362879318a1094e86f865b002209641298255217a47d413b8dd8852b1a6c11688628513064c2c4891284ef283c5fa4259a24e2dfa12ac8391725094e3ab8b75224e22f211cc03d0d360824116c173064e0dac08942139066110c96780db027a25ec011417f9732187c5c8417d92f238ca0b9c03d02e608b40bf867b0cb600440be8213116e1094201966319f5084e34d8dd52d2a2efc1098c02845b21740b9803d02fe19ec0be82390cb6004412981f913c2296c12c89130459094e0b9803d02fe19ec0be8327022610dc1e386672ae608b418c938b12ca29241ec422d8cf616fc5398bb882fb2e4c5398b8682e709543408253045a05f445b84030d3600f424584250f6a195c18b817311b20c9c0899663109e0a24584417d84a608b412a8327022612a40be8276851304f401142878a2a37ca13bc255045a196c340827717762f042018d6284ef196c50d9663180908b61298255045a2ca40fc88d9007a09dc1938113086e0f1c20c81b306321fe41f2804d056a236a13bc65b0d02096448e968912262ee212cc6810326477c69b8bb8845b094c0fc825510ba4a8c11640cb8866032a116c65b0d022474b4486a11792259c86f83490459095601e884484a700f434d8205047300f442e865b108a08e45e48e0d178108e601e8845047208fe50d8c2a8473196c1938113086e38346ea8349135a437c29392f517ed08ce6c48848845b2f0c5e086571c1908a67068c0483ab2cdc5c9417f80222e6460f8a85178905f6212842b17e105de0088c1f1aca2dfa09ec2b5022a145c06480a481d3166c8e840cb88562ffa05bc6a50f2d013618c8d7100160d6201ec04d064e044c01e80b700221a6c0658a9306d6218a065c36b036a0abc3f184410d36032c08c80e9068a082ca2a849481d30464105945511b5032e0da82af08820c1c186872701960f2473093651bd2462a065c01106d61a6c105813d05ed02de1938113009a0dac01e869b28fe1954105404d816e0c9c089803d0fc601340f6811702fa004432d869903e6032c33d8ae10d42259c49990df0f6603a43b194332792029c23985e5288659c40bb817f0e9626f411982fd014905fe2208e1a822345c44b340b7807a01341938113022e05f46f480b702220ef43f1899d034d05f64d0804c823719fc16e4111864e044c01e804d016e045c3f184410d36044408d83f11bd252a422087e3022e044470c80228237045c51f847100450446338848f02fe29bc21481110bce16c40d540b78a5211d2026c11b0022296c32d84a70cf61a844b390df009a02dc3d9404d8236296c32d8011094e19ec350896f110a07bc45b8aed007a52e400884a70cf6196c3f183270226110417b92271a02236c54f943b1536013208dc03d064e044c08d88d902fa312c1bd417d8d360c9c089803d023651f42d2822907924a8c000817d297207bc20c86710fc606d46f5869929fe2a7cacf879306be19240ea8f150a9908a646c92a303de1f8c56382f706f604f654f886282371a6c105803d0fc60c9c08983c71c32046c01e8411064e044c1e38e190d3604f411484a70cf6217433887e3045a08e41f786410c86095489591352b42029c48e865b157e1a8430f85df09022aac5bb4239827a08b45238958845b04f43f18441036a16141ad42298fc611040da869715022674000837b148a168209ec7e312b9046e2088441036a0c64488835918ee321a088c48f02fe340445a40cb8022307c6048b7f059a2f1205bc65b0d42259c4998151016a1d8ca19404d816e2f2201ec327022600f402680cb00222a4c1b58dea81d32efc8828b78819700f4026801118ea07b456d40b79b3e308a01ec04d007a0f24008832702261a6c2d180cb016e0abc113910d2192461ca5887430536097469240b7819601340088c750d36296c01e83c9064e044c07480b7045a08a442e81110232236c105411188820c1c8a58de9050e147c1ae40b7807a0c9c08987cd0cb61a844b290d3016e0f248a5825b035a1b4c40f8d0281d3032c026801118ea1a6c2d18a5b007a0f24193811307de0f8415a82b701d2538c1ad822f052a1dd408d811110ba115c105411b92ee4892088c32702260adc026803d0792296c0088c7501d2538c0658287052a0c2c3cb8723106103a61938113056e1f341f2865b0d42259486980b78626013400884a7016e081a065c04d007a0f241938113088206d411f80e9044e390446a87030196))) (q (ReplayFast.packedGroup 6 0x159c42e84a70cf6222c1728b59081215fc6c391688acf2174253867b0ace2bec17285812d122eea2b3c85d1512129c33d888b0a7a1a6c07185670b2a196c20486a122d225944b3875922ba437cad0883d0a1614543e6869d091a086ca5e877d180a1c0c5e745678cf61a6c59f8b590cb610243c5857f218245a44b289670eb2457486f95a1107a142c3e685670d3a127c424453d90ba129c34d87151512217433d88750d320c9c445853d0f76234e22288330836536c45bc2af1c96177a29ec85d0a7a1eee2c282dc8a7b217433d888b0cea165432d869f12d22634450896522ba06cc193883329b6038c204858522d234b4677875901f61eec3c5856d0a7a3632445cc9b180521d62c28b5a909312045ab481f814e037c0668af5026503a60748517103d20e65dd942f16e9207e10a81e2901b2174af747f590ba4c923f6c03d176e286c5f347eb978a286c61347db94362c5a3dec2af082645241f18c7c8f771e2c56887030f5e029c28587592a0e194a3d6cb7f0efe30523c7ca0b178108e611c8b0c85e31fdc53b82f08e03507c9b38ce68dcf22cc6d4469dace25682310cf751eda17cc7b545638a96379a1d6c3ad1a11144609f80068a1b05ac61244e782d62eba178c48123a2383c97c407383da01cc01e82f100e600f45f38073015a00f45b88dcd0cba06bc50181170cf60fdc2bf8a1b2182288c8b48bb712ca259c5f7875b0ec2252c45990df1bd238a44c8952d031a00cc2b18be902ce370c51987cf0a22128a178c1f317c101ce0f6865b07ee143403981f3180a2dd40178a1b2182301c5dd856312cd01ce286869d00e600bc0f98c0680e71a7428686210812196c33d83f7024a15fc860916912ce25a43ac88b321be24ac4c68e29132220f4053803302c605943e688b508e612040f98a11179e30043c5861f093e3484178807309cd0bc630f82f11272299234ec7ad0a1b041c32d867b0a1a16142f3869d0dc6309234ec67b020e14342c283f70bce045c6f4813d0cb60c9c2f5870108e21a743738bf728ca1084608810113ed1a7623881171bd216b4402880f07da4bec5d683db076233042288bc1120e08dc71e45e7822e37a41fb813d088a102432d8b7b16fa15fc50d90c108e245a45b6896f0eb2036c8b9888505be1b545b9880507da4bec11b83da8a1b19ec286802f0c361a745bd450d8a1a179c370cc2507322f5a2f3c65b0dc6102432d867b07ee2f542fd894d0ae2163c3c789068a1b102432d867b16f637bc5b7410783da1b8408387ad03e61614204865b064e19ec1fb8c0d180a301c3c3857f14364304338916914e22eec4b3875917e2036c45990df0a1a0b7c4c8883d1f1e058c3e68cd90bcd1eb60f98b74820f1b8432d81f3020d1e3e86f8a791821041e602810721811b8632d86e10e021b0c61547018cb61b8e6ae90c08d9f196c3708447020e1a8447e8427197a271c3678e488dc32e0c5118b7a865706bc195455f8abe2e3a351ce2f02fd0fde144885d0d450a2638082890d02004401e86e317d50a2601e86670d461c0434083f7086e1b845f28bef0512515c5ef896507825122370c7010d02324435183f703f21a8c38081250dc22de405c82f9177d1b863408c9a87ef00f41fb8be517de055c1b043f78e021a0464886a30e021a0439e86e103f20fda370c7010cce04940ab8a1f0f12501c6c994d7137e064450685a68d471c04340803d0d461b8460146a38d4600f45f287010d022a52351c6670e020ff4351968a8ecf38345f34701802200f43b381f30e011b8e64d86e28e0300f400887010ecf2e4c5cc876717151c060f687008ef316146034701807a00443808be116e22f945f5840114d11c06380865b00221de463a86a31aba1a823bcc01116f21d9c5bf470198061c043b3c67b19351cf664d8bd28bf70ff451b43f796f22dbc0ab8b82820f25944b3896f21a622142fd83f7181a041c5c143f788124e9c5bd83f7180917ee4b7888512ce10245e78b6f07ee2f722d6c69913790bde08980ad171502464b388b3217e259486c90bd21be109420086810cba040487a80910b920bda048c65d0121158e338813d1166437c71e89fb0b66473466c4107884604062038967121e25ba039c101020e01ca1ebc3d70ac6041407f892f10ee17ec3de85ac8e670ea41ad414f8c3e053a1a2c7ed068906fe33481be8e0719f459046ef84da1bba380c01118110aae33882aa8deb10eca0842f388460bca178c68305e11b8e0088c1e8dbf01043d646c58d7e303a353ca5b00251a8e570801281a7034c4bd46678cb6004a32ac36119d5044e1938112864b057c19245e5819e38822ecc3051cad14f629e85d88bbf265c0c24223833a37ea061c1df146103063c387f4807300e411140038186000c06044a98ae21a844b388b321be12a212aca8304a912a666c89fa81730d2425480b88b7f101c32b816b022112a625489ac82231a04088869e805f05ac01745a7886651842fb93aa8b1720ec4d64589a58a4f0a2a6c67f0a9916163ae8a488a9b109c52b452f87be074216ec2dd19b5107e2c5841e859f0b3ca88452992f2259a205c43116810a564bc8906829f15e439940b98d02197434f839312ca43645728967116619742058afd0e0202e40a790d9036210cc10882948a070f5469c44a9a1b2434c5518ae484ef0eac13b44959e0a) (q (ReplayFast.packedGroup 6 0x306c32c85fa8203040400181ed007e19fc00180ad1b6a2c42080c1ef000500fe048803f170604040c58b1f02ae0a265268b2682af19ec0488157007e2e0c080818b163e303400180ad2b0630c4204865b0d3616548b486a10eb2259c4b488b321be43b44958e29132220f405381630f9a519445a8c1908e6187c274915f0b4a40ba0c5c0910316000a080c1570122000c056803f1706560c61886710cb6108c0808289186a046c6c786a10ae20d92144c003015a102419380910b5e25e4483944d1bf211320abc03f000602b4089c11301220a240088b8318462c7c08d841e8227024432e865918b900fe00180ad081200fc0f6865b01222c7c615867d0846355a01fc1bb03a602448a7400380062e240ab8003007e044c1fb82f70cb60d845b4838d11d20cb21c6c65b07ee1a8c1c94361807e000c0ab81f9118a2e3a196cb9108162e5217bcb8b172e4f9c59a89ac82af063c001c00302ae196c1c6415782ae000e01f82f7065a044c1fb802517ce560c6128671081e196c28e81250122221c4df86c1000634cc86f8571193e06ec32d83f70d82163c3d6432d85ee00fc0128681022602445bd81f905ca116217bc65b01222a9461542e981222e0a172cdb517cd03a606c80e885bb024432e865718cd092e1b08bd3108e2dba01fce71007e092c7018b88849700fc0c7c091173903f61fe89dc807f00fc0c790ef01fa2f520c8c8b3080e59742908d94831f055c07ec03f01fa2b0c46089c510a2024444340fd807e2b0c45f915301ee1a046c885950c5a54cc0488c2a807f2c2c15f8681085e4f7c4e288c11276076a001c65b0b0a1024012842f0d0206c49ef87891b261b041c989bf1382271486994d714b2163c2fb85f50bde437c2908191031e169c3b0875b0f5224b441e80fd0a2623743e889f11126225c43b8917128a000c23b871905d2092c437807b065e0cb401f42bf81222c7a0abc09117b9053e0488b1f02ae2c52048c03d029e1fb417b82bf029e0b742218091022e37a420182af022e0fdc0398be717d619f42bf8475034245a46c5955281230bdc15e8125029e0b9432d82dd17162dc45f3809121810bde40682e5829e0afc17283f702f61fb2172c14f0fda0b7415f8443029e2174419869b00962934157841b0cf60b94a6d8e4b04121eec2ef42e5952a2f920bdc443106619d40bd853085bb21740a78be0857f053c17b8113029e0d8415f8d5f17cd0afe0a7885d1b610a562f28de901b60fb424788b5009e0b7a0a7c2bf05ba0a5432d82e507ee01cc09e814f2b061b8c34c81b51066309c61284710b420facb38414f85ca0a5432d82dd057e053c5bd867d21821d742f3429585ba0afc17283f700e61234ac186e10ce2196c14a8bd517b214a486042958732253414a8c26891b196c16e814f15de2dba172c14f10190b760a7885d0d36082c0a7885d16ea0afc34c83f700e630244018d6b2b06301c47485af166506563f7819510e50b2632d83f7218230947178c10857f053c3fa421b959e323a0a7c14f03da053c1fb82dd064e086c15f80190fd605ec24642bf8436196c0a783f70cea036416e832710660afc221813d0a6221143f58681084a1a5440192f10f6a1e549f389ad136e436449b81d929321a840c680f10ae2508c30a814b0a8620048d142bf8cb60ff415f8b951bea2e2215fc65b084a14f43ea88568437196c0a783f701b20b741fe83270cf6086c15f817b0592211421282772cc619ec0a782dd17722ef4407861f173e0ec443d417b888619d406c841b1ace51542e082af222e05ec9de83070bb24f9215fc21b05ba0ff417288450cf206c4212878f057e1122172c67b0cb60b741fe82e5172a37bc5c442e5829e0fdc33a8d6702ea515433d82dd084a32cca4c80f10685086e2c2867b029e0fdc33a82dd064e20cc10d8b97087e0b94298853d97ae357c6124531883622dc6b3448d984e2e646af8bd884370ff45cb827717f1053e5448699036620cc2988673029e129c40180110b5e16846b5944716aa183a0a7c67b0a622a240a782dd091a196c1fe8595193634dc4278a37177e10845da821b177114c6544814f091a14c42538d6b0efa14f432d8595062d14f65e193e7136e24dc69e8bc08a6319ec2c28d37178512360a787db161112260e383fa843711c434d88050b5a4bec3be83db091a21243ac86ed0f5e264c4428aed1061053e2448a4d0cf62a2416e83fd0d36196c29e80e3123a1a844b3896f21be221441e883f13ba1f343ac95a10d3a145424684810a62086ca5e948b17aa1e6c5e88725029d14f6526865b0cf60ff435386a112de22144ee873d0daa326c5fa8451079e0ec45d544899512293433d85850a7a0b74244865b07fa0c9c2ca8a3711a62f5a29ecc9b18391226526858516310b9621287b485bb0b740f682e48033200c34a81b3106616bc2d0860f0a2a145c00c82150e4a57d44e642e590ba122442e82dd07ee036420d85c308120b92164c59b059112266028a1b17750b965c78c05141615fc8b49125179d0b760d9883315121a6429e88031ad6004416e85a10d66145c958848912a50b7629e804b10ba0b9432d82dd27ce26dc6d18c048a7b14f442e84a70cf62a2444585670e061eec43acd3717752126238869d038a28aca3286490b4a57f23ddc69929b601bca2a817506f625646db8a468e07) (ReplayFast.packedGroup 6 0x19c44bc8c34805f0044092800305ce00bc33f817d035e1974203869f12ca259c4598da92cba4d9c0b48165031e08fc0f9806d87ee000c03687590356211211fc00305ce049433f81af0cba101c4b28967116636a49b3965d02d205940c78091040e041c54889d11811081e4e88b8e831f434c86c843313122b94a0293b504220f5a0bec01102fa063c05a41ab81b6452205ac04b0169063e001817d005e19fc1e0883b12ca28d20bec02f0096196c0be4135896a2dea05ac1f316d100be008814f005e0fdc338865d0006024403e8c351522094c294869e80fb197400180911b1e01cc4b38b9d1166437c36b8da9226e441460680a70eb245245e4402f829e0044001802f012230c461a85bf15222e72008c07d016a004433f818f0cba1a7c4b2896721a622cc0d582c3040e129c09a867112f1081e048939d040e50c458741ab8cfe197434f896712de22144b290d30096024412090ed0e2620e40978a4c831f004433f807d0096196c204806d0d3e1d644b388b321be20f43e6818f149a129c09a85af0ce2438cb37921100a2060400e80e5009641745b6418f816a004432d867f0d3e2594869804b0355004603e809102ee053c32e82c3047e129c00885af0ce227ec4b38df10d3d02d603e804b0d3605dc13b865d080e063c33f869f12ce22cc86f8da92cba029c0b182c300da31ac87a80b50eb21f3416e942f177e22d4a329211177a16449f842dda1be0d24584418f80fa05dc13b865d058608fc25380110b5e19c4a2689fb23e2063a161c003149a104c6468d8e84ef05dc204814f00da05d40c5804b094105d63ac804b00061a6c0ba876316f1092e15784131cb2098470a81758d5205d2120cb110daa2c3a0bec17d16e908fe048867b163e50bc5e441758452080a03ec04b0cb6000c0ba867f0d3e259c4b788b3110a08fc2038da92cba4d9c053833d00da43b4a3c875900fa2f0c8a482c2847f012c0ba887d16f908a60da843b055e104c8a483fb01c2033c18f802282eb053c0178175117226e40488df683ab434c0d5d39d16e5062e0258b0282fb109c1fe804b00061fcc2a68f470fd20ea4592877d0fe100be048802e82ef012caf74175949a012c16e80910e022c7a0a7c04b05d100be0178c30826b012c52681768227012c08940e982320b02056c41b222d012e07486c3026a012c074867f015a165432d8d37177229c43c38bc0826b012c074803d015a04945268595026a2f7c32d842d15e104d60568125149a03a433f80030122165409a80e30cb610248b486a10eb225948a490d3025d04d633f86670d422594869939d19362fd2025c0ad024a2474025832101d1012e05680e90cfe012c43a81ef108a43bc69b8bc08097053c01e80ad024a000c0258175026a2f820bac43b083606cc1578d9729b6038c8a487bd05b6173c130800b009e06ac12085cd1c964b5c1df8871282904d60a794db01c602b40928a4d000610ec074867f0d3604d4104945502ea10242ca837b22d20b043ac83ed2ad656820a7c0e90cfe00f405681250cce1a9c350896721be053c6b6817c829f199c074867f015a049435386a112ce437c0a78453029e199c074867f015a049435386a112ce437c0c586670cfe049435386a112ce437c87787b2829f02b409286a70cce03a401e800303aa2f8492e814e83ab000c157866701d219fc05681250d4e1a844b2843b1116561c0f78c9b1725062e0f781d482fb28e45f2414f83de2e2a074c091015a04940748a4d047e2f22074c14f015a1654048865b01d22e7401e8bef000619ec8c486a11a6e10844b78bc917fe22141e7845102af0ec45d9414f81222484074c0ad0d0202440748d37179103a6048803d17de102407480ad00060abca4887590b2a5a12074c681012200f464b40ad81d21b0c07480ad03f2196c0f68229171d04d601e877917c104061fe90c7178103a6056803d07ee07e40488bef181a040461a81ed173a30ac09a87d5186203a460c857914e904d6056809103f230340f68b9d084a2ada080c091015a00f45f781f9181a0ff4001867b00e62e7413b842517fe196c659966329322cec5e440ad81222c7c05681ef160a196c7068b16815b2c440488b1f0cb6246201fc7cd0f7d000e01f8003015a02440808bdd17aa2f6433f8011026a07bc5b7865d2b062f5c33888e902fa2f4209ac03f026a2f3c048815717b904d600181ed026904060c5814f000601cc33d803f015a024434d879d17ba2dbc0808b0b1c92247432e8407049629c43508bcd0782259c45990df21da20f4b2e907d0f9a058ca3285a48317000c0f7814f800601cc09ac03f01222f745ea8b0b179e16041904101807e000c0568b6f005e2f5a07ec67f084e2b6201fc03f01fa04044288b7b0cba1b22080c10101fa00fc00180ad031607cc218965f162e2c0c3c893a70816101c0a78973137e2c4c2b881348317040407e8003015a07cc58195831631040601f867f000602b4193810110a20b946024157800602b4048867f0d9d040601f867f012203f400180ad0d9e10c41938c0516222dd43c893a707ee19744b989bf081615c44598c012cba36a40b18a7f058503f600181ef007e04044288003015a055c60283fd01fa241c86f93e7184a196c41e883f06421f343ac85710b2253ac6084157807e040442881250cfe000c0568c050d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1652230c57b0de2118434f904502923ae233ec3f10cf615ec2d689530cfa0524822904f099a41421f6c3ed2a8a008a34fc49f07ed031e6f48445106606d415790ff2aa644340638a468d3b1d942f6469b8f0e09da340c57b04ed19fe23096731d79118623084db099e40f233ed5bf0cfa411c27290488cfb133c268905a8cf707d41eb46799032241a1afc35f2209199e99f83d88cbb103441f91050cc20c8222ccd8508b1196e21b8411063214b41ac438d8eca0e3232cc03d0585195e35d935c82bf057c1fd40b7a31602da32accb11972560c61e4647887a54c43e18dca8213094c28981090ca918fe2c881090b2d18d601e84668c5f298415c80228c5b10644e646298b821ddc82946278ab6163a311c22f0c69187e1a180128c371544009417582ea08e2308c3df2aed17ee566827682f7084c0bd45ef89f6011c24c45e78516021a001c0031985099600182648bbf000c48045d980062d322e6c00313f1170e00195d08b83000c323436f80060dba2dfc00329a9169e00189148b2f000c5cd459580062f1a2c8c00317b5163e00185968b0f000c6a245858006189a2c0c0030c4515fe00186288af3000c6294575800634722b4c0031a8d159e0018c2e8a9b000c69a453d800633fa298c0031aa514a60018c388a43000c6414513800631ea274c003191512a60018c0a8943000c565448d800634aa23ac0031a5111ce0018aae88cf000c5f6445980063442229c0031a09107e0018d128817000c51d43f7800630ca1f5c00317f90f960018c3687b3000c5c043d78006305a1e8c00318e50f3e0018ce2877f000c66e43b3800633921ccc00317610e4e0018cac871b000c6514377800631c21b2c00319750d860018c5486af000c63443498006315a198c00318b50cb60018c4c8643000c63242f780063102176c00319890bae0018c6285d3000c6a442e58006348a16ec0031a610b260018cc68587000c58e42bf80063122144c00319e109de0018c2884ab000c64a42538006343a128c00319d109060018d42847f000c5b142398006342a114c4330d1a27bc4df88bd276a07643f48a2e840f000c65d8cc52bd228e20eac11907d9064e21389ec831f184497f86128317204ca8e417f814a20020bec6b5061905a641a8837004d004e001801282070f747ab40bf8b0e3f3a03ec19321b223bc03e40938cd2100c8f792ed05d61f5c48289070fa21f4c3ad876311ca0844459899102ca05a419788fb012602fc44a886510ce25c4081878504a105de1d981d882eb000c62b95831a7d0546aba8ae4829f44746a8411b836223b2089c425080215d2088c00319a64f9c67241078006571c68740fd9082230c07e833109ae427a07ec4e32c4d02e675a902f025a3c5a05ac12b1ea502ce00183d081631984b3140918ffe2cc2036c42100d901f6a65951506ed01b6204844b139218bc059404b9c1220f201ec003016100be25e807880231e749174003807a01b400181f30095000e00880031716000c017865d0ecd01b6017806d00fa000c4368bb680fb05dc0018a4d0cf600bc00882c30c36187c11c8be917c636bc0888be480e71aa4114406d800608e2025c01100061b0c5f0402f8006012c5b8401181222fbc001c06d2b06197401783f7002201f43388e2f000616bc4fd8967059201cc33f858f0d4101ce04890c11855000e1fb80030122046c05a80730c3e163c520878107b22f143ac81ab06ad01ce05a812500063054039817f0d8602e460082f9177902d6048965a80fb01b4ac1802f184a0244618867f0cba0fdc001857f1436288c3c08bc3180e1d640d5406d805e02440258b830cfe102432d83f7000601f40368b770b1e29048b48b6d0eb22dec0d58a2316e901b6204865b07ee012c2cd806d14f101f632d804b16fa4f9c036c8ad136d00be008806d0cfe01f405a865d01fa00bc25381070ce223a44bc89671a7a38d43504107805e2934ac18bc3285a3092017c61f0cfe041c0178111267e2ef2083c61f0cba19fc001810702220f942ca8ae318010446338865d090212a43bf41078bd6197433f80030d360f942ca8ae30e2903f605a801100da01f4ac1867f01fa129c32e8b190ce223a44bc8b131c662c5a07ec65d0bd6584c58c877f0ce2120425440b580da19fc0c580b5149a012c69b8b6c816b102432d867f009634dc2ca80fd22d22db43508b7512ca05d40ea407d80da01f405a88470cce19fc02580030d4e054435083e512ce5a0c44540b580da19fc64d8b1480fb19fc0258c9b16f101b600880910226053c15f82890cba024433d861f08ce0d9460c86710ae2120412a86a0805f186c5e18783163100460018011005e01f4088867f016a06bc32e84070d3e2594083817d085a0c547a388fb0efa0a9431f806c820f19fc32e869f12ce22cc9b390df07ee024410390ed020e1c4c6038e11181105f60f98b8c816b01f400880b5005e044433f818f085a012c0be8b74831f19fc0258c4f084e05f62b4887a82230044017807d029e101c32e809117fe2e7461581f30cfa30346fc8cbe80fb00bc008807d024a044421986810096000c5b9865b0d3e3d1ca30840912ca0bb43be80f106e62dd4152939e82231a040d8800305ce197420385bf02221a7c0b4816512ca259c0c786e680fb1a0400883f700960244174865d0b7e1a7c4b38c3100fa) (q (ReplayFast.packedGroup 6 0x1a5c30785a90b5e117c17742f383ee0d22177c3d703e207d40ef8bf3183230045898b771826304421081af0cc61a243c393c10b0626fc8548f710ac223fa145c1a302ba183c34783d6811b069c1c4828b26ca1aec1778d0d0c6e1a3c34b91fd24a645ec0468aa105e6117c94b839309350bce22f83cc85df0e24145820902ba068c177838902ba068c0d385af05164d9435d89d923f605b45a98aa1042e179c09e849a85df023c0f981f510c508260d383890d2a0bbc0c587fb04110bbe34a95130ed205740d142ab8906004a104c1a70712082434a818b079209a2149d1830275082622f81a707120aac14982ef10b60822177c245031a216c0ce820b0bb20a0c6e98a77216618a2155c2ab10b600ca155c695106645f40d181b702ba1da4221885b25e208142ea82fd149e052a149c8030baa4bc417742398aea11d461d8238834f459c972829302da069c28382ab071209140c683a917e6306433d8345094d0aae0b681a70a0e0a4c150c85b07ad069e1c4828b034e06a47e9829983ea00ca149c16d071212f409d828b067d0986200952d226e1f343ac88d526ae058c0e18a6c84ab19a4200844f10ae241c3e688b31b8a2352128cd930d41084e1098012847b100c20683be835b06b42298401065906b61fe840706c1013e20c81b306324c8440b8e4324ce1c9c027875504ce098c311835882eb40b42fa8fc4817b02f48d1413b894218e4313867d1dad00d60ff8034826f4cc47fb404da0d21e9c838403583f204ec1f2804d137e07cc01a87e9276a446c12a404d826e104c15784370da2365c01a804d21be5a0c1969585066206ac4048e14826f07cc01a813b0fd204dc2cb413b900a00d209bc3d90b2a0f94528910481eb41943d29066806b117c01a40b3970a2d0c5d940ab924e4f8a01ac1ff03e600d437a80ab016616542cb876510ba0f942c591368167098421d921f02761ef400940ab83fe07e41ec408188ce15cc2ca403588ba013c01a8012809f0bf49334035809e005c06a80350156013421d8d9701ea0c1c8a58261010208f435e885d0f2d02068a5843b060e365c0ff81f30efa07e402681370292010c36f8081008e1d64aee852307324aa40ba885d0bbe1cd47fb847f016504de0ff814b0b360e6410e885d273103d6027801701aa02ac0ff81f30efa07e40268143027e0c141d1818d035a0a6412882ab0aa206142428491272e03d43f386ef071a0bdc09b84e71441094614c87592bba48b437780550b3e0bda0d6d24b24220a84aee8550815707fc0f9877d08760abc36881e91b2e445c16d85cf15761abc07a80f10b2e0d9c1f2404f809e0c7c011813d0025013e05581ff03e61df421d81f9009a0e7c1d0825b060a0bf40c68f1d07f6365c419800b196a04dc4ed8829009e4abc10e8398826f144ca6b841e809f148c4b18594809b10ec6b9841106320ee40fc81ff065e058c128870f026e06b402782fd009a1f349b18829062608740a28043006a03bc3fc8d970fca0a4a027c25103e60cbc68b813707720c64208843b0a8a2d1c74e804f006a196a128c1ff03e607e46b9835707360bcc5b683d113d22174128404d84b60c641ac91c500990d5e1dc843b29e607cc1978335901648c2197c41107720c641ad932f087611b42964313a5660bda179c319026e07fc0f981f908220bcc29487650bda058c6ff42f387720c649198137120607fc0fc8411087621746ff881d02c60d6463b82f308da0d3c67b85272632437c3b2865c85e71a741ab4295a30e401a146c41b2b65093609291bd050508860c6926282cb4e743c49122818f1d0c240850480671a9c30f8669018e108c01996630b29031e06385908067004c0f984a903da0f6433481af0806036c063859104ee108c4a688570f16431c55e8905120e1f341f287590eb61d8447288b31c7a38a44c880330442119cac187d1065e059414a856711f603c455982a905ea0a3412683ea8443031c2c88221082e547c1f582e107320a9412382f2852b37a40c688b31c52264401988ef0f9a06bcac1832f0ace23ec14a82a9066a0faa063c3f1022e16b418983d5018e16521eac5ad07d60c4c3538467022e37a40c68441187609142ca82af144d0c4e2d686a7022e37a40c681ed08821d9418983d50af20cb421082490d4630ea1eac6692cc610841f543138d4e1d94201861f0cd2441454b85ed2cc626d41d4816307aa238c189940b06b9187e0f683d88b5b07b41ec81171bd2066c35385ad0c3e004c06a813d0cd21df420185950eca43842b8889f0519187e08b8de9033607a414686a90296020430f46a98b36004a353c1f309511a8e1528245144d1a863c4940729ae0d9c50a89be8d3f41e434f90870f52421234fd0790d3e1e9c841469f8f4a41e233ec63909923baa31cc4a10c4e137c2638ed88c4f138c27086388bf712a42fd859089432294a5b84e5099e429a1c9c62d04090d96265862682a70d9416e84a10512054c274437795d6491c5f042c997c21f5460340bf880602fa0a9c1530919044e1bb836507260bdc08982c88b3f058c2f6447d8b5e16dc0c34461a1ae47ba159ceb52062133c26d84e5205a40ac9449032851b09dc1f8867d105e111434c8cb708fa19ec2bd85ad12a620142309397101e1a8462c869f208a167c06d966905660a3486746a18b5a577434f904b0eca) (ReplayFast.packedGroup 6 0x460c16c935f003601e4275872d22da4594396925f0a6a4f5c2a986130a2a379203cd1650e5a45b44058e2680374594396801b033e45b200dc0530aba0b648b2807900360e3c4d2935f0012002c8c184eb001a0a145028023013e33e40c4921106a220c20f3c6050c1636b20c4c09929b62a3c20992f70cda0b0c6d082048037014c37f800b02aa006c04f8cf9069e0624121416f8aba008c64280a105860c1c32940098012004a062c2d719f101e6180839522c9002600580530aba1cb4980918309d600241418125001a031433a80790412106401e801d013e07440f8811f19da0c048b295db13f901e606280532306120437f8009048601e477f94da823f10641a781d0818b002c37f80530aba1cb4980918309d600241418125018a484401e921b060e05bc329916d0a2a145c8d380270046047c0f281df06460bec1a7416f8016014c37f872d018a484401e921b060e19240b7854322d905be062921100a61cb4980918309d60024141800d050a008c0b781e503be04648b691650c064d1a0b7c0c5242200f409288610401057e75d8ebf0f4e3b0a062c00b00a615748c186ff0e5a4c04275800d00120a0c0928079003a027c05080c50a6a385416b87c907f6580c1358200818b13ac1418125018a079c1838202818b36b432986330cda104c10540798e5a4c042758283024a008c8b6811d023e2b241828ca51aed002609280530aba1cb437f800b00120264011801300f2534c062929310d645b2062c5b70b72247c6dc407980a6002400985390a96026401181250e5a1bfc071899f2422226c94c803d27fe05840f8891f0b722204711400980a6460c275872d26022814192800900f2004a004d18302de002c062805326be14e42a4918309d60034396930100123f2c3038125050a057c17b80cd14ee236c2a1881d094e17dc82c42f7807a2184189415f80a6157400586ff0012057c9af40c5801a014c2ae800b0e5a4c048c184eb0c0e281419280c5097a09b431b864305b24d7c8b685eb0c1216144aa898300f2414c82c870724d101e603c812b05ed0cbe91287a70f5241aa192cf5d1d7e04ac82843078e5a2be20afc24306860b5416880e30e5a0c1c18992932c06057a189c1250e5a0c1c100826b03d50c1e092916d0d1e1eaa16cd18302df120400940c58a96004a004c0530dfe1cb4980918309d628140048ebb1d7e01e43d387a91d863b043a682d90ee901e62a587a91d810026006828500a61574005872d2602460c2758607024a12f41368a0500123d6402b80c51f3a4b9c44791ab0afe16142de85c90bd64d7ca5890570a9214e49129361134d0026006828500a61bfc3969301230613ac3038125097a09b4502812b1eba031479f802d05ee126c2de857f12a2255c453889300f200243d4816f19ea3d7a17bc54b0f523d7a05ad02f016a3ad2062c1c524ea0314240933301d508fe70f823f1d3e3bea179c5af2562194a171c36b05c61e2c5a240fd81fa14240b642efa06640bc3d39036855719242db8e0b00450a8601982048527127c0b6428b83f20b0a120c2990cb108fe09581291d2108e63ec8090845b0fac1d584668277141c09d816c8413106459641ed8cf225320e0c6710cd2103c45990df13f6070489b864913fd05b60b68c0107ae07dc1eb8b91041207b472a8b128413217c60c41ed83fe0f5a0e6c22d1dfd072e52581a7884a0ca4482890721b205da049c1af21da024a0bbc68b084a05dca4c416d854205b460c4193877629720c8c48f042d05b620190c7182105ae28e801282a30f64233816b0acd045e0c886b8811b0c944754085811a05b417781170a1202141558168810b0e240b6808d022e141c0f681a70c0a182c28482ef04d245fc104808502a2494c8be917b0346072c0fd81ff003a0a141e481cd02964a4c07682392516064c8b985432256486a11cd4b112da24f4a6441cd860224c417d83fb083a0b7c6d686f70ee2486c3a7854283970e240a881a3010a05b404681170a0e069c306860b0a120bbc0e5866d0906150c28a802710560fd20e5c16d011a045c28381a702a20e240d191c722f6021430582ef04d20a148bf81cb199a007433796670a860f740c941cb895a0734b1781cb0a8625b48d841518712069c08b808d02da1424283860b0c0a07b40428013090a19b49498dad25ee085a042c38902da023408b850703da069c302860b0a120bbc8bf8013090a120c9498085033a085c1bd876a810b0e240f6860d0c1609a48bf917d0346021433a85430a2a009c41587ca810b02148e38283058502160a8808483db06d4929855c8327146c3a98b4a82a30bec102845b2c060fea08bc08d02da0a4c8c182ef071209a48bf808d041209140c681ed02a20a2c12083a9079608e423a823f022e052c05381928517069c0a881ed0712023410483a903ea0a2c50081df03ee2fcc60c8b131826300421682830cc61192145c209048a06341d487e905160df447889c1183210b4a918c1085170e245f94151871208240d38245031a0a2c3f482f318fe054468f42f387520df447988c1172210ac57281d90d1634ea0f6c389034e07b4412828a83db0bcc17b834903da08fa17bc1f103ea2c8a179c389048a063417982f7047300f411c42f783e22dda179c1ef05e50bbe0468209034e05b41c4831d0e5a1cac393813b0516))) (q (ReplayFast.packedGroup 6 0x13c1de885b01a2035c95180330b7e100c1d4844d120e437c06c95c32cc61d642ca94b300250366330856681af217442d82a100fd034642d80bf90ba12a203fc85b0cb1013e42d8659100601fc34a81cf07ba013c1f3835b0f9a02fc068885b0066099406b80c90cd2215a03fc0bf01a2216c0198125009e01fc06b82650806113c48390df120a4364483840304ca170c0648255042244141e7817707a1035e316801280ff216c01980d1017e0994027869510ba21a49e2836f2016100c225890721be28e4019859101ae091c03f40d78066044c31682ec817f034442d804f0d2a217440182b725e2084c0b680ed0efa165405f803301ae0e4c2b440d78cc21a0418b40d190b61a5442e880301a20adc978821305ba05b4076877d077e08f42bd854d0eca198487040d190b62174144804f006613a40d8842f01a20d8420c862d091a054c06c80d71c2503661df823d12920a9c4d68d59238223ea068c85d10b600cc1a540c9857e14a456682ea809f216c027885d0cb20adc01985fb0b2d01fe1728acd0a41013e42d824110b6196406c92f12a020f6c0649183009e05b43a086f125b219fa027c0d925e2032417e830510ba216c8c18695100603b40b6807f22964ca402792d90f72150203fc0ef00fe45ec30c86490b6e056401180d1041d032606c885b0d2a062c978879304c654041ed880310ba1d2c064883081df0dbc8198735073103260b6874125b2032206cc85b10ba196401980d9040903b606a918c81b3216c00986590d2a200c95180d90cea05e40d9816d1066115c28b8e050a56050c6f383e90572073c3cd885512a61c6c24c854081ab16bc1bf40c986de0aca062d02f206a1ea4819409f8ffa373a04dc3850bea17cc7eb407b9f920e142fb904c80f30abc209843707f5014e029815501461ac428480510046026c0778eff0cde07c4918807b0d1e01e4418409b80a60554358850900a2008c04d85dd013e20c2051c6b10275027e00a8f1d03e201ea04dc053231a1ac425d813a80a7055402185e9004606e402991f703020f243f1918d00f61a4c0f0809b0a3e2754a808807090e05a401385190ba5026e2f483c9231a0554021802303720e6c1e48155247208bc1a7862f043101ee0aa83350345014e2f4815500a60f0c03d405382aa014c03dc1f10345014e029880b03e248c2029c1f1106219bc0aa8043004606e4918868f00f6061c23e823914021f7c258816900a6009a03dd2310d1e20c433785e902aa010c011841906aa01e4322829b0372097c67c82b904c501e63f081b909621814131816900a71464329401b803631bc636401b81ee03e4654400d8afa05b2004c0530dfe002c396855d001a460c980828509d6006c03c91650012052c04d849b00f60b441c880d705aa07a467c831f0742580c1358205156245b203dc09b013e002c029855d230613ac00d872d260200240a5807922ca484403d81f913320ae4076407b80f2484437f80530136006c00591830012126c275855d0e5a4c040a5916522ce16bca9880a30046034404e807b040a486c32940a3833e4c6204dc00b00a615748c184eb00361cb49808009029601e48b28a0501b2036c06a854b242203d404d8999014616dc8b640a38e5a028c949409f8016014c2ae918309d6006c37f872d260200240a5807922ca009c04f801301b2036c06480d50a92484415d85b90ca62664051c307115e45b204fc72d230613ac00d93010012052c29c88f480131cb437f8053140a1574005918309d6002408680f500360b0c90d830700f2459408f849b013e1d3c013916d0a361f1c40880a30fba508c0628242813f027c329411fa43645b408f80270a2a150c01182b90ac606f208fc7c710221f04a118517168d043603c872d0f36043400482c3060e1bfc029921b001615748c184eb00f2459400d872d0a2a1d343aa94470aa645b42db9531068629dc90889990401043600482c3060e1bfc029921b0aba01e4396849b0f36511c04fc5af22d901ee183820480f30024029800b230613ac00d807b00261cb4980854b0a6e151c0a5876b058601e4011407b8036002400580530aba460c275872d2602281404f82fd060601ec16180330296004c08680db027a08149088411113101ee00980532306281400d809f06060bf403d810d801652441608b49242101ee396916d060e1bfc029921b001615748c184eb140a0034004801b04b6027c1819301021a047c2a986530a8616d406a83db00f5047e29c85150a2e052c3cb89eb10be0802086c5e5068627ac2a1853902964524100409f89d603d200dc053230613ac502801b060a027c07ad225065e03d204fc72d22da0b649af85470a6e52c4006801b04b60bec18083050012002c029855d0dfe1cb40f38609013e19040b7810d04860b5c573410d86360d3c9ff409f8a8e14dc029800b0ca6150c46685b5190a3854908811f00f72c0c5878b09163e0d7c58b4079a2da0c1c2a1401b85b24d7c00682850016014c2ae872d0dfe459400d8079031214dc8b3860900f61a5c08686530a66090a03dc00b00a615748b382d926be062429b801b00f245943968123013e01ec16b8e151b2e39642da843f0ca60c1c431407b801a014c8c1800909d612f4142826d0e5a4c045029211064e1cb4940916506c60bbc1da88f7112201ec0af41898dfe) (q (ReplayFast.packedGroup 6 0x3ee20c9c5e91f15058e34785a0812b3fd404a8ff1020e3fbc023810f130e3fca04ad1b31fee058c7f98ff502f202520b1cff5004203a47f78d611fed045e8ab93c2821717d48e48fb8820b1c2408240d386c60e6c069410583c24c7c0d341038b8a49f48a081ac81ff17347ff40d3a4763f82065c74d021502564eb8fee804b25040f4401f8866007c04a802503fe08bc4e394050bf246544588905135a11844c84025803e10240fd81ff045e431c5bd401f83f6032c08b81fb01962dc400980db004a2614ac9801e8197103c065802501a6431c5f340d3881e10cc346819301a6237c42583a9103226fa069c01301b617e400fc319082e0f8c15780d3256a10ec00f82da819719a420781ff03a6210c00980db0abe2f8460292b50eb2376a04ac68d1086032c0e980130b3a07ec04a8a0916e6560c5fc8bf703fe0704114822f137e22f40d481db020a03fa04ac4090d1a06c415e81030cd207fc11786d529d20eac31e8905226e237c3cc87d10fa6436410883730e921c3404a81da820707ec081811783fe2dd2081c1fb0daa241486993e316f5009634684030026036c2ce81fb022e55cc0128b7f16e22ad45b782af221a2aa40ee890514d5009620194e92ae60f8c009866d226e1d6429a93d702060b7c2a88ddd0dfe058c5f38beb004a35dc3078bcb00124a520b1c40329d244dc3ac90f50f9a105c17082a507de0dcc4588905132229ac0b18732822f07ec5b98bdf082e2fdc0128bcd224e26fc9f140ffa80a4ed421380130b3a07ec07f89070daa4f8c5fb40ff8e1a06c486f93e7046230945be80ff0f1a19a408b90f484631fa400981c115623082117cdc903f62dd40e980130b3a560c60381c110b626fc45e8c0d280a2624114877d01e2157c604917308761d5a112c08701f9088e78a931b259a456a110c0710731084e1499044841f14f49d382e882171c8c085420787d253e408142038cd6095a03bc4bd00ed07a625e858e83c312f42c241d9897a11da0e8c4bd08f1073e25e847a839312f42c041ad897a15fa0d3c4bd095d062e25e91e8831312f4255416d89b605b20c3c4dd02d905e626c816c80e301c40b641778af605b20b7c59302d9054e26b816c829713540b6414389c205b209ec4d102d904e6267816c824713340b64113899605b2088c4c902d9043e263816c821b13140b64109898605b2083c4c102d903de25f816c81df13940b640ed89c605b2074c4df02d9039e21e83ec81b313942bf40d782560d92068c1490a21032609c8de2815b1b3436240938de217ba045c421049101fe33489fa809f2bac1bb8ba68033216c00c402189a605b200cc021017e0064161807f0d2a200c2d7860f009e21744198d6b118e2b243be8953045a022c415936f21661144485898d0f5e1d642e0820b193a341c0e382248117013c03f80bf118e08b434a88030b5e183c6b58953036a0064161885d0116043c85991e0811716bc307872501160ffc2ed94468117254c161883126de1d0c48d84f5236a42ccaa78271040d01fe05f8019058600846b5877d088a013c42e8803041601fc6f49531033a08b42288905120e242c472915d21be22844c681070b061ec43d786d90192022c41583cd04da024c056859101f60bd4040888309a2233a056c7590586041c2c180d1015a1d642e0811114c61164162849481a316942d1867501d2074410b83df010612143e5823100a9024e3be82c3045a1144485898d120e437c08385830f621ebc3ac8731039248ac7b0804301fa16942d185050aaa1c9428a879b2916024a045c2c3011648ac0218d268193207c6e985c08117041c105808b0836024e3b2811081171d6416185830416074431d86750b46170411f8f65044638ec07d8aa70b2101fe42e8019041600842228d6b017e013c40181df00fe024c1d4822d2582022c1d086470d6e14ba049c02103be03c405f8019058635ac3be804f10061144482890722ba437c08385830c2a1274040c56f0c6215aa03fc8031c4d008653d801990ba12a40198597084a013c0928033003201fc040880f0192200c42e81ad0b861a5404980210731024e2128905120e084486f93e701a20bac194809281a3241486c84250d16069c0ec822106410326289847304a6072c196408190ba013c03f81ad00660494254822d0b8616fc22689050422165c13b81a707b101fe00c92f10f2600cc027885d00fe0204254806d02f63502036c22d08ce16542b383eb0faa01b2040d2f10f261a544019263231e0ce203fc85d0952006440792f1009e200c03f80c901020e62064c1b325e21e4c2218695100620cc1e992630b5e0ce43398cab056a12242f1408193ce034406493872bba0202068c3a908a2241c86f811108b24f9c2b340c990620c3c9c9808080ff00649788793022a0ce409f82ff0286013c0d98443106601fc0e38e4b1ec2365c07e8df302da254c33f407f827e006497883050286200c3c986950316110c5ae8c8500fe0e7c1ef89cd002501fe417882b01fa04ec3e380e72345006601985970b2202fc019826500fe0af4092804f129a205456689070b0e094c86f8093020e0064064407f90ba12a42ca8591009e00cc13282a700fe1d94124846680ff0fac0198265009e100c2c88e4300fe1df42278905120e2394ad78109247901fe027859108ce11242ca404f80fe) (ReplayFast.packedGroup 6 0x1547fb82811fea03bc01b8fb900b200140178889111e1e7c8d5806503c23f842f585f522ce3fc2002c0251d5e00b47f680551fee3fd407780371f720164002802b00623c3c7f780570bea3fc42758ff300b603642de94b10f523fe202dc05901de015c2f88281129e255c455889311f2065ca3383b7076a04ac86e4057a57a078202ac02d1fda009475780371f7201647fa88231ffe4c4c2e6836d1fe201540f084ed09e2253c4ab8fef1fe622ac449803119a2066403a8f8b029a04b40958f0f1e96012438240559fea00940348eae805b00947578ff5005a03bc4178ff6805b20bc0128eaf00ae3e2c01680551fe200dc7dc80591fea3fdc2d38fef09d63fcc02d931300ce00bc44791ab035a17243d481371ffa032c7fc405b804a3abc02b8f8b005a01547f880371f7201647fa81e1129e255c455889328b20174017405780aa3fc40128eaf006e3ee47fa80571fee03bc02d84eb1fde00c436e8077262607844a8915902d6073a03bc0571fee3fd40128eaf00aa3fc4077805b09d63fbc08188211ff9016e7f9882500b5019e136811680b7016c2de80251d5e3fd402b8ff701de01547f880371f72016498981e112ae224c0338ffd069a06140e28f0f005604b403a4067804a3abc7fa8ff701de00dc7dc931303c225544c1894f13363ffc38386db0e6e54fc02ec36304da162202dc0251d5e3fd402b8ff701de01547f880371f7206b44a8915908c63fbc275882510563fdc7fe86db004a3abc7fa80ef002645642318fef0902159c42d8a2d1fe63ffc98987070f6e30b44d1831d026e1d1c3cb405780aa3fc47fa80251d5e015c0b691cb1fdd015e02a8ff1004a3abc7fa84ed1fde040c4164055804a3abc01b8fb900b23fd409c85f50b9a07847ff894f23ce069c38488271fed00de0128eaf006e3fc47fa805d1fee17344118ffe806f3fd40128eaf00ce3fbc0b6805d1fee13c47f98031006e3c3c096805500ee01d202ac5d7012a09b40128eaf00ae3d2c02e8ff70e3e016c7f082691bbe2a1c17d8cf900ce3fd47f7816d0ba213c47f980371e1e04b4292803101a204548b385eb168e018c02a85bd0b8a071c7fe8173030903460ef82c30026469c8ad40379fea009475780671fde05b40188037035a25448ac816b03a100de01b8ff4812b3fd40128eaf00ce3fbc0b6805d1fee13c47f980951e1e50d42f581e112ae224ca33812b028102560b6812d28ce01de44791ab03c217aca1a406780ba3fdc0128eaf1fea01a403380251d5e01747fb84f71fe604b409581411e1d019e0128eaf00ba3fdc2768ff109ee3fcc0338ff500261734a33851d1ffe2224446888f0f3e250c8d580d301ae07844d78f4a80cf01747fb80251d5e3fd40338069827246cc7f8406784da01747fb80251d5e13b47f880671fc209d47f68069104e3ffa034c0251d5e17347fa406780ba3fdc2768ff1004a3abc7fa918101fd01760128eaf1fea1cc402e826d27860a048c08fed1ffe4b842e68ff080bb01a403b8013012a25f44c1879f00ce017204ac06900ee00947578ff501de004c24087310bae377ca9f86db0db23ff47fc94b50a7e079c29b85471fe6269c9b0813680ef00947578ff501de1cc4384870b0e0e3fc47f08fff09d60214151918080cf00947578ff501de1204016802b00ce3e2a02ec955112201a400980251d5e3fd407780771fc2078401785eb22ce01747f84077804a3abc7fa80ef0902016c2ab892324f201dc7c582e706c605543dc8f61038a00f42cc824c80d3004c28e80251d5e3fd40778fef00d2025401886dd23a644e40e74095804a3abc7fa80ef0e6209b49e1828106a63fb2034c731004a3abc7fa80ef0a0a1c1c25d8ffe80cf49d47874025812a00942778ff109f63fdc384810b1fea019c7dc81e1129e479c0344067812a00942778ff109f63fdc384810b00ce3fcc7fa814921e501a608580671fe602540c581a70ab615640348f4b1ff63f841829302806f16f42e392751f1500967f7810b012a3fd40128f0f006e3fc406881890293052449241898216019c7f980951fea43cc0c58fb90ab6050694c8f4a81a302540338fef004a3c3c01b84ff1fe2010406887171fc20a3c0434037821602547fa84f51fee1b7401b87071ffe004c0f0851d12a245640ec85c51e8900de04a92af04da13d47fb810b1fea474c0a48980804b3fbc068810b00ce3fcc04a8ff5006e149403185c71f1617a4136802509ea3fdc8d6915912fe474c09b87a90e0e3fe44388ffe804b3fbc06880251e963fd404a810b006e019c7f9852500c6171c7c585e904da3fc427f8297051e3fb47f080690e2e069c49488d724764de4106836305ce46f47dc406382820722012c0671fe61494053810b012a03c492d802500c6001a068c10b00ce3fcc04a812501a204fc0a28f4b1e1e149401280639fe213d47fb81370f523fe400c8c46804b018c2ad8025031105268d581e0828345040e8410b80ce17ac7f98095264e019c2f5800702163fd2033c0951fea13f427984f91fee3fc47f785a71f16052403385f30bea06c47ff8fb9247217a2033cff5012a13f47fb84f91fde13cc7f8870900ce474c13685a70325019e04a84f91fde3fd427e8ff70b4e3e2c02184f31fe21c244be91e7034e019c03480631f723f847a58141010e4c0c12d8ad683633fd42f585f50a3e)))) (q (q (ReplayFast.packedGroup 6 0x165c01e82c303f20f6445d9136807b165c2ca8765081a4334036403b8eca07bc14c83d91c4a0b0a006c277001a10441dc83190cb207e401a81f307b216442cb93a313bd0036036846704ee000c2ca800d1386263401d8591006a0b0c3b28787292d00ee21893b9058607e419583d8801b000c23383c10b2a004c0068399043e001411d85670faa00149c38f112726503c762828120d1003613b93a70b220fdc341806b0611000e209827707ee004c03b83e5000607e406d83d9035e103c00683eb006a16449d38431137e434c86f91370eb20b84152886f0076550c233400d802607e41ec83e5273a26fc86f91370eb206ac2c889b303e6165a001c2c3007a0fdc13b807707ca01f40f783d90cd210e4161801308ce102403587870b06000c1e0800d00e61d64870400d84ee160c1f2878708ce1a0c00985910f3a4e9c21880fb137632946df80c1137e270c3ac82450e62437c8a9839d07464f9c006831f103a08642b39465030208dca3b4003858601dc1fb83e508ce09dc2c1840900fa07bc1ec866908160fac00191d5009626fc4e087d30fa2437c47891370eb65a0c2c88079075a2a740b2824f0aee54fa03ec2c321de165a03cc79101f62134874800c80d7022c03581ff03ee07f4253807916f62e5458b8bd500fa4cfc17c8bc0811701ac0ff81f7094e01e45ca8b172aca01f2035c3f700d609da040c1b72b5501e6430806b80d6022c04a81ef07b20b0c2c1807907ca1e1c040911f0b290206045809500d601e421c81b50826077c061921f012e53f466f4079836a20cc03c81ef0586199c2ca406b8b221e2c04582c301f602540f783d90b06102c3418013081e19a487087590eb601ac1f2945f070210c42b28dbf018226fc4e182a90a161c2c45990df22a643d404084a50cb2119c9f386b90ace36540e195a080d70b0c2c1859101f601aa04ac2c3031a165c07c80948117063401981a90116165a04ac0ab00d901e606180788117015c01a863f015501fe28a89aa80fb217c0084077908601b2037c403218d01b6008885b00af01b400880770b2a015c2cb859100fa0b0c206806e80fb21742c88597095201f4233811b089101f62c8859700320fdc3438125085e102c009821b00fa0f6202bc5950b2e004c03f885d0952109456783d900ae01f64e780b10acd015e2ca8013084a1d94221801907ee119c03e83eb101e0e6402b83b10476263c2b3407d884a0c541d5808b0daa0a9403e890480ff2174161859709520b3c13b4077802201b453d80770026165c205812502f621741ec84a9039609da03bc59710ba17ea037c01907ee1a1c56980be80db004442d801100ee0a64036801904ee0b0c2c1885d00d603c46f4820b146201ba035c01300ee0a64161885d0482119c03684a904ee006425382af088a01fc03a83eb045a0d042108883131e01ac2b380c70b4a084a03fc01305320b0c42e824108ce01b425483990762114444188a3120e088405390df27ce159c24084712cde38c42d8876d0ede2b1203bc85b002600cc16182770b2203ec00c83f70d06160c3c5885d095200f44a684231602119c482890b157a215c8ae88a10eb21f542b681331a9a159a036c06d10b61652036c85b00660b0c32c84670eca2174254806d0efa01dc3d7858304ed01de3b284051316264c47090df110a47b422784510666140a036c01300660b0c42e84a90eca199c32c84670d3211144de94bd07d601b411687e9103a022c224895b06f20a942c8818d048a0c4408c82150851004603b8b9d07ca279404a8c0d015a2c7c0698bef002203c403b8b9d00260f943369583267e30c45e480d1120a241c485915d1166437c87681c100fe26342b885990b663364441848f06f6032a068c095181a034c5f780d100ee2e74009894d08a22f741d880751765034e04a8c0d07ca034403b8b9d03e22e0c20081b501a62f2413c841717ba2d3c4b040d387ca01dc5ce81f1170602b423440cb815a2c7c0b78bdd002203c461582cb217604f4040401181a2025460683e50026034c2cc80cb015a2c7c03b8b9d0d2606d421e81eb03e2066c5c1933f17920d0c070848522c600443279101140e055c5f740d380ee2e741f280d103e22e0c06580ad163e025460680d317de0ec45d9933f21da2f244838a07129a2f72069c00101a201dc5ce83e503e22e0c04a8c0d015a2c7c06583a9036a4cfc5e4910103da2f72068c077173a0f940f88b83012a30340568b1f01962ffc6fc8421075e2ecc99f8255179100465ee80ad163e004461540cb812a30340568b1f07ca01dc5ce801303e22e0c22889070d6207046158c310b0606fc82740ad80ee2e740fa83e480ef0f94056812500ed02b604a8c0d163e100c37495f8812b21841f24077963e07fc0fd8c0d170630ac52181ca80eb0f0c50380ad04b61b4cab48d030e76385202dc05b172901a609a8b7480cf2edc5dd81011791019675e810d2081017609c81071d6d016e5c78b87096a2e7202ccba717762f8402bc21f000901561e285fd0bee17cc7ed40379d2a03a474b40319e623a4c0778f32805f3ca479981791e6100b6016814300423ada016cebb02da40fa015c02b1d7604e4822402b821e050c75c4005804a3abc7fa80371f7201640168fed00aa3fdc15180ef000a0d8c1b48fe1258a3fc42fa8104800b0094757802d1fda) (q (ReplayFast.packedGroup 6 0x9c70a967a801309b402280ed03c2002424292fd22da247c44e814f01ea09b478a8cd51f1e002c19d82d329b6007c09c8435022904e625394db029e1154100807703ca0a0c09c404584da03b40f08009029e076c35d84b11cfa073c3ac92cd250a0604324851701fa011404393811002521414c831b02c20cec1c381a8839f053c0e741db84da03b40a781db03c2009c37c81cf839e061a0edc13303b507860a781330e3e13b4379802703b7145435292cd0359002600f826d1e1203b40a780fd00124052076c26d003e023c0768065230609b425b871f0e8a1bcc08c40ed84da4a2413692fd03b614fc07641dd84da4bf49e141db92a602b407a41d98dee1b2a07dd04f09164162076c0ed01f507460b484830001073e95780fc81ff03fc0e6c00504f609f475f40ff800a09fc75a40ab8a0202aa076c0ff1d7a03b4827400d801a08020e5d5c10e5e009a007c0fd001e04ea0e4c6c7234501ce039805d0e3e25d20bfc201079a077ca9840f3828a04fc0bf40e99e823a6c0968ef6805f3e740948f3e804300bc07980e900423cb20dbc1330aa5063e0b5818e806f04a4095803682f31d7c094812d1d4505b600f8a1882cb007c0444159803e284a0a9c9590f39026e04d84a6829704cc39280b6827b0ef41ae4139961e00446ce8b10822b08d410041139046508a087c657234500fe2d78158805700ac01f410787ea1f1c0d1403b820e043c09c803a821f3ae40918ebe820f416c75e813d208d01ce039904320b605b475f40f987ba081a079cf2b02963cea007d1b3001e469400085af02d64b8c24b80f2801f1054249800f0d76045207bc1650bc1028608380a0815702ac07c80ab021e3b4407b8ed6821f02ac0898153211503ae7b68f790f523dda04ec0e501d602740d54107820e03a40bc4107820e043c010908c820f426408390a682f302840918179211103ce0b281b7012a005407941b9826606e488a40ef9ede03bc75041119e46415c0968ec4809b013482b4109a0aa419c074905e8143028484b908b0222427a050c0a1214a042485740a181ee052c85640038142000a081c103000502fe05f800280d701ac00141c78446000a0e1c5cb000506de101800282c7058c00141b1860e000a029c0530005047e08f8002835b456c00141aba636000a0d3cab10005066e55c80028333280400141978d22000a0cad4c90005064eb4b80028317599c0014189a436000a0c3d245000506068b1800282f7257c001416b8d1e000a0b2c66b0005055e349800282a307dc001414f8b32000a0a4c8610005050e3378002826719b4001407380e641040c38ebc815b1ac4001407381de05e475b401f80ee000c0ff8003003e0a64056813300e607ec0344133800607ec0a14073800601cc00fc003053202b40998149172a301400f8acf17810526099840f015a0a640a48765218e000c5c7801f177505263c3840f0cd2296489b814f171d050e001801f16d105063c384011b3104de6e893c1046504d63558002812f000c3478096826707fc001411ba0ce1e9c332410d800619b438d80b681471ab4001409b83f6000a03ec0030cde07ec667406580fa000a01ec0a3000500d66de8002806707f4001c09b021a01941ec803300060b0c205859700da19a401e803504a21642032c06500da003487c406587b201b41f5811b00ca165208dc35f04ed0196334840f00da00cc2cb80650eb21a6c52c40658026000c161801910c60af40d5813280bb019408d805d207904ce01980030816165c03686a10b21046641780050232289208dc06500ba05b475c411984de09ec758411788de521480a4115a34604ea086c0030515015e2018427089a237c483862b292500ae0158ebd0226411a01fcebb209e03bc01589a920a100f61028033800600cc161403b81de4122001c2770006165c02b90ef07c9000e03b809b000607bc31a8327007a00ec2d780130ce20fac34b81b504ee0f948ea89bf21be04342ca8ddd007616bc009867107b243d401f8de0821b09dc01e83eb23aa026c0f783d9137e437c88240d981b2413a085c683094618040ca85fe8143028404c9162820716dc2e541018202040c66580ef2171040e0a1812b1ef504067788ef501d23b9a07fc0ef01d23aea07dcebf20a2050c82d40f98286043c0108ecc812b025407c8e6d01de35ba07cc14301d235e204ac0951ae9036606c802102f2414206cd03f01d2410a06bc6fb01f900f603b803c80eb01d4009403d807a231c0068862807b01dc01e886281a71a1421390c527d100f60f7803307b206d442e83c1001a0684960803d0cb205441619241267e26442b483b31162092c869820f0a61015e421805681a335443c3912281973ac400293c304de20bc75a40c783e207bc04dc07710c501ee04d807a8187232c8df858d23b5030600e80150b5e11f40c18419039902fe33692f6816311ac04440ab8156425c7678139211102ae055816d021a4292055ced5020e3b7a032c065208d029e30788230275025e41180d4812b39a40768e76811703b43d38eaa80c33eb47ca8f431e0e01847d9407d8d6203f203cc4bb22ce0e7a039c1fb16d901ae34792c51a1a172a025cf591eaa00847ad402d805a410482781531d7900ee1ec803b0acd00f632c803bab06119a006c861000700341f580030b2a09dc1fb87650076) (ReplayFast.packedGroup 6 0x4401cc04d0bf2015c1644037803e009c15c8013018e29dc03883711bce016c0789486801f007c417800f015a04ec50980a08043007c090400fa34a007c0568021001e28648c381ad0025003e056882f01fa01241e4800f104a20ac000806726b6278a010c16b015a01241e4882f0c9203740428021006e0a740324037803e28648c3810f0c35008600f816b0c9202b406e864f0ca201241e18019105e00dc0098dad0a76052c8b080bd0096008417181088043008409480d8806f007c0b58649015a0374042882b104a01241e183c9105e00dc14a8088806f003c00f80650c76193c136801900ce14e48b091a312a64d6ca6786bb09320144146806101f204043db803700e603a401c816f1fe500de080803701d217240754061803e0b8c19e8faf0116018201bc101006e00c46658127072d01ce03980f9020200dc3db80311fe6049c01c8ea680e7007c58c4067826605ac2d781a703721bac3df4049815a012202cc06d174e2eb40a08b6a8093052402480ed00da2e9c0378bac8093007c417808f001d011600f8200807f020c011403b88d606940c48080806b00fc0e14025923e13fa006c0492ca20392004c60922dd001e02e8125001a001c01d814f027602ac37881490e720024022807104020034003803b029e04ec02e812501561bc439c8133001201144178115019e01dc6f98ca50f3a121401a81b502ae377401284a7042e37b2012c5eb0b7605740124045827602ac1368f150231002600680070076053c09d8df30a2a20dc02e812500ee02ac2428149026609b44178009094e05ac6f68543014e20a4543818d00e6008c12c8f1501820e3c388835d00b2016c5748066801309b4003803b001a053c09d80ab00ba20bc39c8df3024a1214022918104ce096494e8ca72c320024002827b017202d40ea920e80e700ec136814f001a0964003813b0e7246040a480ab0de201744178125090a045403880cf01ce0802022c007007600340a7813b015601744178df3024a01dc0398ca50f3a009609d80ab04da009402283f91f1d01ce1368f15004901c6071811480bb007c0a48b1700da01bc588403b8292007c01d873100ba2c5c588806d02ee034202ec03b001a208c0038071012e01cc03d800704da003401d882300e2025c0cc805d0de2064c3a287210195025e0b7801f094e02b4043cee91dbe17cc76a405d801a001c02e407384da00ec0438149001a001c04b853f00e5025e41186150332007c05596230402077c141407b80f602aa01dc007001a00ea043c0ad04da003400380ab02761bc44118745012e582402894db0cae01ec0434097801a001c09d8097010f0034003802a80f7066405196230a690036136812b001a023c0438485255e06b428a80071be613fa006c29904da03cc08d80ff0256001c09f84ff0902007c7e981a50b76003409981b3013601ec1e38161032e49620b0c0f5026a36b44688e1c827f03cc0038823027e043600f810c827f09b408fc46b01c103ce136812b000e03cc08f813d90464abc95881ac81e709b408d813d000e09b409584ff09062d4c0b580ff02c204fc0ba8f1501e6028c595882508dd03ce32485b70a6a0fcc079417582d60454155814682c3001c136812b16a6021a09ec00704da04ac5a992ac81ff007c07f804723fd03fe1368007025603fc27f826d023503fe095811f01fd04ae00f814f011d047e27d811b803e023a07fc11b01fe047c18588590e4210ec0be411f967206b43248515004e1c74051813f094e472403d411b8dda154439f933c821b01ec25340ff87b6043207cc75f02f23bf40958e98808b37b4253881b00f5000e001811c804b0014b0c817504f63ae42fa8eac80133ae42f98ec6800f03b40038483008a036c004814f0266009401381150a2a154c0ec875104da4bf4240821d039a03fc0a781330aa61d64942848302d212140ee81b122ce4b149a083830a86047c721837b068e20ac078813d00b20044a43805a804b03b4396800704da4bf402280db00124f0a003c0ed008a036c00480250e4a1ca4258872d08de053c07e818704da117c4fa80771056195c308816101f20f3489883a72606001c00885f90235058630892d300c7007c2f4404388a243ec6cd402581da01140c0818701b6002470a86fd030214540c3814f04da349401292c50716202c56040258bd6053c07e851d14be05840148043004a018c2e385c51f450096821802504e640320b0c26d029e051607e80e1803e021a06dc4ed050e0602034c1351b59011600f80ed029e0114004806901b603f429c84830f4209b407f8133278606c48b3872d26821f149b2800b0a86256449882c10401036e136814f09de01040a2822480d309b4957804500120872022c14901da13b438f84b7008a00240a7813304da1cfc30e80270a2a1a943a8874d00ee036c0d89167268217442a1882f0c4a20a453b8d0100b200440338069084e0ca206dc4b702310116076814f0266011406d871f1c2a1a946f940db81b609b467e804501da053c07e4045826603b40a780e1019e09b497e848309da14e4005800922ce4f0a005c16b063a05a433b400981da04cc136800b008a121478a80090a72033c0b0816b0ced058613680450012152c07681e122da053c09cc72501e9002613680451e2a03b4241814f022a12c400441158266))) (q (ReplayFast.packedGroup 6 0x26400480d70ea220c40cd80a5232205cc010830100f60a7c1ba8ba4805f00748b6916f0cae20c420d94db05623802015c5370a96120c24284ef05e206cc0a1800b008204048b78830804b000c05680170022008c0a18447004a0454071853b14ee195c0798d24804b0bc40d686490a2e01040158d251af61b1c35d8024805701dc22384b1013e02fc70a87e91016100c166890521a601b49da805a802300ac1d48451120a434c2238003015a00dc412882b0046005c03b801101d60f34017803b01be152c0a2403b8316459c49f402f81f607140318a8d123e026c0af402b8752000c0568037002e0f2401586c722d900ae228890521a601dc00380b2804702b40118077225a03d2008c9fd14ce04dc00840258fce20c2011c01700ee02b401186bb0906012c07a40238272050c01380610a2a13bc24281b7019a002c8b64017800602b4223813b00ce120c00b80372576040c0e180d90c2a192440e880700e2008c08a80cd0a9600fc0e380c506ba013a011c6150fd2070c2f580770a6a02343bd8023017a3f2c828904f208a017c0394023888e01b49d5805a802f000c075810d0fd2100c069806c802b00cc02280031046005400b86150219005e39c8003104645b404f80bf1ab6036a00ac033008a000c41180ad0212001425b8033008a000c0568823021200542f58005105220bc8c19634802b26a4002c0550c2a03aa001c003000a02b400a801702ba05940538022802b001400a80a10037056401e401583660424002801b0c92005405880f701264aac0d64015905206cc0848005003619240a180010156009400a80cd2c1206940788194804b00140558823000206cc0a1805d00460414b1180d080470014015401b8002045c02e801b1046028c07580b1015603a4043401b814200f40238022800b003c0008143097200140d28a770032181408b80412366468c0e480ad10621aec01880f70fcd0016000801702ba05948d98077015a00c2001c143029e00ec00187f702aa056c0ae94db000a03f409d8483004a06a400d8219005e010a00dc1b3028620dc00d402f8ee600ba021c1b31062285c074808500f100be41580910272009a012c14f01fa120c09d815d002e007403b819f0c1a12c400580970a2a01a4013882b020d0016001815529b605743fb814d003a00ec03b814f036606ec0a180e7009205b4012819f0c1a12c402580dd000a27cc07f400580ee053c025826d0a2a01a41d4882b052203d402680050eb214ec781877b005e2b7c19b88c91152010c0b8406990622b04131869f080637e416690c7120a03245ca402580ee053c07581a9078601a404c8d7b004a145456080f480d3193c41b81ab08062b043f4808a8093053c0d9814300ce120c01481a90786012441b8a17043220c2024c1430366053c0338483005206a403b8069013203a428a8041043227f43f3912d02c24892014c0a3009235dc00dc5150131000e0a7803b0366050c0d281a314ee202c03f800316a6019c32281052562038424189fd07860404029819a800729dc03b814f02da052c0c381ad0006145428b803f0046018c03e80e50052536c1ee83e1000a1dec6d38c99061a00bc003804d00362b7c7ac8f5501863d7203fc14f01fa04ec18e84850c0a074408b80228077053c41788290e861cfc39c807f09da13ec242803b014e03640ae800700e24a6c00281a314ee022405c811106662e8a01dc07f0e721cfc0b48829104606941fa8287007501fe3a1814f00fe047ca1a407f8e721cfc0b488291046050c04a81071c2a37cc03f851501fe29da04ac8291046053c03081071be5021e043862101da03e405b85f31e5d00c607e80950212046c03480e90a2a046401880ed01de02dc61f87a2823b04d40e5411b826a2a2a00fc01f02fd046600f91a68007007c001400d803e003201dc135007502c600f80b0822f04d40dc40f7803e03da02ec01f023900be017805c813b007c04e411182220172061c0c300b9035e09a80d6814f04d40534115803e4a8200dc01b00b904260b7805c813f04d404f4053803e014a06ac13501a9041609a82f2816b02d402e40b981720172080c135121103e607c805c81ff04d42a140f3826a2b72078c1351c0903b6665805c81d7007c25340e9826a4a4a073c01f1fa5039600f8f0881bb007c8e340d9826a5702068c28300b9033e712805c81974cfc02e40c9826a518a060c01f258d02a6054805c815f02bc02e40bf826a184a05ec12900b902de093805c813704b402e4099826a194a019c0450066007c1b8806c808b052402240978ea61e5a03fc18700fe0602047c0230686026405f408dabba48b4033408b81a60042044c419261502161ee818a80b30f2402c40578c96015a01cc5af00710206136811680f7192c0604073820a048a033c4ff0141018609986a480b319a413040578c9a0232025c133016d012609a864b028e05a2020c143041100e60ab81b9032100de00f816b001e04c400980dd0b6e2094a1192631056052404f8007026612c400c83a9008203f424284830046009c02485530eb2311c0368037040201644ac83c90071012600f8023057229dca58820102a64d2a020c01f02d6003c098801301ba16dc412942324c620ac0a481330962027c00c83a909de2d442a7814b0eb2385402092af14ee03242f383c90616) (q (ReplayFast.packedGroup 5 0x5c009800100220034007800b002a075ca808021000e00643a18ba68033053c03f80370049002e2418485029e04cc0c2801b0306540425884ed003a009c28a800a802b004400181512566264445890d300da009416491d5077a2fc2007c003001200140098001001a120c2428011029e04cc00b8019018e05440da84fb02da006c01485b7001e1e74220837b2a620d0c4f580e1056a005402b400f8266000c0da80290b6e036400380c7029e004400d8151174e00fc00781d7002b0f24012400f81b217b495987590f9a06f46bb8027023a1854418825d13b100360018009000a004c0008011029e005c00c8151001e008c03384b1002a003435f802b255e007c2a8402b8006003435f814f00ce12c406381510106007c0c3809d0456023c6e39476803f1d6470a80cf177500360a7806709620044063815102d2007c041802b013e00dc0138515194a060400680248057181408b8216803f053c03384b10022031c0a892af030215443248515289a01ac6bb80272846540400f80810ca9008e0a78743096e04f2007c14f0176451405580fd0e7e05a4007809f0226036c4ca81aa801f20bc0a7813302a206d40ef81a10c0a026428a80b51b82013a000c013036a000400780f702c6145443c8de101aa00e4032400f815a003c0098017018e05440118025980e560c0658be117760ab4a808025000e089c5d3402580da301c5f8958323aa2f844df885306b9008e060802d0f72480c2db818e804306742db93088037006c27f85010e86018a00dc7b900a200d200bc1d302f5005689586170295004600a881d26dd0016004800303a605ec00880030012054407580cb002601b403b8bbb000a26fc09793a70dca2f3c0038075174d0046001800903a605ec001815101d600240da80111c52264405780a903ae19a406581af0d0628445dd8c07082e16ac0b38017137e270486f8b4f11fe06fc43f913721ea2fc428787610f9e042a00bc06d10864e9c0978279179d0046065800302a203ac00488b11172434c4dc90f50f9a01b45dd896b059100260088008802b4dbc0f181a7105620a4029401180de01b2004c003018e004c0368b7b084e10041638905120e434c45990df019643d45e087cd00122f9c02c865f175a04dca808006801322cc4c8850d000b02b40e040038026011401980ad002a002400180fd00ce4aac060855129b6043a001c009001e00040018077015a06cc0a18005003605b401886490b5e12cc41880d708324d32002c0ad000a0e9400d4005821246940024009800602b400b80230022009429b854b090613bc17881b3028600ac00e802f0962027c0e88007004e) (ReplayFast.packedGroup 0 0x12000c0a88c050012000c0638151000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39327 : (runProg 6 (evenMask 217) (s39327,get4 s39327 0) p39327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h12 h24 h56 h62 h64 h67 h76 h80 h88 h103 h108 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3030 124),Z7520,(R u1 Z3 1)⟩,⟨(R u80 (R Z824 u76 76) 80),(R (R Z4068 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1503 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2211,Z6428,Z2211,Z2211⟩⟩,⟨⟨Z180,Z3335,Z7710,Z180⟩,⟨Z1009,Z4318,Z1009,Z1009⟩,⟨Z1749,Z5249,Z1749,Z1749⟩,⟨(R u45 Z2386 45),(R Z6648 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z316,Z3596,Z316,Z316⟩,⟨Z1191,Z4708,Z1191,Z1191⟩,⟨(R Z1866 u108 108),Z5580,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2574,(R (R Z6905 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z506 u76 76),Z3797,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1386,(R (R Z4916 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2039,Z6020,Z2039,Z2039⟩,⟨(R u56 Z2790 56),(R (R Z7176 u24 24) u88 88),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3082 124),Z7585,(R u65 Z30 65)⟩,⟨Z906,(R (R Z4086 u12 12) u76 76),Z906,Z906⟩,⟨(R u29 Z1554 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2253,(R (R Z6474 u24 24) u88 88),Z2253,Z2253⟩⟩,⟨⟨(R u65 Z233 65),Z3395,(R Z7750 u108 108),(R u65 Z233 65)⟩,⟨(R Z1040 u88 88),Z4429,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1771,(R Z5319 u103 103),Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),Z6740,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),Z3644,(R (R Z351 u67 67) u103 103),(R (R Z351 u67 67) u103 103)⟩,⟨(R u93 Z1293 93),Z4753,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1934,Z5675,Z1934,Z1934⟩,⟨(R u113 Z2605 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z557,Z3855,Z557,Z557⟩,⟨Z1409,(R (R Z4938 u12 12) u76 76),Z1409,Z1409⟩,⟨(R Z2078 u103 103),(R (R Z6124 u24 24) u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2839 u103 103),(R (R Z7233 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 (R Z3183 u61 61) 62),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u65 Z62 65)⟩,⟨Z933,(R (R Z4104 u12 12) u76 76),Z933,Z933⟩,⟨(R u93 Z1593 93),Z5083,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2318 109),Z6528,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z271,Z3465,Z271,Z271⟩,⟨Z1102,Z4496,Z1102,Z1102⟩,⟨Z1820,Z5381,Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z386,Z3689,Z386,Z386⟩,⟨Z1342,(R Z4818 u103 103),Z1342,Z1342⟩,⟨Z1963,Z5778,Z1963,Z1963⟩,⟨(R u124 Z2669 124),Z7045,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z695 u16 16),Z3883,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1446 124),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2144,Z6238,Z2144,Z2144⟩,⟨(R u113 Z2927 113),Z7318,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 (R u124 Z3309 124) 128),(R (R (R Z7670 u24 24) u88 88) u108 108),(R u1 Z100 1)⟩,⟨Z980,Z4194,Z980,Z980⟩,⟨Z1659,(R Z5166 u103 103),Z1659,Z1659⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6584,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z292,Z3528,Z292,Z292⟩,⟨(R Z1145 u88 88),Z4596,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1836,(R Z5482 u103 103),Z1836,Z1836⟩,⟨(R u49 Z2527 49),Z6857,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z455,Z3741,Z455,Z455⟩,⟨Z1359,(R Z4860 u103 103),Z1359,Z1359⟩,⟨Z1990,(R (R Z5982 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7115 u24 24) u88 88),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u80 Z756 80),Z4016,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1486 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2184 u108 108),(R (R Z6356 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2987 124),(R (R Z7489 u24 24) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3034 124),(R Z7550 u108 108),(R u1 Z9 1)⟩,⟨(R u80 (R Z828 u76 76) 80),(R (R Z4073 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5006 u12 12) u76 76),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2232,(R (R Z6454 u24 24) u88 88),Z2232,Z2232⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z3351,Z7733,(R (R Z189 u67 67) u76 76)⟩,⟨Z1019,Z4336,Z1019,Z1019⟩,⟨Z1753,Z5262,Z1753,Z1753⟩,⟨(R u45 Z2396 45),Z6668,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z320,Z3616,Z320,Z320⟩,⟨(R Z1196 u88 88),(R (R Z4736 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1870 u108 108),Z5611,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2578 49),Z6918,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z510,Z3826,Z510,Z510⟩,⟨Z1394,(R (R Z4923 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u56 Z2044 56),(R (R Z6054 u24 24) u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2796 56),Z7202,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u124 Z3089 124) 128),(R Z7590 u108 108),Z35⟩,⟨Z921,(R (R (R Z4091 u12 12) u76 76) u103 103),Z921,Z921⟩,⟨(R u29 Z1564 29),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z6482 u24 24) u88 88),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩⟩,⟨⟨Z249,Z3417,Z7772,Z249⟩,⟨(R u29 Z1056 29),(R Z4440 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1786,(R Z5332 u103 103),Z1786,Z1786⟩,⟨(R u80 Z2470 80),(R Z6757 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z357,Z3651,Z357,Z357⟩,⟨Z1309,Z4771,Z1309,Z1309⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,⟨(R u113 Z2615 113),Z6993,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z3866,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨Z1413,(R (R Z4942 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R u56 Z2852 56),Z7246,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3234 u61 61) u64 64),(R (R Z7654 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z942,(R (R Z4120 u12 12) u76 76),Z942,Z942⟩,⟨(R (R Z1627 u16 16) u24 24),Z5110,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2322 109),Z6540,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z277,Z3493,Z277,Z277⟩,⟨(R Z1117 u24 24),Z4532,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1824,Z5398,Z1824,Z1824⟩,⟨(R u113 Z2513 113),Z6830,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3710,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1347,Z4827,Z1347,Z1347⟩,⟨Z1968,(R Z5818 u103 103),Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z7082,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z710 80),(R Z3942 u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u124 Z1454 124),(R (R Z4965 u12 12) u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2152,Z6250,Z2152,Z2152⟩,⟨(R u113 Z2939 113),(R (R Z7334 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3319,(R (R Z7675 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z986 u67 67),Z4216,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5186,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6602 u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z296,Z3542,Z296,Z296⟩,⟨Z1160,(R Z4624 u103 103),Z1160,Z1160⟩,⟨Z1844,Z5502,Z1844,Z1844⟩,⟨(R u49 Z2531 49),Z6861,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z476,Z3761,Z476,Z476⟩,⟨Z1368,(R (R Z4904 u12 12) u76 76),Z1368,Z1368⟩,⟨Z1999,Z5992,Z1999,Z1999⟩,⟨(R u62 Z2751 62),(R Z7130 u108 108),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z767,(R (R Z4050 u12 12) u76 76),Z767,Z767⟩,⟨(R u93 Z1490 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2188 u108 108),Z6368,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2999,Z7498,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3041,(R (R Z7570 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4077 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2237 u108 108),(R (R Z6460 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3357,Z7737,(R u1 Z195 1)⟩,⟨Z1029,Z4348,Z1029,Z1029⟩,⟨Z1757,Z5284,Z1757,Z1757⟩,⟨(R u109 Z2411 109),Z6720,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z325,Z3620,Z325,Z325⟩,⟨Z1200,(R (R Z4740 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u45 Z1886 45),Z5633,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2588 49),Z6949,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z530,Z3831,Z530,Z530⟩,⟨Z1401,(R (R Z4927 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2048,(R Z6076 u108 108),Z2048,Z2048⟩,⟨Z2807,(R (R Z7215 u24 24) u88 88),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 (R Z3102 u108 108) 124),(R (R (R Z7636 u24 24) u88 88) u108 108),(R u1 Z39 1)⟩,⟨Z925,(R (R Z4095 u12 12) u76 76),Z925,Z925⟩,⟨(R u29 Z1568 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2303 45),Z6496,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z259,Z3451,(R Z7798 u108 108),Z259⟩,⟨(R u93 Z1076 93),Z4450,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z5341,Z1799,Z1799⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z6806 u24 24) u88 88),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z375 u16 16),Z3670,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1321,Z4784,Z1321,Z1321⟩,⟨Z1951,(R Z5727 u103 103),Z1951,Z1951⟩,⟨Z2628,(R Z7009 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3875,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1424,(R (R Z4947 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u109 Z2115 109),Z6190,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7269,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3243 128),(R (R Z7661 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z955,Z4148,Z955,Z955⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5128,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2326 109),Z6556,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z284,Z3500,Z284,Z284⟩,⟨Z1127,(R Z4558 u103 103),Z1127,Z1127⟩,⟨Z1828,Z5433,Z1828,Z1828⟩,⟨(R u113 Z2517 113),(R Z6841 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3726,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1351,(R Z4841 u103 103),Z1351,Z1351⟩,⟨Z1973,(R Z5831 u103 103),Z1973,Z1973⟩,⟨(R u113 Z2714 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z722,(R (R Z3974 u12 12) u76 76),Z722,Z722⟩,⟨(R u29 Z1470 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2170,(R Z6268 u108 108),Z2170,Z2170⟩,⟨(R u62 Z2953 62),(R (R Z7338 u24 24) u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨Z160,Z3324,(R (R Z7682 u24 24) u88 88),Z160⟩,⟨Z992,Z4252,Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5203,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2360 109),Z6614,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z300,Z3575,Z300,Z300⟩,⟨(R Z1169 u24 24),(R Z4632 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1850,Z5537,Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z6866 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z484,Z3765,Z484,Z484⟩,⟨Z1375,(R (R Z4908 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2030,Z6000,Z2030,Z2030⟩,⟨(R (R Z2781 u120 120) u126 126),Z7148,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4055 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1494 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2196,Z6392,Z2196,Z2196⟩,⟨(R Z3020 u60 60),(R (R Z7503 u24 24) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3045,(R (R Z7574 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4082 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2241,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2241,Z2241⟩⟩,⟨⟨(R u65 Z221 65),Z3382,Z7742,(R u65 Z221 65)⟩,⟨(R Z1036 u88 88),(R Z4392 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1762,Z5293,Z1762,Z1762⟩,⟨(R u109 Z2424 109),Z6729,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z340,Z3637,Z340,Z340⟩,⟨(R u93 Z1281 93),(R (R Z4744 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z1917 109),(R Z5664 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2600,(R (R Z6974 u24 24) u88 88),Z2600,Z2600⟩⟩,⟨⟨(R Z536 u12 12),Z3848,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1405,(R (R Z4931 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2067,Z6108,Z2067,Z2067⟩,⟨(R Z2835 u120 120),Z7225,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7640 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z929,(R (R Z4100 u12 12) u76 76),Z929,Z929⟩,⟨(R u93 Z1582 93),Z5068,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2314 109),Z6516,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z264,Z3458,Z7805,Z264⟩,⟨(R u93 Z1088 93),Z4474,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1815 u67 67),Z5366,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u49 Z2505 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z380,Z3680,Z380,Z380⟩,⟨Z1329,Z4792,Z1329,Z1329⟩,⟨Z1957,(R Z5763 u103 103),Z1957,Z1957⟩,⟨(R u124 Z2662 124),Z7014,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3879,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,(R (R Z4954 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2128 109),(R Z6208 u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2901 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3263,(R (R Z7665 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z962,Z4164,Z962,Z962⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5158,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2331 45),Z6572,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z288,Z3512,Z288,Z288⟩,⟨Z1140,Z4570,Z1140,Z1140⟩,⟨Z1832,(R Z5456 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2523 49),Z6850,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3733,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R Z4851 u103 103),Z1355,Z1355⟩,⟨Z1983,Z5964,Z1983,Z1983⟩,⟨Z2734,(R (R Z7110 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z747 u16 16),Z3986,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2180,Z6350,Z2180,Z2180⟩,⟨(R u124 Z2975 124),(R Z7355 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3328,Z7706,(R Z165 u12 12)⟩,⟨Z999,Z4276,Z999,Z999⟩,⟨Z1734,Z5241,Z1734,Z1734⟩,⟨Z2382,(R Z6632 u108 108),Z2382,Z2382⟩⟩,⟨⟨Z309,Z3587,Z309,Z309⟩,⟨(R Z1173 u24 24),Z4672,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1857,Z5554,Z1857,Z1857⟩,⟨(R u113 Z2555 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z502,Z3774,Z502,Z502⟩,⟨Z1382,(R (R Z4912 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2035,Z6006,Z2035,Z2035⟩,⟨(R Z2785 u126 126),(R Z7153 u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4064 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1498 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2204,Z6406,Z2204,Z2204⟩,⟨(R Z3024 u60 60),(R (R Z7507 u24 24) u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3031 124),Z7522,(R u1 Z4 1)⟩,⟨(R u80 (R Z825 u76 76) 80),(R (R Z4069 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5003 u12 12) u76 76),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2229,Z6444,Z2229,Z2229⟩⟩,⟨⟨Z183,Z3337,Z7718,Z183⟩,⟨(R Z1014 u24 24),Z4322,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1750,Z5253,Z1750,Z1750⟩,⟨(R u45 Z2393 45),Z6656,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z317,Z3613,Z317,Z317⟩,⟨Z1192,(R (R Z4733 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1867,Z5588,Z1867,Z1867⟩,⟨Z2575,Z6907,Z2575,Z2575⟩⟩,⟨⟨(R Z507 u76 76),Z3799,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1388,(R (R Z4920 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u56 Z2040 56),Z6024,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u56 Z2793 56),Z7177,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R u124 Z3083 124) 128),Z7586,(R u65 Z31 65)⟩,⟨Z907,(R (R Z4087 u12 12) u76 76),Z907,Z907⟩,⟨(R u29 Z1555 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2263 u60 60),(R (R Z6476 u24 24) u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3397,(R Z7752 u108 108),(R u65 Z239 65)⟩,⟨(R Z1041 u88 88),Z4434,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1782,Z5322,Z1782,Z1782⟩,⟨(R (R Z2460 u16 16) u64 64),Z6746,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z3645,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u93 Z1299 93),Z4758,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1936,(R Z5682 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2612 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z3856,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨Z1410,(R (R Z4939 u12 12) u76 76),Z1410,Z1410⟩,⟨(R (R Z2080 u103 103) u120 120),Z6170,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2841 56),(R (R Z7235 u24 24) u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3211,(R (R Z7646 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z934,(R (R Z4117 u12 12) u76 76),Z934,Z934⟩,⟨(R u93 Z1594 93),Z5096,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2319 109),Z6534,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z273,Z3467,Z273,Z273⟩,⟨Z1105,(R Z4524 u103 103),Z1105,Z1105⟩,⟨Z1821,Z5383,Z1821,Z1821⟩,⟨(R u113 Z2510 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3691,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1343,Z4819,Z1343,Z1343⟩,⟨Z1964,Z5782,Z1964,Z1964⟩,⟨(R u124 Z2674 124),Z7047,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z696,Z3884,Z696,Z696⟩,⟨(R u124 Z1448 124),(R (R Z4959 u12 12) u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2146,Z6240,Z2146,Z2146⟩,⟨(R u113 Z2928 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u1 Z101 1)⟩,⟨(R Z983 u67 67),Z4200,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5167 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2336 45),Z6586,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z293,Z3531,Z293,Z293⟩,⟨Z1146,Z4600,Z1146,Z1146⟩,⟨Z1837,(R Z5483 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6858,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1360,Z4863,Z1360,Z1360⟩,⟨Z1993,(R (R Z5984 u24 24) u88 88),Z1993,Z1993⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7116 u24 24) u88 88),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4020 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1487 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2185 u108 108),Z6358,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2988 124),Z7490,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3035 124),(R (R Z7567 u24 24) u88 88),(R u1 Z10 1)⟩,⟨(R u80 (R Z829 u76 76) 80),(R (R Z4074 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2233,(R (R Z6456 u24 24) u88 88),Z2233,Z2233⟩⟩,⟨⟨(R Z190 u67 67),Z3352,(R Z7734 u108 108),(R Z190 u67 67)⟩,⟨Z1023,(R Z4338 u103 103),Z1023,Z1023⟩,⟨Z1754,Z5263,Z1754,Z1754⟩,⟨(R u45 Z2397 45),Z6676,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z322,Z3617,Z322,Z322⟩,⟨(R Z1197 u88 88),(R (R Z4737 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1871,Z5612,Z1871,Z1871⟩,⟨(R u49 Z2579 49),(R (R Z6920 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3827,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1395,(R (R Z4924 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2045,(R (R Z6056 u24 24) u88 88),Z2045,Z2045⟩,⟨(R u56 Z2797 56),(R (R Z7203 u24 24) u88 88),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R u124 Z3091 124) 128),(R (R Z7633 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z922,(R (R (R Z4092 u12 12) u76 76) u103 103),Z922,Z922⟩,⟨(R u29 Z1565 29),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2297 45),(R (R Z6484 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z251,Z3422,Z7774,Z251⟩,⟨(R u29 Z1057 29),Z4444,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1787,Z5333,Z1787,Z1787⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6760,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z360,Z3656,Z360,Z360⟩,⟨Z1311,(R Z4776 u103 103),Z1311,Z1311⟩,⟨Z1945,Z5720,Z1945,Z1945⟩,⟨(R u113 Z2616 113),(R Z6994 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z564 u67 67),Z3868,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1414,(R (R Z4943 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2084 45),Z6184,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7265 u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3235 u61 61) u64 64),(R (R Z7655 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z943,Z4126,Z943,Z943⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5119 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2323 109),(R Z6542 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z281,Z3495,Z281,Z281⟩,⟨(R Z1118 u24 24),Z4533,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1825,Z5411,Z1825,Z1825⟩,⟨(R u113 Z2514 113),Z6831,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3716,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1348,Z4829,Z1348,Z1348⟩,⟨Z1969,(R Z5822 u103 103),Z1969,Z1969⟩,⟨(R u49 Z2687 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u80 Z711 80),Z3946,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u124 Z1457 124),(R (R Z4966 u12 12) u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2153,Z6252,Z2153,Z2153⟩,⟨Z2942,(R (R Z7335 u24 24) u88 88),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z141,Z3320,(R (R Z7678 u24 24) u88 88),Z141⟩,⟨(R Z988 u67 67),(R Z4224 u103 103),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5193,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2356 109),(R Z6604 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z297,Z3543,Z297,Z297⟩,⟨Z1161,(R Z4627 u103 103),Z1161,Z1161⟩,⟨Z1845,Z5516,Z1845,Z1845⟩,⟨(R u49 Z2532 49),(R Z6863 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z478,Z3762,Z478,Z478⟩,⟨Z1369,(R (R Z4905 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2000,Z5994,Z2000,Z2000⟩,⟨(R u62 Z2754 62),Z7137,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z776,(R (R Z4051 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1491 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2189,(R Z6376 u108 108),Z2189,Z2189⟩,⟨Z3015,Z7499,Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3042,(R (R (R Z7571 u24 24) u88 88) u108 108),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4078 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2238 u108 108),(R (R Z6462 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u1 Z200 1),Z3359,Z7738,(R u1 Z200 1)⟩,⟨Z1030,Z4350,Z1030,Z1030⟩,⟨Z1759,(R Z5286 u103 103),Z1759,Z1759⟩,⟨(R u109 Z2412 109),Z6723,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z328,Z3632,Z328,Z328⟩,⟨Z1254,(R (R Z4741 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1894,Z5646,Z1894,Z1894⟩,⟨(R u49 Z2589 49),(R Z6952 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z531,Z3832,Z531,Z531⟩,⟨Z1402,(R (R Z4928 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u56 Z2049 56),Z6080,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2828,Z7216,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 (R u93 Z3147 93) 109),(R (R Z7637 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z926,(R (R Z4096 u12 12) u76 76),Z926,Z926⟩,⟨(R u29 Z1569 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2305 45),Z6500,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z261,Z3452,(R Z7799 u108 108),Z261⟩,⟨(R u93 Z1077 93),Z4452,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),Z5342,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2490 49),Z6810,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3672,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1322,Z4785,Z1322,Z1322⟩,⟨Z1953,(R Z5731 u103 103),Z1953,Z1953⟩,⟨(R u56 Z2635 56),Z7010,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3876,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1435 u60 60),(R (R Z4951 u12 12) u76 76),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2116 109),Z6192,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7279,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3244 128),(R (R Z7662 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z958,Z4152,Z958,Z958⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5133,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2328 109),Z6560,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z285,Z3501,Z285,Z285⟩,⟨Z1128,(R Z4560 u103 103),Z1128,Z1128⟩,⟨Z1829,Z5438,Z1829,Z1829⟩,⟨(R u113 Z2519 113),Z6842,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3729,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1352,Z4842,Z1352,Z1352⟩,⟨Z1974,Z5846,Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z724,(R (R Z3975 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1473 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2171,Z6272,Z2171,Z2171⟩,⟨(R u62 Z2964 62),(R (R Z7339 u24 24) u88 88),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3325,Z7688,(R Z162 u12 12)⟩,⟨Z993,Z4254,Z993,Z993⟩,⟨Z1712,Z5217,Z1712,Z1712⟩,⟨(R u109 Z2362 109),Z6616,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z303,Z3578,Z303,Z303⟩,⟨(R Z1170 u24 24),(R Z4648 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1851,(R Z5543 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2552 113),(R Z6867 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z491,Z3767,Z491,Z491⟩,⟨Z1376,(R (R Z4909 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2032,(R Z6001 u108 108),Z2032,Z2032⟩,⟨(R (R Z2782 u120 120) u126 126),Z7149,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4056 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1495 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2197,Z6396,Z2197,Z2197⟩,⟨(R Z3021 u60 60),(R (R Z7504 u24 24) u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3051,(R (R Z7575 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4083 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2243,(R (R Z6470 u24 24) u88 88),Z2243,Z2243⟩⟩,⟨⟨(R u65 Z226 65),Z3384,Z7744,(R u65 Z226 65)⟩,⟨(R Z1037 u88 88),Z4396,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1763,Z5298,Z1763,Z1763⟩,⟨Z2435,Z6731,Z2435,Z2435⟩⟩,⟨⟨(R Z347 u67 67),Z3639,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u93 Z1286 93),(R (R Z4745 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1920 u103 103),Z5665,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2602 113),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z550,Z3850,Z550,Z550⟩,⟨Z1406,(R (R Z4932 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2069,Z6116,Z2069,Z2069⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7227 u24 24) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7641 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z930,(R (R Z4101 u12 12) u76 76),Z930,Z930⟩,⟨(R u93 Z1590 93),Z5073,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2315 109),Z6522,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z265,Z3460,Z265,Z265⟩,⟨Z1091,Z4476,Z1091,Z1091⟩,⟨(R (R Z1817 u67 67) u103 103),Z5368,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u113 Z2506 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3682,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1335,Z4798,Z1335,Z1335⟩,⟨Z1960,(R Z5767 u103 103),Z1960,Z1960⟩,⟨(R u124 Z2663 124),(R Z7016 u108 108),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z671,Z3880,Z671,Z671⟩,⟨Z1441,(R (R Z4955 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2133,Z6212,Z2133,Z2133⟩,⟨(R u49 Z2902 49),Z7310,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 (R u124 Z3296 124) 128),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u1 Z91 1)⟩,⟨Z967,Z4170,Z967,Z967⟩,⟨(R u80 Z1644 80),Z5160,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6574 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z289,Z3517,Z289,Z289⟩,⟨(R Z1142 u88 88),Z4588,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1833,Z5457,Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z6851,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3735,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z4852,Z1356,Z1356⟩,⟨Z1984,Z5968,Z1984,Z1984⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z748 u16 16),Z3996,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z4974 u12 12) u76 76),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2181,Z6352,Z2181,Z2181⟩,⟨(R u124 Z2976 124),Z7362,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3329,Z7707,(R Z166 u12 12)⟩,⟨Z1003,Z4288,Z1003,Z1003⟩,⟨Z1735,Z5242,Z1735,Z1735⟩,⟨(R u45 Z2383 45),(R Z6636 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z310,Z3589,Z310,Z310⟩,⟨Z1186,Z4676,Z1186,Z1186⟩,⟨Z1860,(R Z5560 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2556 113),Z6890,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z503,Z3787,Z503,Z503⟩,⟨Z1383,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1383,Z1383⟩,⟨(R u56 Z2036 56),Z6008,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7155 u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u80 Z818 80),(R (R Z4065 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1499 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2205,Z6408,Z2205,Z2205⟩,⟨(R u124 Z3026 124),(R (R Z7508 u24 24) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3032 124),(R Z7524 u108 108),(R u1 Z5 1)⟩,⟨(R u80 (R Z826 u76 76) 80),(R (R Z4070 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2230,(R (R Z6450 u24 24) u88 88),Z2230,Z2230⟩⟩,⟨⟨Z186,Z3339,Z7719,Z186⟩,⟨Z1017,Z4332,Z1017,Z1017⟩,⟨Z1751,Z5257,Z1751,Z1751⟩,⟨(R u45 Z2394 45),Z6660,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z318,Z3614,Z318,Z318⟩,⟨Z1193,(R (R Z4734 u12 12) u76 76),Z1193,Z1193⟩,⟨(R Z1868 u108 108),Z5603,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2576 49),Z6909,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3800,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1391,(R (R Z4921 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2041,Z6036,Z2041,Z2041⟩,⟨(R u56 Z2794 56),Z7185,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u124 Z3085 124) 128),Z7588,(R u65 Z32 65)⟩,⟨Z908,(R (R Z4088 u12 12) u76 76),Z908,Z908⟩,⟨(R u29 Z1556 29),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6478 u24 24) u88 88),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩⟩,⟨⟨Z244,Z3399,(R Z7769 u108 108),Z244⟩,⟨Z1042,Z4436,Z1042,Z1042⟩,⟨Z1783,Z5326,Z1783,Z1783⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6752 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z353,Z3647,Z353,Z353⟩,⟨Z1304,(R Z4760 u103 103),Z1304,Z1304⟩,⟨Z1937,Z5688,Z1937,Z1937⟩,⟨(R u113 Z2613 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z3857,(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨Z1411,(R (R Z4940 u12 12) u76 76),Z1411,Z1411⟩,⟨(R (R Z2081 u103 103) u120 120),Z6172,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 Z2843 56),Z7240,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3232 u61 61) u64 64),(R (R Z7652 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z936,(R (R Z4118 u12 12) u76 76),Z936,Z936⟩,⟨(R u93 Z1595 93),Z5097,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2320 109),Z6536,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z275,Z3488,Z275,Z275⟩,⟨Z1114,Z4527,Z1114,Z1114⟩,⟨Z1822,Z5385,Z1822,Z1822⟩,⟨(R u113 Z2511 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3704,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1344,Z4825,Z1344,Z1344⟩,⟨Z1966,(R Z5791 u103 103),Z1966,Z1966⟩,⟨(R Z2677 u120 120),Z7054,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u80 Z708 80),Z3885,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1450,(R (R Z4960 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2150,(R (R Z6246 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u113 Z2933 113),(R (R Z7332 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3317,(R (R Z7673 u24 24) u88 88),(R u1 Z102 1)⟩,⟨Z984,Z4206,Z984,Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5173,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6592,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z294,Z3536,Z294,Z294⟩,⟨(R Z1147 u88 88),Z4602,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1838,Z5489,Z1838,Z1838⟩,⟨(R u49 Z2529 49),Z6859,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z465,Z3758,Z465,Z465⟩,⟨Z1364,Z4869,Z1364,Z1364⟩,⟨Z1996,Z5988,Z1996,Z1996⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7120,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u80 Z758 80),Z4024,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1488 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2186 u108 108),Z6360,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2992,Z7491,Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3037,(R (R Z7568 u24 24) u88 88),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4075 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5011 u12 12) u76 76),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2235,(R (R Z6457 u24 24) u88 88),Z2235,Z2235⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z3353,Z7735,(R (R Z191 u67 67) u76 76)⟩,⟨Z1024,(R Z4340 u103 103),Z1024,Z1024⟩,⟨Z1755,Z5279,Z1755,Z1755⟩,⟨(R u45 Z2398 45),Z6680,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z323,Z3618,Z323,Z323⟩,⟨(R Z1198 u88 88),(R (R Z4738 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z1873 45),Z5616,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2586 49),Z6946,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,⟨Z1396,(R (R Z4925 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u56 Z2046 56),Z6060,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2801,Z7210,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3093 124),(R (R Z7634 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z923,(R (R Z4093 u12 12) u76 76),Z923,Z923⟩,⟨(R u29 Z1566 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2299 45),(R (R Z6486 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z256,Z3427,(R Z7776 u108 108),Z256⟩,⟨Z1065,Z4448,Z1065,Z1065⟩,⟨Z1788,Z5335,Z1788,Z1788⟩,⟨(R u80 Z2476 80),(R (R Z6767 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z366,Z3665,Z366,Z366⟩,⟨Z1316,Z4777,Z1316,Z1316⟩,⟨Z1946,(R Z5725 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2617 113),Z6995,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨Z1415,(R (R (R Z4944 u12 12) u76 76) u103 103),Z1415,Z1415⟩,⟨Z2107,(R (R Z6186 u24 24) u88 88),Z2107,Z2107⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7266,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3237 u61 61),(R (R Z7658 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z953,Z4140,Z953,Z953⟩,⟨(R (R Z1629 u16 16) u64 64),Z5122,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),(R Z6544 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z282,Z3496,Z282,Z282⟩,⟨(R Z1119 u24 24),Z4552,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1826,Z5424,Z1826,Z1826⟩,⟨(R u113 Z2515 113),Z6839,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z406,Z3719,Z406,Z406⟩,⟨Z1349,Z4833,Z1349,Z1349⟩,⟨Z1971,(R Z5823 u103 103),Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z7085,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z712 80),Z3950,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1460 u76 76),(R (R Z4967 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2156,Z6256,Z2156,Z2156⟩,⟨Z2946,(R (R (R Z7336 u24 24) u88 88) u108 108),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z147,Z3321,(R (R Z7679 u24 24) u88 88),Z147⟩,⟨Z989,Z4228,Z989,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5194,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2357 109),Z6606,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z298,Z3564,Z298,Z298⟩,⟨Z1164,(R Z4628 u103 103),Z1164,Z1164⟩,⟨Z1847,Z5527,Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R Z6864 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3763,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1370,(R (R Z4906 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2001,Z5996,Z2001,Z2001⟩,⟨Z2770,(R Z7145 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4052 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1492 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2191,Z6384,Z2191,Z2191⟩,⟨Z3018,(R (R Z7501 u24 24) u88 88),Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3043,(R (R Z7572 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4079 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2239 u108 108),(R (R Z6464 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3372,Z7739,(R u1 Z206 1)⟩,⟨Z1031,Z4352,Z1031,Z1031⟩,⟨Z1760,(R Z5287 u103 103),Z1760,Z1760⟩,⟨(R u109 Z2420 109),(R Z6724 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z329,Z3633,Z329,Z329⟩,⟨(R u29 Z1255 29),(R (R Z4742 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z6957,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z532,Z3843,Z532,Z532⟩,⟨Z1403,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1403,Z1403⟩,⟨(R u56 Z2050 56),Z6092,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2831,Z7221,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 (R u93 Z3150 93) 109),(R (R Z7638 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z927,(R (R Z4098 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1580 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6508 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z262,Z3455,(R Z7800 u108 108),Z262⟩,⟨(R u93 Z1082 93),Z4466,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5346,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u49 Z2492 49),(R (R Z6818 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3675,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1323,Z4789,Z1323,Z1323⟩,⟨Z1954,Z5733,Z1954,Z1954⟩,⟨(R u56 Z2647 56),Z7011,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3877,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4952 u12 12) u76 76),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2121 109),Z6196,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z7284,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3245 128),(R (R Z7663 u24 24) u88 88),Z87⟩,⟨Z959,Z4156,Z959,Z959⟩,⟨(R u80 Z1638 80),Z5143,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2329,Z6564,Z2329,Z2329⟩⟩,⟨⟨Z286,Z3505,Z286,Z286⟩,⟨Z1138,Z4561,Z1138,Z1138⟩,⟨Z1830,Z5444,Z1830,Z1830⟩,⟨(R u113 Z2521 113),Z6848,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3730,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z4844,Z1353,Z1353⟩,⟨Z1975,(R (R Z5906 u24 24) u88 88),Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z745 u16 16),Z3980,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2172,Z6276,Z2172,Z2172⟩,⟨(R u62 Z2965 62),(R (R Z7340 u24 24) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3326,Z7689,(R Z163 u12 12)⟩,⟨Z997,Z4268,Z997,Z997⟩,⟨Z1723,Z5229,Z1723,Z1723⟩,⟨(R u109 Z2364 109),Z6620,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z307,Z3585,Z307,Z307⟩,⟨(R Z1171 u24 24),Z4652,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1854,Z5545,Z1854,Z1854⟩,⟨(R u113 Z2553 113),Z6871,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z492,Z3769,Z492,Z492⟩,⟨Z1380,(R (R Z4910 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u56 Z2033 56),(R Z6002 u108 108),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z2783 u120 120),Z7150,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4058 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1496 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2198,(R (R Z6402 u24 24) u88 88),Z2198,Z2198⟩,⟨(R Z3022 u60 60),(R (R (R Z7505 u24 24) u88 88) u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 (R u124 Z3079 124) 128),(R (R Z7576 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z883,(R (R Z4084 u12 12) u76 76),Z883,Z883⟩,⟨(R Z1552 u126 126),(R (R Z5022 u12 12) u76 76),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2244,(R (R Z6472 u24 24) u88 88),Z2244,Z2244⟩⟩,⟨⟨(R u65 Z227 65),Z3385,Z7746,(R u65 Z227 65)⟩,⟨(R Z1038 u88 88),Z4404,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R Z2456 u64 64),(R (R Z6736 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z3641,(R (R Z348 u67 67) u103 103),(R (R Z348 u67 67) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z4746 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨(R u113 Z2603 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z551,Z3852,Z551,Z551⟩,⟨Z1407,(R (R Z4936 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2071,Z6118,Z2071,Z2071⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7230 u24 24) u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7643 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z931,(R (R Z4102 u12 12) u76 76),Z931,Z931⟩,⟨(R u93 Z1591 93),Z5077,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2316 109),Z6524,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z267,Z3462,Z267,Z267⟩,⟨Z1095,Z4488,Z1095,Z1095⟩,⟨Z1818,Z5375,Z1818,Z1818⟩,⟨(R u113 Z2507 113),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z383,Z3684,Z383,Z383⟩,⟨Z1336,Z4802,Z1336,Z1336⟩,⟨Z1961,Z5768,Z1961,Z1961⟩,⟨Z2664,Z7039,Z2664,Z2664⟩⟩,⟨⟨(R Z693 u16 16),Z3881,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u124 Z1443 124),(R (R Z4956 u12 12) u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2136,Z6224,Z2136,Z2136⟩,⟨(R u49 Z2907 49),Z7311,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 (R u124 Z3297 124) 128),(R (R (R Z7668 u24 24) u88 88) u108 108),(R u1 Z92 1)⟩,⟨Z969,Z4172,Z969,Z969⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5164,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2333 45),(R Z6576 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z290,Z3521,Z290,Z290⟩,⟨(R Z1143 u88 88),(R Z4592 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨(R u49 Z2525 49),Z6853,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3738,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z4854,Z1357,Z1357⟩,⟨Z1987,Z5976,Z1987,Z1987⟩,⟨(R u62 Z2742 62),(R (R Z7112 u24 24) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z750,Z4010,Z750,Z750⟩,⟨(R u93 Z1484 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2182,(R (R Z6353 u24 24) u88 88),Z2182,Z2182⟩,⟨Z2982,(R Z7370 u108 108),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3331,Z7708,(R Z167 u12 12)⟩,⟨Z1004,Z4292,Z1004,Z1004⟩,⟨Z1736,Z5246,Z1736,Z1736⟩,⟨(R u45 Z2384 45),(R Z6640 u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z314,Z3591,Z314,Z314⟩,⟨Z1187,Z4692,Z1187,Z1187⟩,⟨Z1863,(R Z5561 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6899,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z504,Z3793,Z504,Z504⟩,⟨Z1384,(R (R Z4914 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2037,Z6012,Z2037,Z2037⟩,⟨Z2787,Z7174,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4066 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1501 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨(R u124 Z3028 124),(R (R Z7509 u24 24) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3033 124),Z7529,(R u1 Z8 1)⟩,⟨(R u80 Z827 80),(R (R Z4071 u12 12) u76 76),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1506 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2231,(R (R Z6452 u24 24) u88 88),Z2231,Z2231⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z3341,Z7723,(R (R Z188 u67 67) u76 76)⟩,⟨Z1018,Z4334,Z1018,Z1018⟩,⟨Z1752,(R Z5260 u103 103),Z1752,Z1752⟩,⟨(R u45 Z2395 45),Z6664,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z319,Z3615,Z319,Z319⟩,⟨(R Z1195 u88 88),(R (R Z4735 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1869 u108 108),Z5610,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2577 49),Z6911,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3823,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1392,(R (R Z4922 u12 12) u76 76),Z1392,Z1392⟩,⟨(R u56 Z2042 56),Z6040,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2795 56),Z7186,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R u124 Z3087 124),Z7589,(R (R u65 Z34 65) u67 67)⟩,⟨Z920,(R (R (R Z4090 u12 12) u76 76) u103 103),Z920,Z920⟩,⟨(R u29 Z1557 29),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z6480 u24 24) u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩⟩,⟨⟨Z247,Z3413,Z7770,Z247⟩,⟨(R u29 Z1044 29),(R Z4438 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1784,Z5330,Z1784,Z1784⟩,⟨(R u128 Z2469 128),Z6756,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z354,Z3649,Z354,Z354⟩,⟨Z1307,Z4770,Z1307,Z1307⟩,⟨Z1940,Z5701,Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z6984,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z3861,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨Z1412,(R (R Z4941 u12 12) u76 76),Z1412,Z1412⟩,⟨(R Z2082 u120 120),Z6180,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 Z2846 56),Z7243,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3233 u61 61) u64 64),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u65 Z65 65)⟩,⟨Z941,(R (R Z4119 u12 12) u76 76),Z941,Z941⟩,⟨Z1606,Z5108,Z1606,Z1606⟩,⟨(R u109 Z2321 109),Z6538,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z276,Z3489,Z276,Z276⟩,⟨(R Z1116 u24 24),Z4528,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1823,(R Z5392 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2512 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z392,Z3706,Z392,Z392⟩,⟨Z1345,Z4826,Z1345,Z1345⟩,⟨Z1967,Z5797,Z1967,Z1967⟩,⟨Z2681,(R (R Z7056 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u80 Z709 80),Z3886,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u124 Z1452 124),(R (R Z4961 u12 12) u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2151,(R (R Z6248 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u113 Z2934 113),(R (R Z7333 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3318,(R (R Z7674 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R Z985 u67 67),Z4212,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5177,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2338 45),Z6596,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z295,Z3540,Z295,Z295⟩,⟨Z1148,Z4604,Z1148,Z1148⟩,⟨Z1840,Z5493,Z1840,Z1840⟩,⟨(R u49 Z2530 49),Z6860,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z466,Z3759,Z466,Z466⟩,⟨Z1367,(R Z4882 u103 103),Z1367,Z1367⟩,⟨Z1998,Z5990,Z1998,Z1998⟩,⟨(R u56 Z2750 56),Z7129,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u80 Z759 80),Z4032,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2187,Z6366,Z2187,Z2187⟩,⟨(R Z2997 u126 126),(R Z7494 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3038,(R (R Z7569 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4076 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5012 u12 12) u76 76),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2236 u108 108),(R (R Z6458 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),Z3355,Z7736,(R (R Z192 u67 67) u76 76)⟩,⟨Z1025,Z4344,Z1025,Z1025⟩,⟨Z1756,Z5280,Z1756,Z1756⟩,⟨(R u109 Z2409 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z324,Z3619,Z324,Z324⟩,⟨(R Z1199 u88 88),(R (R Z4739 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z1885 45),(R Z5627 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2587 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z525,Z3830,Z525,Z525⟩,⟨Z1400,(R (R Z4926 u12 12) u76 76),Z1400,Z1400⟩,⟨(R u56 Z2047 56),(R Z6074 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2804,Z7213,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R u124 Z3096 124) 128),(R (R Z7635 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z924,(R (R Z4094 u12 12) u76 76),Z924,Z924⟩,⟨(R u29 Z1567 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2301 45),(R (R Z6488 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z258,Z3430,(R Z7797 u108 108),Z258⟩,⟨(R u93 Z1070 93),Z4449,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z5340,Z1789,Z1789⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6794 u24 24) u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3668,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1317,Z4783,Z1317,Z1317⟩,⟨Z1948,(R Z5726 u103 103),Z1948,Z1948⟩,⟨Z2626,Z7001,Z2626,Z2626⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3874,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1418,(R (R Z4945 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u109 Z2110 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7268,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3242 128),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u65 Z69 65)⟩,⟨Z954,Z4142,Z954,Z954⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5127,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2325 109),Z6548,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z283,Z3498,Z283,Z283⟩,⟨(R Z1121 u24 24),Z4556,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1827,Z5426,Z1827,Z1827⟩,⟨(R u113 Z2516 113),Z6840,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3725,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,Z4840,Z1350,Z1350⟩,⟨Z1972,(R Z5827 u103 103),Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R Z7088 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z713 80),Z3970,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1468 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2159,Z6264,Z2159,Z2159⟩,⟨(R u62 Z2952 62),(R (R Z7337 u24 24) u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨Z148,Z3323,(R (R Z7680 u24 24) u88 88),Z148⟩,⟨Z991,Z4236,Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5200 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2359 109),Z6612,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z299,Z3572,Z299,Z299⟩,⟨Z1167,(R Z4630 u103 103),Z1167,Z1167⟩,⟨Z1848,Z5535,Z1848,Z1848⟩,⟨(R u113 Z2550 113),(R Z6865 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3764,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1374,(R (R Z4907 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2002,Z5998,Z2002,Z2002⟩,⟨Z2779,Z7146,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4054 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1493 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2193,Z6388,Z2193,Z2193⟩,⟨Z3019,(R (R Z7502 u24 24) u88 88),Z3019,Z3019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3044,(R (R Z7573 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4080 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2240 u108 108),(R (R (R Z6466 u24 24) u88 88) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3380,(R Z7741 u108 108),(R u1 Z207 1)⟩,⟨Z1035,Z4374,Z1035,Z1035⟩,⟨Z1761,(R Z5291 u103 103),Z1761,Z1761⟩,⟨(R u109 Z2421 109),Z6725,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z334,Z3635,Z334,Z334⟩,⟨(R u29 Z1267 29),(R (R (R Z4743 u12 12) u76 76) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z1906 109),Z5663,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z533 u12 12),Z3847,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1404,(R (R Z4930 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2052,Z6104,Z2052,Z2052⟩,⟨(R (R Z2834 u103 103) u120 120),Z7224,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 (R u93 Z3151 93) 109),(R (R Z7639 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z928,(R (R Z4099 u12 12) u76 76),Z928,Z928⟩,⟨(R u93 Z1581 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2313 109),Z6512,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z263,Z3456,(R Z7801 u108 108),Z263⟩,⟨(R u93 Z1083 93),Z4470,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5358,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u49 Z2496 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3677,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,(R Z4791 u103 103),Z1327,Z1327⟩,⟨Z1956,Z5754,Z1956,Z1956⟩,⟨(R Z2652 u60 60),Z7013,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3878,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z4953 u12 12) u76 76),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2122 109),Z6200,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z7307,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3246 128),(R (R Z7664 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z960,(R Z4160 u103 103),Z960,Z960⟩,⟨(R u128 Z1639 128),Z5152,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u45 Z2330 45),Z6570,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z287,Z3506,Z287,Z287⟩,⟨Z1139,Z4568,Z1139,Z1139⟩,⟨Z1831,Z5449,Z1831,Z1831⟩,⟨Z2522,(R Z6849 u108 108),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z4849,Z1354,Z1354⟩,⟨Z1976,Z5956,Z1976,Z1976⟩,⟨Z2731,(R (R Z7109 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z746 u16 16),Z3984,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2179,Z6284,Z2179,Z2179⟩,⟨(R Z2970 u60 60),(R (R Z7341 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z164,Z3327,(R Z7698 u108 108),Z164⟩,⟨Z998,Z4274,Z998,Z998⟩,⟨Z1733,Z5230,Z1733,Z1733⟩,⟨(R Z2381 u126 126),(R Z6630 u108 108),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z308,Z3586,Z308,Z308⟩,⟨(R Z1172 u24 24),Z4656,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1856,Z5550,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6884,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z495,Z3773,Z495,Z495⟩,⟨Z1381,(R (R Z4911 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2034,(R Z6004 u108 108),Z2034,Z2034⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7152 u108 108),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4062 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2199,(R (R Z6404 u24 24) u88 88),Z2199,Z2199⟩,⟨(R Z3023 u60 60),(R (R Z7506 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3080 124),Z7580,(R u65 Z29 65)⟩,⟨Z894,(R (R Z4085 u12 12) u76 76),Z894,Z894⟩,⟨Z1553,(R (R Z5023 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2247,(R (R Z6473 u24 24) u88 88),Z2247,Z2247⟩⟩,⟨⟨(R u65 Z232 65),Z3393,(R Z7748 u108 108),(R u65 Z232 65)⟩,⟨Z1039,Z4428,Z1039,Z1039⟩,⟨Z1770,Z5314,Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),Z6737,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z349 u67 67) u103 103),Z3642,(R (R Z349 u67 67) u103 103),(R (R Z349 u67 67) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z4750 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1931,Z5671,Z1931,Z1931⟩,⟨(R u113 Z2604 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z554,Z3854,Z554,Z554⟩,⟨Z1408,(R (R Z4937 u12 12) u76 76),Z1408,Z1408⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6122 u24 24) u88 88),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7232 u24 24) u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨Z61,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7644 u24 24) u88 88),Z61⟩,⟨Z932,(R (R Z4103 u12 12) u76 76),Z932,Z932⟩,⟨(R u93 Z1592 93),Z5081,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2317 109),Z6526,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z270,Z3464,Z270,Z270⟩,⟨Z1101,Z4494,Z1101,Z1101⟩,⟨Z1819,Z5376,Z1819,Z1819⟩,⟨(R u113 Z2508 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3688,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1341,Z4815,Z1341,Z1341⟩,⟨Z1962,Z5769,Z1962,Z1962⟩,⟨(R u124 Z2668 124),(R (R Z7041 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z694 u16 16),Z3882,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1444,(R (R Z4957 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2139,Z6228,Z2139,Z2139⟩,⟨(R u113 Z2921 113),Z7317,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3300 128),(R (R (R Z7669 u24 24) u88 88) u108 108),(R u1 Z99 1)⟩,⟨Z971,Z4188,Z971,Z971⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5165 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2334 45),Z6580,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z291,Z3527,Z291,Z291⟩,⟨(R Z1144 u88 88),Z4593,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1835,Z5476,Z1835,Z1835⟩,⟨(R u49 Z2526 49),(R Z6856 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3739,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,Z4859,Z1358,Z1358⟩,⟨Z1989,Z5980,Z1989,Z1989⟩,⟨(R u62 Z2743 62),(R (R Z7113 u24 24) u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u80 Z755 80),Z4012,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1485 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2183 u108 108),(R (R Z6354 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2986 124),Z7375,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z179,Z3333,Z7709,Z179⟩,⟨Z1005,Z4314,Z1005,Z1005⟩,⟨Z1737,Z5248,Z1737,Z1737⟩,⟨(R u45 Z2385 45),(R Z6644 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z315,Z3594,Z315,Z315⟩,⟨Z1190,Z4706,Z1190,Z1190⟩,⟨(R Z1865 u108 108),Z5567,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2558 113),Z6903,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z505,Z3794,Z505,Z505⟩,⟨Z1385,(R (R Z4915 u12 12) u76 76),Z1385,Z1385⟩,⟨(R u56 Z2038 56),Z6016,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2789 56),Z7175,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4067 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1502 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2210,(R Z6424 u108 108),Z2210,Z2210⟩,⟨(R u124 Z3029 124),(R (R Z7510 u24 24) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39327 ok39327)
