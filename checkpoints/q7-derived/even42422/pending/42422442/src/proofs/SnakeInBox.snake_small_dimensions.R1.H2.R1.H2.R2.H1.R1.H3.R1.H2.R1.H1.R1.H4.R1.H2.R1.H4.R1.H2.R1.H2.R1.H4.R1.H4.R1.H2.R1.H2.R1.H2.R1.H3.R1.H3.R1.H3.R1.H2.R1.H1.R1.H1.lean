import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 6789068426640514777096) (lf 57349)) (node (lf 1351843) (lf 12080930868) (lf 8707800060372300988486) (lf 1351843)) (node (lf 96718788228421268288241712) (lf 8855247889082935050268) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925283) (lf 8265096208204882935862) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3178821) (lf 7231952416195958210572) (lf 110511187370119)) (node (lf 8707655931444491223180) (lf 1080963973643788342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 7379508364282998194206) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 891797947497889800) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 3375473) (lf 129752305074196) (lf 14161207443)) (node (lf 99517816152213) (lf 7895909108658213191704) (lf 99517816152213) (lf 99517816152213)) (node (lf 16175079633) (lf 123157516910646) (lf 16175079633) (lf 16175079633)) (node (lf 70926083956785) (lf 1130504671472320532) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 31337759301641) (lf 878288799225069596) (lf 135251071254566) (lf 31337759301641)) (node (lf 516123) (lf 9371810764144247308312) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 9372026947921477763116) (lf 1728715) (lf 1728715)) (node (lf 16577650871) (lf 936856480001851419) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 3440925) (lf 9445480638052814864392) (lf 1335443)) (node (lf 1026915284114751620) (lf 14362894422) (lf 134155988795496) (lf 1026915284114751620)) (node (lf 1614019) (lf 9371810766343270563868) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1008911876090331200) (lf 16443580645) (lf 16443580645))) (node (node (lf 3020136461) (lf 3440973) (lf 129751768203276) (lf 3020136461)) (node (lf 131403384938639) (lf 1080969474624847936) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 7896071241543333707806) (lf 1925323) (lf 1925323)) (node (lf 132507057823917) (lf 738675560435449868) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525703317) (lf 3473789) (lf 101165136543766) (lf 117108525703317)) (node (lf 31339772698647) (lf 95667712540696) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879316) (lf 15033172044) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856721) (lf 1130494776941264932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 253979) (lf 85767007789084) (lf 114361021104176) (lf 253979)) (node (lf 1400987) (lf 9372026936926361485336) (lf 1400987) (lf 1400987)) (node (lf 761885) (lf 7896071250339426730030) (lf 761885) (lf 761885)) (node (lf 135256306679992) (lf 13288128539) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 8560172030501967134728) (lf 10000375941)) (node (lf 1400875) (lf 107213927055404) (lf 9445831974898843418734) (lf 1400875)) (node (lf 954873085387358340) (lf 9372026939125384740892) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927751) (lf 8855446071655795523656) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222795) (lf 3391835) (lf 108861181181966) (lf 11745222795)) (node (lf 7583834161) (lf 123158389325900) (lf 7583834161) (lf 7583834161)) (node (lf 16040730827) (lf 9371909846634584522782) (lf 16040730827) (lf 16040730827)) (node (lf 16175194347) (lf 1062934733606715404) (lf 16175194347) (lf 16175194347))) (node (node (lf 47830836387863) (lf 878288798956634136) (lf 7305793448880598712356) (lf 47830836387863)) (node (lf 135801968418967) (lf 7822194189957278826520) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 7084360466799689891884) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 1130512369261789222) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 774708756708950046) (lf 7674728341350577111096) (lf 1302559)) (node (lf 12953559197) (lf 109961632350236) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 8264961099116549947444) (lf 1827031) (lf 1827031)) (node (lf 14093889002892771967038) (lf 1130537660848177232) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 4764917767) (lf 3522869) (lf 9445831918823750402056) (lf 4764917767)) (node (lf 59926403915789) (lf 1080959575597277230) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 7084324430306089467934) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 9371954913417183887446) (lf 1908841) (lf 1908841))) (node (node (lf 106505) (lf 3342691) (lf 7231952420594004721684) (lf 106505)) (node (lf 12282388627) (lf 1144037461594194016) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 11677564974) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 70926084202605) (lf 1130511268139532302) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 118208171532435) (lf 83567984533528) (lf 8707655927592038826022) (lf 118208171532435)) (node (lf 106115288719541) (lf 7379508360984463310872) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 7896107278036934131756) (lf 761939) (lf 761939)) (node (lf 16443416757) (lf 11812429872) (lf 16443416757) (lf 16443416757))) (node (node (lf 6509813785) (lf 954849988058832926) (lf 7674737355146901635140) (lf 6509813785)) (node (lf 12953575607) (lf 8855211860285916020764) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668560) (lf 9371954894725486215220) (lf 140752589668560) (lf 140752589668560)) (node (lf 8657969249) (lf 1130534364192292972) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 81372987424776) (lf 1106053)) (node (lf 1351717) (lf 12886237248) (lf 134153707094086) (lf 1351717)) (node (lf 141300197728433) (lf 819740899189112860) (lf 141300197728433) (lf 141300197728433)) (node (lf 8929278100447367282850) (lf 8855401025763917086774) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3342661) (lf 7674728317161321299980) (lf 109960357789828)) (node (lf 1433647) (lf 900827140743299136) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 8264952079822667284510) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 10402988040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004497941) (lf 3277173) (lf 9445804903823055896596) (lf 29139004497941)) (node (lf 101716973625493) (lf 86871619387416) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 116561118134336) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279995991730552880) (lf 936833944576983060) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3825410057) (lf 774704902311346204) (lf 7674674293757002055728) (lf 3825410057)) (node (lf 1564861) (lf 9371846792941266337816) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 8264952088618760306734) (lf 1663131) (lf 1663131)) (node (lf 16577896681) (lf 13154607172) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 872488965) (lf 3359007) (lf 96766150443016) (lf 872488965)) (node (lf 10847144912193109418018) (lf 15033983072) (lf 134156257230956) (lf 10847144912193109418018)) (node (lf 1613893) (lf 954848888547278876) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 8265096213702441074752) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3375445) (lf 9445795892225754628108) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 1144019866924638272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710733) (lf 9371846796239801221150) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957302050988) (lf 1130500272888872972) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 99516339626117) (lf 3383707) (lf 127553416003606) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 109961363914776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 131955623329876) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057660081) (lf 882795697320525860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269907) (lf 963877533110681628) (lf 127555160834096) (lf 1269907)) (node (lf 1548349) (lf 7084261378811794538524) (lf 1548349) (lf 1548349)) (node (lf 123160135106716) (lf 8265042160611307880494) (lf 123160135106716) (lf 123160135106716)) (node (lf 2056435) (lf 1062958374113345606) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 9445624753240890982408) (lf 13221666949)) (node (lf 7181033515) (lf 1080971124496269356) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 100066161770526) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1080980466318344268) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 3318163) (lf 129751902421006) (lf 11745353871)) (node (lf 132504104607919) (lf 139651063988300) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027382927) (lf 95669054717996) (lf 14027382927) (lf 14027382927)) (node (lf 132507192058031) (lf 1098963530625744908) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447049751) (lf 783715955561054232) (lf 127554355527716) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 9371720692151699734552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 9371756731943835041836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880243) (lf 1130531060959739942) (lf 16577880243) (lf 16577880243))) (node (node (lf 105014031999119) (lf 878297595452440606) (lf 9445615772429915291704) (lf 105014031999119)) (node (lf 864795044384964764) (lf 123155772080156) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1826975) (lf 864790089602433076) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106334) (lf 15838961772) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208302727) (lf 3178809) (lf 7231790286609372577804) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 954862082686738484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 8855211861385427648542) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 138004682096667) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 663565) (lf 3309929) (lf 7305793440084505690132) (lf 663565)) (node (lf 64324987412517) (lf 1144046255204073539) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 139649654702126) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1130531059349127182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145159) (lf 954870333587488792) (lf 101166210285606) (lf 118209782145159)) (node (lf 12953526455) (lf 8855247886883911794712) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 963864884029259820) (lf 680011) (lf 680011)) (node (lf 69826975260727) (lf 1130533260654116912) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 237593) (lf 1008913529518686238) (lf 8560226106682844512324) (lf 237593)) (node (lf 12819292335) (lf 7084333436405832597532) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 7822284278442500816950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249067233) (lf 1153059509825962102) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 7305586267904576503816) (lf 1597573)) (node (lf 10773348927599370608674) (lf 13422362691) (lf 129756331606096) (lf 10773348927599370608674)) (node (lf 1153027620231151800) (lf 8855256896282189807644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 900825483691229248) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3342663) (lf 7674737324360576057356) (lf 9597722763)) (node (lf 61026049810471) (lf 107215269232704) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249747652) (lf 819741998700740638) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742797) (lf 1071941932593037320) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321931657363) (lf 3342711) (lf 7305658333195195957270) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 6715326495137909162008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 139650862661696) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107185) (lf 1071941933398343700) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715094446217) (lf 810733699330375708) (lf 9076626843361478115376) (lf 101715094446217)) (node (lf 2056381) (lf 1080947480969445400) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 7379517380278345973806) (lf 6510321741) (lf 6510321741)) (node (lf 16577798329) (lf 1062957274601717828) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 9002803816279254106120) (lf 4630618117)) (node (lf 100617059360903) (lf 16107724912) (lf 140753461313646) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 1144000075715411996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15369543845) (lf 8855401031261475225664) (lf 15369543845) (lf 15369543845))) (node (node (lf 94567463469188) (lf 3539285) (lf 7674638246268285353998) (lf 94567463469188)) (node (lf 35737416622125) (lf 954873077803057219) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 1080950779504328734) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574827) (lf 891797947766325260) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6641530511650192507012) (lf 3506559) (lf 135249997512726) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 123155503644696) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 131956428636256) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419117745) (lf 1130533259848810532) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85837127663780156267462668) (lf 1080953531236483100) (lf 135251742343216) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 8264852999531353325596) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 9371900848231422787630) (lf 6510338079) (lf 6510338079)) (node (lf 1711438234930479164) (lf 1130538759688732742) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 129751499767816) (lf 1006706695)) (node (lf 11745452171) (lf 864786796906020910) (lf 11745452171) (lf 11745452171)) (node (lf 14430052551) (lf 116558836432926) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 1080987063388209228) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288457229) (lf 3473761) (lf 9445804900524521013262) (lf 3288457229)) (node (lf 1080969475564880044) (lf 1080980466318344259) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13624729743) (lf 11543347244) (lf 13624729743) (lf 13624729743)) (node (lf 17114718443) (lf 1153006726154289164) (lf 17114718443) (lf 17114718443))) (node (node (lf 118207768879251) (lf 878300893584719896) (lf 135250937036836) (lf 118207768879251)) (node (lf 1515577) (lf 7379481339386699038744) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 8855256905078282829868) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852679253) (lf 1130534359494672422) (lf 7852679253) (lf 7852679253))) (node (node (lf 999903581552459918) (lf 819741998096760862) (lf 9002947957855609290808) (lf 999903581552459918)) (node (lf 4362592287) (lf 6641602571436743295004) (lf 4362592287) (lf 4362592287)) (node (lf 8657838161) (lf 8855301945472603127860) (lf 8657838161) (lf 8657838161)) (node (lf 9408965512754617893054) (lf 16509747227) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 82472767504396) (lf 13355835527)) (node (lf 103915728511141) (lf 1080962874132160564) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 7084333437505344225310) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 1130484879457419272) (lf 16175145191) (lf 16175145191))) (node (node (lf 5436219401) (lf 3244397) (lf 7674737328758622568468) (lf 5436219401)) (node (lf 64325255864341) (lf 6346382606463792283672) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 12080218164) (lf 6510223437) (lf 6510223437)) (node (lf 70926084186217) (lf 1130534357884059662) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7896026202252887867526) (lf 1080953530968047640) (lf 8560172046994641551398) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 819738700165857304) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 8265096202707324796972) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 1130512370469748792) (lf 17114783987) (lf 17114783987))) (node (node (lf 794653) (lf 1144003926154002462) (lf 127556503011396) (lf 794653)) (node (lf 17114325167) (lf 7895990175650529263644) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 9371810780636921724982) (lf 1876163) (lf 1876163)) (node (lf 141304358772929) (lf 7674476113383164837896) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597575) (lf 3358995) (lf 90169080578056) (lf 1597575)) (node (lf 99517413499013) (lf 1597516) (lf 8707908152260916215888) (lf 99517413499013)) (node (lf 565315) (lf 7822284264148849655836) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8855337980866691924032) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3457353) (lf 8560226075896518934540) (lf 13624270987)) (node (lf 97318524477583) (lf 963877535526600768) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249747592) (lf 9371765731446508404766) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722466349) (lf 1153059502443986952) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670547) (lf 3375485) (lf 8560081966206000955414) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 7895918115857467949080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 123158724870216) (lf 1744981) (lf 1744981)) (node (lf 141303419363537) (lf 1130511268676403222) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 828746454143238280) (lf 864776894858919964) (lf 8560172052492199690288) (lf 828746454143238280)) (node (lf 2056383) (lf 8855401009271242670104) (lf 2056383) (lf 2056383)) (node (lf 761941) (lf 9371765740242601426990) (lf 761941) (lf 761941)) (node (lf 17248886969) (lf 1130537660042870852) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 101164197019656) (lf 9463472261)) (node (lf 1035927981531652258) (lf 878297596391964716) (lf 8781713156148537688168) (lf 1035927981531652258)) (node (lf 125908377215173) (lf 8265105201110486532124) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 9372026958916594040896) (lf 7986815079) (lf 7986815079))) (node (node (lf 2080497671) (lf 3473751) (lf 101164599672846) (lf 2080497671)) (node (lf 62126769446959) (lf 116553870311491) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939109294114947084) (lf 8855392005370522796062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110621361578709332567834670) (lf 10403020812) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7822230220957683957892) (lf 702645109250031640) (lf 96768029491236) (lf 7822230220957683957892)) (node (lf 135802505339063) (lf 6641602569237720039448) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364884) (lf 7379481350381815316524) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445818464107209818288) (lf 1130538757407031332) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 990878240020267148) (lf 1144000075715338268) (lf 9076843016143592292400) (lf 990878240020267148)) (node (lf 499757) (lf 95667980976156) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 9371954891426951331886) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 16846028880) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3178801) (lf 140746616209416) (lf 1543626759)) (node (lf 59926403964965) (lf 95662612439086) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 139648580960286) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 8855446078252865290324) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435940873) (lf 3195235) (lf 7305658332095684329492) (lf 5435940873)) (node (lf 3691421747) (lf 1080981571400237142) (lf 3691421747) (lf 3691421747)) (node (lf 16040845455) (lf 131952938975276) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 747682759824424974) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615582834823) (lf 864774695835664408) (lf 6789194543922755797030) (lf 100615582834823)) (node (lf 35737953542169) (lf 8264925054926368129048) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108003719927611542) (lf 7896071249239915102252) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443662549) (lf 882802294390292528) (lf 16443662549) (lf 16443662549))) (node (node (lf 4362330141) (lf 900806791725080606) (lf 134152767569976) (lf 4362330141)) (node (lf 8523341879) (lf 774704902915325980) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 1144013269854945332) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658083905) (lf 1130533264412213352) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7674638245168773726220) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 100060658950198) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754491495030974873608) (lf 8264925058224903012382) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241481) (lf 1130500272620437512) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 3244399) (lf 114359142055956) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 7084252369413516525592) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7583965257) (lf 139650057355316) (lf 7583965257) (lf 7583965257)) (node (lf 70926084186161) (lf 1130485979774369812) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1677910037) (lf 1143997876692082712) (lf 127554489745446) (lf 1677910037)) (node (lf 499755) (lf 864774696439644184) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 8855401020266358947884) (lf 1827027) (lf 1827027)) (node (lf 17114783959) (lf 1130537659237564472) (lf 17114783959) (lf 17114783959))) (node (node (lf 6510092313) (lf 13087637548) (lf 135253084520516) (lf 6510092313)) (node (lf 4362543153) (lf 6715425576528734748700) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 8855337975369133785142) (lf 1892547) (lf 1892547)) (node (lf 141303419248833) (lf 7674485120582419595272) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 7231790284410349322248) (lf 155653)) (node (lf 1368227) (lf 12080144436) (lf 127556637229126) (lf 1368227)) (node (lf 106115691389105) (lf 9371756723147742019612) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 8855392018564662329398) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3195205) (lf 7674674273965792755724) (lf 110511187370117)) (node (lf 8707709976289488486540) (lf 1144014369366499382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 810734799445983262) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1130512367248523272) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 135249863294996) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 8264843990133075312664) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353737) (lf 131953610063926) (lf 132506252353737) (lf 132506252353737)) (node (lf 111225898279995991999184976) (lf 1130511268542185492) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1677893641) (lf 10940022812) (lf 140748629475366) (lf 1677893641)) (node (lf 417835) (lf 900803493458673688) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 6715425586424339398702) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 936856485035114564) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3473693) (lf 6789194527430081380360) (lf 1597587)) (node (lf 1026919682161262724) (lf 15033172003) (lf 135255500439656) (lf 1026919682161262724)) (node (lf 1630403) (lf 900805692481929244) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1080969471202000960) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167620109) (lf 3457357) (lf 140746884644876) (lf 5167620109)) (node (lf 7010555477762724118670) (lf 1080969471201927232) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663115) (lf 8265006123018195828766) (lf 1663115) (lf 1663115)) (node (lf 131957302051044) (lf 747682759690207244) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 99516071190661) (lf 3506557) (lf 107762206408726) (lf 99516071190661)) (node (lf 65424767508519) (lf 98966247473176) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308434414017740820) (lf 16107044940) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057856689) (lf 792723704772952100) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 221203) (lf 107212853313564) (lf 8560226095687728234544) (lf 221203)) (node (lf 2056363) (lf 86871887822876) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 8265006131814288850990) (lf 15101305045) (lf 15101305045)) (node (lf 140753999036600) (lf 13288824902) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 8707745983091911983112) (lf 11074117765)) (node (lf 3154485291) (lf 963864884029186092) (lf 3154485291) (lf 3154485291)) (node (lf 1026930679425286276) (lf 94568603549726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 9371954905720602493000) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3440987) (lf 114358739402766) (lf 96217938911367)) (node (lf 11216124835161333678124) (lf 131948912148547) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027415695) (lf 8855446048566051340318) (lf 14027415695) (lf 14027415695)) (node (lf 132507192090799) (lf 1130533258238197772) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447000599) (lf 10939990040) (lf 107763145932836) (lf 47832447000599)) (node (lf 135801968320663) (lf 7895981166252251250712) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 810742496027377708) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 936839992360697894) (lf 16443662547) (lf 16443662547))) (node (node (lf 2080563215) (lf 774706001822973982) (lf 107764488110136) (lf 2080563215)) (node (lf 12685058221) (lf 10469605404) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 8855256909476329340980) (lf 17114587351) (lf 17114587351)) (node (lf 14093884494345342271550) (lf 15570526312) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 6493893502061884063756) (lf 4765048839)) (node (lf 90673421238059478307651620) (lf 864790088998453300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 774706002426953758) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 9372026971011221946454) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288440841) (lf 3178857) (lf 7674674278363839266836) (lf 3288440841)) (node (lf 16308953267) (lf 1144037459110920259) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065127054) (lf 117659421818926) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856946257) (lf 1130512367651176462) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488007) (lf 107212584878104) (lf 9002803832771928522790) (lf 100615985488007)) (node (lf 101717107974297) (lf 810731500911099928) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 8265042159511796252716) (lf 761931) (lf 761931)) (node (lf 1103514964915290292) (lf 16845766704) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 532511) (lf 963857187447791646) (lf 108864805060676) (lf 532511)) (node (lf 12953575599) (lf 9371720694350722990108) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652176) (lf 9372026952319524274228) (lf 140752589652176) (lf 140752589652176)) (node (lf 8657969217) (lf 1130537662727225452) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8707529810309797806088) (lf 1138821)) (node (lf 29140078338053) (lf 13087801408) (lf 135253218738246) (lf 29140078338053)) (node (lf 141300197695665) (lf 7822239228152575868956) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 8855446061760190873654) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3162439) (lf 107761535320076) (lf 900803497552822404)) (node (lf 26941189316623) (lf 105558217064483) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 8855247890182446678046) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 16845438984) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 3309941) (lf 9445831925420820168724) (lf 46731190542357)) (node (lf 134702591025317) (lf 6346391613663047041048) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 117660629778496) (lf 14430150867) (lf 14430150867)) (node (lf 111225898279994892218925104) (lf 10403086356) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 84122774184073) (lf 878296495806578716) (lf 101166881374256) (lf 84122774184073)) (node (lf 1548467) (lf 954846689524023320) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 8855247898978539700270) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577896633) (lf 16845930564) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 8560081958509419560968) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 16107044899) (lf 135255768875116) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 963856087936237596) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 8855392024062220468288) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 3391829) (lf 90169483231246) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 1144021520621748288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 954849988058906654) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233580) (lf 828747552983023628) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117108525670533) (lf 3408255) (lf 129752439291926) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 10201169944) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 139652204838996) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419314385) (lf 1130512369127571492) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269899) (lf 1008895937198424092) (lf 129754184122416) (lf 1269899)) (node (lf 4362575925) (lf 711654508132024348) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1008901980485681198) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 1130533262130511942) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3375405) (lf 114358336749576) (lf 13221798021)) (node (lf 11745468587) (lf 1144008871808360492) (lf 11745468587) (lf 11745468587)) (node (lf 56630687899719) (lf 105563719991326) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040927463) (lf 1144030862041055308) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 3375457) (lf 130851414065166) (lf 783713206178758790)) (node (lf 132504104607917) (lf 963886874261880899) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966988943) (lf 98967589650476) (lf 14966988943) (lf 14966988943)) (node (lf 17114734831) (lf 1130537656284774412) (lf 17114734831) (lf 17114734831))) (node (node (lf 84022336846697872777953286) (lf 878297595049787416) (lf 129753378816036) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 6641611576436974796824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419007622332438) (lf 7379517379178834346028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16309182643) (lf 1062940781927301158) (lf 16309182643) (lf 16309182643))) (node (node (lf 855771350710796430) (lf 810737553727979550) (lf 108863999754296) (lf 855771350710796430)) (node (lf 1564735) (lf 131951865233436) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 7822284277342989189172) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106302) (lf 16846258284) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 7674512144379207122956) (lf 13355786375)) (node (lf 97318390292645) (lf 963869282075697204) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 9371720695450234617886) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 698134917183275016) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5436219405) (lf 3342697) (lf 7674728321559367811092) (lf 5436219405)) (node (lf 64324987412501) (lf 1144046259834699888) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418185) (lf 100067638165556) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 1062934733740933134) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6715326495144419672198) (lf 963853888912908312) (lf 7305793449980110340134) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 9371756720948718764056) (lf 12416639129) (lf 12416639129)) (node (lf 614427) (lf 1008900880974053420) (lf 614427) (lf 614427)) (node (lf 65428660084791) (lf 1130534360165761072) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 4362313753) (lf 1080953531370700830) (lf 8707800059272789360708) (lf 4362313753)) (node (lf 12819292319) (lf 7379481341585722294300) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 7896071254737473241142) (lf 1892581) (lf 1892581)) (node (lf 17249067201) (lf 5239505895649074839560) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 7674521149379438624776) (lf 1138823)) (node (lf 10773348923200854310916) (lf 13423370312) (lf 130855843250256) (lf 10773348923200854310916)) (node (lf 1153027620231151792) (lf 9371765730346996776988) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 7822320312737077985344) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3375433) (lf 108861046964236) (lf 11476770955)) (node (lf 61026049777679) (lf 954868679756505152) (lf 61026049777679) (lf 61026049777679)) (node (lf 936859236700815496) (lf 7822239229252087496734) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584194661) (lf 1130534357481406472) (lf 7584194661) (lf 7584194661))) (node (node (lf 99516071190675) (lf 3449251) (lf 91269531746326) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 7084261376612771282968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 13422395464) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 1130537656821645332) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 828746454143238280) (lf 819740898585133084) (lf 9445561724836340236336) (lf 828746454143238280)) (node (lf 1564851) (lf 1143997876692156440) (lf 1564851) (lf 1564851)) (node (lf 794717) (lf 7822239238048180518958) (lf 794717) (lf 794717)) (node (lf 17248985321) (lf 1130533261996294212) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 9445525674049088651272) (lf 2483200005)) (node (lf 127005875364007) (lf 17046986878) (lf 135256305746036) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 7896161312436369653788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 9371909865326282195008) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 94568470126730) (lf 3359063) (lf 96766553096206) (lf 94568470126730)) (node (lf 3288719405) (lf 1008916274136809539) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947140) (lf 1144001175227039774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574823) (lf 1130512367516958732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 140747555733526) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 131951596797976) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 139653010145376) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014928) (lf 1071946881670430756) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 103914386137229) (lf 1080949679992627228) (lf 140749300564016) (lf 103914386137229)) (node (lf 4094074909) (lf 8855148809891132719132) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 8265105211006091182126) (lf 8523604055) (lf 8523604055)) (node (lf 1711438234930348092) (lf 1153030364848504859) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 130851011411976) (lf 1543577607)) (node (lf 15772016811) (lf 864786790463569966) (lf 15772016811) (lf 15772016811)) (node (lf 15503794375) (lf 117658348077086) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 1144037459110920268) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435940877) (lf 3490145) (lf 6789077440436839301140) (lf 5435940877)) (node (lf 131954281685166) (lf 1144030862041055299) (lf 131954281685166) (lf 131954281685166)) (node (lf 16040681615) (lf 116559775957036) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 1130484879860072462) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301511) (lf 819738699561877528) (lf 140748495257636) (lf 87421443301511)) (node (lf 35737953558581) (lf 783709903146827800) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 7379562415175108132908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852679221) (lf 1130537658029604902) (lf 7852679221) (lf 7852679221))) (node (node (lf 8191210140077751713934) (lf 864780749256523806) (lf 127555697705016) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 6715389547731715719196) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695248) (lf 9371810779537410097204) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105473) (lf 16846340214) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 90169349013516) (lf 11208417415)) (node (lf 97318390243469) (lf 1144013269854871604) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 783713201681711134) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 738675560167014408) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 663601) (lf 3309933) (lf 108861583835156) (lf 663601)) (node (lf 64324987297813) (lf 6420169582758764707864) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 116560312827956) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 1130537656418992142) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551489900678) (lf 1080947480969371672) (lf 108862791794726) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 8855256894083166552088) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 8855392013067104190508) (lf 1810635) (lf 1810635)) (node (lf 16577880279) (lf 16845832248) (lf 16577880279) (lf 16577880279))) (node (node (lf 6510092317) (lf 1144001175226966046) (lf 129755526299716) (lf 6510092317)) (node (lf 17114325151) (lf 8264925057125391384604) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 900819986133090358) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 76974940848136) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204363) (lf 3277079) (lf 7231871349203642138632) (lf 1204363)) (node (lf 125906229502117) (lf 14228414548) (lf 9445795929609149972560) (lf 125906229502117)) (node (lf 581699) (lf 7896071240443822080028) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 9371846814931498893376) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 8707800028486463782924) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 1008911880586788928) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249731208) (lf 7379562407478526738462) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315497005) (lf 698136016963354636) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283283) (lf 3391869) (lf 8707655918795945803798) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 8264852997332330070040) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 131954818023496) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363505) (lf 1130512368188047382) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101165338640520) (lf 878307490923020316) (lf 9002893910262034235440) (lf 101165338640520)) (node (lf 1466539) (lf 9371909843336049639448) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 7379562416274619760686) (lf 6241820701) (lf 6241820701)) (node (lf 140753999134952) (lf 1130538759554515012) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 8707691939896383438856) (lf 10000343173)) (node (lf 1035923583015338118) (lf 864785690951942188) (lf 9003074085033454960744) (lf 1035923583015338118)) (node (lf 117111478853765) (lf 8855401011470265925660) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 1008916274136842312) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154370575) (lf 3490135) (lf 7674728318260832927758) (lf 3154370575)) (node (lf 7583703087) (lf 117653516156995) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939107644646129676) (lf 9371900839435329765406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666995246) (lf 16845471756) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230220957885309060) (lf 878287699444989976) (lf 8707655926492527198244) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 7084324427007554584600) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 7895990184446622285868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818464106941382832) (lf 1130500274633703462) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 990895282651873428) (lf 1144021518205829148) (lf 8781713125362212110384) (lf 990895282651873428)) (node (lf 499741) (lf 98966515908636) (lf 499741) (lf 499741)) (node (lf 1843423) (lf 7084369478396991160372) (lf 1843423) (lf 1843423)) (node (lf 70927023792239) (lf 1130531063778312272) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 8707908112678497615880) (lf 2617368583)) (node (lf 26941055082509) (lf 1008901984982138926) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 6420241643651337650206) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 9371954912317672259668) (lf 16577781927) (lf 16577781927))) (node (node (lf 401423) (lf 3228003) (lf 91269397528596) (lf 401423)) (node (lf 12282405043) (lf 1144031966183538774) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065159878) (lf 100067235512366) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9372026984762366017710) (lf 1130494775464869902) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118207768879239) (lf 878307490654584856) (lf 7674638259462424887334) (lf 118207768879239)) (node (lf 1405158271937331252) (lf 8855220865286147522584) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1108007568553853078) (lf 8265006130714777223212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662517) (lf 1130511270421233712) (lf 16443662517) (lf 16443662517))) (node (node (lf 6509813789) (lf 89620801486878) (lf 135252279214136) (lf 6509813789)) (node (lf 4228243487) (lf 7822194192156302082076) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 8265096207105371308084) (lf 123709958095056) (lf 123709958095056)) (node (lf 70927023743073) (lf 1130534363923857512) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1122313) (lf 3408193) (lf 96766418878476) (lf 1122313)) (node (lf 130303739076749) (lf 954863182198366262) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532530700077006856) (lf 8855220868584682405918) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16175145161) (lf 1130504670667014152) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013707411) (lf 3285391) (lf 8560226080294565445652) (lf 12013707411)) (node (lf 101716973740197) (lf 7379400274593406222360) (lf 101716973740197) (lf 101716973740197)) (node (lf 7584096337) (lf 105565330604086) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 1130493676355878932) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13745439023113) (lf 1144021517937393688) (lf 129753513033766) (lf 13745439023113)) (node (lf 499739) (lf 7822284261949826400280) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 9371909854331165917228) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 891820483057057819) (lf 17114783927) (lf 17114783927))) (node (node (lf 794689) (lf 11678277678) (lf 140750642741316) (lf 794689)) (node (lf 70922862534705) (lf 7084360458003596869660) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892515) (lf 9371846809433940754486) (lf 1892515) (lf 1892515)) (node (lf 1157564758318907584) (lf 78074452492296) (lf 1157564758318907584) (lf 1157564758318907584)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 7305577260705321746440) (lf 286725)) (node (lf 1400995) (lf 12215148598) (lf 129755660517446) (lf 1400995)) (node (lf 141300197744825) (lf 7084369465202851627036) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 9371900852629469298742) (lf 1990819) (lf 1990819))) (node (node (lf 83572078723204) (lf 3227973) (lf 101164465455116) (lf 83572078723204)) (node (lf 8707709974640019669132) (lf 1144021519950659638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 7822230222052832739358) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 936833943771676680) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3457393) (lf 140747421515796) (lf 1220629)) (node (lf 134702322573461) (lf 8855139800492854706200) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430984) (lf 109964048269376) (lf 131956429430984) (lf 131956429430984)) (node (lf 111225344864161882050265136) (lf 891797948303196180) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825410069) (lf 13087506460) (lf 8707908129171172032550) (lf 3825410069)) (node (lf 417819) (lf 7822320290746845429784) (lf 417819) (lf 417819)) (node (lf 1728667) (lf 7084360467899201519662) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 1130517868833275972) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 7231916385199915925512) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 15033720928) (lf 140753058660456) (lf 8412526040113556504708)) (node (lf 1663171) (lf 8855337961075482624028) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1144019866924712000) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167751181) (lf 3490125) (lf 8707908114877520871436) (lf 5167751181)) (node (lf 8781505959783715651750) (lf 1080971125838446656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 8855301933377975222302) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218402152620) (lf 1130494775330652172) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108257235077) (lf 3539325) (lf 108861718052886) (lf 117108257235077)) (node (lf 65424767508503) (lf 100065759117336) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 17046683724) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419347153) (lf 1130500274499485732) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1286299) (lf 954848888547205148) (lf 8707800048277673082928) (lf 1286299)) (node (lf 2056347) (lf 6346391615862070296604) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 8855301942174068244526) (lf 15101304989) (lf 15101304989)) (node (lf 140753864818872) (lf 16845946950) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 8781532959386884407304) (lf 13221601413)) (node (lf 3020251147) (lf 1008900880973979692) (lf 3020251147) (lf 3020251147)) (node (lf 8412670170696942895236) (lf 95668115193886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 9372026963314640552008) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480967) (lf 3473755) (lf 9445669792535699652622) (lf 10671480967)) (node (lf 106114751783085) (lf 131954482479180) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966988999) (lf 9371954882630858309662) (lf 14966988999) (lf 14966988999)) (node (lf 140203907735783) (lf 1071941932861472780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47830836371475) (lf 13087473688) (lf 108862657576996) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 8264916047727113371672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672326) (lf 8264952087519248678956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662515) (lf 1130517866820010022) (lf 16443662515) (lf 16443662515))) (node (node (lf 6375596047) (lf 878296495940796446) (lf 8707746009480191049784) (lf 6375596047)) (node (lf 12685058205) (lf 116558702215196) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 9371765743541136310324) (lf 14967038111) (lf 14967038111)) (node (lf 141304358953199) (lf 16846225512) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 7674485122781442850828) (lf 9597689991)) (node (lf 90673421184014633310388236) (lf 878307492533633076) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 7895981169550786134046) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 9372026976508780085344) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5435924489) (lf 3211625) (lf 101165002326036) (lf 5435924489)) (node (lf 8929043885775664726162) (lf 1144037463741677664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770662473870) (lf 123156980039726) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946225) (lf 936833944174329870) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171532423) (lf 954852741401444376) (lf 9076590809066900946982) (lf 118208171532423)) (node (lf 12416639157) (lf 7822230218754297856024) (lf 12416639157) (lf 12416639157)) (node (lf 761883) (lf 9371846803936382615596) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 1130531061630828592) (lf 2023543) (lf 2023543))) (node (node (lf 794655) (lf 1008895937332641822) (lf 9076689904751377694788) (lf 794655)) (node (lf 12953575583) (lf 6641611578635998052380) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 7379562420672666271798) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 1153059509154873452) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 6124994647185017716744) (lf 1204357)) (node (lf 55528894341157) (lf 13422362659) (lf 140750776959046) (lf 55528894341157)) (node (lf 869299194305118384) (lf 7896026204447548293148) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 9371954895824997842998) (lf 7315726437) (lf 7315726437))) (node (node (lf 109961364447366) (lf 3211591) (lf 8560172032700990390284) (lf 109961364447366)) (node (lf 61026184060967) (lf 105564055633984) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 9371756724247253647390) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194667) (lf 1130531058946473992) (lf 7584194667) (lf 7584194667))) (node (node (lf 46732801155093) (lf 3162487) (lf 90170020102166) (lf 46732801155093)) (node (lf 103915996881045) (lf 6420178589958019465240) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 123158187999296) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 16845537300) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094462613) (lf 783715955829489692) (lf 8560118009296671146032) (lf 101715094462613)) (node (lf 1548459) (lf 963853888912982040) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 9371756733043346669614) (lf 1810525) (lf 1810525)) (node (lf 17249001705) (lf 1044942876092203076) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 8707655911099364409352) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 16107462768) (lf 140753327095916) (lf 10847144912192639614982)) (node (lf 42336097181701) (lf 1008892084881031196) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 9371900858127027437632) (lf 16443547845) (lf 16443547845))) (node (node (lf 774704907278172292) (lf 3424597) (lf 6494001589552452780046) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 109956263641155) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 963857187447865374) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302001836) (lf 882790748511567884) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 117110136348821) (lf 3441023) (lf 130851950936086) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 116558433779736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 123159664394326) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419314353) (lf 16845668388) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1286173) (lf 1008892084880957468) (lf 130853695766576) (lf 1286173)) (node (lf 4362575917) (lf 7822131141761518780444) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 8265096203806836424750) (lf 6510338135) (lf 6510338135)) (node (lf 8658002029) (lf 1130534361642156102) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 7231862348606289805445) (lf 3391789) (lf 8707800026287440527368) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 1144021519279570988) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 109961766567966) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 1008923970718318668) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739465) (lf 3408225) (lf 140747018862606) (lf 1006739465)) (node (lf 105564995961004) (lf 1008922871206674499) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040730767) (lf 105564659515436) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735727) (lf 1107970729880502284) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421443301523) (lf 810737553325326360) (lf 130852890460196) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 6715398552731947221016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 7822239236948668891180) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 1130533259983028262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999886538786652302) (lf 810734798842003486) (lf 114361557975096) (lf 999886538786652302)) (node (lf 4362592311) (lf 139648446742556) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 7896071253637961613364) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 16846274670) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 81373255860236) (lf 10134610055)) (node (lf 97318390292621) (lf 1008905279020490804) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 6641611579735509680158) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551800392) (lf 1130480481410842632) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 401417) (lf 3178861) (lf 107762072190996) (lf 401417)) (node (lf 31339638464533) (lf 5829873772398985314328) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 105565196386356) (lf 5436448841) (lf 5436448841)) (node (lf 70926084202545) (lf 1130533258372415502) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7895918115861830975622) (lf 1008889885857701912) (lf 7674728331454972461094) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 7084369463003828371480) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287955020955674) (lf 1080958476085723180) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 69826975031351) (lf 1130537658700693552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6509797401) (lf 1080950779504255006) (lf 9076734940747651481668) (lf 6509797401)) (node (lf 17114325175) (lf 783712102170083356) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 8265006136212335362102) (lf 1925349) (lf 1925349)) (node (lf 141304358904033) (lf 6493884492663606050824) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 82472499068936) (lf 1204359)) (node (lf 10773348927598900822020) (lf 622627) (lf 134154378182736) (lf 10773348927598900822020)) (node (lf 1153027620231119024) (lf 7379562406379015110684) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693637) (lf 7896107289032050409536) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3408201) (lf 8707754992490189996044) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 954870336271843392) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 8264961087021922041886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584194637) (lf 1130537656016338952) (lf 7584194637) (lf 7584194637))) (node (node (lf 117108257235091) (lf 3187075) (lf 6789194535126662774806) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 711652309108768792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 116561655005256) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074449) (lf 1130538756333289492) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84122707067016) (lf 878301993364799516) (lf 7674728336952530599984) (lf 84122707067016)) (node (lf 1564843) (lf 8855392002071987912728) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 8264961095818015064110) (lf 6510321693) (lf 6510321693)) (node (lf 17248985273) (lf 1071964473856475204) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 7231952413996934955016) (lf 4630683653)) (node (lf 127005338427527) (lf 17047249022) (lf 140753863966836) (lf 127005338427527)) (node (lf 97926681115941660810297348) (lf 8265096193911231774748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 8855446067257749012544) (lf 1892455) (lf 1892455))) (node (node (lf 94568470126724) (lf 3408215) (lf 8560081961807954444302) (lf 94568470126724)) (node (lf 62125695688749) (lf 1080973874818842696) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344237589254090412032012) (lf 7896161313535881281566) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574767) (lf 936833944040112140) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957885309074) (lf 131954482479139) (lf 8781695096670051434518) (lf 7822230220957885309074)) (node (lf 135802102669491) (lf 139648178307096) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364932) (lf 139654083887216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818464107210014896) (lf 1130534359360454692) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 121506572181645) (lf 1080971123422527516) (lf 8707908134668730171440) (lf 121506572181645)) (node (lf 499765) (lf 9371657643955939688476) (lf 499765) (lf 499765)) (node (lf 6376054815) (lf 8855401021365870575662) (lf 6376054815) (lf 6376054815)) (node (lf 1711438234393477180) (lf 1153059506604736582) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 134149546344456) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 878307492130979886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 123155906297886) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 1144046255204073548) (lf 16040911047) (lf 16040911047))) (node (node (lf 122889) (lf 3514795) (lf 82473304375316) (lf 122889)) (node (lf 131954281685164) (lf 1008923970718318659) (lf 131954281685164) (lf 131954281685164)) (node (lf 14966907023) (lf 117659287601196) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 1130485979371716622) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985504407) (lf 878301993096364056) (lf 8707908128071660404772) (lf 100615985504407)) (node (lf 31339772813337) (lf 7822203197156533583896) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 864785691555921964) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852433461) (lf 1130538757541249062) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080612377) (lf 864777994370547742) (lf 129754720993336) (lf 2080612377)) (node (lf 4228309039) (lf 7084324429206577840156) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 1008905279020564532) (lf 141302345490641) (lf 141302345490641)) (node (lf 8658083953) (lf 17181139072) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 6494001588452941152268) (lf 13355901063)) (node (lf 130304007577765) (lf 864791188510081078) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532530700077023300) (lf 7822203200455068467230) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257865) (lf 1130494775062216712) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389090457404407816) (lf 3162479) (lf 9002902902068126203924) (lf 10035389090457404407816)) (node (lf 93091568025198314593337380) (lf 6641530511643681980440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192777) (lf 123157382692916) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 1130538755930636302) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026205551422750854) (lf 1080971123154092056) (lf 114360350015526) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 9371765728147973521432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 9371900847131911159852) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 1130531062167699512) (lf 16577880247) (lf 16577880247))) (node (node (lf 532505) (lf 1144021518340046878) (lf 130855037943876) (lf 532505)) (node (lf 9371810785588483047582) (lf 8855220867485170778140) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925351) (lf 7822320307239519846454) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 8707493781512778776584) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 7305658325498614562824) (lf 1335435)) (node (lf 810742502000967812) (lf 14228676692) (lf 129757942218856) (lf 810742502000967812)) (node (lf 614467) (lf 8265006121918684200988) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 954868679756578880) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3375437) (lf 9445669791436188024844) (lf 1155085)) (node (lf 131403519221903) (lf 1008911876090257472) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 864777994974527518) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 698139315498287116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321931657349) (lf 3416479) (lf 8781442895090918227990) (lf 86321931657349)) (node (lf 1499191) (lf 8855148807692109463576) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 139651399532616) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507191877809) (lf 16845553686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101165338624136) (lf 900805692213452828) (lf 108863462883376) (lf 101165338624136)) (node (lf 1466523) (lf 8855446045267516456984) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 864786791067549742) (lf 761933) (lf 761933)) (node (lf 1153056760913526968) (lf 1153059506470518852) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 7674728314962298044424) (lf 11074084997)) (node (lf 1035927981061849222) (lf 900827139401121836) (lf 9445804952201567518828) (lf 1035927981061849222)) (node (lf 125907571875973) (lf 9371909845535072895004) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 1080973869248512072) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 3539287) (lf 107761669537806) (lf 96217938911371)) (node (lf 4362477613) (lf 123156241842252) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114897932) (lf 8265105202209998159902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584176538450182190) (lf 1044920335097200652) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1237015) (lf 734173610880778264) (lf 101166076067876) (lf 1237015)) (node (lf 135802102669479) (lf 7379472332187444281368) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 8264925065921484406828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818463007429755056) (lf 882796796832153638) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 990895282651873420) (lf 10940039198) (lf 9003074054247129382960) (lf 990895282651873420)) (node (lf 12953559221) (lf 100066027552796) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 7379517383576880857140) (lf 17114603743) (lf 17114603743)) (node (lf 14093889002893308969022) (lf 1062963871671484496) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 9445795890026731372552) (lf 4764852231)) (node (lf 59926672416805) (lf 1008901980485607470) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486466154191170060422) (lf 6641602572536254922782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 9372026969911710318676) (lf 15503777959) (lf 15503777959))) (node (node (lf 663567) (lf 3260771) (lf 96766955749396) (lf 663567)) (node (lf 12148170899) (lf 1080987066810892384) (lf 12148170899) (lf 12148170899)) (node (lf 999913480043151502) (lf 105564793733166) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1974385) (lf 792718756098211854) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 900827138058944536) (lf 96768163708966) (lf 118209782161559)) (node (lf 1405154423445291032) (lf 9371729699350954491928) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9076798001593970114710) (lf 8855301941074556616748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 1130512369932877872) (lf 16443547861) (lf 16443547861))) (node (node (lf 253977) (lf 86866519416862) (lf 140749837434936) (lf 253977)) (node (lf 8523341871) (lf 7895981168451274506268) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668572) (lf 8265105214304626065460) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023743041) (lf 1130537662458789992) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4899151881) (lf 3522881) (lf 8560081960708442816524) (lf 4899151881)) (node (lf 6936768500368374268044) (lf 1008906378532118582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 9371729702649489375262) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 882790748243132424) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161191059) (lf 3309935) (lf 9002947938064399990804) (lf 14161191059)) (node (lf 101716973740181) (lf 702645109854011416) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206729) (lf 109963377180726) (lf 15101206729) (lf 15101206729)) (node (lf 70926084153393) (lf 1130494775867523092) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1677910025) (lf 734173611149213724) (lf 130853024677926) (lf 1677910025)) (node (lf 516147) (lf 8265006119719660945432) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 8855446056262632734764) (lf 2056415) (lf 2056415)) (node (lf 16577781975) (lf 891820488761327684) (lf 16577781975) (lf 16577781975))) (node (node (lf 303139) (lf 11677491246) (lf 9076843027138708570180) (lf 303139)) (node (lf 8657575993) (lf 810733699934355484) (lf 8657575993) (lf 8657575993)) (node (lf 1990891) (lf 1008906378532192310) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 8707502788712033533960) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7674512142180183867400) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 13087719478) (lf 130855172161606) (lf 1466531)) (node (lf 141300197744817) (lf 7379517370382741323804) (lf 141300197744817) (lf 141300197744817)) (node (lf 1597603) (lf 8265105215404137693238) (lf 1597603) (lf 1597603))) (node (node (lf 900803497552822404) (lf 3293509) (lf 7305793435686459179020) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 900825483422752832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 7896017198347805163550) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 9127026696) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122323) (lf 3482023) (lf 8707908119275567382548) (lf 46732801122323)) (node (lf 103916265447573) (lf 9371648634557661675544) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 12885524544) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 1130512368053829652) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 31337759285257) (lf 774708756574732316) (lf 7305739412282139934768) (lf 31337759285257)) (node (lf 11584834534455200006170) (lf 7896107267041817853976) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 810743595539005486) (lf 2056395) (lf 2056395)) (node (lf 17249001717) (lf 13153894427) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1089541) (lf 3522845) (lf 7674638242969750470664) (lf 1089541)) (node (lf 1368103) (lf 15033172035) (lf 130857722298476) (lf 1368103)) (node (lf 1728707) (lf 9371846795140289593372) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 7896161332227578953792) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3539277) (lf 8781713105571002810380) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 1144019869408149568) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 9371810767442782191646) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152620) (lf 792718755963994124) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117110136316053) (lf 3359103) (lf 114359276273686) (lf 117110136316053)) (node (lf 65424633159703) (lf 105563317338136) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509764628) (lf 123159530176596) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303419347121) (lf 1130504672546062372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1302683) (lf 963856087936163868) (lf 9445669811227397324848) (lf 1302683)) (node (lf 9224227824150015983770) (lf 6420178592157042720796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 9371810776238875213870) (lf 14832803997) (lf 14832803997)) (node (lf 2089211) (lf 1130531063107223622) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 108860778528776) (lf 11074183301)) (node (lf 3154468875) (lf 1080958476085649452) (lf 3154468875) (lf 3154468875)) (node (lf 1026937276495052932) (lf 98966650126366) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 1008922871206674508) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3490139) (lf 127552879132686) (lf 11745222791)) (node (lf 132503030849709) (lf 139646433067075) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040730823) (lf 9372026940224896368670) (lf 16040730823) (lf 16040730823)) (node (lf 16175194343) (lf 1130534357749841932) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830836371463) (lf 774702703288090648) (lf 114360215797796) (lf 47830836371463)) (node (lf 9076653869361651925158) (lf 8855211858086892765208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617996332616565440534) (lf 8855247897879028072492) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880275) (lf 16845684774) (lf 16577880275) (lf 16577880275))) (node (node (lf 86441664369572064459407374) (lf 783715955963707422) (lf 9002893914660080746552) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 117658213859356) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 7379562419573154644020) (lf 2089183) (lf 2089183)) (node (lf 141304358887615) (lf 15838576667) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 8707502790911056789516) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 98961147322420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874311) (lf 8264916051025648255006) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621357445551800420) (lf 2056219) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 401421) (lf 3228009) (lf 8707691946493453205524) (lf 401421)) (node (lf 1482805) (lf 1144046257687216240) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 131953073193006) (lf 1712209) (lf 1712209)) (node (lf 70926084202601) (lf 16845488142) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118209782210711) (lf 954846689523949592) (lf 9445525690541763067942) (lf 118209782210711)) (node (lf 106115288719513) (lf 8264952076524132401176) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 954857684640301100) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 1062946279485440048) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6510092319) (lf 1008893184392585246) (lf 114362363281476) (lf 6510092319)) (node (lf 17114341567) (lf 6715398554930970476572) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 864791189114060854) (lf 942183) (lf 942183)) (node (lf 17249067249) (lf 1130538762775740532) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 6789077433839769534472) (lf 1335429)) (node (lf 10773132750418740527108) (lf 13423108168) (lf 127557308317776) (lf 10773132750418740527108)) (node (lf 9445602264933595545776) (lf 8264961085922410414108) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852597349) (lf 9372026953419035902006) (lf 7852597349) (lf 7852597349))) (node (node (lf 109961364447364) (lf 3293511) (lf 8707745985290935238668) (lf 109961364447364)) (node (lf 61026184060943) (lf 105558217089088) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035209) (lf 7084369466302363254814) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722712141) (lf 1130533257969762312) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46732801187861) (lf 3252619) (lf 6494001593950499291158) (lf 46732801187861)) (node (lf 134702322458773) (lf 6641539518842936737816) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 131954281152576) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363565) (lf 1130533258775068692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715094462601) (lf 810737553593761820) (lf 8707691961886615994416) (lf 101715094462601)) (node (lf 1548443) (lf 1008889885857775640) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 7084369475098456277038) (lf 6510321749) (lf 6510321749)) (node (lf 17249001657) (lf 1130531062973005892) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 8781442887394336833544) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 16107044931) (lf 134156391448686) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 1080949679992700956) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 8265105220901695832128) (lf 16443547813) (lf 16443547813))) (node (node (lf 85771370446980) (lf 3473749) (lf 91268994875406) (lf 85771370446980)) (node (lf 1450033) (lf 109964249628744) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 1008893184392658974) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1130511268005314572) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 3473791) (lf 134150485868566) (lf 117110136283269)) (node (lf 93696104730988573316399126) (lf 117657945423896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 131955757547606) (lf 134705007206597) (lf 134705007206597)) (node (lf 132506789224625) (lf 1062939682415673380) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1946329101) (lf 1008913529384468508) (lf 134152230699056) (lf 1946329101)) (node (lf 532541) (lf 7895918118056491204636) (lf 532541) (lf 532541)) (node (lf 8523620447) (lf 8855392014166615818286) (lf 8523620447) (lf 8523620447)) (node (lf 1711438234930479196) (lf 1130537660177088582) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 1105927) (lf 3457325) (lf 127552476479496) (lf 1105927)) (node (lf 15772000427) (lf 878301994572759086) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 10603823134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1080981565829988428) (lf 15638257863) (lf 15638257863))) (node (node (lf 122893) (lf 3440993) (lf 8707908115977032499214) (lf 122893)) (node (lf 131953275027628) (lf 1080980469741125716) (lf 131953275027628) (lf 131953275027628)) (node (lf 16040681671) (lf 109962706092076) (lf 16040681671) (lf 16040681671)) (node (lf 16175194287) (lf 1130538755796418572) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615582834835) (lf 810731500307120152) (lf 134151425392676) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 7084333434206809341976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 8264961094718503436332) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 1071947981182058534) (lf 2007157) (lf 2007157))) (node (node (lf 999903581552459926) (lf 819744752982736926) (lf 8560226100085774745656) (lf 999903581552459926)) (node (lf 4362592303) (lf 6420241642551826022428) (lf 4362592303) (lf 4362592303)) (node (lf 8657838173) (lf 8265006135112823734324) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099197104318) (lf 16846323828) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 9002677717688710758412) (lf 11208351879)) (node (lf 95119232770189) (lf 1080962877555081268) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 6715398556030482104350) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621357445551784008) (lf 698136016694919176) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 663561) (lf 3195245) (lf 8560172037099036901396) (lf 663561)) (node (lf 64325255864357) (lf 85772107743256) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 109963242962996) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 1071941932995690510) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551489900690) (lf 1008913529116033048) (lf 107763280150566) (lf 7896026205551489900690)) (node (lf 12953526453) (lf 7379517368183718068248) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 1144008871808434220) (lf 1827037) (lf 1827037)) (node (lf 13798700558169410289718) (lf 1153018270220419099) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 532509) (lf 1080971123556745246) (lf 9445669822222513602628) (lf 532509)) (node (lf 12819226783) (lf 7822203199355556839452) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 8855301946572114755638) (lf 1990885) (lf 1990885)) (node (lf 141304358904001) (lf 6789032397843495747592) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 9445408580458776805384) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1335372) (lf 140751448047696) (lf 88255274414894044026257412)) (node (lf 1153027620096901296) (lf 864776895462899740) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693605) (lf 8265042170506912530496) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3424585) (lf 114358605185036) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 963875879145463872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044945627757707400) (lf 8855256897381701435422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194605) (lf 1130538755527983112) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516339626131) (lf 3219847) (lf 96767089967126) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 7822131139562495524888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 117661166649416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074417) (lf 1130500273559961622) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101165338640532) (lf 864780749122306076) (lf 107763951239216) (lf 101165338640532)) (node (lf 1564827) (lf 9371900836136794882072) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 8855256906177794457646) (lf 6241820749) (lf 6241820749)) (node (lf 16443580601) (lf 1130534361507938372) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 7674674271766769500168) (lf 4630814725)) (node (lf 819750800901554310) (lf 783720904101576748) (lf 140753998184566) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 9371900838335818137628) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 9371954901322555981888) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3424599) (lf 8707655914397899292686) (lf 1171471)) (node (lf 4362477615) (lf 1144024269602144328) (lf 4362477615) (lf 4362477615)) (node (lf 100344827885064449117683724) (lf 8265096195010743402526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438324271) (lf 1130517865075179532) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230218758660702340) (lf 734172511369134104) (lf 91270471270436) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 6420241640352802766872) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 7084333445201925619756) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8892402629997261095088) (lf 1130537657895387172) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 846763051944411276) (lf 1144003926019784732) (lf 8781695110963702595632) (lf 846763051944411276)) (node (lf 4094009373) (lf 94568469331996) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 8855446057362144362542) (lf 8523603999) (lf 8523603999)) (node (lf 1711431637323710524) (lf 13959913552) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 135249057988616) (lf 4764803079)) (node (lf 1417261) (lf 900827139535339566) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 131951999451166) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 8265105231896812109908) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288457225) (lf 3162467) (lf 90169885884436) (lf 3288457225)) (node (lf 1466419) (lf 1080981569252753494) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 123156845821996) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 1130493675953225742) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171548823) (lf 864780748853870616) (lf 9445795905419894161444) (lf 118208171548823)) (node (lf 35737953558553) (lf 7895990173451506008088) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951382) (lf 7822284272944942678060) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724904574675183108148) (lf 1153012772662198299) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 253981) (lf 878307491057238046) (lf 130854232637496) (lf 253981)) (node (lf 4228309023) (lf 7379472334386467536924) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474257) (lf 1080962874132234292) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658083937) (lf 17181925504) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 8707610877302113878028) (lf 13356032135)) (node (lf 103915728511117) (lf 878307492667850806) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101424440460528091144) (lf 7895990176750040891422) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16175145189) (lf 792718755695558664) (lf 16175145189) (lf 16175145189))) (node (node (lf 82814444134824463330082835) (lf 3211631) (lf 9076689878363098628116) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 6715317487938654404632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 131953475846196) (lf 6510223433) (lf 6510223433)) (node (lf 70926084186193) (lf 1153006726288506894) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1253401) (lf 1144003925751349272) (lf 8560226090190170095654) (lf 1253401)) (node (lf 516157) (lf 7379562404179991855128) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 8265105209906579554348) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 1130533261190987832) (lf 17114783975) (lf 17114783975))) (node (node (lf 794649) (lf 11544059948) (lf 134153572876356) (lf 794649)) (node (lf 1581121) (lf 9371729701549977747484) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8265042165009354391606) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 6493893499862860808200) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597579) (lf 3391773) (lf 91268592222216) (lf 1597579)) (node (lf 1026919682631049378) (lf 14362001475) (lf 130857453863016) (lf 1026919682631049378)) (node (lf 680003) (lf 8855301932278463594524) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 963875879145537600) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020005387) (lf 3391821) (lf 127552744914956) (lf 3020005387)) (node (lf 131403384971407) (lf 1008913531800387648) (lf 131403384971407) (lf 131403384971407)) (node (lf 12175328511995280900106) (lf 7822284265248361283614) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057873069) (lf 1130484879725854732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339658901) (lf 3441021) (lf 9076590800270807924758) (lf 99516339658901)) (node (lf 31339772796967) (lf 9371657641756916432920) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200348022960848916) (lf 14227767372) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419347177) (lf 1130531059885998102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 237595) (lf 900827138327379996) (lf 9002902917461288992816) (lf 237595)) (node (lf 2056371) (lf 9371954879332323426328) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 7822284274044454305838) (lf 6241755165) (lf 6241755165)) (node (lf 140753999134904) (lf 936857584546742342) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 107761266884616) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 94568939356204) (lf 9445831973799331790956) (lf 8486322024707295297670)) (node (lf 1026937276696404162) (lf 8855446047466539712540) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986864231) (lf 1144024264971223112) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480971) (lf 3359067) (lf 8707745986390446866446) (lf 10671480971)) (node (lf 7583703085) (lf 123151745384515) (lf 7583703085) (lf 7583703085)) (node (lf 14027415751) (lf 8855401012569777553438) (lf 14027415751) (lf 14027415751)) (node (lf 140203907735787) (lf 1130531059214909452) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 30238650343447) (lf 711652308504789016) (lf 9445561718239270469668) (lf 30238650343447)) (node (lf 135802102669463) (lf 774702703892070424) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653250196) (lf 8855220876281263800364) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986913395) (lf 1130511269750145062) (lf 7986913395) (lf 7986913395))) (node (node (lf 8117414155484147122316) (lf 13087522846) (lf 9445795912016963928112) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 105563585773596) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 7822239241346715402292) (lf 15101321375) (lf 15101321375)) (node (lf 14093889002893308837950) (lf 1130534362313244752) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 9445804897225986129928) (lf 2617434119)) (node (lf 59926672416781) (lf 1008913530592428078) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 6715389548831227346974) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 8855446079352376918102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436219407) (lf 3309923) (lf 8707655917696434176020) (lf 5436219407)) (node (lf 16308936883) (lf 1080987063388209219) (lf 16308936883) (lf 16308936883)) (node (lf 1071971074081079438) (lf 109962840309806) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856946281) (lf 882790748645785614) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488019) (lf 89620398833688) (lf 8560081975002093977638) (lf 100615985488019)) (node (lf 1405158271937314840) (lf 7084360455804573614104) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 778333) (lf 9371810775139363586092) (lf 778333) (lf 778333)) (node (lf 16443547829) (lf 1130517867491098672) (lf 16443547829) (lf 16443547829))) (node (node (lf 4362330137) (lf 107212987531294) (lf 9445795916415010439224) (lf 4362330137)) (node (lf 8523341855) (lf 8264916049926136627228) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 8855446060660679245876) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023611969) (lf 1130538761970434152) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740205143286557491204) (lf 3547567) (lf 8707655913298387664908) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 1080963977066709046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 7084360459103108497438) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 1130511267736879112) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3342703) (lf 127553281785876) (lf 12013723795)) (node (lf 134702591025331) (lf 7822122132363240767512) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948553) (lf 12214435894) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 1130500273425743892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410071) (lf 711654507528044572) (lf 134151559610406) (lf 3825410071)) (node (lf 516139) (lf 8855301930079440338968) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 9371954890327439704108) (lf 1826971) (lf 1826971)) (node (lf 16577781943) (lf 1130512371275055172) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 13087653934) (lf 114362497499206) (lf 319523)) (node (lf 8657575985) (lf 7896017197248293535772) (lf 8657575985) (lf 8657575985)) (node (lf 1925315) (lf 1080963973643862070) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 9445372551661757775880) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p36683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ec2ef539f8b8e1b2c3e452a387e24a8a9cec3af077235029cdc7e50fb234ca9ccc039010a05ce00980b082df05cc00a816ea5bf1dec96f53978402010c10e539581f204c29c9c5030fe61782356c5a30bb51aa635685ed0d514e462ce80a526021a6c133938f9242213e483884ea71b18ec335538b84860a5a9c4c52b0b154e1e04880ac83a30e3c1c485bf03a10ce605f8024866b0ce419a83a6a70b029484d4b1da7022dfc0f18b1ca7071a5c926493da706255c0f1893ca70707740fa89d2a70307740fa8ca4a6ff0fa41a2537d81f205b29bdc5eb0bda1b6a9bcc7f70bc14dde0f28b0ca4af495c14b535d834e4c140e748eb90ee23aa426d35d10994dd638d87a4a6e71ff4471421383fa00bc1308212a6e303e409b536f825a0c529b6c09101954dae2e0858aa6d302440585367a5120e9c3a482e4a6bb2474495527f834e49fc2c5411982324d725ced367173a079458e536783ba07dc661423f8406196c11f52fda5fa07a458281d716394d8e2b79362a6cb16ec2ed93638ae6136a223c4210b46111a581c1fb03ee255a0e7c5c9039d178e97c8b028bc3178c2b785e0a6c31694986487592660e1c43f8874a6bf0ca45d8c92d10cb244c4324b1b884218b422385a70a66490a581cbb11606075c58d4bb183ba07a45d8535d8b4e490a5bed35d16fa07ec0f28b1296fb4d7458d81e316f94d760ee81f703ea328a9adc27f050e093405753598fe61fa436d92a587de4a920dec1a503791f1e3e3935787c61b6a20bc41726ab07ec0fb81f115f14d4e2df85daa6a34d440fa81e303de2bb29a8d35115f2075c589535183ba07a45d4534f812202ba9a6c1ab034a02ba9a5c50d0e994d26102824d00494d1e191822ca68b0f8c20647fd8ffa222c2265343802e18229a0c649089b106c226533f8836018c227533d9072242647d8908a6770b6c1d35339809204ca99bc2030cae182299ac5bb09b94cce32b806904754cc6032930690b7243c42d532f8cd24cb6115932ba4b6238a42cc91510b13c4e7bc82ed1e254ca628e9327923e22b648988aca64b00fc22253238c121ea43a3858aa6432f040f88d18a63f30fc0eb8cc2842f07f494c8216a63b0f3c200531b8b261eba219c419086541a6017803720d14c6648a888aa62f0c8c67e531583fa084a989c067010d4c4607080ef01da41e2869c18302fa062486947438f521d0a987c4190c2211b4219530d8b76176a3a1c7430b154c2e176861300660852984c1ff00be0c84115886986ba20fc48a8868a60f092c04b80caa60b03e409940b58b960fcc3e740b38166002c05a526187d64982980c3b90d361ed22b1c1a7039d12f62de9300896f12dc2b184bca607167434a924ca6031e9c3f892ff87ce1f3a97ecb0503ba2eca97dc1f703e21f8458252f983ee07c40f28aec882f105c58181ef16f9105e0f481f5183904ee25087ab0b8e1b443e783950d1104d609a800d02751056100803d0c5e0c2c111408f882e0e2420a408d811e002404652f780ce023297ac04908814bce2648554a5e3025405852efa492232a947c2c5251d4bb6311843ea5d7189433e52e98dd618dc33652e78c26084a972c20304754b8610192e0a5c7080c32e823aa5c30cec11e52df87da1f2a96ec5290a5e162a96dc2030ca208ea171c2e3074d4b663b087a0a5af0b6c1a352d5809204da435c83510d54b4e48a88e2a5a3095c16852cf81f205c23e8c7a70fa121b647d886c846f080c11b52cd8842111a965c4210402012c01252c98c5210fa485c629088d23d648a88f49003200448552c7897e13142a6858aa58b3bc4777858aa58720d447252c18c62012c22152bf9192221a95ec72f05a520d648b8834a5770d4c591483d81f60e9a401c8031079026e0d5809aa573132426382a8a56f196c11e52b5840608fa959c0ff02d54ac607c816a904b169441252af81920aa2956c3c703754aae095811900494aa608a812500494a9e064824b055106ee2d381baa54b17240d380c903a14a8e3d385c70db21f3a950c2030cba08fa94dc3bf082123c60d2929a90c3243c478480b90162182441c91711054a7e32e823c916724a4459529d923a213245dc91b119922de46a88ba900b201445b529b878206f294cc887119220ea3e5c7a70f954a5e441891711c924164828706a52b217c489891ea527092c15249279012248a482c92712522402403c807120949de1db9276a523492448c4ca983ae32a2947c3bf0819491e1b69246a51b0d3c945c39b05594a261028207074d4a1e1258282a50b02dc1565283907e24544405267879a499a40fc91d103d4a069378400a4ff04040e7485d923a217293ec425084e162a93dc5090a91492e925870aa4f31a5c13352778b4249d634b87b4a4e70b6c938c24b07860e9a937c91b10f549b61e2811f248549ae0fa81ef15f549a60de81b9078a04da933c2d9065149962d087b2a4c7049c0ce5261834e05540e7525f8c5a111292ec83324b7245441f52599266100443ec80b10f9235e3fe88d70bd1495e3e0892f10af241c42b5255852e2404429c92910a5494e07c8024a4a3069c0e8524f8a1614e2926c7070f6a492e481891b923a246a414c929105120c649888d5106149264948926a48f0ef420652458bd2238c48a88d6904b0f1c0de4809901220920ddc1a5024206ea921c1a50375) (ReplayFast.packedGroup 6 0x42aaa32c54322a1518e1f581ca812b0254057546185ba040aa2fc0390111517606e9146a6670b84081466f85364cca336c443088218b429c45e58cde1794336545b8b7e0732a2cc53324bd515e035932ca8ab172c0e9528d87d24a32a29c5c90399514694b9446a89f4caca23544da88e184401a88e5110610d2a25c05b0516512631e822aa88f18443345445895a4c3aa21c7a50e821e8a448c89126815106307866ea87f18a4221543d81f24e42a1dc5790b021372a1cc7f7011d50de3fc808ea81316fc92854038fd217829ffc5a503714fe60338088a7d715e429c48919122212411553b7a61a16eca1553b585364ec632b92e4a75f17241f99250a72305b40b883eb27131724928532f8cba1172996c64f08b94b9e93e9388a56f1084a01527980da4ec2934c63d275d499e23593b492530694934491d8c7a4cba489c60d2811243e31e932c920f18f495b48ef80aa243a470c3b92721237e1dc927891bb00e404248db8c9623ba46ac6e527fd234e20d93b69193018c9fc48c783fa4b9a108c1fd0421083e0fe820e842b07f410a41b1833e06c2218c419086110de20c843690ff0d4c93341c78342071a117c1ff045d08ae0ff822a845307fc114486790fe219a413c87f104d205e43f881690e3235443848c591aa234a452c8d51149127e464849e800f2324003488f9192223a451c907114522664838898902b241c40a48979226225a42fc91310bd206648e88188fff24743ff489f923a227a439c92910e503de49480f690c724a443145e991c217a2461c8df0bd1230646e85e8917f236c2f4456d918615b244dc8c50ad921ce45f856c90e3231c2b64819918215b224fc89b093d0e1e43983868fff21c41c340f7903203da003c7ff000d4f660d293ea80bb01749ec54358b4a4d4a9e4c06327910d36211834ca667080c999534b8f524d2a109c61704254e7e3d3939ea683018c9a05069806641a297ac42125e94a3e1f1928ea5ff1e9c97f52c988424b22485c42112154bb621092eca5c301cc97052eb8ca24baa412c1a51049040e0d481028e9b1ea43a64255840a09523e4c7a70f911f363d387cc8f9f1e9c3e741b7834a06da0dcc1a5037106fe0d281be844b080411242238402088a10fc201043d088610082208883108422046898f561a2222ec42308b90b9610382e48a2f109c28b421d840208720e6c1a70399074e0d381d28397069c0e5526587764992221c421088510fe210843e867b01cc19e54058cb250129efc06f27bd02d63d380b4a54301dc95052c188424b0211dc0250bf208eaa19c50b0aa550c60a68024a85f019c97bc18f01150d0e0c792f6845b18f40ff8343045950b60348203053208ea143c4a30b150a06140838d050d50ae2b984e0a8531b3c39b54278dbe1992a12c03f09214b4e2b7857309b9113e31d844f25a64e32a11c62927c549ce1f4927290ef01a49e8484990ee2122445c067010920fe2b88552889f07fc20d883f111608b4227831d0a8205c2198c331074d508606582cd26da0b4c04b872705094cb60ff92e9051a4cb2997c1ff051a1bac997541fa65619a2a0ec63b26e5506e0348088a56f4d1c1a1d32b0cd50cf61018343256d08e6101833d0cb608e29e8c20327a1506646688ab923a22aa9c4c7430b16040428b45318a624e22a0bc1ff052608aa21ac419086950560ff822ca7cf07fc31e93e6a53f080c94f541381820092992c1ff26494a7e19d929ea82302542c5540f8c2218dc3758668a7a3196c9e8540d8d0a162aa05d297271923ae34186a2902723ac40954098dea19a2a03c4d50b15501621180750aa21172a01c0490885245e3c093f691df1c5c33e44e3922e23ba26fc4df0af6138aa00c6190a361d5a487c32310d24d1a47cc90f11f14ffe12f861509624f829fec6bb11ff212443b88fe90df24a44378386a7f70f9c3f78412a78f07fc9e353f986424f229fbc203253d4fd69f7819691b31dbc46c8848a7e71e041a5453f8316022a29dc53b0ae214fa9f8c03b01154fbe01d8088a7db1e042ac4445884211129f5c5a703714fa62c0857b0aa5216642c883ea7cf0c8411653e58b02154a9f1c421008a110a183c2890d750bf618382fd074d4d1e0ff9346a7c31a0434e41cf839e4db29efc29925b54f7619983a6901b203444553db8c821aea9ecc64108994f5e0ae819aa7ab1dc430449158b8e1f4223fc47f0cf9236643b8910910f245c46c85e8847b080c11e48019002221a486c91512194f4e0ff8055268f191c9a353d1867a08f29e7c419005a10d2967c18d259d4f3612983a6a79707fc323832704594f260ff864904594f1e145822aa78b0fcc2e58562901b2454406807e84db09dc13683a6a77f223c9df8664a78717f436d53c18c1a19aa9ded3bd0cd54efe46488e8a77b4c644715325851a08aa2adc42309024c922acc5590af2156a9ddc50b0aad4ee601f8088a4bf108492f481b864e206a9dbc6450a86113a9dad38d00ae23a403f8811919220421a6c65900d611721a5c34b07260d329d9c03926d14c2e0fe930a903707fc40d53b182e2003404353af83fe0c8c116932b0cd94eb6006800902d523ee004816c903718f402f822c863723ec40d431786360e2c18b53ab8b8211442a953a98b464e9e2dc85daa53f01dc94f53a582ae17142ab53a38242169c29c53a18a02)) (q (ReplayFast.packedGroup 6 0x1fdc80e8e431a960f8c69c80bb0d6a57ecaa78d60abf716dc1ef876d2bf558562d295e6ac270ef41b68410ac2301bc11b560fa7ee137ab06d405265e0d1aae7d5cf123d582e1ef85b70f815826251809aac0f047c0db56058d2a13bc482554b8c5608821dbc3b72a961d5441389252bb54f0e2fb93c2ac0716743da5601a71e1ed2affc2b52b0957f61de8410abf705243e18831038d55eeabd8c4cabf30dbc20855f78b8e4bfaafac073046d57ce047841107c60b3aaf8c7f52ad157263fc95c8abdf168c9d055ed8b46553aaf5c7eb254557a625c85670ba5579e3f895e58b7a1772af1c3c1020a06daaf0c3c10821577e1f182c90825577612182b504cd576e34d859d0f6d57662de87e90bb9575e2ce9300abab1694ad255d385b257463aa9566a5bf1f9c36692deab9f22b4290537f84624dfa34fc6a10d3e1822ae6c3d30f7d572e3f995c98a021782a4fc3e1293d50e61b99438aaeb1fd4aba55c780ca022aae2c3b50eaa1eca654cca91899570e45b8548aadf241438385672ade240aae0c6b526054fee16593fa995332a4adfc1e31a0956f635a87c0ab770b6c18a55b9923220a40e355b790e2248aadad2810f6556ce200926f0f6956c6aa184b297630ca45d887beab5f049c29c55ab8b4a56aaad6c695096556ae4129243008202a40888024aacf0ed4ab387b2ab5318b422155a78b4a490aad2c5bb2b4714042ed55a18b7a176aacfc50f0205567641388b0ab370dcc2064e41850636a6acb827c995355ec6d48e41077e1fdc65483e71c8532a6abd8da91c82309e3fb8ca9184e56662d2957e9c833904ac4c3e70fd65622acad24b0f5d56261df8e4386e61042720c1e51c8536a6ac48e412b2a4a3c3ea8da8ab2f18ac1114e3b823e0c526d4c5b707be07946d486b5057638ec2799570ab2b0dccabd5557877e0b14aab55938a161552720d5891c8255eaac8c4590c1139060f28e412b1f0b2cac6c7f52b170dcc0475589ab06075c5e05587824e0c52ac2c6b5120954be28b952eaa7717bca9d55838b4a56063fb957f8b761772abec4f3260555ee0ee8b28aadb1694ab65579924623142e955778fee55d61b7808eaae701d495855718d2a241648287c0aadf227c25c556d8ff24e82ab5c5bf24c121d63b682d910e955a61f083690821559e94a82f6aacb0c64ab1c39b04fd55862858534aabf0e5413f555d825a490aaadc87112615566456851c90eb21d43e1555787c6104aaaac5a528cd554e3b687beaaa31fdcaa3554f8b721772aa6d4f30965552e1d88597014e552608781b0aa8f168c2ee55458362208e4518822916f22dc4985543914a248aaa0c27d2a7f093c351553d809250faa9dc5fd0d4554e6023821caa6f1a6c85455358b4a23c2888c5a5037940761f08367082140461f4833105594036888901100c601848065011a222407402f9010a223014c02a8057222154ce3129531807a0882a2bc48728ad21aea7582ef10d554be0208139034a06d42c5525380da494aa96c649045554ae07d82e4854301bc15055298b8a158aa93c63d00aa5124a0a82d907aa0e1e14b8857070d549631e86130dfe19a2464c5bd0f99186628d861890d323241908868a76301bc9d85523902223a4a90c63d0cd5547e0e18c48aa3b21bc4258266aa371c5433e551980860882a8bc62f043d11fe311847ea9fb18c4a7e54f1808e53c2a8ac5c524a11d163a282e4aa27011c317830f0445544645a8544aa1f0114220550d8c26537aa85c6312a13012c96646878d0e0952a83c02d00fd541630986370dd6533ca6f55038c6e19aaa80c0f9061204daa7fc30b044553f60258444a9f70a4ca2454f984de0e9aa7bc47d27c551de31b9476a9eb188c24493e2a8b30124a2c54f39146226aa03c4d1280d4c963219324a9e31894a77c309044553ae17794eaa9db187421954eb8c360852a74c72f091219f2a73c64f0cf9539616d8348a9c70854435c86b06b9538613583a6a9bf00bc12d9314a9bb118c03093bca9b722b42b654d98c5e088aa66c03708c6533410a54d785b60fa41a454d58ade155aa69c3c3250d53460a88102a98300f403494c0a99f20d4a4a54cd906a23949c6536b8a164daaa65c5790bb52226444880304295326a3a8668a987117ca6154c785da4c2c435835ea98b4a443e054c38c3a4c5494c8434a983194431294bf847a4b941119273044152f63188222a9770efc20694b9872a0a0aa5bc48f296b1cbc33e54b3807e122c04454b18c620882a57c273044152b6033818f010952ae033818b010952a62e08552a94f01ac2438088a94b17242b1544f8c7a513aa51c64900c60a34448540b8c22502ca2242a18542195c95a53b185424ec2a32d46522195146a289444a9430fac1a4549f86ce1032a4ec3e1081d526e16d8310a933196c9725497a52e1792a4ac8e50cc9524e3b0875f2599524614786baa91f187c475548d8a664b322fac5f50d45522e94b8664a9130f9420954878af214daa42c3e52711520e255930ea9030a24167547f87da0e9aa3ec6290d4551ee30686f30cc94f9e02f93e6a8f3168c29b544fa8961bfca275477889a1ba49df547591c651ce98c9340a77b18ec2268611277951c62e59250a8df1844335546d8c1e19aaa22c0312889186630c8434a8d700fca34c6230885519e1e09242a8bb0f940e550aba8ba) (q (ReplayFast.packedGroup 6 0xfc7a592b91ef939f61d083971cd63a0407592b91d0923b61c783a105060a241cb82a91cfa3aac34086e51d8a39ac07588d51d0a23b495c88f527b63a02762c03d1d83039c7504eab9d2200f47994e7d8c2a009c12e9315106620dc47a88611cfa3b047624e7d8c2a10a434086e50d76235434e86412c963d2a739ce7d009600fc7394e7d9cfa00f479448fd946e1ff401388fd1e5e3aac30b9315106623d41d08397051203c40718eb51d8a4ae434086e50d76190475848fd87420e5c51b82a9051206a40d592cb01e2038c75a8ec51d924ae434086e51d62190402b86bb089a223c47e4ec99d5a11947568eb108de132475a4eab81c63a8251bca371d9206ac0d380d11d56032c7374eab81c628de1c783a105061ff451b8eab1e5e3b32768c05526493b361c783a105063b32764c38f07420a0c3fe8a371d563cbc7648ecd834a069c7918e9b051e2f3c0eb8c5a9d931ff401f838f07420a0c51b8eab1e5e06ac0d38ec9042620dc43088d501a2032c76f4ec9807e3b047944eab9e5e3b140d28bb71d563c440248ec11f293aae0d78ec4946f1ff41c783a1050606a40d281ab2596011c51b8f951d8a3c44258825f147f06bc5ec4a37835606a496587fd007a0e3c1d082830d021b9451f8ead1cd6185451b8ea325ca18d432e86511d623af423280571d5651dc75a4a3f84be28fc760c4b119a128fe0718e7c946f0a34321805527fa08aa3fec38f07420a0c7a187fd071e0e8414181a90afe0e5c0d58eeb1e5e28fc51b82a5040600942108ec11e963b6476286e51492592475e872b1da21f3c52687bb0f5a3b343c48ec89db30694051898a9d833cbc0d2898b01463b0251bcf2f146d08ee101823a946f28dc7918589035215fc0d58ed90406009479ec42309c93cbe79796511d813cbe12d825f1e5d3b6676c828f05163d3a76cc5890afe15dc2c28ed9051a4b12791c1ab034e032a775c38f07420a0c7b38f231d4d1ff61c783a105061ff47b38ea71dd63c8e7918261035206ac51f84b11f7a3d62775c38f07420a0c7a147fd871e0e841418f43072e0e3c1d082831f1a1ff41518eeb035206ac7cf825f1f2228dc0128421147e12c479e828b1dbd3e7e7518e9b1d420a2c12e8a369f233bac12f838f07420a0c4fb4f43835206ac7c847fd9dd60e3c1d082831f1a135c26681a903563ea412f8a3f1e9612bc21092cb1e863e7c01291470c92018c2f98213088620cc22f87fc9f5313340d481ab1f523a8412e8a3f1e963ef621089f700493ea626681a90356080496580251e9628627c8c221040217c40124a3f835206ac51f8a4100493d2e7a584af09563ab27a5ceb509623e0a775c38f07420a0c0d481ab1d823bac01282011e5e096c4fb4eeb871e0e841418f8d1e963b0421084231f223ea4018864900c65934797825b0c3a290498a84ad10663ef492d93c7099a3baa7c6c1a90356080c01285f11f1a3b04a6782211e5d533e12d89f89f1b1084211964f04ba185c5208f8d1d5a3ac401b96551d7a1bd431d8463299e231ab2ac42104ba29047c68ead0956595c75a4f8d84ba108401784b1095e3e0cb2a8f8d2caf1c5434a8a48acab097421184211efa185c37a863b118e594e41a88e50ccd593e2f884212ca6097c52084b104423ca2b24c38f07420a0c76086611d4e3b1439b96492c9d594e1108ea0ac9f3b14760860d071e0e841418ea703520e5c0d58ea3054a0a3451b825d1d42080496580251d5a108c7588a3980c6118c48e4a37835206ac51c8a370049592630686dd035206ac101802508423ab4b2796492ca30974750564f835606a431b82031d560094b26c5f104413aae0d581a925963ab4013803d008e39ac74e8471289a19a428d88e91d922044317964d030e087c755564d80fe035c02b8e9b2c971324758564988463ac423184ff147958de0fd9636843f0c2c10f56478c52189c29a5645840a080c15140998b4e0264048858b072206f2b21c16102ca0092b20c3eb0b8a059c2b1563f8b5a16bc719563d87d605540e5563b8b8a055c0e656398b8a055c2b142698b0215ec2ab426584d20de4132563783e207945d4563583e2265aadbc7e32b6d58ce2cc87550f6e4c9cb195245a48a19a2b19c5090a4158c608f8316ac5f17f43b142258c5e0892b16c5c108b61392155c7790b861f32153c2ab072a0a9ab15c5c102a2155ab14c12127b1581e1e29606ac4f1f9c3bc939ea6031644abc9300ac4b1fb4626c6cd189956deadb87b4ac4704f405b81c6ab7f048429b4ca982b6066a626c3f10f9d309e2d2926c984b24b43df4beb97d656fc6264beb989a2fac6138ca92b920f04612557b87ce1fc4b094ca9995231345f5957b184b075c612557b989a57246134ca999523134abd8c270b4a490c088811d2a6a0dcc3fb954f203a02c4009808902ea066ab10c09d036d587e12182b311c156063aa82f69a73144c0814beb989a2fac613c1e51a312fae36e957b189a32a469c8c270fe212f4b0a86970bc202cc35492a3099a075c6118beb014a02ec8334c27ab02309ab0ed5dd052e214c425561b8fee553aac0cca9189a1b74abd8d390d2e1f54b0d9580ac330f8cb0c561b8b4a02cc35481d7184602943fb90a8ac330f04b0bc3732c2d57861b995e0ac2f1fdc2084d65855e50e26b0c3c10fa6390a69cc1d717ae0f042d296151aca) (ReplayFast.packedGroup 6 0x5a1635780b4a95f010ca5748d3878a234ab41c69509e6492cb01c6952c055a06093853aacff01d4012567da962088401e849a846718243ba8233068d59ee1cd8284acf31d44443567785020a1412582d28eeb1dd43bf8608aceb029413356738d821b1c30454a185b65282b38c3c5248559be2e084e0acdb0f0c163821b049609fab35c4510ab11b0e36186c90c1157fe1ee95fea83b1184a0e48898c362222751c63d1d4502660d28098a99b1874a66540b88ce502aa27c46d289d4ef623193bc9d931d8476455bd87ba56f2b2bc5a72cad49ee2d6927aa78f18dc9e3565d8c1e39f2971c61b25c53b6602b8ed89d630ed4758562b8a2658aaa7dc50b2b7d38ee1e28e3aa9d3188ca7441a380aa53ea07bc1a301ed127e20e849eabb716dcb2e555387b2554a3bbc5c70eed4ff603593fca9db00dca76552d80c654b2ae2c5992b8911fe327847e8c3300d430c555d8772576a469c5a72ab9018603088d2acd30f94a045667878206ea182c5c92cb103ee18280faa7b718b49ed54b1809652c2a35c48d28d54cbe03b932eaccb0f94b1c56638b7e1772b30d243037a0244955565f825606fa764c2db025a3b22b2ec3df0f7d554e2d99552acb716f41f687ccacb30fbc06481d2acaf04b4b2ac7610a7156ae1e395aaaca315d40df564f8ef60d2275ccebb1d72162ab26c16728c5592e5f583f329fd592627085730bb159162e583f30f9956be3b095aeaa9705541f58344aa4b1b2c05a54ffa4a22faaa67c3c32ac60c4a3bbc6d50eee1f22a5acc1501463842a46c7790f3d51de3bc87c8847f01bc11f5449a8921382a2ac3f317d551463688608a8934db403884daa84f0fc436687caa83f1d6c30453d58eee4f521bec11726910cb61f9945486570cb41be832a81f703ec3a2540180aa51229fec48528bd4f6e024948ca78f1834a13534d80ce03e40c58170a5c70bcc10a4e91a83e08aa3fece911d124b8c3fe4fa98c3a3ea2971d2e326994d0e0ba8196a5c7002401c825a9123018c4484fa9806e3ea2444c61905e62222962c0370c3a4c527dec01926853ea621992992629224632488909cef1c8473b4f9f80aa24727cac61108653e4623e943e9f1b11542494f5980863d627c1c48309c13df60258f229ecf09e40594801900250027b0c15d032d1c8e39186511ced3d66315827b04413d3e7a781d903ce26ba7a7c99b03b62a7a7a1c1a5034e3d0a4f4c9d7130207cc4f44f4b892202227a1cf4313ae07bc4c04f4383ae078c4cd4f3386d608f2797c1a5034e26ac0eb89e49e531c8c30f94e69e4709d4aa54f1183863112775c32110d53b9631294b491b7236c2724edda4ba4c521d0c3a1071e06940d580af0166010c13f4ed988ca1132760c46d28a13af619d82369d6b53fc1118ea7861214e2751c60d0cd13a866868bc903b2315274ec5a107761ed274dc07725c53a161a2832119b539de30f867c9cd71de42a947fd84b61ff475380e1019e39dc0328edc8ffb03b407380db1cd6019474d45898c5200fc245844284b716247b083a1071e0e5c3fe8201040609f44fb8e8504b63a7479184cd05493a761018ea3072e591474d828b13f53a160d289830402028475047fd9db23d843fe803d1d823b643fe838f074200f413e8eb500763d84742825b1d393a161c783a11db21ff401e827d1ec206947428eb89d6b06940d38c4303ae2eda742c25b1e211ff60d481ab004a069c4df81a503ae26122c4c5890ffa3ad47428f612762034477247fd9ec203ac7b085891d0a4ec43fe4e859db216241018f61074206a41c781a503563af47758eb51d0a108c012803d04fa2edc785c0a319a13bae7758f609e13108c26d4ebd84ae3c2c75e8eeb81d63ae275eceb504b6451a758c10d2c653ab601d81968b133ab42c48f091ec23ca40758eb09d5b3c247b080eb1e123d843fec0df1d3516261c783a11d5a09f47848f610ffa03ac22485890afe3a8c7508f2f1d7a3bac26d4f2f88ce51d4a924f058c021aaa756ced90b1206a42bf81ab040200f4012842309ba3c240d581a92596080476c803d004a3c147b080eb1d5a3a8c230864900c606ac0d380cb05122242782c4231db20e3c0d28397034e3ac47be84ad1346277c0d781d503b23c144b18a9103221032794c3a1072e06ac0d380cb09ae0a92784ced90ffa06a40d283970356069c78482010c5600f40128223130a26fc0ea81d9128a491c5054f099d6a3b647b083a1071e09f48a3825b1e1206a40d589f713f20092784c1a500763c24788c1af176d3c2e01e8f429dd7187c341870d0d493b7e38686a29db33a447444ecd8c3e17d433e4ec986ca0c52762cfa308ca3e22755c4cd05453a460768f609d0b16242bf84da9d03108421184969cfb18e43354e7393ee02844c14e3f8f7638fa737c6510cf928fe390867c946f0c8c67548ed8dbe199a3fec7fd1ec1087e317821e842f085c21947fd9f921ff41c783a1050623b451b803b1d72097c73784b1147e3c2a737c03f1cde03ac7c14e6f899a034476f4a3791da28dc75c8e73099a03447374e7381d63a1251fc1a5147d28de07188ed146e035c74d4a3781e2133475a48fd8d2a351a479c8f3257e10ca476ca370ffa009c47e88ed1ce6097430b9315106620dc47a88611cfa3a4401f8f949cfb39cc30b825d05120e841cb86810dca1aec34e86411cfa)))) (q (q (ReplayFast.packedGroup 6 0x3400a8084b0131d74304580789e65702c02c04329b1600e2428554ae9b5d346725801803a003c05757ff808601041885735afe65cd405857fd89ca114428257fb875a099abfcc68509c95fde0048132afeb0c540238312afe7004c00480b0afe300e4a0d57ef878a5faabf6d7db007a0c42bf5c11f2a32581abf4c4b72a86575ab8cd7191a195e06bc082ac82e700e40b980889ca31a6c728425984b21ec2bf3c42909755c7e2e0971ead235a446ad82bf1c69583eb0782a6afcb189c35257e380e60a9abf0c2512c115f7e102820305495f76250936aafb70c44be08220afb318ac35247c38eda1f0abebc2db0ebe1d6c11953cd8f564f32beac6d30dae1822be9c16302be0092be8c0c92f9f0c14bbdd07900e60a8ab50c7a92d415d3e0208043062d41e6bbd82a88d0f15cc25196aa812f025c3434ff7ae9e3fdc06680d920f15f3645b8544af97144c2c557c98b9249f4b8557c78d6a3f82ac8c4e109be1284ac857c58b661db4aa985090286570aa8cd7c12a320c42be1d5d7271e5ec2be0c3110c5e0c52bdfc4a309c95c362e4970caf7b0f140948317008606dabddc07502e15ee644f88ab096a15a428e57b78772099c9c787b6af6b0c4c1d382090482098abd9c59d0d2a1edabd8c0a50d360992bd7ce3b0726584abd6c2432f2d5eae133951d10a215ac45284b8af53167c051956eaf4f1f4ca92579baf361ed2bd2c06d02d55e1e1f39786af471facb95574387ce5d0abd0c7eb2c251fbe1f387ef2c255e7e33d87a4852f0f7435a8296af3b0f94928579b8abe1f02bc8c3e52f215e663af875b2ce55e5e1dc955d271e59d2bcac3d507ba3832bc9c5c924c15e4605b9388af1f0f9cb7b578d87ca491ab80c4ff2e015e2e3fa82ceaf13160c2ba8536af0f1fbcb7b57858b9649f2ab7c4f305760f7435a956eaf074db4004934ead135a246865781a7ee13920a9c15328a55dfe43088e6846b582436b8025046a0ab2bbec06500d20a8abbdc6d7047a0a8a9bfc15926fd5de61cd830304fd5a56b4a8d0caabf557c2075777a59a542c022827cae4f0f0c10c9726aeeb0f9420857738cae1b6a7c1cf8309c95dc62bd976f8152026abb6c76125995dae19c9452aed3114c26f57678a221dcc3ad96c0aecb1a7cbb1c6890c115d8605a878f2d195d7e16d8344aebb13cc25c575b8b925d662b1806d24a15d5e1e18129015606dabaac08511ba00ec0db5753923242c69249552a0c7069c0e781ca9fef3fdc83180e521615d462b7857309c95d3e7fb8fed01a6409aba6c2bb1a615d2e22885c109b55ace01c8086aca31704b5954e18786538413983092ca15d26032974501095d1e03280892e8b002c065488ba75a222aba1c7eb08215c0e28b858aa8a3171c3bb94510f9d4f0e9e19702ae231ad434a84f3120a4c0c38385ab06f2240492888532e215d0618083a6adff17242b196ff24a15cfe1e1821902520c42b9ec2db0ef60d1ab9dc06702e10cae432832aae730f9c2085737874e01b49835735801a05c2b99c2a90546195cb98c06904795cbe8d691a90dbe46aab96c45f0cd55cae3bd9644ae5316ccade52af84964aba938c3ef24e159b6350966ca55f0fbc9575727815609f2b92c13d0ac55a2e2d3968aae47142cb2b57218b8a19ec27f84510932124401f808500ce0314b8fd43b0aa95c763f396f6ae130b6cb7492730f525c22b8dd71702e15c6659883571a014cf699e8756ae2f0b7407c8310ae2b0b74189571387360c62b88c0b7052d1e0e3c187d0ae1f1b2c3e852af8d9e4abab73c85109da5b9ab86c39305ba5c2e19c9250ae130b6c93983e90f5608cab83c157032d5c163b08127062d5c0e3298784a83f5b8ca0f8316acf70f0cb3d8310ae0319ec24c56ff829a0ce2a38c3f328e1094e1298688ad675acc2aa56fd88a2124ab7dc74f2dad5be61ca8284adef1b2cb7056f580ca01b40ca445782b6115c2ac56f389da5bc621584b6a84f081cb5c46cd858e092c1f886cd284e5ab432d9292addf055c18256ed86963a6c9f656eb8f56093c1d356e98786086c3af8312adcf10ac45284b6a863054ca1856e580ca0222a38c33928e15b8e10d875f062d567e0a6959e8673031419c56e18b8e1f3ab6fc19d27f34fe40cb56dd8a164e8ab6dc91b0f69504e0639412adb306a416e9270865f0a541c1832ead87030cb6156d78432048c18b56d584324d3ab69d36d00124da2b68c2850e4e09f2b67c5cb24c15b3608b812900494dbe1e2936ead970adc1608db6ad93195c03992e4ad8f09041d356c587360e3418956c3817a009279ec4251e7949fe2b1927f02e15b0616f874c9003200430c56bf86260c540238220ad7b1a5c6b556bb8b3a1684616468989421a22b5cc2dd00491e763af879cad6f234c71447338cf61ccab5ac2bd19ad5ace2c084daad5b0a94b5682a8ad63011424d56aba4865aac0de56af87a20f3464a56a3879e5a8ab56c06f04795aae02080b0ad530f14b53c1bd248601049b456a58fce5492b51c3cd1b295a8616f83a6ad3f10842118490ad3b59ec18c569b874e4a2412786089e131094784568f87865a3aa70c3c305f65382b4cc04525995a5e00d8170ad2b0adc6725693a4ba0842b48c2c1057a35f2b47c27f05f60e9ab46c5cb07e61f42b45c12d037d5a261608d30acc3169cb3056758d3659d2b43c7e72545) (ReplayFast.packedGroup 6 0x62ee1c9838906310e8601d831884b70e8412d4a398c2228e2c5cc06b007a0222c5bc0a501422eaac5ac03d2dc951fe3d382db28fd62ce0f88c04b163048c0898338ad3b0f0c02280492d39627e0f789829113627c8d7919721ba222489c5713a6b60a0413f80412e2562be0ab8554b15b0af462158ab81462f52c53ccc9314d62a6960830b0a755ae694496b9074d629e66e82b319996296147828b22f9628e14991acb143312c15b8c44b13f4684814846f232d62760fd81e51895626e8d4902908d64672c4cd61f193927164ef95d71389625e2788d12b12b17345be5893837e0094c48c5710205623e2c084e499930af415b8cc8b11b16b42a257bf8aa25efcb21569780265a5ac43cb3b31072d3cb0f8b78b0ff0f140b89735022e06dac04c015001204e2aeec5b50292071a3acc75930112136aee884d2b7961f63ea95bcb0f70ed4c035871a5520672c29c369011d09b61369488b05356f4c03d2912c055e9694887b4ac5f189c61fd62f0d450a861508c3f16b15d366e781e319115d160ac8231069554e69cb9539036d0a861508373187e61fab9cc3b52af953ee2d394fa920b169c0de42a1920a0a84b95c3c12e713ef6c298fbd0c115c460329745010d5c2e036816ca56b01cc95a431f863e0e9ab44d26f2f49597e01c819c987f0a8461f94892d12597c8d956919a0233d41a98d0cacbf0a8461f94891a621f8c68651678b4e14da1c3c243070d30fe61f9166ac3b02ac08e81b6aa930fccb9582ab02e10c7e1a0831e987f241415083c12eea0dbc136d64507825dd41f985cb0ac60cfcbac93af016a06943d3831f074e025c13681b705564b3a150c2a1187d420e9888ff101ce409a7f7d08301d203bc7f75167a2ce2412841d08301c240da4d5c9ab03de2a6a150c2a1120a0f9c1df988f08214d9e0c78562a63b602cb9d52ff807a0212937c01b002a032a7decfbd003e032a8b3d82d05a5442626b84cd092130762e384c725fd0c7e07f874885436234750890530f66234b2280b5183a0dc4482987b311a172c930831f25460a8261fcd0d03de2f2260ec3f30b96069c3d393af24c2158c04b814d24dd0c7e6ad81ef17bd0a8661f86970772241475080b5275e0a8405b86af2d220b448848c1d17e6303cb5187e304863dbc8c99167063e0e1a884c1ef014237b48848da2987f38d40f78c3ea4df0f249b347498e920b92884c24307aa5872482c9051a650ece1d9859b2a912e3e0879108920b2e3c5608904a4b3189c3b14b8fa54a34c448282c1075e601a482c9051a192d666868ac183c6315255ed2592aa5297e1d783532b8a49bc98e4905b10e61c4aab8d3114be2414c1483730faa61f455e86b5057613cc2ce86952ade55f438380cf06f24952482c7d506ce0d84c3e974d0d6a0f7455e84f30d2a55f448283b50b6e322255eccaf03ba2e3a52fcd31310e61c4aab83bf07ca104c1578369311e0dccc1483e506a20efc52f8abd06de362255ec3e50faa5c441b78dd494bf1f541da988305b22af45ac8a5f14b66104c188dad1b66597c08c85c52e152af616c87d52e222e3c55e8ac13082391c2e4965f02325c2ac47c37330f55c969af85c92e49621ec388d31077e10441f2955730fe623cc4396670faa33d46728d271a42581c2cc8695013a55baac3c7612b0d623eaab808f055e0ed4c03c7d519ca601c69058838faa3654c038dfcb0e361c41b9808f31060b3c1f184110782621ac46d883310d622e33087a4b1134e3c13258879792075c62a588598f2075c5f95883b0e20dccc414875848621d2c41d86f011d61c6c38987eb10305249af587f9662077462a587d98f207745ac5871b0e261ee59881e9179161e60ad8065033561de08f96072c2661d61c99518b0e700e40c95871a91261be95282ceacbf169c1e380ab2cbd61b695282d29c870f94721586b87ca52923e1c3d90f8561a61df9568b06f1e040b6554b87c260da122d54b053258f204fc245013e099a0b3c1670609619e6c483531b2901e622d8078b0cb0ebc3da5863808a4da2c30c7730a22154ac2fc7730efa1a7ac2ec5a726d5616ebf996b282a70ce40a98024a6471964991548987825222bfec755196d59be1da87b68f631704bfe966e85d302ac0df426392361ec494e87ff05d2098ab5ec7810f3d394672886952d7939467288d7cb0b313343e75857899a4ebac2ac62b0d45614e00e8017019561463bd87d0b09f1facab4584dafa60d22c25c04102611d2e3a5851305c90bd616c82f48e6b1b3c39a542b8ade50aac24c3e92525611e24280868a2b14543a65845803600340575843803602bac20c7550b320434ab347c38b661f0ac1fc451093160f639e84cd0e696066c0c9264b0770ed4b0158398f021e8ac1bc369081d4a6e1f2929aab370f94acd5835807202bac19c6952add60c60a1935e85c30b841a4582f8eda21fac16c0b5053a4eba3c1c3ed0f0560ae3278608b0535e546ca83d91b71609e1f6877b053f1fac3e64097853e025a43ac3d50d6a16cc43a535f87b21db49af9552b04b09f4315981ea50f092c943982384fe010cc10c625044560663b29818b03f00f411156ed8f020574b76581d8c4a0a02c0dc1632c1960663a7879eb02f17049dd5815821e5602c09c75d0f4957462d0810f2ba1604602594bcb01f0b241f1840eb01b0f8c162840eb017)) (q (ReplayFast.packedGroup 6 0x172439284e10942137c38f960f0d561d7c31587a12daa50140e5560f85f61724343870f30fe4b2439287270e3e5e741b2960f31dd61fe38785c90e4a1384250871f0d5618a424d468785f61724c3f8686b1271e84c43d405039961febce92a505995aa6a8596a90eb61d7c304800f25995aa62e49712a1071a6c84d46878d0e420aa14c39324a11a1e17d94290e321cac27f87f52d524a941e285c930fe3a6c34384e4b0ff6354c5394f8b09b57343df8cfb07aa3372a14c7f52852630ab5fc4a309b950a6b5482fb0b920f14b5f94290fea629c8d0974fa052036485956bf8cee1e4c38996bf1e7a0b7cc6c5713a4a25b561c9838906255936950964d265d4f969f284e4ad530dc43fa87d3254a5aa2b45d8a72d155aa60fd81f7310d5a2ec4b91a0a9f30a9c8d69029232e46a4859915d269711c41498cde9473006c00680b089b30b7c9a544d1b1524d7217dc7f531860bec38d94f909b21c3c1e1956314725e64c4e80bf018a1342ab1c20131d553e626c82fb0e361b04363870f06e21e3c3ca9355312a0f0ca7c839504fe080410d83092ce215c4b60874d0c1153e6bab81a5078653e413f82812aca0e8c1028117036a5f22a70c3c304fe5b54141535d87865c4a26cc7f509b258dcc68989489b30bec38d871931ae1fd426c82fb0e36135c38998d130fe0bec26b87190e26126226cc7f509b2234cc6144d989b21fd41b8989489b30bec26c871b09ae1c4c3fa837106ca1e3cb8096a8a68b533c960853aa4c715f42c384da928b0ef49a242fb85f625143fa88d324c64d5287dd0fb035e4262611c4f109ee308a806c3c52d152c6e10082052da12c0e05782192ac65ffa4a2c37105f6234c3fa9354911311c48f342fb8fea2c0c17d98df31290bee58187f5128a0bea268d757319d0bee17d87310b923c2406280bf1606222439687f509a24d54c6a83c32eae633ca138b1b0622625c9ae96cc96370f0c1398b1a96071fd41b8989511120bec3ca83710e621fd42e48f09018a02fc9aa83c32eae509c806831916065b329aed04b241e63cc8f3500d834e53840e4989285f7638c17d4a3983f6282a4a2c19d023e630a17dc7f5312a1fd417d93548e9b25140fc8a0a85f72224bab82fb0e9a1cac26898d509921c9406280bf01921fd4c26878726ba5d3c05f80c91472080c806584db19e5d3ec78974e8e9b03242e482fb0fea22242688f090e9a63d2806d61107d6613258dc30f036d1d3606280bf0ce21e343c9871f299e0864c678b1a85f71fd4c4a87990f2a1e3c1b287f51112134406480c5046e63d439284c926aa069c1e197570bfa0bec1848117050209fc0da839507460814be442fb8cbe03240d383c32ce206dcab2857104de080410d82fb29f21d3434481c90c124034c7898dab1eb1cdc96498eeb1e711c45075893840209ccc4958f194160adc4ff58efb12e468482591e7241e11c4c604a3983ee2ca4c4d80ed147153e61e182fb061259c40db857529f163b6b669242b1cb63948f88465240563ae102827eb1d3639481f98e788c6411ac72c46b08e2478a444c88931c71fd4c7158adb15a312ac71d8d13185638608f819cb1bf067408f9636a31318ac35548898fea134444491890e621cac264989530ff0324c53974fa052462cc4d8189165146263fa91893129468eba79368a313134444498d50fea172406480bf018a3c2416698a730fe625c81391a3231246540c48471165161fe3c998d72f7a633a444c7f509a20d943c7879911121cc426584c9312a5aa606480bf018a629cb0893550bfa5aa42b8855330fe4034c6d48898fea2224c4a58dda6d206da444c7990f2a1fd426885c9019202fc0628f09059a629c39b98d725923c141e296cd036e4da47ac80271111624e1e296cd284e624ac6dd1a9233a4ef48cb58d98ce219dc3c9871f2d7e081c1cd9762a9a3144ca6858d781663fb2c4bc4f7312d6356960843f25ea18b418b58d38c421894189577983ee07c45774a39a03e414c823903f1472413a2fec5fd08815c0e61080a31c4922ee45d87b2ad3b16542c8858f185113462689700a843012cb4e535d87865de2988c1f103ca2e8a58dc3c3017e509cb7483150266145458d44d189a2420e3fa98c296374d74099839500425d92268c4d10e5a01c421184ff2106508424d87f5078a2c6c06480c1058e509cbf5989496370f1458d9310a84313fc396842300e2420c3fa83710f2a126c98880c931294c461e2950b259a50842f980bf2d9a5c3418c50838bfa126a485c1f703ca2c222fec3c50252135602281b689a3135426884ff0b9a242c33d849b0e6e18a43fe85fd25993fb6841931101d203cc7f642dd85ba5c0a2fec45109fe003433d849b0c5216a4c698391078617f42c558d3801a16a4b81804b0092634c3ca8318b1a70034024804b0b520c44b81c39f05be5c0ac68c11f06e20672c67c3c5284e0c5418982012d99242ec6784ff0cf61cdc485849ab19f04a41e284ff0cf61cdc24d9699036d63360518ba49e0b17cc78254d185ba5342c65c03f08854d6e140827f26b60e6cbff58c9a5826322c54c3093151632629b830f0a69631e0058009019563160fd81f11829630e0fd81f1177d630666f82b71a0962fe2e3968d07e650142b1569b87865a6ac5ed1ff241e11ac825556587865592b4cc6292d3117f635585fd0a2d) (q (ReplayFast.packedGroup 6 0x47168e391c90f5a4712695cd2b23a945368a591530dc24532aafc6f9242d4a762329142a5331eb490b4d739ae61a6c724524183e22eca91fd775011e0efc16751d989ee13c471e5157b0124fba758c3bd2daa103a756d77517d5245e48b932e9a5747743d691d899c3460c3d6917e8bdb3ab4a0d40a78c46187c33b86250cf217b42f787910f1219343c68661014d334e00a97f68e0b0efcaaf44e988ca06049069405226510de8a9923523ba00dca759299086d029e05384e889eb2f2c0ed8c5689d3334c68d84f51a6213a43828d1b1a6213a467087ad0a0a4852670c5052421334e27a8695245a48a48a591d50faa1f841778d3319ea0f9cafe4b2d8fc20a8227acd231a26348427a87e10e0b141490b40a7965a5c4c758973d014e33c46918d1f0eaa48a434b8cd1077e555cb0b8ce107ce349436d87d50d6a4902053d73d26f2139cb899439055e167469583e7097a585420886af07520efcbb48d2919e62f146698695014e1c14481881f253a246c0d8826505e65eca695d73d2ed234a46958cf30d2a1f548ef915705de48fa758cd131a2a3ac4b9d97658f0a55ac5f5573b87ce55ecb0a841119de2f041df83b7199d3ac6b328bea965b2cb468d8d130d2a5c4c68a8eb11a2e1de468e87d524593ac65948eb119de0ef4b6a8410965b5c4cbb297691a522cb434a91d5245a1f540bf8189030a34ac895975f22021dec3bc80f92e755da62159762aecb2cac046807d2ebd5d8e8fb91fb0f5a47cabafd05120b21eb482a573dadaa584ab89c5a30a6a15e42ee44c5871a0e2433c84bf09921314bc082ad0f024cbab82c3e106d21032b62c5a3249d5b061b987f52f3d591e0058009010661c2a06d6470d461eaca0656bb85b260c2b54c4fd26195a661f785cb275e158c0a696c2acaf4a94b1b564d86a61002ae7d5c50eaa573a96dc06f25b558361ef81c6abbb0d94b9e55bf86da5ebaadbc5a72b7d0f5e1eb95dcab3f0f04bba5565822a567aab1c5932d753b261e28ec8a9f3168cb3152e380664b8a369c0c12fc1094e3698252889f018c22754d1875e56daa1dc0752c19509e1e296cd284e0c62a10c3d91b1d4fb63c085529b330f4c1e783cd1b314d762f885ff0d554d6e81f846d209d4d2e90a91f708de4152857d34b215e432c14690b2a6976294c51915ca68b05749f652af8b5e16c462c50c38f0a1e827f5cc8f2aa6329a79ec3712e092c6e08994d08e4f18b4966470f80e64df2363c10503251b067fb80d701a2037c7f846878afa161c27045158b821552286d3db2d89136607880eb1fd504bec71812e89a315e4c4744cf80ea11721bec65d0c110c3e103830e825f04bc3fa9894861f0e6c16f976285f70cf42a9412f825e1c6c286870f0e321c4c17d830f06fa1d8426792d9299e1a1c969943b3191133e3b0871b0e1e1344c54975e86fb0bec286812f061e1fd438d86cf0e260df426798d52695133e09787130e360df417d850d061e0f0c38795630b92108cbcc989286fb0bec286812f061e1c6c1e1870f2ac61b0436387190e2617243ca878f06fa50ec26e97232d821094b4c860886fb108c17d812f06e21e3c1b287950a1a0c3c38d83c30e1e558c38985c92e465a64b3982df2ece1454bdd81cc861f1c6c1e1870f2ac61c6438985c9034e5c0424d84551d02133cbcc837d299e086cb3987a905be0c54298830e86fb1c6c1e1870f2ac65e643c7830f08721364b39430fa8420f0ca85935d04fe0df4ab2412f85f6143458d830f0e4e1cb439882c709be04bcb2690c331aa3cf2861c4df2c9a04bc3ca97231e7b625c861430f85f6143458d85c91e7a0f0cb549765061e04bc3b092d90e4a533cab193450432049c096925128a60e541f597bf05065a5c581430fad52143417d85c92eca4abc58d87f531aa0c3c9a5d34b2352465c81490b3233a01449de430f8b9a0bec2868b1b2d524abcb2685c91e7a0f0c3fa976531aa5da439295632d325ddcb8984bf09ce164c0d387e70fa653e4b2b85af0ba6232c924984d0eca1e84b0798e126b616a4187819925ce3b9c06b8e8aaeef5d9c22c824ead331d7cb4c5769a55e63babb2cf3d07861cac33886770f1a1e4c38f84e12ac61604b60824eaebf04b4ab25723a8421102b54c3710fea583ab4cc21b0c65093e304824f2ec9583e0fd941f83ee2c9a58dc5c91e7a0f0c27f97690cf65c04270849b08a211542c084a10946507ca858b1b0e4e5aa43ca83652842509c18c92cf03992c6e39b97231635507e3b0960f30fd2c6e35083c32d32542c9668b1b0092507ab91c6a107861e543c796c10d3e0804103820516360c64bbb812d30014d6e1e1935aa6976304909d8e52cfd430e909920f2186412c8ba934b23cd5c4e16d83eb30365d7ab3fd03f31ce413ab2bcce9056e3442343c5c9310d1436343871b0d9e1c643fa850d2d151a1e34387610fea14342e482fb025e1cacb2b92d9310e13942c0857331925c4ab2bc12f0b920dc4b3f84e50b02595c9aa567f86e24d543b0812d201a5c8c29d97f329ee59f62f5845c825f172479e876109c2137c2c08573094661fc29a812f02364adca2985f32cfd143634382fb0fea13fc2e487610cf6126422884552c1e61fc270849b08723a04b3e98c30ec20f14b2b83190a1a081cb39587f8b0215cc29c560f824e046c9c894528d0f0bec343987f0e1e) (ReplayFast.packedGroup 6 0x4e5a47fc63d1d2123ce1df82cb082523562b18bea90d70fccbd0429f87ce0a7a42cc5bf07ca158a382d89d16b11bde18598048a7f019c01d853e898b216490640598f1a131437b8059009200fc3c4879100960c5c0228009014e193422f867d0e0a53a4390828122a621ac830905d20660bbc12e8cca90d746cc07190a28e0b061c22f87050892501422e81990f0234ac5924705a0b248342349216830f41640c3910480b31bdc26287910f121e3402c88f3007600f438294570f020c5c29d88d523f6117c91a910522a634ac177851b1b7d1c1646a920c80b31bdc02c8039014e193422f867d0e5e1c8401e82810f121e4401d8317098a1e348a991b30e0a0bb4177910a8e0b332c12e922c80b3029c326845f0cfa1cbc390878d10b2016237bc0a70c9a117c33e878d0e0a1bdc4798721014e193422f867d0f1a1c1437b88f30e5e21ac02cc059241a132486680d723650166053864d0cfa1c5439786dd0f1a412482e903320be50142648681202e3ffc02c88ff122e408247fc28f0c8608ac47f949091e741648fd846f242d21ae22f844310b3416423291fa8e0b029c326845f0cfa1b7426287910f121e3437b886b11aa1c8438a94b7236648c41fc91b3245a48d442c915311e6097417787051d62332a42ccfd51fae54cca6082572306018c146932510b20b0a479d15304ba0bbc66694cf19d923568fd8461242d21ae3c694a724191c065028a0906a6280237bc45f014e110a262c7910f1a477221bc27329610d7e324933e822712c401888f311a9029e2748437014e188c30f86770c4a19e430587910f121e34896835f0226450c41c886d098a1bdc916870123551bde37b86fb236513168be84c5098e21ac8d986e5246121ae37086f923591316aaf91a082271934274835f28ae1e04b988679280a044c21b80a70cee18943c88789011a0b4c16a94a702ee131401384f9239a451c90a91271dd645d21afc35f0f1a1e2430f90e286bf1e3432687890f22182c33c86250cee187c31180a7086e13a4896913f106620e492d886d06be453401b8ce123aa48a404682d302ee0a24435952d063a5cc48bd4ce18f1a19343c487910c1619e4312861f0c46029c21b84e90cee44b489f883324b620e4436835f19c2477437091d705a619bc144952d22d133863c6864d0f121e4430586790c4a187c31180a7086e13a433b912d227e20cc92d883910da0d7c1698ce1051248d4a9686e122fe19bc9174ce18f1a189433b861f014e10dc274864d0f121e4430586790c4644b489f883324b620e4436835f229a00dc04682d302ee0a24435952d063a33828a6d14d0cde0b4c89b82892a590d7e8be91c523920d7c8a751c9a3ba1be48c551c5a46a1be48d7435f86be1eb48d9435f85de00dc37c808d02ee21ac1af831d05725cc4a969182a2fb452c91691d5245246ac17783fb06be05dc046513f8f1a1e243c8860b0c4a19dc30f8623014e10dc896913f2287450c8a591d5245200dca755143a286453e89c86f922a5450e01b92c504ba462ca7591aea27f1e343c487910c16189433b861f0c46029c21b912d05aa095c962915322961eb48a7512da38647ec8a191f323ee1b8437c86f705de47d48cb91e7098e478c16982d5225a095cb4944e98c46187c3c4878d09d25d8a896c289053654b48b744e98f1a1e4433c861f0c4610dc089913f0c4a1e2489684e926964a6423786f720b144b68a59051245200ac2329205280a44ac0c0886b063a0c849fb917a89d31e3430f87892ebe1e343c886790c3e188c21b8113227e18943c4846509d2438e871920c89d300b42329405098e453489686e109d248d4435831d1a5544b6896922f030221ac18e832127ee45f289fd1d52386477481c86e10dee11948eb91cd098e472a871d2050f5a48227d4c2f321c5358e2329038898b092c30f862527fa131c262828483d70fcc2b14113886e029c311861f0c4a19e43c887890c9a1e340898cef03d61e343c487910cf2189430f8623014e10dc68287e319fa0d4c8e291df227e1a5434b8fa883d719e43bd8d1d0cf21e040f58d16842f1acc46b41eb8cf2029c21b8d050eca0ebc3f185b32b9a24ac48d96031a25044e68282e70c161f8c08982171ac607aa594c92b12363a720f5cb2919fa0b6c18983c503d62f026b1c3571651085e8e291df227e1a5434b8037042d044e18b96d50be617c42f781132c62048c6b1831d17d658e4a3887849ac71f8c8e48d63245a1a5c0f98bd7180e0b6cb744d639bee0b6c91696e90d2e358a8e4c7e323921e0491686951be547262f985f1239216f45f583392c9547262f79764886f19dc33c8d1b0f1a1e2430f8623086e5d8a670d73119c110de21b842b0cee348a695d20d280a4fdc8998321230510de31286771a5610dc79e8d28886f1e343c487910c4a19dc30f80a71a564724687860b238e340c3bd82db2dd234d466c87d9245a1a6c21b51c786ae2cca695c67719ee471c3c4878d0f2219dc30f80a71a1e4994afe8d0306a634aaafec677014e343c3c687890f22187c3bd8d350fb257f41778d2aabfb18948a952658cee029c68786230f1214ec3b291c906a60d646818b330f021dec0908d2f1a6a2f2c2d987d924ca4a44ae651c78f1a1e2433b80a71a1e34a43aa91c71a060d4c8e4c78d0f121e4430f8d2aa38f1dec69a87d92469))))) (q (q (q (ReplayFast.packedGroup 6 0x15f422487650b06154c32287a7288e347468b88e30eda496c9e48cfd06763d1a448cfcb295e2242483c05d0dba19143b2844d0892106c145857d0b063e2c7e285531ee6184448386651e8e239447188832632018478e80731eea3f1436e866511ca1d943d38a0d1a3a345c3b387a3110e1c9438c8fcb0d023f327bac28b07460e442be83990aea140c24b92ff007a062c9218f0d0c323f3c31794d904421e8c3fa87250e623a84a7092509c8b39146884ee59a0a140c722c7d71a190176722805d0afa0e6414594ff099a3f32753c347262d3a1692d88e31a553916722805d089a11247e28f8b1f9a125c7428f4700c64ef2742c7ab0cde3d8c37a98551f95241e03189069c8b01743228765089a112414587ab0f5215f43d385831f8a3e2c2a98fcd092e184468186650f4228c469a8d2f11c618bc3b6925b266e4f247a34d03807a3e2c3088645051615d42c184150a6a3f3c33288e511c6220c98c917f00c23c3478e830920c122367a4876507320e7c7ba83470646340a14dc7ab0f4e0a6cbb9405d8892113456c805d11192c0e02394ee911b1d9414587a71fae1eec3738e45092e1e6c20a87a280bb2b643b286af089a1124446865f0bd61914145857d0b063e2c2a9861100ba2c0c7e586df0cca239447188832632018478e807306764b3c78686190f2a3f3a581c7ab0d45017644685eb0f561a8c3b2844d0f420a2c56c8fcb278e238c98c805d1dce23944418f8b0c2222342f587a9072215d41cf95131e1a5e2401a8763086612c475d9519012209cc9218b0295b311347e24935805a0624933488d8c8a1d94226844908360a2c2be85831f8a3e2c2a98611111a18ac3178fcb1f9e1b7c340873f0cca23944718887263207fc0308f470f424b8478e488d8c220a2c3d587a90f4e0804304888d0d463f2a446c6df0d0224d45758ad90ece4912226c44d111a18943d587a9040219ec33a8609002260847b18e8506de0e441cc840d1d0b28c41608a0a911b1cbc8a7844d1d0a189414587ab0f52080433a8609002208841398a311d4e22347728f1f8d2a2862772cfe11d8613340668eec9d4f1e9c56486951f9522462588eb8911b1abc35a85870afa3e0c9ef88911431113614587a7089a22348a7872f25d6347468d8d130d6a224634a88911e9922363128f1905160e8c1cc87a7111a4bac1528d1d1a361ad466f488d8c4a0a2c3d587a90402284c3388608889b3a143128f191f2e00b402b828b17d603b47b5914f0e5e3b947f086350c2a4a9422682cf111a09cc44191531d8d3a1674586250892161c2be848f1e3262d427248db8cea1822145ce8511b6417c326865130220b9c22f94fd05163a9ca788fd31d1623be7b98f47031223ba78cc64b2a353c467d28e8b08d23ee2753c5750b065952742ce85051648c48a18fa69d0b48c41458e8b08d63e9246dc28b246244fa145d231007a236cc109811051644147d3428b91b6604401e982107324ba4032857d00ce074c0348e851d4e0a2c78c4ea788c63f12742d23111b6604401e9821043a4ba403282731d0a118c77480cf1d7d3a168828f8e91b7117c46d808c85170e641d182a31e7e3b847ad828b1e21236e97480650afa006491887ab0b0e1ea410088db1d0a3e9c3128f1f0c113a16974806724623c6c0348f4100ca3b8c0bb82e70afa0e641cf90331d0a074c1a88321068a312405d930891b74ba40bb82e700ce01a446d8e851e8e21a478e4e85a462117c2ba8583220a3dcca7e84151d4d236e7428fc525d20194918845f0b0e15f431288da9d0b4ba4032857d00ce01a49188587267e3a1478fc64b09c93a161cc83a3054615f40e98ee91eca3d2478f828b1d0a0db40e198a09d0b3c7c7a48399073e3a147ba533f87320e8c974806500d20a8c00c87ab0f520804304862504363d9492398a6a5d300f422f8088a5333e947e28467204149961468ce6a46348c422f92c11f151a7634086df0d39336e7498e7507460e641528cdb1cf148c6917847108be62e4745522f9f8a48a6100862522f9336e1468cdaa42b00b4a41437d8f561ea4211837ca3af1eac9e085e50dba475c97491df8d463f828ebc7ab0d463da28e4c05726e547160239500a2ff118c30c4f6d8f561b7437a86a31d1d3c5e31e80551eb600b4308888f1eda19ac30888e511d2220c40893cf0c32453428c8eff02ee011c184813701f205f478b488f8c221ea4185862f0ec6146421a92972a41211e7a480551eca3f6c992884701c63afc447863129ee4d047d3517d8f561ea4211982a8087010c1399368a29f1ca48a751758f56161c1d2857d0aea3e6c7bf8423264500a6014846b24ce05dc22780cd00da3b9a8b4c7ab0f4e1b6c1448890a2a712c4219514f8f5609d4bec514d88e2541a476c60d11d9450e7e2846b1d1544fe7458fa508ca3e2a896cf8b08da3ee2750d6371d41442e3be8552a20b3e942318f8aa1c74d047d8506183164dc282fc7ab0f52080421086310c11244e21187ab0f52080448986090c6a1954a3792e91f2d41267f0940f1f25244e315862f122618f47a68f530dea5102489c91328da3f8a819c63b0c7a3d02810cfcb0b123ee280bcf471ec6512c7734fffa4ba4b12758c05b051623fa748c62d2d8904ce0999613027136fe3fa836f301d34ae3088463271933861e081b686030c04a9549178612) (ReplayFast.packedGroup 6 0x496c68a8ad91e7d3456146940091cf0a2ca0788e311ea3ee4207863700621b7c34088e70d7633a6144828d1d3639d2473c28b1f7200c436f940f081e035c47188f50c6e1a044734a1589923b6a473c2af07460e6435d84c925720a3474d8eda881f01747d2403180ba00c47d58f591d66453c7ae88e71d0618ac01e822307220e643d380d11dc610cc0328725316a02147da85031a2e0db420748e79eb23acc8a780e31eb900c691480311fb23d648a78ebf1eca038c4478e8c8063131c018914f1f95223e24298b88063223c01888db1f95223e14583a3073208047c98f971eb618ac1be8f3f054a0a344878cdf00aa121473f403185160804018888f209218ac1be8912911f184414595031ed500c6914842305161eac2c383a50afa15d410088e71ed23d643158ea906fa4c8c0188f3b08661c943cd888f0f45239e471925b0402239c7f0862b06fa3d44a2584c91de1239e47384331f95239e21187a90402239c32c869f1f95239e37588e710b6238c92d825707460e643d38ccf054a28547aa922b051a1c9467482c30fb23fa2667c3a307322b6695c8e9a942b0e8c1c88399054a285439282831e9a4ff414694011d1d28561458f470f4e0a34a008ce919be1eec2428e9894272394a9048db8f564622400c6110c32200444185e7292922063d58ede81d703ac7b246918b0e15f4348476b8cf62aba29ec2731ef2087493680b288671eacc2a442f8c961b6c14e84dc84371eac31582750d55017602e842f1f0a086c0798f5a843710bc2198eaf1eb23e4c10d8f03008e09cc74f8f74886710bc2198f8f04363c0ca898f99008e01747c284490a7a3d6c7918f93095e1bcc69187ad1f3a1c6c931453d885e01740758f84886710bc14587ab040218942198f931d961a8a10dc05d085e3e143d5821b1f263d6431586ab1d5e09d41afc0eb1eb5086e082805d085e3e1414587ab0f521e9c100868b08663e3c31d860d0de619a4471876b1426344c68d869b095e333c75782730e6e086c77293371f360d7c79f421b851615d42c1862f043614f46818f988ed710cc7874691a76213721afd31924b6106c0ff93c906be1dac3b688d70d223492219c05d05160804312843308921eac3d48a130c12125632592628867189402e842f1f0a0a2c3d587a904023b2c21986e30df63e5c7ad864b053645a479f44338cf628c446d442f85161eac3d482011a2a10bc3128ad909563ddc689442f9a2a10bc01a810500ba0a2c2ba8583086618bc29e84950c7622047e0851b1a3e1a54a264881a9064a5c7c144959f763f74255851b1a3d10ce68a8615085e00d402e841b05161eac3d487a7040212546958fbb0956286450a8d250866348c346860911021b8c31a925b1fb6235c99b86531e923f7c3b493c89a57125468a8d2b09561bcc6914d2b9a2a185402e828b1ebe52bc75b8d2b12693d7e24a8d1500ba11241458f5f0dea124468d44959a2a1854217803500ba0a2c36e84950c7619a4472888329063ee224ac6dd1a2a1854217803500ba112414587a904023eec2558d13143210cc24a8885007a2184110825727c259cc7ed4d1580ba34547dc4ecb8f561ea48a94d158516080468a862f1d961eac3d48fcb1f8a1a8c8a9c6710cf6418650986089d97161c2be85750b06502c722cfcb1eb23ae268ac42f020a5e2402e84490516391433084911a2a146c7e74e45885e0414bc4828b1c8a3b2c28d8d15143a3f2c3d587a904023d643158ebf0c1219cc3514e45820a0e442ba809d095a06fc68f8bc30a36043c0858fdd19e22cac1b88e449fcf4cdc9314d2b91062394695442f8aea160c78695130a6a10ba7c1c63b0de6511a765cfe31eb23b2a7bcc27327313dde50c88da9eeb0174224828b295e09cc31284951a261a6c667442f885e2b6274fc21d2732047c0594ad980ba3ee249ac03122a510be786805d08921eac56c84ab085e18947e586a30e1a498a217c4ad09560a2c74f8f0f1a2a10bc7ba89351d7e39b402b941d1a5524d67ac8f771fb224d47474f75851615f41cc853f11a93c3e02e844909213a7ea89805d08920a2c58183090c563f8c6818cfd092939167bc8a190f561ea41cc839f0402189430486510c9a0d1c7a98fe7064633fa56cc05d14320a2c68984490f561ea410084910c4a236a378c4ab095a3c3c7ac8e9e87f719ecb4f433d8c5e544c18597890ec50176145805d0de20fec56c8f8b1ee63f4c307863b28da2394471888324b64c648bf8f751e1a3a2c7228f47067a537478e4a2b945659e46944e4580c64f9c116835f1e3a0c742a0934c9a2f4e6c722444d8e3a0a6a1fdc44d1f8a0fec3088f8a87f71bc402e8d1711ca220c1fd4f758c763b62772d3190f561ea450986090cb64d0479f43fb85160e441cc87a71f163dcc7e98fcf0c5e544c7868787006a3f5c21988911ec6103c37e83fb1a1e3b9468848918b0e15f42ba8583229e224268bc28b27191bc602e844d1f8a3f4c31d878b1f9e3e2c7e2861105161e3c7eb8d171e1a186444188e50cca1bc437e8fcb229e3d8a68bcb030c561eb47e54d039a2a1d546774cfd807a241e184819100c3602c09b405d889a112402e86dd120e01847e28d03092d283614586648c8b15f41cc88d480c3017436e8645089a0a2c7e28f8b0c22283478e93bf00c128367c5805d0dba11347e289070516)) (q (ReplayFast.packedGroup 6 0x3d6c79f8eb100aa3b8448e84d71f2d034e01680350516001420792290062014437992151106239475189131e7501460788f64806300c42079229000a00b406c80e51dd2010c75f4031806a0014016828b0f561e9c379860d01a63cfc751805111c60a2492d8031095e3abca5780430bd618bc7708f9903463e5c36d871b0f5a3e72069c28b000a00d401686f300bb525c90a4035800a00b401880351f2612b476180f11ed2010c06c8eec806b00c4207922908460014016828b0f5208047ac862b043610cc46d869f06fa195401a84ad1d7e3b1c7548ea50c223e7a01ac201081e18ac1be821b245200141458f8f04be3d6c79f8055121d00c6002807b081e48a401684e709360a2c6894005805a139c02e828b0402001431292291efe00c401a8fab0956498c3d587a90c9618243b58ac4806b01749148f7f0c4a00b414587ab0f521e9c1008f5908662204759871f1f5a12b47da876b0c1219343398e3f1f6100c602e8005245200c47ae802d0dba1bec2198faa8063001402e92291d0654cc12b8f7f0c4a00b4273828b0f56161c2be87a70402086ca578fab1d6618542558935110a218401886dd0dc610bc7d640318f561ea49f08fad0c961c5c5628608800b00b402e80051d0600c40748eb2806300c401e85750a7900c6016805d1efe3e9c01a8fab095600f414583910aea08047ae80311d66034c7a0944f14323b8c032830681a700b42739263005a139c34840318de6184408980d100623eb49d88ee2806b01747bf8611005a0a2c7ac821b08663acc7ae86dd288a220c47280d11dc600c49d88fad0c6e1992018d0331d8100160168005006200d47478e7f1eb210cc1848e6d0dba18dc7604035884600b41c88575040200f403580eb04be0c240698ec3060e3bb401a80df1ed100d6075825f0612034c761835f04021ea43d584231fc21954304862f1fc61844035803d005a0a2c9da8f7904e63d3410e80b3006a0b9c08f88010de10d7e01e802d0aea1bfc29e8f6881a703ac12f83091fc200b426b80d31dd90c26211802d0f561ea41008f590c5610cc30486dd0c6a19547608ec684bf108c3d587a904023e4c7cb862b0caa1822075c02d01d63e4c7ac821b06be3aba075c637005a1ba414586110cca239444194450b0e15f42ba85831c8900c6002802d1fb23d6410d80eb1d7d001600280311f8a3e2c016806b09ce097c74d830908634ed419ec2990d0d0c2612f830904020df43178fce8613080412f837d0c5e160c2ba8535005a12ac3798fcd007a0c2428d8f0d120e3d8c1c883991ee610341fc8d0686133a6c3678e4884bf00b425586f30d16139c145830904be3d1c31e86f30c1a19a4471925b09ae405a184c309005a03740748ef100863b1a184c02d09561bcc3068f47006b08043d487ab08461954304862f0c7a00d41a893751a4500d6016828b006a522c9874035851600d4a45828b086214647b98cfd1e1900c601684e7051639fc255849b1a250016016828b000a3a3473f8637061239e419e8e6d0062511219ec02d0d5e139c0218686861300b40028e7f09561b8c357868b09ce0abc12fc7371a45001601686e30d5e1a2c273828b040200f47e28005055e1cdc12f84ab1a45097e157860d00d61b8c357842307460e441cc857504be0c1c1548ee11d363ac479f430781224d3c04280250222490a12fc2af0d160e8c1c882831d5e12bc12f8d6c800b3f1431b802d0dc61a041458f63000a4f1c47188f5060e3b8402180e91d5d0c1e35d828905263a6c79f4005860e18bc7e2802d095618dc306828b1f9e00142188031910600c2002c4190c6e1834340828b278e23944419679000a520a183cfc5007a00b437186af0d16108c273828b0f561ea4100860904420c1c1398f5b0e6e12ac2298e3c860f00f411082570c1a00b414583071d5e12bc9e3977f0d390c1e01e822104ae18dc306802d051612ac34e84e300632394a3d402d805a3ee4018805d060e3e9c184833d1f5e1eb43cc8fb48613017418486750c4a00c414587ab0f5208043048ecb1e3e28c2184c62505161eac3d4820120c23dc41cc839f0c9a19447d88ea71e810c1e917802d80ba00b47d2405180aa23fa016c02d1f72131c7e6402d91ce3d8c7dc88e7060e0144447863700621b7c745830911061864018860d00ba0a2c1008f730cd2238c92d802d1f3218bc1be917527a63cfa016c28b005a3e547e7862f112118667dc80310dbe18dc18486810c1a1d3c2c185750a6a1eb47eb8731145e28aa184c6370dbe18341459494860f0144447863700621b7c340860d05160c2447288e31106496c47a86f7067a0c1c4088e7f1d2a24d430c8e6d11d239c2183c3071d35204619e888300621834145881103463cfc7a989350c323a9477e88e984e6245a408c031067a23a450a81ff10210cf63d4833c91d3132477948118c6e1b7c34088110f1e1eb47eb48118e9e183433088110e7e221c51787310f3520462648ef48def0a2c73c8ccf1e2e3cea184c0310c1a2832028c88f0c6e00c436f860d00ba0a2c7bf8f5d1d060144a45828b126a3acc13986f7272e3ebc18486191e0d014631b86df0c1a0a2c7b8944711ca23a44418811126a3acc0218ee300a206248a6488f80ba223c7d248e79f72103c4478fb9081e0abc31b80310dbe183414583a30732239c73f866911c6) (q (ReplayFast.packedGroup 6 0x26d224ac495158a1a6c52444958d2a1a5c5204309871e0e441844433a6f2125420584fd01a600442808ab509c6133425e8ab70a5216fc2ee85a508664d3c4cf8aaf0d2a1f5405190a88a53034c5f544e381a659a45f5449589fa1252089c1132339136e2dc8554892b0dcc069895d0fee2fac0f49489133d12261f29514886f07c44cd44338bfe17c4351435f86da251219bc5bf058716942ee428b8ade490a12ec63711d9034e069845f003200440444221877e4fea069c45f0bf217c42118421227e0a2c19b835f1d8a639433e8f19147e1b74395872f098a10cc1108437005628a4244846523e647d430b825d0c821a040699315106620dc47a885b0d721f7c16144898e5e17e421180190022007c902848904ba08f497289f924e64a1c14083c7015d088619b842108460d7cc72845f0be217e433e872f08661cac2628f191d8a0a2c89f80190022088c11094bf0786136c2329173092a481a26dc42122de47d424ac28d145227fc3f28dbf14151226211842123c645cc902920700aa09747ff932488a7482423291f6886f0d7c2118421253a4512219c35f08461084217d19708ca467220ac023002210842138415026d103e4bd87db12e90d7e19b835f085e1cac20744318b86162a217c35f066e0a2c2188433085e2b92219c423084213141af8337081e1c8438a975f20a61e243dd90568863108c21084c50fae28d421883e706be0cdc20787210e2a5d7c3c487ca8863108c21084c50fae1f941af8337155610be20787212ebe1e249cf44158a6a169c098440f88461084b3f429f8b8e0a7a1afc421084663a4827845f0be217e433e43318fc21f5c575421d8b860872145c421084644fc198833706be0a2c18484230022007cabf85a5015e0384849428b8842004400f84650516169405780e121150d7e2118421227e0cc419b8309098a1404210903f0bfe17c4008801f2afe169435180af20a23fcc25880cf158a3fec37084cd20a50cde2118421066e40fc823846120950cde2118421066e11a423791e2866f108c21091e708ca47fa198c42308423b14744430b8b763c22184c425084e17542eb858a860f0ef46df428f8b4256c474e428b8b7649f212fc67b09fe5a7a10ec423084e39aa10dc7a70b7a49f208dc0392d61044e8d88543222d042e19b833081e304340848bc481d733cc5dd810b1645034e144828f051a42f496d916e80a7014c015818100fd017602e80ed01b63fea02ed0b301aa40a2028c3b90d2e164c3da40358a6e56a429c40319e9e27a2016c627087e14bc2948725281a17542824029806e10d2002c02d1f720014c0880290c62012cbb64029800a00a43188b030aea160c29c950880530014a858f73000a00c423e848909160e44c08839f062a046c093936f20be00d402884371f8a3a2c32d87a700ba06047e78fa51e8e3aec78e860f005101765958b3515de1dfc3be87a507762c9459787d30e62554cc038b3280a3001482f80350cb6194c018848909160a2c02888471d19014600280310916417c01a865b0ca611f431a8631051601448eb88e324b601747a08fad1da23d7202ec00520be18d414591c880a303ac7414035800a00c42448034805b001482f802d0cb2139c069402d805a01740288661000a00d696c9810805b017401680050c6215d42c184150069037e2ed87fa80bb542c0024051805a0014018848d1f8900c69608004805b00b40288004805b00b4002905f0c6210843d58587074a15f41cc8575073e080402e80311d0639ec1be93230caa39d41a38e970646336a018c05d01bd00b60168005006210dc7be8e8f01ca3b0a028c0512a1500c622484e70f56001421087a90c623f9c002905f0c6200c406f8e791eda1bbc746864b1d2500c6002905f0062037c22484e7092a3a32018c28b0062037c075ce791cea528c74940df805a03c40728f691eb23aa2018c03101e23d8a018c00520be194cc08828b1cea3a5c03192691cf60c2c74a94752cb900b6273800520be18d4318828b0b0e15f4100868b0062017406f802d1d1a1bcc30680eb1d06136c32b94c91ce903ae73c83a307320df432a8e750e6e3a4c1529264805b0014a58868b07460e4402e828309ce00b4075800520be604402584210b0e15f41cf85830402137436b80650122032c04292cb316250c4081402d805a03ae00284813171037e00284e701be417a02ec4e7000a417c02e80dfa452125202ec4e70afa15d42ed805d000a604421b84e72a164034960905f072215f41cc839f00a21264ac392d90efe1df497f931d00ca074c2f140d38ca6498a02ec0052a16604431884210f56161c1d2857d0aea080402e403189ce001482f98110c6210843d58587074a15f42ba820100f600c496086732a16126402ec05126464b62018c07b09ce001482f92c100ba1b8c06984990caa00c2069c64b1f99017600284e72a160144960805d20be18c4210820101a648a4325802c81a701ec3d58587074a15f42ba849906fa4c8c4468fde80bb1bcc02e828b1a350176330807b09ce001482f8453093101460028631009615d42c18eb4806b2c0c29c40318de61b8c7ed402d89ce498a002c02d09ce103c0188e9b00ee10c42079229000a00b40288035000a00b414586f300ba00b400280f11eb500c601a840f24520014016828b00620144379860d01a6) (ReplayFast.packedGroup 6 0x1094272813310c217fc2f886a50e56034c06885f90846108441b849508663eac7c98fd90a0a3a04a1693bd00c63d32430c4ff01a628f439585ff0be21aac41b8aaf0d362182442c0051e591cae2ff85f10e561a9424a8fca8e570e441cc872b0e5e104a430c4211f26108c7d587a7026628a40688fd908c610cc3988fe509fe23a241bc011003e02c238bc3a3111d14a62cc8509021a573a14ec3eb0ac5095650c869b13f1034606881f9826628a2068c1fb03f2034414e886081a3218436780d10fae14a441b85c901a60954388c1f1133d09561f2825503f22184211842109221c44249871326ce023a294c6af1122095406885af0b2614a4bc988848a53218412a966703f217c421180190c06007c06592d324da14a43b196c084ab2184008801f043a0f9412a8717016122162e988cb24921f041ee83d9149d095644285ff10c223fc10e83e5034e008c008801f19c223c42ba85a7026e241c479959f04aa0bf2483c3e50b92158c38d812f295a2042442c1f703e224ea13fc3e5034e17c40088885049609fcb47822291ff1b3c43048e786ce4a3a448c8610d9607e41fd47178fea23ca388c8610846108438b84908d9713c427b8aae81a3034443086cb1592004400f88e70e22224447f81ad014602bc48348ff87ee1f4c36588fe920f21840fc88e70e1a1b2c56484f10846108484890892132118c2488ab691231b2c44848e790c21b2c068889110c21b2c06881f911ce1b2c56484f10022007c48382cb149a02c40529082920f1b2c1e081ad07ee1f4c01180190e7a5224483958b2a9619ec4bd8a8502d623a4046807d027e404a068c8610d9607ec55587f510c21b2c56484f101a11eee34d921a81a31eec43086cb03f607e4008801f01a2427405781ad11ff079448340d190c21b2c0fc87bb234e07ec5558ac90032007c06880a3218a26eca4486cf01951eee43086cb03f62aac56481f90022007c38d82cb149a02c427880a5213907e643086cb03f21eec0fd8aaa8f7716bc0fc859311fe139c2e988610d5e232c92487ba83f307e41de88610e3a1c64487836d011d1bee1de86fa921f218438e8719086f104c1f2821c83f323fc430871d0e3207e40fd958b0d962aac2d78a6509ce164c21b86ff152a1056abc95c483f323fc43086cb0d5e243c0fc896312f616442d783d3082a1f02487c8ff10c21c7438c86cb0d5e164c0fb895b12f616bc20a87c107b2614c4aa441592a20ed4210892b123657143d989690e9e105429d4907955626eca4489f491ff218436588f58fae28d2474c7d7156d239e0f889ba91b75e94b0548918fae1f9455547bb8f820f4c1ee86cf14a9086e10d87ba911f001413f488d8b5e16c44fa4885800a0e8c1c882c504fd22060f289f490c317e42ff87cb0db604cc51492a510b707944df471583f61c52423c4fb09e22b1241bc1f103ca2602408c3c108191f2e09987bb945200c6011801900621f2c2e583f310221fac3dd481180621d323e5c031043b07940fb8940806308740fd803109c61c560f289d6843b1c543e587eb04391f2e38a86cb0f9608760fd821c8f970dcc047982d247d138e1f387ca80631ee42e680310fd60dcc0f281f109c5200627d91d88f971facaf046cb8fce171c36547bbaa92158a3b5c8a311a107aeaa481ea8d9731342118019084a007c36584e52a4a032a38ac1a70e291cde1f982aa8e430f94be4471f8ec25a0238ac7a72f091bfe09086fe8e07549415046878846109c34346cda5be1b3237fc421084e459a37dc36129391bde3cb853a8ce70ef433946f187e658e2377d6030d2a248445184b68dc30b6c1f6964e8d730ebcada469d876a4a04ae246918a8644ba343c5c5315d19ce16d8361062919a616d83610ccb0f841a246558cca195449d466583e207a44b7465787ca57e232ac1f7135d178e33d873c8a7b26544dd95531351138e4c0972b13e90c2e1f695dc84bf4bbc2e9421d861604cc54f825f154a1f842c685ff0be2108454886a30d2a47cc7e3922d0ff6087454c85ad0ba6232c466891b26363a744cd85a7152a142428d88732202129c0da90a0861704cc54f830984be13ec552429d81a60fec544425f81a6097c5444133ab960c2406985ff0bf217c40118011003e0a7455a8aaf09e62fac9528a570d460aec34a830b0b4a168c4cf80af03d207bc051895d1512426c83f837307ca1fdca5b813303390c2e069829d156a2abc5f586950bfe17c435192a514ae069c2fc85bb084a109caec858b156e1b6cbe3429d8b760c2433085ff0be2108c00c8011084a007c27e96a909ba0c2c2f085a50d5e1f4c35180af0caa032c14e86d90bc6138c29e45e38be2004414094d30445138e24a85e309c61c0c27984e28bc7240448192491236178cb0589c48cab17fc27e85e1061617e49ac462b819e03547fa46199ffa038483346178fe212f4306c4cd0bc1086e0d285a50435178e56495d7149914f64d181d713bd10ce0028f311fb23f8476195051ed10c2606985e308662a242fc85f10032180c5f58f4303ea07bc29e85bf12ba267cab58c270b4a50d410d927d06120e640dd924311aa58e43b192cf2185178e211842109fa124229ec0d317d607bc2df82c3133d10ce21985f10c061fdc29e85bf07ca177420885a3077a14ba29ec7f70bc213f4294452f8ec61e92271c9ef03ae)))) (q (q (ReplayFast.packedGroup 6 0x1944b98406f8d2e325a001c5f1000603b4037800301be3f5c0a584c7000a1e543c784cb045a4ff418d80ef1d9e3d542568f3881df131c18d84cb000a18e433388e5053620d40778f2086371bac7e6429b89962394471883524b6512c002824929be132476b42498b0e15f42ba85831d7108b626582af07460e641528e751d2e3a4c74a81ff0c7a1bac674873f0cce27f467388e5110e1c943408e8e8297000c03782af01be3f5c0a582490f2a132c74591052066139c002803f0b1208b47958f411f561bd433388e511c620d492d950d28963acc9b48ee2845b441401f9033055e00142c3857d0aea160c7968f47045a1bd433388e511c620d492d950d2a5a405c75c828900ca108a124c427220908b681091048297000c0378fd70f2a1e3c26584b111c64c640a590e31ea9052e745800509622394471883524b6052c7958f412a1a512c40d8eb31dc63c6c01c806525ed052ea398f4681df5434752406f8006037c03780ed1d15000e0018f6280df0d0c077808d045a01ba077c069296501be2be8399031e2352001cfd701be2214077840b0e621e543c7806f0c7a09240a580031d15052e31e846b00563e942638fcd0296068c115c4c91dcd052e420925b106a238c98a88ed04ae1aa47e54003811a05dc0c7819105a60b54144825704562104422883506364c540008027000600ccb728f151df23b4c0e18327029508aea96822b00be016c78d84c91da9092631e857d073219ac47288e3106a496c12494ff11aa01b41a18e9525c639c407c818d089e1324741424980565004463828925a101be7eb80df0f1e1084037857d0b063d1c1249143081e3e92124c069011a063ca59822d886e4412037cf470afa0e64a7f88d500de0a6475e40df9fae17c406f80ef8f2a132a06fcfd701be1e3c7e940df8be20a6c29e85f901de284c124822d0be20a6c2fc80ef0c7a07fc41a80df110d092629e8a10845b14f411687a70ed2347206fcfd7084a0a6c06f853d0be217e407787a71a3a18f4002866b11c6496ca0086b704923efc79a8e690056085446380d909d103be0778f44845b17e42f8853d1fae109414d80df000a17fc79a8f510c26015411645ff8bf217c429e8fd7000a181c02a86030bfe1e3c79c460785363d1407785f88c0718dc0028055282a496c471965d0bfe1e5479b45ff8c2608b22fcce8b0a7a15f41cc834311a917c62108fc48a7b10847e28fd7084a3d8c205857d07320cf4896853d007e50bc2b187048a7b15f42ba85da81bf037c7b144e98772549a06fc57d0aea1e9c205871b01bd132e00286130c1e3cda258d5210cd618e47aa433d9d1611cc7dc429b884a3f5c19e8f630e360a6a19ec4251ec6498c19e8e9a895b543431e9652892b15d42c1866c886f15f42c188770aae4cba211c57d0732108a213c00507460e4413e94230e2d10960798fb88847021c9b3936c88431e647eb440fa65e4a7c2ab43098c5a0df213fc2ef19dd08ee1cc839f0eca3a9a10ec04b2962534ca5e421b8c9a13a433e40f1a1a640040bc900e81d703c407541f9801a23ea099c13303f2425c255908a83f312bc25891e68267484485084ad23e5034e1b194d6802304cc51481fb002100c645688a08023004401881f8802308ec00880d30842109c10d8aab026628a4adb85af0e2a09fc54a86870b1e2a642e988cb2492087213fc011061108ee008899b03e207e210ed5532f2629da069c1f900221d32018c03111e903462ba857d0bbd018e1dd81b0802304cc5148011043a00440698133145207dc0188847081e25ec0998a290b5e258c069897500c60efc2ff85f10d461a5400c823b1295006615d83dd2b0900460998a2910c204cc514803100c603440088423003204cc514888d01a6211c0f2888113be27244f787db05760f7435a9570803304cc51480d3108e599cb3280190ade4984395401980c6034c0998a292cca0f9442380d10022108cb33801911e2418c0aa872a84770b1413f928e81970f84065402386c24b5a00fc5af2b79004603180d10bf200441f182c50496239cb56401180460064008801f0475108e1f182c525250cc61f288f281a7034cac7806281a7018c16587f500c60efc09984371451018e03180d30266195212ac7d72bad032e1b094e480c7032c3fa81331452018c0698011003e02c410e83c10046004432b813719c1032e0998a2901a6032c16792a50439032e1e0842300c60f0406980230032004400f883719c204dc1b78945081a0f9406540638b4e069406981331452087403186070046004439040d390b60954069963d09964982069c85b2cca1f2c0998a290bf2180c3c28373111e1bfc06983310e2222442c98495084a24ac0f8853c91231fd4448433181a61f4c19888e9112319ec3d1488f826628a442d825509ce1f2cb32872b8e5628d45108a07143a23d4aa9858f04bd21860f8898490b704cc42d8a288e670db4b18442381a2108c00f97512d551cae2d785ad15b5109648d84248d9755e402846a78cf61cea212c7b51d3a0ee44c543fb8782527a12ac13314520fec36583fb08460064008842104aa4d7490091eb01121094232904c884b2abc51e8011003e02c49c243fb8bfe17c421286a707f6125490844338d3257fa212c0d10bfe17c435587f50e650fee0998a2907f6211a031c0d10846498c2be80d10846) (q (ReplayFast.packedGroup 6 0x3544bab853c911b144c0b085568037006c00a860e9107216438896689103114428a4877849602a4060960890d34ebc26680b490c30dc40cb485b898e154a423c5bd0fe20f9c3e6484583c6325c3ec8a7f03f607bc7058c11106e354419e80ab015200540a94837ac3e37fa40dc42b0965203e2e187c88f9716fca0480110ac51dd69528d968ed313f42f047598b4a579236ac6d50da2085a3a8c02b00aa3b74a0a474d8faa1f8c68847439a1e1f6469a472ba9d61cfc419890d0edd1c8e192832122c91c8688f8323221d1c5e041808100491c5630880552a464532388c0910082004237fd251071206f2361c7e50fc2343a35bc77b2cb51a7e3a192dd0ec51a1e28485ad0a8d19b61cf8391000a0c443b1466b8b7250ca32ad3eb2a8d004600892528c8b0044b4c463b8022591a31bc01131d9183e00898ce8c130044a13460780225a6a127c011049d0c3e008830e8c070044c5845ff802261c22fcc0112d7117c600896cc8bdb00443ac458980225f4a0a9c01102a514f6008943089d30044c2f44b180225daa256c0112fad125600897d4846b004411a444f80225642226c0112ce510de0089450884f0044b7f442580225c32211c01128250ce60088338881f0044b61437d80225c221adc0112cc10d1600893d4867b0044ad5430980221a7a119c011046509fe00886c284c300443ba42498022590a11dc011255108b600892aa845700449a4421780221822012c0110049084e2e1947682970d9496b406fa4d62ddc0f48c1480a71664ae7402d807e1102014d499069208da001c02900de085c001800507220e7c7968f730c2600b47d2938d11ca20d49858f0d28b209fa016c0051e5a000c014806f005a080c1c8839f06fa18b413f402980de00b41018217000600147968f731f1600a41be814b101e239411594051e3a014c109422b800a3cb43098e7d1fa5052e0028f2d006e184c441883529da4b1410a822b029500a60028f2d0c261ea47d294cd271a0b9c0a588e5110620d401494ed258a14643b1822b8c4e1a6c7e5406f805a085c001806f220a3e2c238821384563a2a037c003042e00b47b9806f0c1e080c109837d0c523f2c11580051e5a0cf474584c700563f34a758637258623b2109c6611f4a18ec8a1846725323ee4109883511ca199c47686f51f9a11347b142139f4a19848a1800504263cb2037c06f1ee508ae99793f7011a05742f6406f80de3a2c10180051e5a3f3c115912d220a19741be84c70c4e3f347e586370dbe1a0411688f7106a084e10997f1049108b603486bb05124b92115c011000a3cb430982030cc21eac3d4862d28b20df499b86091e1a4a647e6863526161b7cb29406f840611ac2388fcf1f4a0c247c5402d842e000c7eb806f04560cf47a38f73045a3a2c00283a30b0e0e941c8857d0aea0e7c2c184711e5a3f3c7c5862d28b200b49f183111e1a3f2c1428eb905da0984665422d9d1600141cf83910e9e0c4c2358f2d1f4a00ac0a594eb084a20cca02925b27ce3c72115c003000a3f5c7b98f2d1e8e103c11d835a81df07bc5e0406f80de3f5c07787310006085c1c8857d0aea176c11586450a7e490c990422ba25a00fc115853f28b20224002806b00ca08b4855422b807e4fe404640ef8006001410b8fd700de08ac29f83990722103436e834501de3dcc1fc8f251e763bfc309863d2ca64c2a077c005073e0e44188839919f633b41a3878701dd0d161c88575248600141cf800306220e642068fd70f4e0d146888ced177e03bc1da85a10e9e1ecc3f989191a1a4924b1b81ed2aa62c9cb1c8d0a868b0c741c88575248600141cf8311073210347b9835317761fcc0f9969084570e641c8840d0afa0e7c1a2856304563dcc7a383211e3908ae67d81e3189101be10b80031fae108c442806f0a7e3dcc7a38f0d26160bb441c886d04560c8c1adc7871fa508ae7b9835d03ea0d6a037c8850f5615f41cc839f068a3dcc7a38f1d06424f9c4208883106a4c2c78694591f1600dc96282572fca3f2ca418fb90ac62fac0379105038608aa211c0051e5a000c10b84230cc2052c3d094051f4a53347c5803f2626062c24a44238006085c21183990afa235421384c707320e7c1a2800507220c4c3d38f731e8e3c740a58fcd0c7a05fc19093091b8a1ad46e1442780d64ee48964423800608b67b9814b1e8e3e9478e817f10d1085e0018fd71f8a1e4c11682168297052c7b9429ba62233d210bcfc51fae0a6c39682170f1a000c3c98423073e00141c88313084b0e7c1cc83471ee63d1c51b8fd2884700141cf839106260e8c1cc86512fe25cc43918285069214fc0778fcb0843108447e8d4288431a6c34b8dd6842f3a2c7e2829b1fae000c3968793042e139c442840f1e2211bc23f8f8a881f00141cf839104ff0c4c7b9827f1f9d085e0028f2d0e5a1e4c10d82170c4619f43288f731f9e3f4c17788ee842f1cb43d582170637187c35142178b061cb43c985750a6a00141cf839106263dcc7dc8fcf005607f43d382ef0c3653ac6818cf9140633dc6798833227e1d442638fcb1f9a1a3410b429b9f8a000c7eb800507220e7c14d879306250a6e7eb80031f8a0a6c18d8f6307f23dca18dc39907221034676429b8f2608b60028f731e5a052e1778fce81df00140778f271e6e0bc477d40ef9e260bbc1798f0081bf) (ReplayFast.packedGroup 6 0x93a2f2c45f0bc927d601f806b09020222290c59b021e14824f8c0a7302527be34d97e893d31e7c02c87a493cb00340048170895b0d9425646a78fe61a9a336c7a90cd9195e1de865693bf069c93849db86aa5aea0f6c5a303d9007e3ed801e93af168c48349d3807652aa446c5c51119273e1df980c8037003400d402387c2008a4e5c5a32ac11b861b286e0939306348e249c78b6e58324e2c77518211ade3f486b693831894c0f40518fc201424dfd75924fd08d62fd82349377069cbe4432f87aa0cba119c3e9046521d61d88874936f5a5cb9a44ad87d212b2227c5c1089d18de9649722873b0f1431b424f889a093a16ec39d05b926d61dd9814935f0fbcbe849ab877259d21bec36506f917f646985fc884b081c21249a98a162202155c3e70fd60aaa4d1cf3d29621c7a4cfcc270115266e10282070f4e0f9c1d349418c0217ec1f39356926b24d44a0499585b262020f5c1eb002d262e4b78aa109f60fbc1f9898a931f26ac0fd963493172a9c5288aa112ef16bc00c496587ee07d44af8977129225942cb956f12e125764ae8970930f2a8452886b5154d25ee98681572c7613242ac496f92de274c0fd89e492df07940f18a9a92ab26344d886b5136d252e3f48aa6922f0dacb7647c78fae554a391c7e9016a18349d747218fda5492380c5bd2c490a3616c98408043069c0104203827a151a0f6c5b90bb1076e2d787c080431e9c1f99288802f0a341b7808f002e07b41f187f513ee27ec15a8a2c802f07b41f283e1051a0e24103820106de0c4c18880170e02080c3908787011d005e00b802102d650e408f81db13051c863e387230e424452391c3270e4645623e3d1910e46447a380c1ed07c22812146c9170f8e1c040f683e307c20f9c1f283cb040627044e589f1139e271c1dc85af0fae0b64121828d123209544ed428da49221bc3e08f6f051a3d5a3e3c1ed07c60f9c1f286010bf617cc3fa87c70d4a245c4e089eb13e2271c15a896e922f0794380c08b144907b60f683730e02022c51281f7128507b60f6839108191c060f6839106de10320edc9bd03b6289226cc1f112a907b626c870107820ef4ac5808b03da2892380c41309b313644fb86970fea28b20f6c98303da250a26cc7fd25120f04007801d015a13647828e7320fd13663fe9289077a0f04045800f003a02b478280db01e6039c84d9067099a080c0739077040a0a94853828d14b607c44c641eb840a081c1df87fd074d022e00780210e0224dc4bd813703d6022c9c989432aaa252c26c8916929725ec50d44d9821a283c03e900881171c04045894283d7003c00b808481171c0449b85f30c0a25ec3b1800f004204dc4c28445130a1fdc1fb85fb0be6003c00b867d01161e6c4be84d9280a07ac4a5498589fa4de24c0c9812072061480449818312060c87244d992fa005c01084d906d205aa4bec97d02fa060c86a497da01205e480a44d9802e008426c816b01e3434c078817f202925ee49b89758b7655424aec1dd13d5255e0c4817d2241253630085f3040a0804c0086a305090dfe4908925109e21f4bfd837f080107ae3f481ea926f1c044a687f3127a16fc4ae893692a31694b54494d8e0225444ba87e90fa625ec4a6895712e225dc1d582c112be55f495286b5129125ee0fa8a0892eb1c0449e495f951a07d44af495192a216ec4aec5a52a9e0694380800f00421814aa381371252145c9218391078e4bc42c549518e0224de4a8893712ad25460fa81e9132d07ae00b80210b7e07aa49bc1ef126d2436486895d13a5250655087d5154d1c065008701130625443fb81ef14111c064ba85a52bb256643fb87f3141228b4160870103c626f2380ca3314120f4c500800f003a55ac380869d1282286a4bac01d0fa625d44c185a50eb228cc3ec87d5141228b4a1c83c105965aaa4bac7d3140225460f789511412075c4de977529f20efc50d89f7076e285a4b7c6b50d2e46ea4b4d2c727c9258e2dd954692bb07bc4be495b92aa075c34b89c092ab1a5c4c3462b93d6075c4d846198c5618624a8c3731411252e5048a2d141e28cc3fb87d50989250695680b12c5119962d195d889b3080c00b8021040e0f8426c86648d4f140c35346658406081c332493b8fd21cda49ac7d90fc62b9a48ec5a30bb1245e0f4898e9227244c48b90f108de43a248bc46508d243aa489d00520061184803490fa8ca4512486c1e303ae265a483c5bb09fa1762360c5530aaa1d9409e8bb089b360dc1a340e39fee1b0426c8ff901c6419247fc0a501462f8a47ec2a92fbe103a47dc013001202ba47bc71f25823cf247ac1272d8923be16d83630629223eaa8876290b7166440c484587de5022407c7e90b7a1de440795d90bc215c442d47758eea382c44781fb1bdd1dd64478def0eea07d45b9483787de1f2a3bac88f1bde1dd40f18c968eeb23b4707888f1bde1dd41c483ef222221146cb47758b4a16fc2ee87d314fe5d6419e8d51106e1dd2476c5a52bb1223e476888f0fee382a447c88f03ca325a476c88f192e0794acc8e0a911f29fc441888f1c15220e1e085a52222220c92148e98b922356928975906b5223e1e081f716e606ecb328e031c12163c2d688d5111e23342e984f11bfd23561f28d60911f246c1e081bb1c060f9453f95c51b8649b4b03856f1bfe49442b195d70122))) (q (ReplayFast.packedGroup 6 0x50d44ea499b916a22ac28f498d89fa4de44c64997acca24e24c7c7f911e526363e289d5155213f49c98aa30faa50d44cc8a8f1317106420e84f3051d261e2df85a50bbd260e0f4897892e353cc25a495f8b6a068420f841d10b6257a4b7c5a5274d257e45a894092bb1de49d547c5a726257c3e2494b954625344cc47c592ba13f4b5485e10ae215cc2c685a512e216dc2da894b0f8a25bc56347c589fa1fc43e28a9692df0eec20c8ae909e625ba4b8c1a10832107c20e8873113a25c40eb89b309e656b24b8d379151d25be05186ee8f8b5d2c3e293aa92bf076427e81a1083e1074b5485e10b1a16944d093930fd226cc4dc869512bd2596190917292bf16dca68495d89fa1f4c2f0495b8b4225562ce89a0929b1a5474e494b93321fc44dc428f8d2a0a3a4a4c5a32d51250e08281948adb55642b64941883e106c0a085468ac31714ac94527877a4cea291c5230ac2149a49ec5c72e1d24de16d83652f820924a72493584de02c2007ca030b4e0694228800e921b280c2e085a7034a142c2a993ab001f116c001936b0942128c0074905883a107c40c4903991e07946f648e980e24cb246acc1f0faa3082441c5bf0a7a158a098c025026204dc0548904906f0f1c0de47cb84960ab23a6c39325151d0e48089032492246cbcd4717a54a2faa341c6832ff11c4601c8065269e081cb5946db8e9a1d0a326c64d014e52da10ac2f3267a0852342c6270d0a0812007c00f13fd1b5600788e88d4b003c3884645801e1c5a31dc00f0da918ae00788368c13003c3e54605801e2352301c00f1105004600780108c03003c32245ff801e18ea2fdc00f22f90e76007839c8be7003c304424f801e093a2f8c00f0c0517b600785fe8b13003c2f8457f801e17b229ec00f0b11054e007815289d3003c29e44b1801e13a2256c00f0961125600784ac889f003c24a444d801e113a21bc00f0899109e00784368847003c213440f801e26ea1bec00f08450ce6007833886b7003c2074345801e0df219ec00f06b50c26007834484ff003c1844233801e08ca130c00f04fd092600782608477003c124422d801e08ea10bc00f0459081e007833c840b003c10b4025801e009202fc05f279507ae15b81ef15e502b60db81b90712022e2b7856280431de4b46401787ba495a007c00f1412005c0fa808b1285003e00b8021002e003c4de81dd2872250a00bca25040e28941028a25001e005c1f283bf03d61034056857d0ac607dc0f8894313060634a33408b8116309cc4f4397872e15fc3e744d9a75e1fea056c5750aee4a22007c00f015a1fd4056800f09b226f40f281d7144a55b44c144d9815a0f942e4856309b207c40fb898307ca069c1e0959f251215d4921818d128513660568021144910562c9841488070b643ff40ad815a2894102c1fb141108062d293530e620cda056d5cb001f003c0568aa103f607bc0fa8add1362267c4b840ad801e02b456e8201004218aa100c00f015a2b744cf8200815b07c40fb81e5136225c44f581a5078202b4b32966707ca2b9c56b8acf25121f5c284857528ce49b4082805314dd0806010895c815b06941e0899a80431fdc32b808a803b0efcb0b400f840202b400786010be600740f78983078e1a8c102809d0042136420140218ff600844b7440383de260c3e984030042022c4698c2712be1a544b2401d84021f4c056800f0c0217cc00e8a510bf60f1c3518a8d040a1a542ce809d2ade2a9c01087e912dd17ee007801d14a208044c789970b421f4c5468695014655bc4a5401d801e007400792a512de13669528403927a309c49b4201815a003c15782010806627c4cb83bb121a4a942fd86af09b117ee05a898709b355f45464403801e02b410086010be606941e386a308060a840fd82a1151a1a547f2898b2511100e0458c27066e24f2100c7e1126a0a8404583c300420804613893c8403022c1e1894c815b003c16a401da54a2432007c6010be6080420483bd07820efc352800f003a02b49d780b5099a022c15087e109f6136490d40ad877e0f041de840301160a8430085fb0db617cc35284d9247a07c44aa401da54a003e2f9860104020efc352800f003a0f0405683bd0812100c4ad8e732151100e3f0808b054108061008403251218042fd860513361b6c2f98a3313f61ad48ef8695142d100e20181a71379181620192a51379100e20181e51449100e2018201140e17cc30082c50d4a07043029289130a000a302c1a512b63f22201c1c10402281c30085fb0be618147de8403017607944a089490fe23bdc4cd49498c0217ec36d80bb03ae252494481a512aa3bba4a4c5752d52000a4a0c0bb0c0a17cc30081c10bf63ef4797899b25121b6c57086b51de1100e20181e514b5100e20186010bf61fc436d81d7131a0694944857d0b0e000c27e84e0880710440f28a050541080620383e504020a84103c1e51379080650386050be618041f285fb07c63ef41f389410806101c51989bd040202ec35a90d08403081c100808b0622075c0ee898d023e2522503c7d30faa1f841508a0508220f9c5194a0586de022a102c20504020f1c14249ff8bda27fa501c50b0b8211648854a018b4656924ffc5a7045a493a17dd3f705f527f639d86830e7927e63f9954e85170a2c2b149f7938254cc312820128ae193c243867d2ece) (q (ReplayFast.packedGroup 6 0x107423a86e715464e84547858d1425034e06986c7102f139c2f040d383b21c8455481a1052e2a5c2d9828f12b2042420f841d0fa61fcc551859910b628344c585ab13f624ac531813d0eca29d4ade80d314a51b1e0d0829703b22a5c3908aa90b660a3c4ac81090e262a1c20c841f0836107454785971032262c3328895027a0524454847714ea147c03d836b0d8d1c860ec871308361c840d089d514323e82390c1d90e262a1c20d881713aa4ebc50c8721154613e43f480b5099a47fa40bc1090b320a5c0ec8a970b6a26c40a486b714e90a3e0ec828f03d22662332c41f083a16cc439428f8212106420f8665051e22d4455829d8b32147a147c29703b22a5c1478aa90b66107c20d89410a8e275409e81430b7e0a72147c66502120a5c0ec8a970832107c20d828f13aa0fcc9e293af027a263451d85990772147c45488ad1166247c2a58765127a591455187d324e919962d2810903b20414086967114c50a3e084829703b2257c54b4109821207641478aa90cca2a4a084c975021116ae20f841b142104261478ad32b06269425e819f052e2b2c08493792872139c38e8ad11572250c2da89e1099a59a2084c967052e1c4c558828f15a6560c4d285a10fe212f40cf8acb0d6e29ec0a189b10b6a2784b3488590cae286493c84cd13ca29a409a84410212244a147c5ab03b2256c549899903b20a3c4ea85bb03420a5c0ec8a970b66551c35687f309ce2a8c4a18a8e851f07644698a63066e50d43e987f309ce2a8c40b8959051e2a3a40bd43509ce0cdc3e985bf052e076454b89db14ea0fac2b19409131a28ec34b8817151d256e3fb95990b5625d44d2494b8b3a26c23e2c2970b6616dc4d3860313c516ae14b894b0f8a16ac2d9955115951f164ad894b13224de41b9897513c20f7c3fb899d0faa1f124cec19f083e10742d0881910e224ac49198190f7d256e4a585bf052e4de4aa884e7159616cc4ad8ab89323252c0cf829712ea2b2c4b385b303aa278442c813d0b4226c24a5c1ad033e0a5c0ec841f083a2a4c54b85b3151e167c438892303ae252c4ea429d853a29d24a5c5a303b2598c3e987f31295262e2d989b08063165c25a80310a3d25c620c841d0146167c25a495b8b3e229a4a1c419083e10742ce8a24851f1a54147881713324ab451d48a78832107c20e819f014625c23e2c50115a10a5e2dc82970b4a17743fb87c4902f106420e859d2b62575a3e2c5b9052e16942ed850103b2205c0ee89d5151e16e414b85a50bba1f4c55181d9254a294c2d2859d0f8a587c45383a91476298c88892432eae02a408b823b0959205e0ec8a8f0b720a5c2d285dd0fa625646138a63102e2a8c2ce88a7876a1f1240bc5a52b450a5e0ec8713083210744ad8a21131626645438a8f03d2075c27680a312b2275425a81572c7258ec44e88a707de02dc4298817104e294c14b95cb15450a5e15d829701ea0de403d89430361262e5108713132207a40eb95c9143a1f544ec898b2cca25824c8ca2112b61c4c20c841d133a268427695c913661a5425988a312421f543e287af076a1d3c4c887f706de27a2510c1d914520aac4dc8a2103ae59944f94a2993322aa40f481d712b21bc44ea4a258d2a5532510c983137128760f481d712e659944f649b1883e106c4d84a19a75e135cc5f49c38b724eea0ecd5cb138607640fa8960942f08eca2d4a158006162a4e1ca1503b2270c0f789a1158e1fa419b4a0b87e6108a4e1c9c3058228540f787dd07a64a942df926103b229e452c89a10d6a50d46138a6707560d4c52f8401157221e450592490f862aea50ac1d903c627724e1cac303b30764476896f2b96285a4dec443139507660ec896f137a270c50089ed03be25ca4e1c9bd03b2168c4b78a150b462864b1492ad013a10643ec8a1d1386286c4f74a1d8b3a106420f841d034216dc44d88a3096a286e273930c941f13b45074a0bac76055c28592f2937b07644b789bd15d21f640f789b3254a2984b0f8a47255a07d44b949bd8b7e076428086ac83b3076450589bc8c570f1c41280a9248602ac3154a0bab96282c2cb896f15d21f645068a71184e285e0f789b2941b106420f95c50eaa4ca2505ca0b03ea28324dec96f15a207040f785011379076650b896f14362b444f685b7143a07644d94a1d8832165c20f841d034221cc454851f020a14742d296710eaa29c250dd5d51433078c0f7897e942f285c0f789b8942f16944b78a15ab4a2ba2509c4b30f5a1472508c9052a21283e20c841b00fa11da506c96f2baa25ca505c1f503de24e2504c441087e0024b3e4a07a9b6147a502c419083e10742cb84b3006214724ffc11102a527ee20f841d0b66556caa9428f8832107414749d9883210744ec89dd12fe13ac14749bb833e2062389c4fd0e2526362d283c7104a1a94921496f875e16743f187c48e2726340f78949280626ec389896f137227ec9c989b293f726343ec83af13421f1620c841d09e61a54ad896028e272544a01898d075e1f144bf89b9134e1f6438989392ad6264c9c995531342601c4d9471383ea2632288c4510a2a5944b8f85110a261c4c8848437087a0ce24f5c5710a2926f64d2943513c126ee2ce8599157126c648288b50a8d267e49088a30975263627e898d26f2267c4cc85e10fa61fb4547898b1545267e3e284fd26f2) (ReplayFast.packedGroup 6 0x1b8e3f285448ccb106420e869b0976228c49095d704aa1f94554456d89d20a5a1c0c0d3159a0e0453641e78342079c2b6460f87ca108a2b6ca930702298a0e5c3ef06b6072a2a2c5991419148e0f189e68703106420f841d0b321d542b6434981a6106420f841b0782599c936901d24862b345368a7d020a0ed43aa82d90a4622a445888b31016151c2a2832505ed0ca620c841f083a163c503410981a604244b689390b26034c4b685ad0a82107c20d841d06921d94c4688b50cca25e440c81a1127e0ca43e987e5038a2562194c41d083e22d440c81a1127e0fcc2e5838506f60e0445e886712361f0cbac832912ce064c37143298f661d3c09e8765141a253c3bd89532d2e279419483510c1d1996069896d06921d943eb87588693034c4b6841b083e0d24c4688b50b5a10747e888188693034c4b683490fa61f5c3f08979273e25ca1a4c541069225e43e289530ed604f40b783f30cc91dae069896d0b5a107c20d87c30a8e05243b547c5869225e4069896d07da19943e2893f03ce25641e0984e8f8b04f49e289788f87107c20e88b5103206843b5d3c5127d1996069896d0b5a107c20d8547100a233c2e9893d09f625ca1a4c0d312da106420f841b0eda254c3328967141a253c1e28365069204f434388b51156147c28e81050e9e56ea1a4c2db01a625b41a480cb07d625640f3893e8ccb1994371c95901a607ec4b6466581a625b4764894f076a16b420f841d07820f843b5893f03420f7c43886651262248c46595690f821ed42e987f50dc625ca3b5c3c10da91d662d6841f083662342d5880507023092390c29713c11c4e2e9876b09691b1e3eb8ad282f31f4c0e2410983ee042406989ad02f22b3210bc21727b1183606987028ab71fec150417981a605e42a5c1dd13cd12062ce8abe82f31724069817903270f041f286048213034c20f841b12be064c2d9854b135a279c0848599157e18342b7855b03ea2a741f28563027a151c4d888b9090222645078ab28c1b034c2cc81a50b66106420f841b03ea2a74a3383e5020a147c45488b30cca151c09e945d0ac63e847338579280d04260c9860d0b66106420f85990211183620c8f868ab7106420f841b02fa060c4cd85468a97064c20c854b1f0e064c2a585190a82106c3638fa10ab6183474346c78326152c20d84810c1b163c20c841f083605f40c1899b0d0d12067d084811d0d156e035967d0ab5152e2c785b30832107c084c665136222a408444778fea195a14bc3e50116519a0ecc58f0832107c67081050fae147ca0c85d28327257c069819303ee279a0c9c0d303260764147c1f715c5076606981f70e05071632b826c8327034c0fb8ae30fd6034c0bcc1f5153904260bc851e81a707640c986c701a604240e289b90b4a54d4a33809d020a2b1c018c419083e107401841c581a612f40ec87210d8e106c2f087592f0e133460e89a113664ebc8608fa1128607144bf41d983b20a5c50f41d983260a3c2da84770a9607640a0897883b3034c0c9828f08ee16d42a5814915060f8409e81090b36067c3908367203a0e2c0ec83488a9704242cd819f136111de2da81090b36067c06981d9108d11d63069668851f04242cd81930d8e034c20c841f08361074147847513e6211c3b2978713ba27b434a84b3140a22743aa88b3139a152cabd8143127d11d60c987210d8e034c08483e508ea260cb098ac714e6028c4b88823076511d606996690212106c42c813d0b361c4c20c841f097a211c50c87650a9622d4455851f099a1b1c08485190e26106420d91e1035e543c848428f8212064c36380d30a321c4c20c841b051e59a423a8a83097a2864bc384cd14f22a048f0869501464b24a87909a88eb064c069956b2f46260a147c19301a627cc4e885bd304d064e06981090832107c3e185b308ea067c2cd86651152064c4c585ab0a3e147409e876d020a043c3a7885913a219cc4e641938e2607045f584750f8616cc084859b033e075433288a9112606b436380d30832107c20d8477131616ac28f807b027a05243b28105051e0dcc0c944758f8a1f0c2d9872101a6042444d89a10b4a180c23a89dd12be258244dc7c50f8616cc06981090832107c44d81a1114e227445088b3115a244c2d29467020a147a489c0d3083e106c4bf820310b1229e39086c701a6106420e84b3096a1a5434d809d2a6a26cc4c4833112fd226e3e287c30b661c8436380d3083210743328943113a12cc25a868b0d360274a9a89b313120efc40bc2cb297223ca3e2c7210b1a55fa3e1c0d302120a5c3e189a70f8a205c2cb8aba902f0a5c069860313c60684a9a809d0d8e106420f841d1136228c25a8aba8f871f0c084859b0d8e0a5c4538aba8f870a5c1dd81090b361c8436380d30b6e278c32b8a6b1576028c087954512e11c863fb80d28d8f034c3fb881688eb034c0848419083e106ca3383c1020a407428f88a9116619942a281a10eda2742147c0d3021224e44a9810f0196253a0ecc7650b55034e14b81d9083e106c20e8a97051e25643908aa90b66034c4ea85bf2ad629d41ec876d0a8a22d4402892d0f7e1f4c23a84e7130e177c4cc858d137511d614b81d9152e1c8455485b3051e256406989d52ad629d41ec876d02121c4c543841f08361514402892d0f7e1f4c3e188b9113222d4455889f0832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a4274808b0726040c0a944278b8e1f343b884268a3f0dc4b7144bb8d6a106a25ac7f32cc512ce1f792a6890319ec99644598fd24a8a20fc7f12545107616587f52a95106e1d787e305724c0a069c62d087d00c601881f101a510663b0867287331df43b98204870b1f4cb7b82a0867b170422c910b0ab2588c26840d381a6289a084c1b302560424352833d00e215821c0c6cf0ab5074e2e2823b03a50dee1f283730bfe108a06bd03d2176035c8ca434988b6145214ec1bb071258e2147d3270a49079e04881952dea00e401241d98c8a0672084c5c50a16169c0d281cd24a21bfc11d8399282100c6018810903b20a3c14e81f70692079c0f2893e83cf0d243eb85af0b8a07ec4ac83e50912064c2b1896702c215144a7896109e24c040f343498fae16bc0f283492cca58e41c481bb03f6164c20c841d152615145319607013a0dec3898a8e86f713c454743498b26106420e81fb13aa599c4f08545139a581c4ee809d09e21c4a14ec7d70f722aec14e8a6b0a8a2b2c1bd85932cce4ab41c09628853b16bc3eb8abb11a62b2c2c98419083a0e1427885d3119a227c45584b506920a721c2c1fb152d0e0604e866514850dee0fb896a851f0764084803101a62b541bd896d07022a740f189e701a62a74b1c83ef14ba0adc1c481bb159a590453e87d914be0a3c536438181a604240ec803115aa034c1bd896d2cca279c2db81a12cce2b3420c841f083a166442d838110e620ac1b6811f2c0e227455f809d096a065c06e813d138d0dee0698419083a07d454e837b148a07744f385c503262b342cc838519c2027455f869b0976228445188ad12420a74aeb810d0fa6195c53643858b32034c20c841d020a0a744578abf11461a6c05284ba86f7034c0fa8a9d0a96034c2e2848907ca064c2b18acd02c20dec3e988f305410dee24080d3141a0784536429d8832107c14e4349813a578a0f3c94703c35d5c19c41d9821200c406981d903ce078456a82ab153907861a48a9709c61fac4b581e1038a278a1a4c2ab0692589c55143498556164c20f841d0fc20d244ea81a10b6221cc46585d309de2a3a1a4c2ab03ee1bc44ac41e781a607ec0f181f515aa279c378896c83b3042456380d315c613c42c98419083e10740f3809d096a228445188ad124207ec55483c103b22b4c28f851d020a1d3c3aa8a7306de0c5c18a8393082210343e982732bae292a0f3c0d315c60d240828ce103cd0d260698ae309e2164c20c841f083a0d2425988a1114622b4490851f15a6076455487e530c90d260698ae30d2a1a6c5748a4b03ca27cc0f383298fea0b2ca44428f82ae047c43041e783f62aa20ecd66712f2034c14741b58a26058408b946082f31b14109410983b2266401889a701a626b40f281f7132e25fa018c41b0062079c4cc832912fe0d2408489b9278a4ebc09e81790fd63ecc26b80b482130d24018832912fe04240da979313250d2601881e71332034c4d687d70fc226e4bc389b2865300c406981e5135905e6018817901a626b42d689b083cf00c40ecc0d303f626b20bcc95500630424018817903b216b42408419083a07ec54784f103ce068419485d32602233451d889f078e588425a432993aa1f4c3eb87e11552549455141e78b5a24142d588cd0eca174c0f286e283b305e4018848101a62afc54e896f15be0ca4522869b014a079c3ec81d886530f1c069896f15be490c2b7832903b30764571432981a61f640da8a7d24c2148a0f3c419083a267cc3241d981a61f9ca928522836b16cc20f841b0eda5f34aa94179806212040698419083a338404e8179157e06d425a84bb09e61a6c56f8a452f0e02ac05482cb15c615b41fd85b313ce29f40d08149129506d60699667159a106420f889d11424924456851d0e9e1d542718a6d15c656fc33987d32aa629f20bcc03119c2599c2408179090206d40ec84fb09ee2b0c5569787158e1f5c3ac876506e622420ecc5ad03b207944ee41d9a8ce15bc670841908360a5c1f292512eb204f40a68091136200940228f8109923dea0dac5ad19c2027420c841f0836107427884b5113a228444f88b310e622b44668687034214742e9813d0e9e1d543e982972b7e27320bcc5ad013a106420f841b083a2ae427884b5113a22cc4398547034204f439040318902106420f841d020a048408f81e703b202740da83490b5a00c455c84f1096a227444f8873119a06842e989e102f21b1a018c3490b5a0f042408419083e106c28f8329115222ac1bd838511662334c468687006228342e984f114cd00c620c8481083e147c458880b0fa6174480e803114f2299c19295808693034c5668abf14da00c42a284f30fa62b7c1a4978f0b662b8a0f3c11f0242034c0f38acd14da2a742a287d30fb22b8c30689e7034216d41c041e78242047c3458105090216b40f387c303f62a4a3e1c5ad0832107c20d851f115222ac45988cd311a1d94371876b89e2174a371c7d30fca1f5c4ea964515511a2e0698abf151e2ae43718a6683b3047c090810501a6076455f8ab914ce16b42a283290fa61f5c0d08ac704da27720ecc3c1023e0484082848101a6106420f81d9159a29b428f85450eaa22b43e9891f05425574b378a450d16205a0ecc12109e21f0c0f285ad13c207643b547c3823a183a240c0d30b2612023b5c4e313e5) (ReplayFast.packedGroup 6 0x414a106c87111c5082e0558024800f082c106800684cf029434c826685ef1d1c080851685531b8c15482af05ee50e415482af0dc619cc42d87f30b76140436795a50d4e592439d88e926c51b8e17b82a90dc622e415488a719aa0afc69748b9855e5632453cd2d12260bdc371868b0c1e229c65e893d1b6602ec49b48a785ee1b8c345860f03ca24f448246e39a5a07ec3718e2f03ca328242dc2a9114e342a371d2a50ce50a2e1f7824b078e24fc14581cb06b613a4bb8925085170534088828a8ce70aa43398d0a8d770f9425dc7f52bc10cae195892c870f18ec37142a985ee0aa425d8941070e0b24a1c441f8f3e1e94326821a870f253c25d8941070e06b415482f706e61fdc4e780b311721aa420f885b0d76233a42dd0a903ae216a4a7d2a51281252e16c95d092830aa425d95c909760aa49bc84e7070e25044a58955129e1f544a9495583ae32fa4a9c3bb129e075c63b95c11959253e0eb8cc09297250417b83e70b7a55ecb0b9551077e075c6568cb5190e0edc63249418fee0bdc461c373247d0e1e15484bb070e0f8c17b87f72bc22f1a1c3c2a905ee12ec1c388c32b062fc461e8c2b175e02ec4a587d51281252e40b8941ab9230ea461c5bf0c060f945f88c2b0fee585caa89613077e30cc5ff88bd17b90e1e25e96152af62fc45ff83b5116a2ebc0d083db01765854abd8bff097a1abc1f386b72c2e30341df82d9070e2f7245ad669099a4de225dc4bb1a16078c9528c529137169449f83c7040e490c00989fe8e43046c9a744bb8976572c15444bb89761c8445a81ef1876226c1d78c3d17e21ad4abe8c2a916b1c8425d8da11c6238cc60d86b50faa0eecabe8e1e8e4312ec39088b50fc6230a45ac7210fa60aa425d8c1b03ae17844348ca08e4312ec1548721116a230e0f78c3a916b1fa41d781ef03c630ac5d796852af91c861548e310976306c1dd87e91c3e55f40eb86af016a328225dc8c30976226c71887d51c6512ee46182a905ee309c2d2872105a225040f186a9116a4d4c27384bb129636d4b0f8e4e92971aec8d544bb9a7635e46bd84bb1ad11c8661385a5127e0f1c10388372486004c04e894103c627fc39049419b4238c46e68e331c3e1ad4b9c48c391da0aa61548d2c915f04940cb42a983ca314c15483f7254a22ba154c8c312960aa44a0494b83f6230a154d2a50551251e0e5857902224cca461c8c30553342c4a382a91283078c65e42a9928e342c17b8941055207bc61c8db312964ab472b808b2f26377452f8e06928336cc150855b0fa60fcc0f78c391282252e6bb961f1c99251e0fd8d0a92870fcc4a0c423127f0f1cb0e493d86e64a3a461ce2f03ca230a457cd0b115e34b249cd27711bf4e3c46f49379c9a138c730958f0542397c3e98816915f22bc489c1f1178d22be0f288af18a60f0417b959b06e65e2cbba48af85ee22bc482cc77195a138c66088fd2b1e32fa47ec7d709e21a544bb48d7803e224e94895c4820702a42b8815309d2040a1afc2c506bd127e24f8892800f001c44948cf9c9e1a6c6bc48c3a54a3282460c3c3034e0b6c0aa83eb2c7a5bac2f8893684e30dcc3f5923e84d709ac13883a6917f15bcb5348bd8eaa5eb245cc8b9014a028c5ee48b99ad2028461548af87ca22bc17b48b598ee32b4b0f8c6491630f94457c68b084522a63e98b2c9133047c0cb46bb8d2a1a5c6b4468b823a02ac670460d8fee555a17bc60d11320bdc5c6868b03c62c62345c68b0fa61f643f18b9b2a4a2e62345c3af03de2c042d2868b168620941e3862b015202ac9218b570c120adc1f98b9b0b4a5aa45c384ed2b821aea345d61f0d151aeeaea8b9880631aec47c803091071d5c484888285c71ea417148a7858234ba315c5a50c55226e3ec87e31cc522660fa82f6806300c445f48938062230a443c031110d17a601885e8910700c446048718062235a003c031000d1f0e126853c8d8f0f1c29142f7965e1b1c17b87c290cf0f8c1df824b27ba4a3a42dccbf0faa3302411c2c907c61fe4125841d0a021b3c39d86712d5910761df841c8ccb1a54bae42f783d21834ae482f68bc716643aa966e85ef183461d85e30fa61f5461e8c2b0b7a609c60686650cae551c5ff8c33076a0d5408682d90eaa0bdc94a97b28bc7183461d8c2b0bc619960ee8bae8bc759a405b85e3187a199440bc6b506ed178eb3480b7097a1fc4357837725462fc21bbc69509e60aec981870706f20ddc92a45038a06178a405c2b3048626aa3e2c75b0ebe10da3e1c6c703d2306a363c6c72b061832390ccc1197e32b463b87d50b3a60ca363c6c70e411d66a8792f527fd1c860ee8ca08d8f4a9430695d50d8d1c4e1e285228d8f18343018da10b7e169436387d30bb91b1e3018e310d8e3564b0f8e1e8d8f180c2d283c7106e490c70f809d015202ac2ce86950c1255bc1f98e3285531f4c3ec95251cc1030e163824b078e0fbc0d3966d2d425c9c13082a911fa030c05e86c72db11c3e251976e8dc71e1cb4646c78aea0e72362c7e51c611a2e9528b568ce70adc6714665a54a2fc2306cd2d03ee2cba2d8c3e70fd657e22d5c7552f2d15b62d787e12c0907163f581c4846f584411b807328b915869d997808a97032c38780228a8b0fbc4228563029a0d6a291c5a52222490c02083eb11060244a04408baeae49b4b03811f0ae2)) (q (ReplayFast.packedGroup 6 0x3c0978021001e04bc26cc5cd09b1003e00784dd11c61446b8084ff0a225d24445971e91c7170400784dd30c217343fd877912ba59ac289843d275e625226ec7d3001e28fc2e084dd13e6589c52096890aaa142c4714a41947e13744f996270fa6069c52084c300064d54c2e88e293e7023c2e6850513e600862e687fb016e1f4c01086af03ee07ec5bc8b7f06ee2d3a26ed895001e170404785cd275e49443fd838909ba1c642729751148d13762e092510712003c04792d309ba291e25196ab26a9144633d85112e0129163c7855894871e3c9f449f3ada627ca007c4510fa6173452185052c4e003c4714a4388a2290651f808f2d15003e00793548e2b11c438a48e383ee07ec4718b80947f023c1664a3d807e4b3217cc74905f128ee3d597dc946f07c45794a3582a22202519c627063128c61f28a1c945f42d481580cd20f928b61778fa8945701b495944318f4e10c2514c61f30391436a85850c944f04641054a25807e00ec29b4a2180ce01acac94a1f88a24b4a29cc7870a7128669d688fb143128762e0856302c20ce2141d82305051c3e1d3870f0e92155a50cd84302d5284ebc198c71c81146e28d91ae942315c42b7910a941f1df4053867c8e4f00fc3934187830e4772506c3b5180117d62f585f48b0b16143874a078bde28162fb867c907b539c2ac41a9835220f24fdd541050127ceb888fec93db23ecb5949e78fae31624f1c7d718f914bea21852e93c31f5c5ae49dd8fae2cd24ecc4c10b15275687c904b02f6449a4e8c439092d27369b6806d0d81235e03585548e97142c46b4169846205a49f9470f8b061d2c1d3409b804a082c04d424d849a1c3a1ccc3990e925baa328d2a10f1a194495a855893771f5c71249b98fae374a4d9c7e50fae1f8471c49b19bd2379c2158de48ce31cec39c867104fd26b63af86770f49144627f94250a2104be046812e8c6f10fc316863693570b0462b49a787a60f3464c49a585820adc673497789f625da2cac5950b1e30624d0d4fd0501146e86e851b232d144627f84510b82144411d80bf2d7d267e21d8496933b00fca1f499b88d648924ccc03d0c651b460d497ca887b5a24b468339099a1b4431d843d0cea12420dfc3c7041608ac08e81be932f0a0c14080470455264e03692b093230b4c7f6498b856e0b045ad49898d2a0aec383498789f613c4711498388a24d124bfc20b106d25e62b894d492e7142c28a497186321e2c188496f800a5d024b6c3d307ba50824adc0a912b5259e4b38b7506a62daa4b5c7290a0919e619c8513280e145233ac6750cf208124b3c35706b237124b0c78d0ab1257e002828492b702ac11d49598c4219f2471c8e316f125562b9809a92a7116cb8f494f88a25c024a0c4d10a2905460ad8150841702a4105491382b61554035819491af0f1c2b88513106e490c0558136911b01acc23435b9c3a57146e440bd8b8a0fbc928856302c20d6a047c0bd262202f4047890a84431f5c653408f811e24f411046c188b6156222bc02508ae1e3c2e14221817a62720a8c15100490786054827c811f02f40f0808f0d82088442dc5cd0fc22e72110c22103ee07943c1c7d7163d1b0605e81e1011e563c0f282ab0c8b1f5c3f08cc6883b05440888196811f078405e81f703ca023c42d8b0d03ca07dc58a85cd05562c7c47e8b9d059655d217cc22b074d023e0f281f703c202f417c8b0d161e07dc0f28b1505562c7c2e084f107ba16bc2e688fd173a0b2c20e87f5036a2c440478b1705b20d44285800f0d810be60f0958f2cce0aac0f280bd05f231cc6588cb31906235c65542f983c2563cb3382ab03ca02f417c8cbb197223f463a42f9817a078415584f103ca0be463681b518f9170e012864519510be60f0958f03ca0be40f082ab017a316217cc4f103ca02f42d788fd082a322a0f0c1e1017a07940fd82f90fc2329217cc7d72c4e329a0f0c0bd312a24fc0f081e503f602f463f9895111a329c2e18c9d0b2213c41e381bb193e31c42e683b52b8a1d5448f892110be228cb138ca50d2a0aec98195950d5e19843c1890305b2170c1e387790fa20e5417c9243036e15c42b98553289213243d842f9ac560ed449f81052ace0be41a882090f42244c04e80a90972009424e98792c59244e1e381bb2c5e0a12446c1e503f632741e381bb193e216c4678c7e90b724fc0f0d26d1636581c2b880a9004a056c1a440bd834e1714b20885b078e07841f7824b24a2158c05e823b01565d5c0db8837008e15d413e8285074e0b1ca9d952a84db09f4140861f2a7d078644683e52cca216c0fb89130fa623cc0f0826d126f1f5c3f08ba0922707dc44689132cca0aac59a491383ee2234489885a83c30784244491389120ca40f0966512262d8c5b488fd1695244e2d785c5032659944898b55120a2d4a489c5c5032659944898b8b11fa2e52489c5af2cca571448c9249003e2e44482c4f1082904261e385a7106e0424921428d86aa0a32471cb5f16f6233e27881b58b5e10520b2c1b52eae12b419c81650476229e115870e911b2234b0741e1836a0782446c85b127e200a438c93f2c76055c2ac888d274a01c42b88025012220da401d639072658ec0ab80bf02a627fc69c45e9900617a242dc85b3185144627f851090b75994bbc4747802a002409b406180760182339d0cb01aa) (q (ReplayFast.packedGroup 6 0x25da084cb310a8e04641a281ef160a18ac1e38b5b1316148c1e7893b16e62e8453e839d2aa62e64084816511150e761d7893310fa471c200434582324a94391839d068a0f4c3ee84f303de2bcc2d28825078e5aa404e852316a20ebc2ce84dd0e861bbc48c8567085649243df8b5502122a421cec119254a2a0c39183cf073a29f424e86b509e6106a24ec723153a13cc2d28825075e167426e96a9013a2494377887d13fe10044698966873b1c8c2df83eb2c8250242b182a9016e263454e87dd0d6a16cc00b837912ed0d1654e862b16b9046654d8b7914a22c4c5c08b1d26a216941e38825015602742dd96a917d629f42ce8695152a2d3c1a28b7b11a604644b78b5f06fa0ed4c1d88db1232248435792491146576c3328765093a243427282a9265e01d4aa9928d16d90d16412809d0b4a13cc34a80a9034a10acb7986ef113a0ed49248b5f2bb6582c1a2839d0eca1abc5b680c70eda0aa4b16845b27d1294647693508e870ebc33295432c05151e59885470e862e445bf81ef160a29443e98a7d07e623243bd893a94a329449528b5a8e8716fc3a18b3b153229f45404a9996760afc5bc84f30d2a1aa49d783f315324a945a74a9996760a24b0f82d10fa661648d24743875e1f8c1608a9f167e1a5c0f78afd0b4a2a645c983d3254a2d4c35a87432d521c1c27c8b8295332cfc34b82c10fc62a649528b5295331aa41448a98953f1f8c5508a9f16922a549528b36953f2a7c9528b2095431aa45504aa38fd202d2550d2a50fc61a541608a9985a22a6254fc7e32c3d2a1e2798a86953b07bc583454796622c742a38b7903c62c522a3d3510b4a1aa434a8a9b16762c4c15f85470fa629f4aa786b705522db40b7814925460b4488d4547857e029427983b916264d442d295d731065a0c4f7891912421164b549249116620544518b8117d619942db95db2de611c423185690eca2dec07a890d0386151c1544a9b83c62c2254cc7e9237d2a5e3fa83308477171411d4a958b3a1a5440b80cf2add2a4e9528b7c95232d343b68b56951f1fe419844e18b7e5542250c5bb0a021b3c25084e08e7b2d245b58b07076e2e5a350d2bb164919c633b86a10e7910de21b8670951b0e3412896aa909b4b24976873c8abf029434c855f10992a2657697a916192a1e00c855f8abe55ba542d50b05092a0e15d898b169d28ce05280a315e1100e1da8402937f27ec1cd8a3292771fa405a893b0b4a26fa540d2a5310529fe105882494fb29f45c087e3174129f63ea87d916fd29ee2ce84dc937f172c1f987a7275e134c4df4a7997b21a5c6174a778b960fcc9e297592e35085630d82148197554c0a180ca94eb1f8460f4a738fae31023e1c1430282323a370c3c3034e0fac1b282db2b765fd418996eb2dd20c3412487c286171dec370830b2d925a3215cc2b917c11b363f386cc94e30e6c1c683148f871f0ca504a6f835204da453c36505b60faca72973f02c6057c29e8339114d032e3b695c28047032c01181f900e64df4bed4a6d87825c12535c3c12be129a69528be894cf0d646784a6586ae33fa007c783001e4a944f04a558aa21e6a501c1fb16751e0e00792a5312a07940fb8a0305561e0a501c2ab03ca07dc58f81e503ee023c52a8b0a8aff280c2bf4a638fae2e02530c7e5170129763eb87e51abd296e34d8c688e730fa499d46ab814a2f4a250c73b0e72128433b86aa94b310ac64042218fca0882527c7d7184110ce34a8bb284ab246c12a400f801e0aac21981f7165527860f281f7162910ce21989e0949307940fb8b0c8867293c00781f70866122449b80b714b2023c5244a59811e205c528d61f168d10ce0fb8a4b0fae16bc0fb8a4f011e29442198a578b9a2e722c8c591118a2294af4443389de10ca39bc4ef0d6a1cda527ca4f13c3023c0fb89e116ba2cdc52ac5af09e24c02529c1f115e9293e00787f5011e294c2e2865703ee2954527948903260abc3eb8b4916d622f45cb4a4f8fae293a52ac1f7001e1fd452986570b8a023c52a819314ae16bc5244a57ac3e13c459c841516812956b0f8a4c94a7023c0fb8a4b0fae587c528c1e51615293e0f88b06949b07c45784a4b83ca2c7a524d61f1691291e05298cc944f575c6344a0d877628324ffcb8908562e5a4d3c0b72f3925de3ea9828813708ac04d4267857e099a40bc7d5102d19962ce86648e231c449d9495d823a27fa0f5c1f503d513763f1895c8043008426e496f878e289a186c30d12dd22661b6889892d31fccbcf452787c2149a454c7db12ed0f461e889a68dbb1b7445441798fce05e22d8c3bd0b611a7e2e08968875b18b434f437f875a0dfa11ac37d046919562d18654948316ecb2440eb82ee03aa51fc7d71c5927ce3eb8df092bb1a54c3243998f020e624aac7d71b4d238e39f8882801f07ec007488b972a2da452f89c4847708ec2b1400f801e625239bc3b9056a4c0a007c1f7001e2e040478b3b0fae620a007d641001e1cda33cc3c5025206da288c6951b01137626e8da5057e34da26ec2bb0566357226cd251072a255437f443daece1d7c102412f9b4e357cb0f8e2480430b0415b82bd1a7d003e01084510a2262540108451001e17040d384d9025e1554522966b0ac615c42c1878707260e24bfa8678825f1734007802109b25d9c0b087fb08a21de421e4021b12a) (ReplayFast.packedGroup 6 0x1d0c0f88bd118060ae4600474386e60b3c2d446cb814602846a14685843219b41f284bb021e07c45dd466d821e07ec2cacd410566090c4708dc885bb1b746e842198b2a043c0fd821905b9197e0f88bfa8433071410c45f983e230022e5c7d71bc51656087859503ee2d8c5b588fd16d116a61f288108b2b07ec0878219152e07ec08782190b2a0da416e83e50b925d642b1800f259e05c451c8ce08b2b07ec08782190fea567c16e42f58fae300a16ec1f714a508660fb8b5e821f0b7410c82f5021d0b7610c810f10d6043c10c81fb05ba1bc418589a3055207c42ca85ad183e2f5453a84d389f61b2a185c371023e581cb2f8a0a85bb5a9410c426f8ebe18ea087c2190b6208642e583f30f4e069c9aa93af278a5d641e280bf001e16240db810f06165d5c21285f904de29dc2f989710f2a5912087c5cb136e0d9408742378eda37ba10cc1fb0e8607c43b582f107ca584cb32836d077a069c2e687f1118208dc30785c90016003409196d704324944b71875b0ec21e1c3c98311033a19b428b85a9306a0b74a03967b09a6197c34247f188ee0f94167924685e30db4936811f2c0e022c2b782f12f391dae3b58a4f06e2022c4dd8a5d0f6f090c1599797084f1d3c213476b8f5a30842d785930f6e023c4608c1b180a554c49888c50ed6305a3dbcbd52c3e305a3d6c371023e581c3d6965f08491eb61e2837101165faa3a1c1f103f61d0c3e9865703f607c43a181f714c51d0e3a181f715f22e041ee85af0b26003c1548b79310613c459d87ad04be1efa3d6c7650eda229c5b6474386de07dc577800f00870f9440883bd0b925e742b19759017e1624670804329365c6a15cc6971151095612a892a85630ac415c473d89f613c45c8473b80724e1a28fc13d070f1db4aa988b724f50bd69d783f306e20bd421185f12dae147c3ad838688eb0bc492844279c765ef421242f587e6109c28f812314150bc69d9819c821f1dec08742e188ea1abc9c54225a1be0bb4178913b044a46f204bc1a70f4e0fcc05a9645275e025c9e2425985b20ec443d825910ba0bd212cc87910f621bc48d825884c70ed4131414f829e0b82329c3b52c65185e024897c863f40ec0c190e6812f025c18f459fa6b6412a2a3c07502d9149632982048a434b2454244eb99ea0b6468044dd86d64f5a0e9c4a303a51296275881a89432294bf3448186c60e721e9c3d3157911d61f69850873b0b6cbf742e5a54a3312087c3ed25ae5394b6487d0821313acb7840d796620424ae4810f01ae0b945c888b51726180c57e96690b724a945a986b50faa1fdcaa886570bc22e2c5b18135099a2e3a172c0d7021e0e7442c81612cd202dcb2083e50c06069c2dc92a50fee57b4aa786570bc215d42c684fd0992618417284dd08ea2c145b98b9516d2067c05183d9076e0ecc16c8b47103a21bc1df96c688eb1a5440b87d50f6a2bcc5aa8b511242028c45196f2873b59a43018617160e2e842cf80a30d2a1fdcaf68b970cae249c5b542eb89fa1d0a087d5c9021e0bac58a81d715f90bae08792fd05d61f543fb8695152a262caab89ff15110bae08780d7055622720d8c5a52c35043e2d2961b01af043c3fc95ef021e1fe406b8b8d1716142423a8afd03ae2c545478b3f0142195c5b187550766567429040d7821e55b425280d7151e151c51980b30b3a1fe428092a5073a2d5457f8b4107ba067c34d880b0566090cbcb88512a3a202432b81b105d62d921ceca8f10b21fe41fb93930cae20c409a84ed08560e7483590892a164b24220843f25da451c84d89e50c5a4264a6387ad06d2474206bc10f0ff214049d080d70592208c25086cf018e4d8c240873a81af043c3fc93a10a0255b449d8525077e0b2c4c78395272655dc5f5884d14260234276842b01ad1496280893b016628cc9c98beb09da10ac8448441087e0024c6385eb08ba4b4a252d56d094a2a3cbc384770e791296bc3889c88eb55b4087c975021e2e441548b8b08ea16cc3ea958315fa075c58a87f70cae2d8cae2891912464924404987d07662d4c0509557167d11d60878b93097a1fc4b0a8afd03ae11d458a410f92ea0aa43fb8967172a165c2848847174216cc4fc86030cae2c145b48a0d033e028c3aa810f07662074410882710e622b44928525094a1eda4fcd58325f9211e4b38b950fee0f9c2de88472c2a609c2d88b0525fa2da409a80a32cd221643aa83b7021e27945a3934f077e41bc3c5841092cf1fdc15489f90b66294430183e50cae167434a87d509ba262c4bb83bf2aae2bccab4841112ce2d2c5a68351021e574a528c2a913f216cc3fb95830d2a1f544c5955709e62a2400c89ff83ae2bca4fcc7f713f2180c32b859d0d2a22d45cb8b0713fe2daa45ac8b5097927e63fb82a92b0622742de98270b621a5449d8597254629445768af315ea27e42da83db01761d54adc966e94a3165c0eb8b0f13ff028c493c7552cde249c1d949f995da052457b498b8d5202cc51990a892cf2a545aa493b962e075c57f489d960e075c58f488b817657ea418cb3d15f62e141db8b608fbb4a44c3e474388a219969b193a68a8f0eec1dc8af089bb0ed41dd8af4893b554c41883d6883716944fc439da13a543c8f741098212572c5984119aea6575a084cb2b1662151c08c81090e462e045bf92a5169e29f454a43458b66)))) (q (q (ReplayFast.packedGroup 6 0x79c021979304aa355c6a683af056e05e212ac1fb2c3e38720f3c1fb1b3d06d66ba8e4b2c3e36c2097c097025e4a940da82a9012e02b6b1d81571006003408e81e7015906d6bc9804303f606d427d84f12b8a24649249553104e1aec3ba41b5836a010a0dcd26102aa0dac12a856f023a61cc0dc412f83f60984b3296ef025d09860fd8097055216b49528043082a13ec2788e550d76389212ad26102aa251a129c8932aa5025e0f892a5012e15b412a8c28812f07c495282532d3a025c058d78704e1025e04b80b084a7094c2b681f118524a9412ad61f17dd094e0f881fb254a010c12982552cca30ac4678c3c84ab305c5ea961f17d1094e95281fb2d3a094c12a85ad120a010a12ac3e518621724bc985630a3e3022129c255182e13c42e4926104dd05e61a983d2812f008c1e487e7012d0536952827081631bc415485090b5a4f140a6813d275e008c0bc80b11232247c3aa8415116622b428e84e70d0e10a4230833908926314041849282f307ec5fd40b183f622645ea40238b260b9c01180b10e864a94c4a40b181620b9c45340b1860e0b9c058817904a3581cbf98a39023e0dc41ce8541268502c6183960724da15bc2b8811f078a0dc4435819d00724ecc0588251032e20c4bb38261060e21ac1b8811f032e20c4b038a39033a4ecc93685730046173435483710f62094c36b843d10b10986bf582fb0726098415141238246020c0ce426f8b5a0b74137430780460b9c453963684df07ecc59425583e207ec610402385ce09543a192a500450146195955280470b9c12a874307c60ef40f285cd0d8a4be40d2836f0b620c1c4a2841104de2e7415783b90d2e014448c89212492213c00782a90f8e16bc01182db0f0e2084bda45af83ee2c4212ac2e7114e09522b6c1f117b509560f282e72622047c670809d0b6219a42b68255103632c435f8c628adb4c4433485b1023e3384bf9926d0ade15c41b683bd03ca0f8c4a2886b10ba5fac157819d10c20e6c9d9803901120bec15686af0ada21ec4548cc70eea21cc2d783d9298922a61dc93828adb31ac62f8c6918c60f642b648a7a54a010a44ec54110b922660288c1e90f7139c50f4873944e32c2130c2ad0e3626b4130486b823e0f140d282db07d21254477485d86e2047c67097f314720e740ba88988a2314446b7485990b2047c1e297ed2c6229c41c9803d2a620df42f597332e620b5436782ac90b3047c1e282db06c65fb2426ca47316e318a423c74f1175203603697e280af015c4068ed89063581c51c97f302e9209e71295531bcd208e3f28a3e80470b6c1de802290430014189481d8fae29823f7c46924051f6e82b90150a86411a24ad3cd09291e0e1f797ce8deb0af466c43a1807a0e82375d72f0dcb1bd437286eb24391bd691386f5243d1cde8fc85432245097e2d684fb04be5ca215cc5ef0bd61e120bcc2a902f21a1402182b90e6e07943c187ef0d0a010c0478823104e1f5c0f8881c8e6f079404788210556490439b87db104d1cde0f887369043023c3c188210556206a413c1f11769208e04786690f0520863e9836d2e56191240ed61f17491cde5d28bb50e6e2eca40dd61f18d223f4635476b8fc229ca15cc1e502f21a140218743011e0aac6318cb303e22eac33482b919611d0e021890a8d8b07dc58546bf84860ad446f805084df07dc58f4179855209bc342804303f605e43a181e5044119de0f28c9c84270d94c1c4179aece1f9c3bc817904261afc21e82050cee1e6a137c76b0fc21b143e99767001e0dc44d9821304de52323b5c76b05511fc60f28ca48ed707ec34280430e870794047989918c11a16021825503ca31b212ac2550086079433685b118fa16bc4f18595023e3384639809d09e21d0cac7808f0bf231ec63b8c6f0d2a1a143e3474398e613c49808c5a8d0b1644498466d83ca07ec6384669877a0dc408f84bb30ea338232fc39306da0ef4bf545f9a4da15d408f81a506da0ef41f082db07f609aca4d459583ca07c45d34331affe024c49a425580862922087c7e512a900a601486688087010c08781fb04aa165408781fb008609546c288b103f6043c0218255066216560f88be48663043c0fd804304aa361417ac3e509761d0a12ac25503e20bc43f888c108ee21ac1f296130fa65994154836d17da2fd45f38bf70d2a1f1c495891b26365bec307425585ea022c12a42f59a6e0bd46d385af1b3a13c43eb930085eb0c2c12a42dd84be554a12ac1f117d1010e08782dd04aa043c1b7800f03ee07c40218af285bb07dc5a54255821e07ec0fb8b4e84330954aa9410f85ea086408781fb0b2a0cc432f85f903f60b7232fc10f05ea08640fd85952f4e0cc63e983310cda0dcc94d43318fa60cc44dc459585ea086408781fb0b2a250c32f85f9877e1fac72145958b2a043c2fc81f1180517e617a808f021e1a1415485950bf213ec00f8931118a16b42c985d28b2b086417a81fb021e023c45885948d0b0bd40478219021e07ecac785959ba63734b1f85931b9213c42e99793119642c46dd42f58432043c0fd85950fa60bd446182dd8b9a0b72336cdd10fb6374a17ac5950fa654942ca866d021e07c417a466d84321aec2ca87d3021e07eca9289b88b2b19b410c81fb021e1a142ca82710cbd16563368219021e07ec27185948cdb0864336810f0d0a) (q (ReplayFast.packedGroup 6 0x23c15485ad0b26006c95681e5130e06d41458261000b10542e98005119649247f541b5836a0f9c0f28ca5193a0cac33641b583ca07dc00d8b8107ce329a0aac36b02aa22bc0da40058516092c1e381a503b231fc08f83632936001439c429d821e24f400b41d9858a0fea011c353060d003eb32800e8037043c00d84f700461b3400d810f09ee1f9c14e8023029b5c741c9939f06e21ddc3b896e9049d006e21e84f7029a07ec2e68ea1021e008cc4a96070152027404782a90b5a0f0c2498593023e1fc413086770d2a13bc2e9859106e22334491889f0f5e04243a78beb0036076227bc4f7087b10f445344f7887a05340fd81e518fd10f621e814d26aa13dcb5281fb03e213ea20ac5ad021e105227dc14d087a307c60b84fb021e13dc2c986f1055216b4abc983a89ef10f40a6963689b30af41608c68892706ecc4a443d83f608840a682a90b8e10f41f983e7092618141e3810f03ee2a045014493829a0aa421e96a507ce16b408781f705ba10545bd443d8b5a05340879895002e4ab433b890504c10f9e0878103002d0886087800f011e005a0a6d5eb03ee08840e2814d2ef108860a69377029a0a74bc3810f13c2295c0f282bb161e0ed41f3957c829b56240a681c5021e005c51b8221021e005c2c98a4d056a13ec45483e78d5e0c063f595f68443043c00b978703e22c120a6c7eb2f0e0f9c0a683c103cd0536087801725f1043e0a686c3060207940a6810f114e0882209c831032d0536209856d0fa605340f286570c89104e0f2856d021e1f4c249843d016a1b6402143b1ab1e19a2087c4f7021e26cc08784f7076207dc49b43b1821e13dc3e983730762567c0f286448763043c27b81f10ed5043e27b856d021e07dc40e410f8ada13dc0f28221254a15b427b81e50442104c0878103820604444ae83b10026082a081c93f08460e4c1e381b70206490a1d8c5c9023a04444ae833909b1043e27b84130ada043c52e82b30b1e14840fd82430b9e17441d883c905b2169c41187552f2e147a2d3d6290a3e027434d97aa8b1f13dc2b681e52f2608822b6c4f703ee277420986bb03ca13dc4f3441389ee07c4209452fb1563552290c7e513e5147e4dd87df0fca389227bc14d06021b0a0a6c4f7038a0c0497d84f70602053227bc30109ee138c42d44f78602173436e82f489a7019c0b644bb89f613c46584301af0e0c02252c2c725250c06bd3989c84470f1c0d2827304d6088c0db85ef0601124e3f085ca887b1f8464544138fae2f32207c42b17d50fb62b781bc87a70a740218b0e879b14bc5028762879325b46d383d51be10ea62898a34873b1a541a995b280a31db4028437b8b2e129219ed50f0a41032e2d980ca86571f5454a43078b32574a17ac4f5263d07ce1d581f285bb1cf406b426b800a09aa158c6851b110a761738742842b1df419e414f8faa5702019c0330429005e0a780172cce0a72151d21317d5005e0f282a3002e310a151c1e50546005c62842a385620a8c2c7814f002e0dcc44896c10eca1d3c16e84bb09c60f2c95783b90f66246492487bf03ca316216ec2a30562053cb6087f500460dcc33d852f0c4e005c05981f103ca62dca9b8baa8563079400b8c57053a005c0a7858f09c64abc26942a3829e005c011829d09c64abc15181e5188d0a8e5f584f708290a7600b931084e31aac604426f86e6066a130c1e5193d087e1a98c48824b0484285812527b107ce1e6964c829f005cc4e411b8092125a00fcc8b191a007c34240b187da1dec48a409786d65d141f4814f0049005e04b92a50162005a04bc0172d4a005c1f9809703e6139c400821f02424ebcb1484232766011408d86f70339087e059809703e62004011801707e64ebc06280bf045a108c041821e844b08948c74255808a14ec3ca85ec83e7025c00b92a505a200840f9421f887614eca8b804c83e717348d083f308464ebc28284cd2ec217fa00bc01703e6025c00b82a9053a055c4d4821f09ee631210fc097002e0aa428585c502ae1554b77963b0992629c16691a083e75994154417985b20d4c9af41258242169c9d185370eba4f8a00bc017012e58a4bf981bb071655941c883890242169cb3392a5081e002c02280390bda14ec3ca98a7059a46ca00bc017024a13c40f88bd8824b07c400b80b3012e0954611860f024a020c21d804d033a087c29d401783e205e400b826100462f4404b83730fea0ed41bd81f284c307ec5ea417983e2025c00b85cd04aa0dcc3fa9775075205e41bd932084ab07ec60b961f14d107ce5eb81798b2616b44f488470ba5005e04b85cd002e599c35487fb03e605e412a81fb1ab90956354817904aa13c43dd425583f6388a0bcc4fb243607ec0bc82198d2a35520f9c1bb0712048428285c9084610ec04192510a7606742648797133d05e627d86972435005e0f892a5002e30bc5f0961f17e9005e0f992a500861724930801702f223f45e741798762157c10c8be6802f010c2d68bd917da302415f86b5048605e400b89a7182d07ce9528be31862587c5fb41e7859e104a0dac1cb022a065a0bcc3ab02f207cc158412f875605e204bc097025e06d495281c503ce0954b0f81fb1aad09560fd8e1c836b4a940218097025e1bc40e282a90b5a5a940fd8987082904be952809705ea025c09780ad055104be09792a5036a) (ReplayFast.packedGroup 6 0x6600296b6801f003c04786031136169425a80212cc61f4c4768027003255ac02b80b103760484b14838903a25fcc04893b304aa108a058cdb1025e364a02bcda500ae61ec6ce40579b1e554c6d34019811e1694007860311da076402b8027096a0084a1a84e70b4a598c3e984b52ad6254405881cf03f616cc09780191c0507ee725961f1ae9073e6b986970d2a359a02bc1d9001e023c47683b5004e1694b3187d3096a180c4a88057016306ec090962907125fcca2f8423033a01143ca853a80af38b46ab8e2b0abe3872013c08f0b4a003cb3187d30eaa142428c81d90a8202c42d296630fa6254400187590c0612d401082d1286a55ac2df81a502ee4ffc92197f3071207440e784230e221324261802725ce584402b41f3a8b6158c0f2c3892d4d015e8189163233e466c324846500ad023e002808f03ca368c0fd8d9503e636e43ec812f2aa60af44958d3d12364ab4ae28dac83e7001404781e51b4607ecb5182e730ce0ed400781031a7a0af46d5859d0d3656cc3e9870283cb0014047800f2cce0f946d684e31b7207ec6ca95e10fa6094a047c1f3011e07ec0ec8263056e0f3c1308005076a38347298e5b1afe0b6409081e484c707640fd808f03e61d5415b825f04c31f64097822084bf001472997ad1afd023e04796a5001d08860028dfd2c3e353a0f9c08f001e1aecb528d1703e507eebc9800e83e700140818d5b2c3e3882047c005001e023c1fb855b000a0f3cb6793c5275e04f405b82a1056e07ec3e98a5f03e621e4429886310fe1d94b4686af271608841bb8e59255a35f2110c0051c8e4ab46b5410f8b3a0e72047c005076a003c0d682210ab60a84b3387d32f26023c12f85b32aa624ac48d95c5021d097e00282a10fa6040c6bf961f1ca5023e0028e0d138a023c7004221800a138c710801b0fa6587c0818d5a83f7001415087d31bfa587c0818d4e83b3040c007407f88be01fa007c1d92baa003a0fbccab03e3142402941e58486167434d80a52f2e202ca8e874f10a215ac250853a801f003c07b41d9801e076462241db8fc61f6466341d9801e03dc47683b518b2313c1a28c5681ef001462a400f83c603dcaea800e81ef0014007804307821fd4ac684e32ad20abc00b8c55003e001405d80f71a0106d60028d00821316643aa84a709520a3c2f140f787b606841da814905b21db41eb95fb105620bc41687ff10ae2194148832e80870014686400f8086560c00780431b4a23b46d387d51b3a1a54c1d8921114625446cd80f700420b4435491aa81ef2094956809d0212367a007c0432b06003c02183b5194a23b465385b312ee3272007c0432b0602ec2da804311da06d401082d103b258a407b8d5d0d52003c71141d9804207646ae8e2b04861d54bcb8e2283b30084173814503b21d5471641d9828a3894bd68d5e836b16941e392ad248604140da8e2b0a1255fc3e98052836b4ab42da82e7028a041c7164145865661f43ea929106b5041e2d283c72486041471286950ca503de16880210d525b4c85b809f8d2e0862021c00505421f4c0218ca318f2330cb3384e3196e3314047d5c50b661f72021c043003d001e34b83b5013e142413397b10706001c0a2810701ed010e00281a105421f4c05d83db0086599c71a855b05764ab46ad82430d2e098c41588550b8e0f5c1708dec808716d41da804309c6023c087c0051cb2396c4bb8e46811f00141ed80bb0b6a0a843e985092b8a246441481c7027a023c058c10500a5023e1b981968087001405d82a10fa60ed471a855b1c520aecae2891910520f5c6f68e2109e64c0c35780b0803f0014672401b800a0a8200bc0051a65003e34d96d3216d00160fd81f1000a5de4002800f254a242a007c017000a07dc00f800f07820884154890b07ca006c047841500860762047c3e504420aa41e0810f09e2172436a8563171604f41c38a6b16e1010e1f2822105520f0408784150daa2e2cb0f83291681006e007890b0036043c5ae8b932c3e0ca45a4401f83ca0f4a007c1f7003e003c1548043076a0f941e082dd082a023c0da81d98daa2d520dac00f055216b41f283c10daa2e2c4bb8b94811f006c36a8b96803f07dc52b937713c20cac00d8a4a802f507c002c005003e06d49528005021e005c00f958f17722f2c08780170b26023c154825f00362f320dac10f002e24f40878595003607945da8017011e0aa42c9825f2b1e13d200fc3e7000a0a740878017000a079400f958f0975007e0f2810f002e023c15485930036007c6598c7304be563c658401f83ca043c00b92ad0036007c65d8c7511fa563c65c401f821e005cac7810f0b26005c04782a90b5a174c4659249082a079400d801f0bf206d466387c7138906d60f2810f0b26005c04782a90b5a174c46592490036105400f960711a2201c466891b0d0a1a544c482bb26361abc385874f0cc21ccc139827b0dd500160da98c3021e005c04782a90b5a164c00d92ad03b20a2c130867703ca13c400241d987ce043c00b808f05524ab40ec81e5078e16b42c9801b193a098433684f10a120f7420a85d318fe232c466811f2c0e49b492488ab0ade15cc7f581db11de1abc3a794490a3a13fc20741d983ca006c6538e2d1c4a010c2788414836b06d4b2b810f036a307c00d8c21002e023c154859304be2fa20dac10f002e))) (q (ReplayFast.packedGroup 6 0x317426c80a50232009cbe186ef0c3a00dca71408f800e1694ad28007104a0274956800f0c5623b405881e31916320c0ed8c8509e60ebc04786ee817333b4058c007001e586400385a52b4a001cacc80b1000e169400781070f2a02ec54682d5017204840dd96290a760e24bf9804526d241e205cc007020e02ec05c83510fa602c4476812f028e09640a24147800e23b405887d3017602e409789510eb20952097c1491a2102ee0838351000e1f4c05888ed0b4a003c31583c7255a490c08280bb12a2051c097814587a21dd4160869d03c6324a097c1e3025e0c1c1608cb88177001c2d283c724860414956800f0c56041c1a887d3016223b405d83d1028a0c1c0f18cba828b1dd470282c10d39041e00387d3016223b40078541028a041c95282530eb206e412a83ab03f6041412c877517d6078c27c8c5f03ee05cc64941fb83f64ffa12cc1e309b204ba12ac6a9021e24649249553104e1dd44d8869523e5094e090962903f75fcc0fd41b9801e001c08392a5028a1f4c4768149037107ee9ff8197147205d20dcce1b1c5a38e46af8e2509f20ed40b9c42b02b30294377414d8b7e15120a2c0070fa602c4476800f0c56081c9568107028a01a4032814707a205240a686af054e0abc09781e3043e1a74649414d8b661f04495891b2b8a05340f18cb8829b0eac160957d025e33fa0a3c007104a027495687d3016223b405d83b5021e24649249553104e1dd44d884f30ddd051600392ad020e1d642d283c724860414103800f0c561f4c05888ed033601d40a283ab028e0abc0a4812f0eea0534b418661054505360f18c908293078c62c414787a20eac09e85a5035a203435781470b661f044968865305e1dd4160957d19fd051e50d8146828b001c103819b00ea4ab408387590fa602c447681ad0176051415783b502921984683859d2d062714715875503b105269098d04828b001c103806d001e092c058977b101a0f2c3578144828f051c4e280231cb9051e1d582c12606078c0fb4145800e4ab43e988ed017616cc3e0892b1236043e1ad95c5307638aa083c951000d02ee9568e2d020e38e2058c0072b32001c3e9836b001e254400180b1017604849568173033902ee007800706d602c42d2930d0b7625442a080bb021d02c69ff91110da6047408880b0821f001c2d2800f151a0dac1f48541034a28e4bf9945f033a04740d992f105c654ba05dc5bb07d216940d283c70496081c17183a7002a08c4063851713b21d32058c0b1004902e6952800e81630e2c9bf4007800a33d4003800f01620f8cb3384e32bc21f4c00283b51a02349c69987550b320762003c00f0162138c0dc80bb000a0ed41e0901d0fa60fec16482af2cce31546938d311a66288c2da85992b8a1a5c1ef89191242236c4149249109e1acc35887bf0ece348400381470172271a05dc00511ce335a058c005001e010c05887d30fb2078c17280052d0e0a82058c0b10086003c05d810f03c65a1c9528005192a319c65781191989043e00283b505161b340f18cc5192a32bc2ce81d9255a5ff205dc00f254a00141da96af03c6330c64a8caf0582043a058c005001e06e45ac408b876a100435c856504b1009e15e869b014a0dfcaeb400f804e560c0138c27001e022c2d28d8511da36343ec81e318da55ac6c195531256246c25a8d8b14f6361a045c0272b06009c2d28c27001e02c42d9808b2cc612d444d94350fa6008427383dd084256146a3961f1bad022e05885b3004e1694613800f01164ab405d8c7f19060ebc4bb95a5191502ee2d981e3028a02ea045c0b10b66009c613800f02921f640454149984e4e742d28dc912ee02eead28dd08163009c47685a5184e003c6e980b12cc6226c3e98d492c3e3762058c02711da003c61381e31919023e4a88a588117078c641961f18b9009e002800f004e0ac49368dab0ade16340478c7924c20bc4045830b1b2a368c69e8db90eda5a8c1d7869b0b661f64bd287be811f00144698dad0a1216d40f18da309c60ec46dc8db70dba05646ca81490eda570caa94027800a003c04780272cce138c1b980b12b3e0bc435d87d31b82376c6f08ddf02061664aa98d4512560ee434b96da8163001427181ad02ee015cb03809d076202c405d832b0d6a32bc4458dfc8177001415087d31986271405d849c81630014bca8cc51c1a399472980bb07ae20ac417889f1236205442b88070299015e0028cf4804f023c02b802706e2022c936858d061602c421383af056e097c3ec822103b35d4c3d940b1800a38843db8d5a804f001402b800f1b9e02c46f087d90206009c6a240b1800a0fcc0818dd51a8a0e14b0f4057800a023c0078057078a02c40dd8ac1000a240c6518e371c5205242da80bb0eda14241eb882d100a1522058c00f011e015c1b8811f0a82104c007808f00ae581c04e80b103c603da058c00502ee240c6518e2107aa02ec1eb882b105e227c48d881510ae201c0a680b11c69053636e82bb09e61a54b0180f5096e1c2c1bc8715052902c63f3814c811f003c04783c109c655a43fa80b102b317e424040b1800a37846ef832b1ba9023ebc9800506d6003c02b83c5023e0b6c477808f0ab6581c93697ff0ade15cc3e29449032e067427f81590111023e1e2811f06d60b6ca4d81a528fe0cc4b034057800a5d32013d61f1ba9) (q (ReplayFast.packedGroup 6 0x180c1e8401187ca5e74008856281ff02a41f280ab04760aa40039467052e15bc29e975902e203fc19483ce87a3005c12a801f102e09621e7c24b00361fac12a8017003e0cac12c40ff87ca0f040d283cf2f3a158c07f8011074e15d4a3343cf87ca0f042b7857d0352519a1d8c3e52eb6082a1d7c3810d5246921d6c7d300350eae021839d83de043a1ccc04925990e2e25f858a870f123401f8444870b1974a16400186461cfc395876f000224444249346870702cc8504159872a60940ac4005800a13aa06bc00501ad0e060028e5086ff0014b8c437d800a5a521bdc00516890de60028d3c86ef00146ca4363800a37da1a9c0051c8d0d260028cb6868b00147144331800a36b2197c005195d0c2e0028c9485f3001464442f1800a3882172c0051c2d0b860028d4485bb00146ea42c7800a2d9a151c0051b9d0a860028b9e853b00146334295800a35aa148c0051ab50a3e0028d7c851700146b8426b800a2cc2134c00519ad099e0028bde84c700146164261800a30d212fc0051a4d09660028d2084ab00146984253800a3462128c0051b45093e0028cc4849b00146bf42398176493a115c00504722714607822b180a1fdc2dd88a1123e4de427384fd2a8e301c6048c0b08561a5425b85e304e22fe42d8955718260cac5f34239800a08ac60295c9181d08ae0028c0f0456572c4e2422b923e29ec60442238fb238aa10fcbb503de329a103c091306907ee47d945e83ef169493680f4813316fca0480990c1107964c693c483c31bf437c86ed23e247cca4791f483b71104a87803f1fe106fe3d487ab040906ee0dd8bb7014a2f0a0ddc0a11e1506e627e940282e70fc44644159871252e20a4c0051b4607bc5f9414780d611720a2c005310904962d29670824300146bb8d3d2e5235fa087c0051791042648c90b117cd041e3ec8c4081eb001c15481450b72169407a8121024903d600382a9028a16e42d285dd0fa64c342738023025e106c083895117d603d464f8c9d18c2329421583b902b103d601180070552041c0a285a5261a106c2dc85dd0fa604bc4a8800317d6341c35485b90b4a17743e984e7034a03d46a08d5d1aae0ed408786950856248437788a3013a0dec9ff8569020a042207ac4e70772029434d95d713de248421588151c560afcb41847108c603d490281c3258e44aa0a2c107008504be00382a92c760794b1c4107800e0aa401181070b72169498685dd09ce1f4c4a880ad024a078c5f58c43189e02944f7842b18a10486011800705520694b6e81bb2c5253ec21d839125e20eb2083c007055202b438240bb947615fa058c45320a9026e00296b4811f167c047920f08de47c2047c473111101e6049870e804b165cbdc4023800e0aa400781b1000a003cac782a1000e0aa4007893d122e0dcc20e958f0d160f1c0d287d30046101c11180250006141404d88f10ae215bc03c815b11ae09ba03cc22b05f20e9c14285530e8a3ca43d04025800e0aa4007893d122e0dcc20e868b08ae004c054808f11e24eac2ba80248047003c00382a906e6563c34583c710220e5403c85050046026e20e80a904160544c3c895280f30dcc20e868b08ae01e405495972975025e1e3822b041609f203cc68b078e107440885c3072a0782012c3c7034a10742e1801305f1008e6d494ba801f0f1c00382a9034a06b40dd893f001e092c1458079004a16e42d28207104a23b42ee9243002600540ad809d0fa61fcc22b810500061c3c04b83cb0eca02ec357809b01620b0469489c5004633da058c7650fa60ebc0f18c590f7a24cc43e8401043e311a04dcd110f7a24ac44f891b06b6043c6e38dcb1ba21a54b794025800a003c00382a901361de42ad82c7096224fc43b80250f1e1e4439a4025800a001c1548151083a066c1be802500d60e044a0409b800e0aa4007893f012f21dcb1581510d82009203cc93f078e1e040ae809712f202a40de400f8206001c154800f0f021de41fa81450836001c154800f0f021de41fa814509621dcc3be893f078e06ec0d2824f00f249bc3a4809b02b661e408384410241026e9379307025d01e600382a9001e1e0449f83c7049a0544058823900f2490c0ca8571069228d404440798136064403c40b1800a24fc00382a9049a054400781450f021de40cb819b013601ac1a496912e3e134405887192d2a345c8c94145800e0aa40078779078e069403885a5040e00541cc937b0177056c2e085dd08b60d243c7858130f21392038c0050ab5003e49f800705520f1c0d28871001e49bc4e68071106e06dc983857512f205740c681452c4e0fd405d4145800e0aa4438800f0b82273441b85710aa625e426483c7036e062c4c8400f800e0aa449f83c7049a05442ac826912f2490c22d800e825f4db44af82f88243029c3c7878b307a09ac319410791021144b8093310b0902ee1d387450f3e1e84c1096d081730014b65407182b601c42ac40b192821c74b8f409b878e069408e8111001e161c17c408f878e15c428981bf0b09003e08e81110135001e0078007023e009c1f1926d06be0db4670856f08ea003c003802706be2272013c00f254a009c1288006804f001c0078c2705161c12003c00f000e586400385a52b4a02c405c808f273a023c00388ed016216940078177254a4c34abf84e70fa6078c6458c83191a) (ReplayFast.packedGroup 6 0xbacbac9641254a069c1d380ad01ae150413a866b0aa60e642c298d500de0ea418680fb27e21e8432880b10002470c6b191ca8003062480c8189203e415c3238000875302344c04275834e05942e285632812130c28082fd05d659041d380ad01ae153c2c585d7011a260407d827486f70dec0c291c323a6118c8e5437ba1e643fc23190ec85ff05940d3968d016a153c9b284c30bae10c217ec16505d6590495281a7074e02b42e2806f011a0dd417e82ff2d8a4d9428082d306f61e643c8839886f7484c1bd989a873320fc2ee437b8c6e00820c0d1252396060482342e989da13e4691422d878e0ba20b2c165002208b21a9c0ad048105961a980ad02c90d4e0568416852f028c0528bb680330064155822d815a09040214019815a00640b2c1c102af0a5c0f4826a803302b403880d703ea00620a9ce1d01463062062cdf11bde205c6f340adac7605940ab819b032e00ec05f8153075217c4062822d015a455a0b2d66502ae05944bc897b015a0eaa0b2c78f02ae58ec0b2954f0bc215c4264851482cb02b4b3283aa80335c841728417254a059400c825105220bc41a4c0a50d365b9c40543318ce210da194c3c3050226fc13e412182422ca45db431988ce413a189c4730fdd0c3e2b894ca860f1cfc2f442f5a2e646042a1911285b30e24b7c42c9aa160c6414ec62907310a3e5328d0684eb1e7c10d87a484cb1e349d541f19c3a387c0f88dc8848b25e4986424183ea035a09bc50b0a2604da10ac42f2051013613a804c84134b244d041c78fa6553a0d0c1ef176d05a63ea852882bb1fdc32b415584c2075c1a4401f803e09ac0f4811b83ba0a5a00fc01f0592006c08d87eb002d046e162826907720b2412a869700361f4c132820902aa015c79e825f0236166414787b5036a24641ec88292492554c37192a501ee011c2db88db0e665fbc35786a90ebe08541874155858a09a41dc82c904aa1a5c00d84090fa609941f182e702d205540da800507b24a9407b81a10b6e057437185c1008e599c12f85e30b32246446d8829249221bc35795db04821d9419285850aa6071c9fb928482bb001c02341558d2e05743718007021e3a7405080471246055440483b304bd05a616282690592095434b801b0fa6099414e81b502ba1b8c003810f1d3a011c48f8155048a217c12f82d7136905760b484dd02ba065c01d898301110a76164801b0fa64a9414e825f2cce011a14ed2a501ee265437185c103420b641ec831d058a09a41dc82c904aa1a5c13283e30bc61664ae883071232236c087810510de1abca338ce1033a09042b9856084cf0a740eb8266852f043c00880f6851f0f8c1de82db092a0c4a132c2c9049908261648209049b102c00d420985920b141c082c900360b1412684090fa654e410482af021e4a9414b424d85920b1415792a505ea52bc2f5862f008e006c3e9820907c60994147829d03ba0dec08f848114e20e048d197f3052a08f427982ad0d5e1c1c48092492c161b641264265813a234c00d87d32f860ee41c0835304ca1664b0042f5a54a0b2400d87d3058a0f8c15782f5034a581c67080d7061a0774120829d11c20cba17ac01b0fa6082415782f50652099cbe1826286530a5c0eb869705390c7e19781d704c50a5e0eb829d0142622474e428da4963a72136c0a902a2218211dc8ff014230c2105c5110d2e1a6c72a41c58d2e2f620dbc6950d2e318a0c9ca5b196105c65f0869b185d057e0a08143192d046e0d281a7008f03dc0eb810e802300441558603008e005a07fc2bb05660a3a04bd0df030640b2023c0110912011c0b18a30808f011c008966501ae17141f297590912590430183c1012e03fc0af84110fa6046c0b883810d52071405f858901920ddc14682b082e30b2400f415f8816006caef801e823700442e281930c064a9419840ffa9121f4c2d480112cca035c2e281932c82180c1b78057036a0a3412f409780220f942e2856302c2064cbac86030782256c0db80ff0b5252247f6899713921c94282809704da114408d40ff808e0044b3280d70b8a064cb208603058a0b2c1bb833100361f4c14681650561011e3dc8011091202dc1f28603051228740af80ff0092011c0b882cb07a105c61f280110b8a158c4ad8489143a058c30183c129120a047f68725099209b424b850482bf057c301826882c700ec01c8ce082bf057c1598243002217140c9860304b2097c2d5805682bf004424483e5143a19e49d9865702be0dbc2d4415f8022122405f83e50b8a5d642c4966501ae102c4c040118552001c0af986b2d2e05c40b183c10b9226dc00881b682e3057c154800707ca0f040b889e501560fb42b141718552001c0af986b2d2e0f0407f80f900220ec41f640ff8c0603fc670416382be0aa400383e507822794a2e88bf0ac5057e1f294a50552001c0af816327220aa4003815f02c6035c301817119c2082c9d9836914d60e0435481c5863e06240c2900a82e30f941e0836908221fd41e086a502e2180c05b81a5037a15d443381c507a105c60b886a50552001c06b823b00f606247f7423b8c060aa40af81630d4a05c43548381000e08ec074833900763fd211dc3c12eaa41320b8c3c102e229ac06482cf2e0905c6352816302be0f941e0817111e61cc4392899682e35e8c0d283c10d4a06f42ba8867016e))))) (q (q (q (ReplayFast.packedGroup 6 0xdda1bdd02720561ba481743638336035a07dc0fb1add0d0e365834286bf0af46834313834a069c9a84101833a260406b40fd81fa040412942e5a5ba034a129c1950625023e047849b003908ee3fb809e841b08ec37e820c847744743739118843b0afc13441e58d9e1a9a0ecc21d050106d624c823b003900ce39f80328293484c00e4145a54a052208cc42b0039014e00f89450289009e0ee826a803b094c01382e5003a0d7c70d401d804e094c172801d0b462fac25a8e19004e079412994b50722384200ec253004e0b940f28bc11c26166c0da8c9b00a638541dd83632ad6007408c837b03b10466013825305ca06d464d836303ca2f041dd8e1300a638542d9874f0eaa371c1b881191aa65b5c0a68d9b1c2225dcae58e188233009c1298e11004e094c17281b519360d8cab5801d00a6385408c837b8fa61f542f085011c31014e1298027036a326c0f2805284a7094c1b1c0d703ca07a45e04353b08a612a129c25326f214045f583532b160dcc75683bf30dd0d4e3fb825283cb009c0f2835317d60044aea8e1886a7009c1a941e5804e07941a9c37b05c907961a987f706a61f4c0138e11004e0e340138beb0b7e0cacb0f8e1b1aa60794b254353804e0d4c1b18389222202741bd8e111c360e463ea8695150e0e3638b8d9a86c70d8c1bdc01117d50d8e1a980271c22386c5f59409016e032440b8d9a86a7169401396150b7a51542ef87cf03ee133406b93af03ba326a077c2d30c560b52013cbeb06a609041fb82a9004e03ba1afc72317d50d0e14b8bfc86330a5c61480a11acd0c4e4be80d684db15ec2ee400f984e003a00ec26d1bca0d8c5f58011180e07a45b783e5003a09b46f2836317d6004460383131bf237cc34a84f3014659a435480b32136133495284bd214e364435a8dfa862709b46f2836317d6004460381e916de0f943fc8a8f2c2653e46a58df31b7a0edc6fa426d87ee07d40f78b6f180e07dc1b141b583822faa071c4431d221102042c0b301c5005e042808d00d61242002c3130fd609b402392a5062609b402396650552005c1f283190fa60efc1a181b5000a0d7c20683512e490d7e136804707ca0b2c2e49251016e0f421a1c26d2f26011a19ed2a505610c6613680472f220c4c2d887f506be0f42014c2db07c200a2136c68b0046001c08f960704da0aa2189d58f00350bfea40801e85fb16949ff92432d6601940e842f183ea010a175c0ad055106860d0829084c309840f7834484c70bc40f782628137026c021410d852e043414a4275882e1bc475041cf839e035a11dd8bd06260c64823420d8dda44d20e9c5a3290e551a0e7c135130107260e486970d2a33420e4cd230d3633620b0c0f50755043605280a104c503ee12b823a81d705844de40598c86505a000c16500b2137c27e97510b8a1394075800b00020e241c980ad01ae514c07d954f14864fa43c381612fea04d41d440fba222256cb55405980b2059400082eb039202b406b808d12f901660b2800105d6072407583e5071200ec02480412222156428a85712afe1f4c0298059242503ae07581650b8a13942518a1681d700040e483390a261452000c001143a00042e281d309c901be14b852f0142305a000c1650cca4a940b285c50ac6502428082ff016e0bac00082fc80a702b4037400180a6059400085c50a0209d41c680ad01ae03ec00883bd077e04d43548689021a00fc075410d8a021aa409a80d7021a61843fb82050732029c4cc9212821b61843fb888f073218843c5837a81f703ec056816505d6023207dc1650b8a158ca04850105fe0bac13a80fb0db6043207dc0ad01ae03ec3ca879313020124909410d898a4bb419e905881f74a9402981a702ca00041c885c50ac65024261850105d609d405685d70b16153c07d843f0cfa484a07dc0d701f61e649098049041903ee4c087a100921a941698a2900420852029c1a702ca00041c885c50ac65024261850105d64a9413a80ad01ae17ac21f8a110b1603ec28387d30fee17d4029808d05a6484c10a8799004226041e183c70269014e06b806f078a263401082d1021a04148d5842100a6073a086d3ff0e22025c21090dd021a073a13ac001072205940d3830d2812130c9d4416193960124b62400182ca50240b2834304ea140427e952902c200041d1839b015a17140d380bf0672130c058830d07620e6404683cf07a60124507921287a7035c4c0879124264b044b880eb80fa03ac80443cf819202dc17e43b983ea07a446a43b1834e05941d184c3061a02fc0588161067202b42e285d70b16153c3fb84fd076213f404643b1873601bc06b83b1041b01f44c0879924264b0410643b1809204d490987930f325fd2106c9810f2a1e64909843f2592182c82a905120a6415c80c904f0e7e1a0412e863f03fa08321a1d52902ca0bfca04433d93364832186c5a326d509d6332816483cf0aec1608d9e80030004931816509fa000c2ba81c6800305942e294090ac60bac05f82ff016200040f3866502ca4a9413a8a8f281202dc2e285630ae2168c2eb8553067a10441a18a0f24260bf668e8d1b19be205c68941e782ca50242e28563017e02c400092a505fa4d8c2eb850103cd0bf60b294090b8a158c05f80b1000209d63fb80fb82ca17142ee40b18b4a2634b55400182ca19940b285c505fa) (ReplayFast.packedGroup 6 0x4b606b853b025a07a45df428f84be035c03e828f07f20a541a883ef31aa0de46844295852a0aac14a8cfb06aa33b21f7c25f01190f7e4d58c4a86ff01441bf43cb81da036c0798ff884bf014410e81f70172572c12f4379823240fa153c4c9054d0b5e3cc85dc857f42f48608391218d0a9e9fb84c7054d0aee84f8269a1160e44849421d9aca01461348051000a0872134c8b900a101c61338070843b087412a4251800e0aa20d0c1a103c609a2113c045269d03d600c80f480a3014402140ff87960f7a04ac095266902e607f95cb017103fe07f92a502f106fe05197030faa348a0bcc9a5018903fe6b280b9a54a05e407f8005017105e6157958d254a0df205cc0b904aa0aec12840ff84aa03fc15f8378827b04f415f82c1199904f637a8d0e80a30b2c15e82b703de0ffc1fc840d021e09f45db8bb90b7e55ac1f796ef0e022ef42b182a9179a04f4028935f02f2089c16b8bbb094a277cb3686c9037d103600381f705520df4b7787048597103416082cb03ee0952206c32703ee010a193c0c5254a097a165c2c1054307bc5e5425f87ba097c160826983de2eca12fc3dd1895017e02f832711b109663ea8c98840744848e5854323b50706898817d20ad05860b0920882af005c047411b83ba03da02bc2a103ba093a013c02701ed011e16580570166096414b80472b92007c134811b07a20f942ce869b1016212c42888b3114a12e425b85670ad2425c394872f214a17240b283910ac6080c154411b8596096402395c9003e09a40e082af2f5a1d3cb608156808f015cae4804680af015cab6801e80af096416582af2ada046c06b9667003209a412f88bd00ad046eab681ad023510260f481dd17550cbe0ee832e84b3572412c440189fa1144248436d877a0db4af943fba252448c1e9901484e3111cad041918e8214920b0c6912465038e1b9808a816f00fc071408b816e022c13e8191011605844a481d706a213f42f087d306d60dc41384191811602dc0fd8191005a09f40c983cb0232028c84543cb83ae0f2a0c9c1ef03250fc687781af21190fb60c983e783c62eaa1efcc1903c62eb213ecba303c62efa0c8c1610322168c13e85370a7615e43ca85dc84fb05842d1808b016e06441a8803f01c600d415485790bba0dac1b895d90fe609f462581ef174500d62d1803484db15cc13643dd83c60f6e0eb8bbe879707bc64f43b58e6e478a13ec1e303ae2fec6028c2111aa2652138c1ef193e323c4a58c7e816f07dc0b0408b82c2063c2df945b0ac60e2404585a511365a9a045c191031e0584a2d808b016e0f6a062cd0f0576337205bc18f02c216fc2b183ef072a0e2401e8039018a09f4c5380b6818b0b4c16685012da2178205bc371007a063c0b085bf0ac60e2401c839504fa0d0cae5814e811706440c781612ad616fc2b183ef07960e541c493c506a2572c16980b707ba00f401c827d19921aa4062814f076a437c89d81af05e62edc13887d901150f760b0818f28b606441edc3db2dc90ed60f7829714f1053e35481c920fd0316354820b01f641fa05bc2eb031e4f1468881612ad6063c2df856307de0e541c4945b016e4f141ee96e5316a00e4ae582d304fa629c1da82d304fa0f7c66e80c507ce35546ae83d1029d0f9e0cf88751a1d0f7e60b8be9183e23542af8bb687bb05840c7819101060f6e2df856307265aa4c4884ac82c30dc41b9816087af117c21a401d88f600721eac47900390f4e238801c87a313b400e43cf89f200721e4c46f00390ede236801c876310b400e43a988d600721d1c46900390e6e233801c8733119400e439188c600721c6c46100390e1e225801c86c311cc00e41558cc60072095c155240503ee47f80fa80530d84014409982560262104d50f04110dde0bb831280b3016c02c43598e1a523a1abcd9907910bde2a782f68693188c1c3431f80b6016442188f90526190c34086bc844b0b9c11242e9837e181a159c0811f190aae1ac835719d50a563508b26852316949ff803b12510a2e31192b684eb07e49ca4215803a0854976989a84cf203c0b282ab04ea099c15580f516f9099e40782ab04ea010c0f181f501ae1eb407b4263b1a61e7204bc1c9012d06deb8b8311293650a40ba41a1983e075c6524193993a075c60b416b83de078c2198baa82ab44a42a19222828b411c0c491ca824303e40b5878126f9047e2dc839880fb01f400e4053836e064a00cc0532c0e047cb38801902420db40a281551022007c14496d303421c6c398942a8343014c090836d02aa0bfc408415580a6197c090414586da0f14c3b412180a61c1400cc00700320aa2029c0530342014c750814500a6098c34d956302aa043415982432c3e5edc3e983ad0e9e0dc4bcf405382aa0db40908267063e014c15982432c3e5e5c3e9874f2f3e006a133c36d07ca0554091842282430ef413396652eea5e343e9801f05121fd42d88cd907020482130c0bf09d1055647b83710516007414881551d42098c130834902890556bc6831f02aa014a148d8d5051604340598291003a098c13084ed08561a6c844896b211d0a461458291003a007c23b831f02ab0d240aa4291803a043405986a907021414174909a8517007408680b3176e099c14a828b03de13b4148836d077a5e34bba98d521121cc4282428b852a10ac14542218442)) (q (ReplayFast.packedGroup 6 0x85603c8111003601ec00880d700fa60fcb7e8623042a4b349d68616842b142c132411180f604f406b894f00f9024e023824c80f301ecaaa824f01ae56641008093080a063412885a5261a56642ea87d32aaa044461380232a6a0f040d296a92d56000c03c4093849e035c03d82510b4a4c34acc8201043a17543e995352aaa010401192f12cce309c1e081a50336054404996a900060cc49638585080e0852127d37909fa01f2124c07b00b908a606a818921710806128836727ad07ce3148a3c83b718a447540a583b638743ea80a50d322a1c9528d9e83b731440ee834516f607dc07f4153868a07dc0a983452b9602b47138345254a08040ed8e2d0b6607dc60c81f31b3d0806100834503ee306405c80ad1c4e55ac6f4876909fa38743e98e9d0776246492495531c5a0fcc3f684231c56020c27996830dde1984214808e84030d1470e86952b9638aa0f9ce2b1c5a0eec4bb8e1c813b02740f98e2a813b2dec70e92a51b3e0d1434a81e91832169447688371c5a02743ea8a8683e72dec0f981e9183107ceaea834483b70d14a0183f3068a16fc0d39409278a133426187cf0fa20bdc1984107820e307a0e8c1190367064c1f6417f89ba038c9a2845b27de3d820bdc2df1d1104be1b484e10fee1d8420c81db0a961e943bf89f113ae19f2094c4cd09920002092d1c3031240fa08bc17b20e1040e2d296a90205004e0098088820702342d285bb0bba1fdc0fb4023984e008a07ac17f207103be1d5800f0e0902a6023943681371fac1274099808e0bfa04bc249069d003e008809701ea003c2d2812e812f03d404d8097024a04a438983c522220044054809903e626dc20d86a9039246aa04dc097078a44440928117002204a438980ef013602a416640ef802203ba04cd8a726d2211204bc0a90022025c95298a6812f02a407a81f30206169406b801103a25a9c04c81b304024e4c16a86a9012d080607a81d10b4a040c2df80d704520b5c10041d1815203d408180d7002207444228523059a0dd42064229853202a407a81f30206169406b801100da5a9c04c81b330c60d4419d943507fe0dd418e8229030643b2114d0252082406c16682d50e521c7431e828920864114114932b04b90ffe81a818321c10d4607a810306a2035a14cc0a901ea07cc08180d70022026414c835186a208020f9c5a50b7e07ca100c0f501520804206433b81ea0ffca1a4299867659041ba93f72bea103c14c8844867726dc99783eb06765024207829905990ffe05480991472035c21480f5020616942df8011082617740a487d3099250144869390813303d49ff80f907fe026419b4413882604640fa8d06882b299c683441383ea342219bc33701e9103e8c390230752463204cc0f527fe44441c480990b7e169437f810301520804207841309920522100c01104020b52209c4fd01e9026696a852b0131103e3cc80d7081b462c0c4902887ff50d407a41038206019c4e988dd27fd040e2df945b0ac601941c4975481eb040c05481f5002203d413541038022010a054c0a90022010c0fa810301ad02a641280a901560f1c2d292430c120fcc008800f01ae18ac0fa8d0719ba344419595d51a1d0fbe47d984502d90f7e0f481f5182d0f6e8f9921d072248121e8c3cf07a2348a1e5c17103ae014a1d0d2c7099d0dfe81c91c30732472a1bec39924190d968fb92090732415202fc64700bd030e061919c86631f4c2eb8a14827f328409f8dea865b0d840e282fba5da48720e3c5a5038d0b7e7db83611f850b2e82883a324090b26004845c856b487490283a920a10abe2dc93f705f6136a155c799011d0a3e828825fa3e60f4c90e4243a0a247cc1cc9204838b0f248f9417182e22edc34c81c48423027c6ae86970d36348a0f5d22506c2485a0f2d1fb242e0f2482c414b8f02052a0edc3650ec25af209ec0472b190286050813c8397092c1f4927314dd064626b9405065904f612182b51271030e8148399232d02f68d491970722467203fc81300fd026e06181cb017a26da048c3e904965df200bc09b027a024400b98ad164e07dc1ed413d802e0774c56412d8b724fb2058c07d06f1024600b81e33159005e05c8017254a0df4c5386c703d62efc0f48b26802f005c04884fd01da0df405880c916f902c61be809b049603b4157878316f9005e07682af002e02c404d824b135e2df2058c09101da0abc00b81e5027a092c4d796a90b4a4d4200bc0ed01220abc1be8179314e1fcc33d80b11402140c19883750eb60f0c16f82c9011e0e8400b40f385da43f2076c05101224e4c16540b18cf61a9c3f989690f4619c44fe819081230fbc096828f01da097c1ba82ab04220fbc14783cb01ae01f415780e701e607d47f681e903b640f4048835f0b4a0f149d380b1286a0aa43e1901286bf306408c8c168557097c549837c84230fbc147825f025a08441ba80ec84230fbc12f80d700fa04b481c876105ce1464c54828f04be035c03e83ef20960f3c1e8835f20aa406430d8211107220d448488e50eae179c39f866720ae1e44827428f84be035c15782ab051d0d563d2924f0516272a155c50104be0abc1be809b0a0a1b3c2598b7c81db03b40799036851f04f40bc824b135e07741ef412d87f2097c14a837f06a20abc1478761025a4b0418b828b2a7a1e94a6787f30279) (q (ReplayFast.packedGroup 6 0x1adc00242298cd60012112c655000908865208004843b223c0024217908a001210ad551000908169bc8004840353e400241cbac2e00120e3d5350009070eaa78004838357b400241bdaa8e00120d6d5d9000906a6abf8004832b50e40024183a76e00120c0d3ff000905f69d4800482cb111c0024163a61a00120afd3530009055e356800482934e4c00241458b7200120a1c5bb000904f62d18004826f1fcc00241318b7e0012096c4fd000904ae3f48004824b1fdc00241218bc2001208ec5dd0009046e2ed800482231764002410f8bae0012086c5d50009042e2d280048207065c071819481ef465c1e9902881df060c8284061800a160c2ba857d074a161c03040d183d205c2055c501000901ce00280030fa60342013c4bf27d1005600285a5078e490c0028023004e010c00a8375000a0f1c12581a50216161c2be85830b4a176c030c5dd2d520cc200ac0050c560054011806126fa0f1cbaa80728143187c31387a080e70014011809880c3001401180d7000a008c021802704620dd4034807300c1005600283c70b4a490c002802700460054004807700e604dc26d4015800a29fc01380150a2603e4050823d0f0200142dc8556814300142dc865b0cba157204cc06101ad025e2a8803681271004002404fa65a013a013c005012e024c04c8071004e010c0118295045240e204bc005012e009c01183c70c5602ac4c980a10e9600142d281a5280e136a050c005004e18ac01183c7012e028405589930b06220400140abab4e0012050c005038e025a04dcc9d0d2a329204bc0050c56009c011816f0086026403880d70136001401180d70c56009c02180970551026e4ab8295201d026600280230086009c1ba409783ea1f0a049c0050046035a048c951000901c6081800480a34b1ca1e404f8ab2060415487db07320ed2013c005078e16940139242806f125c0a44027800a01440029599000a008c03893710fe6013c0d2824b07d20f1c171862b01226084013852b08fe188c096937d00da113c1564027800a1e343c989d30a3203e43f9824b07d2010c011862b04ae272c154937d0a8e01b415680d706b2009c0928037227a062480c4037806e530a013c36506fe090c0a28125031210541c3938120ae40641d8868f004d024600289d30fa60fa401183c7049618ac2d281a501220d1c3d0839f0a6614b40ab85d5131a162c26082ac81230fa4171834102424f341d3823300ea27440014071800a013c01185a501ae0184b54808c80c3255c049404f800a0fa401183c7049616940d280d700e201840e583a703520cd428c833313860aa404d879902ae06f409880ab009e1e543cc831d04ae0a2404881c10132025c05040ab849609cc75582a481431e64050910d02fa4062050c0370c3a4b14419883b24b64afc11783d7203e0f4c8bc4099a07e05f48914091809e0c74144808d012201ac139890f02c204ac1da82f50c36026204dc005034a008c1e3806112c6072a04cc0370c7a08bc94183d6812f18e4323917880c3001403883e9004616942c1857d00c214d43ca954680c31eac1cf80610e8e4dc404b834f0bd6029c3c78781013211740a44099920e0012038c00507d2008c1e385a5034a01c40e59371073e15f41a7878f0bb901c600283e9049601c42be80990f1e551a04cc1a5078e0b8c3d58099073e4f6c18e8257069e274c3cd87d3000610e410286351d1622147a387510c36132c7ee40998cea0a2a038c005034a092c1f483c705c601c404c827f0c5223acc24827910490266002824b078e069419a852b30224f6c2d2828512de02649868005078e092c2d281a50baa031c2c584c120210266002879b29ea178203cd6a9000901c600285a50bd65aa4221405181562092021c60d0009009e0fe861b060e53aa00dd32d001251a2002c0ef000a011c00d810f03d25634135401b800a03bc023958d004e03ba00cc00b001200e410b40058036035c038801900860dcc0028051021e007c0888043021e20441f18011075a1aa41c080f72236463c11081c306420c9485b9161047e48aa00cc04306e6001402880190d520e04038810f003e01e4816816303160892038c043000a0e043548051035a0434059809920fd010e0388042803301c4021801b01ae026c0028018813701c400d83ad04aa0a8c163800505c2026c087829b01420cf204dc0710546006c16383ad003e026c15883e306e6204204dc00505c2587c16e407180360fdc03880d704a20e7200dc1e9021e0bc408881dd03d2043c17880110036046c15483ad0616026c00897c513b6314446982f88237059408d4111803e29b207ac14304b2057a049c0f52029007eac1801e80af062cc01401f808e006c00f82550022026400280d70fd60cbc195805680f301e40498251004d024e049817700f2009e00880268127024c03c807b040209aa049c3c10022047406b807d0126044412496a70ae222049d6899331b9044604980790222047406b807d09fe006c228807b042a017400889930279085603c80d700fa13fc00d8a4512ad04f606b83c100220694080924312fa10142ba8a2b2e6d024e03c811d01ae004400f80930512255cb448228823b01e40288005027a0e0435480992355044603c807b0782044410a966700a2001408e83d101320eba08ed83f2dfa188c966811d09a9) (ReplayFast.packedGroup 6 0x7f430d8180806705fc1d4920b21e64824019914482ff414c82a9057203205fc804418185e6220a0bfc63f03fa184c17988e282d7023c07992c882b30e240ac4115825e0d6414d40f3827a058a04dc05303be0842040c1f503ba026a03dc64b0536050c079810f0102047c03d85f502d60b4c16a92a5004607ec08a81b301fe037c08c91f282d7192c03d85f50536050c079810f0102047c12182d305aa4a9401180de81e7047c03d82d50bd6192c0a1811d027a10fc03d85f5023e09b427282c7053605ac12180f3257905ae07181fb316a107cb3b83c30799047e03d864b0bd617dc102812506e609b4163841f023e050c272821d1d9a07ec0b5411f80f608141b98125083e192c2f585f706e60674a89819b024a09b40a184e5043a3b34352811e822b092c0a1871f037a27043c98ecd0a760b6401d8115046905aec5a811f86da0b64b0940f3a54a037e13e816b0153075c6254081a8d60a2c0404093828606f2040c11d0f32040203dc72d0e5e0482034c21f03c6075c610405783560a1a017c7890f26047a013c1d101fd002e0bb80e3005e015c03480270532002c03d808101120edc9f7803d239a43e415b914680f7002c017807b01031984049407b80d2009c01780810241002e0348027005e0484005807b23d2024c09b83d080f701a4013802f024201ec2438081826e0f448f3407b828a01a4013812104ba01ea005c14500d2009c017812104ba002c049848700f71e342a9400b80d2009c050825d0532038c0bf800b01124fbc05682af306a00f40cb807b0aa2020490e80df07a212ac05481b281bf473c8bb90fb05cd0206056812101c608143c9813707a247348a38317041e28b4079407b824209740a285530f1a480a034c02f01c60514033987900d6020403485152c7605fc2b8811d00f62584901407b8cc20afc8e591250542547a013c02f00ae038c1558083007200f401d9707032e01ec8728181004e19848e5855101be42040d782e304f9037e84281af0561009e01385512395009e8e991cb0a9a009a03dc0e3055600ec0cb970700720604041817f007a139c017805700f605dc06f854d27ee1544013825b04d208ac15b82dd22f20b9e5de832324450b8e09287a285bb06bc84f42b7856207bca6342b1978a04645e1422b830209a4158818123fa0f541f89171112e0c8c11542b1a98e0fdc0f7827c84d3440c86d83231892075c5de425b830241cc86b9137035e45441918bbc804f05143278027015639dc33e82df05ae04941c7825b2cee0b5206fc03d228a01ec071802f00ae139c0418039007a00ec0bf970704d2037c158818105c6436416e82b7177a0bbc19182e921e90b7616e811905cd0ba63c490f685cf075c62742e385da00e415b81af21250b760eb8c50856f038c01d97070072060401e827d17760ef4188839303950ac6330818121d2421c8a083d522d606bc176889704562eec19183170f124792134c0e300765c1c01c8181010600f4017920304d205dc8799145035e09f41fb94c6855700bc044848f01250a864b2912480af051409e817d0a16288451282b100ae0222017c145005e05f451094b2805f542c4fa914513ea038c8e589f5007e05dc15090f303161454892825d091652cca87925f00d2424c904802f22e50a864fa8349240600fc071810526165b7c41a848b11ca02848ff92050de6179214eca0f05be20f2009c64d232d002e005801283cf079c6d782b705b909ee1c89224848b1f8c3ea8e24841f311c0f18cec8327142c15840a182fa028414e825d028a064c047818b0aaa01ac04993ee805f00bc77541f38542343a0c9c1210f1a0914050818b026e05f414e96fd1d99028609082e30f2609ec12e8145024205f417187870aa6189c05082ab01c65c1c0f9829902ee081409b97670d5223ac0d0817d01fe095c1738093089a0f3c1039147065241a41c2820f107221b41748193023207bc1f342e9a38247b48b6832306b909ee17186270242028415580e3032e5c1c7b081630aee00f41818151040a04dc13f97670d5217d4174827b0da60fd2171c0a10556038c0cb817d03e6051412e891302420c5c171803d0f4215447a542e3828a1e344fb855281430aac0a2812104ba04dc050878d0aa6121c766419381fe0d7c08c8192814305f409081372c5e0aac071819703e602843d09405025d028609081370556038c0cb817d03e612442a887a1014230fa155c17d05564b24c1f819d05c31e6409042ab833a0aac09042df8c42029c3cf42dd9c560464691412f825e479c8f1839b23e104be09791ff0722483a097c38d076e480a002c12f000902a605480048047008c00242d786620012157c2af000902de05b8004858f5664002427184e2001201ac03500090b0e1aa8004856351e40024095812a0012156c76900090a96af38004836306c400242a3930a0012148c291000908ee11d800484db09b4002411f823e001214dd36500090a669b0800481d703ac0024295861a00120e9c1d300090a1617e800484ff500c0024245848a0012139c91d000909ae270800482bb057400242659546001212ec30f000906e60dc800482e705cc002414d829a00120fbc1f7000909663ac800484ab0b0c002424f88b20012126c711000909264c6800483db07b4002423f93ae001211ec8f5000908ceb3180048463)))) (q (q (ReplayFast.packedGroup 6 0x8e29892f48027004c011803d012202a2009c01300d6038c9fa4013802600b43c6802d043a004c3cc81970076506ca358033004600f42ac834b0552094410183b5004e092c4e0890f02561e4c06f806902c248ac177876d1b7607bc5fc402d802600cc0a1802300ca0aa4ac9802d07b6022601e821d03ee037a032c00700c901ee01e80a880cb00f40548023a8a604c42b1838900ca042c01196a680cb04c4b2c803d043a0b4c071819728a6081c2b185f102b200840dd814e802701941828121025a01ec03280132546050c0de802d01120d3407187a281130b1c01e821d034201a404487d50469004e10e8121028600f403d82a9058e515ca3581bd0342009c8fd83b503c2004a032c03d058e02a4a2980650262158c1c49793278a00f410e82d3011601ec15482c7040e04840cb93ef090a123c04b82b90f4a544c4fd81bb046d025e01e821d05a6080c08983f90189022601391e280f7002c0e1844913d500f601e820480af1aa405983cb213500f6096807b032a015c071803d28ae029c08f94b680f7087402b8143007a01ec12880890992025c067829701f6348c3ea8125042a00b40ec40cf832a015c1df82c52e8e0f940e5409780ae0224264803d04a207ec0a180970575022602b803d04a207ec07180cf01120d3417140cf8286015c04bc2150059022615f80cf057501ee0ca803d00ae09440718301053e0a94ba1866f098e193409e83bf016601ec01682bb099a08aa03dc0b3043a1aa4041848b059e180414483cb0376429484a908f20ee3a14a964057832a00f4128805700f601e409682ad0aea15dc09e808f036a102c22a819d033603e4024860f027205d4286852680f7015c092837305c61e940ce819b27b6501401b405780ae08740928373032a0b7c151807b0cf9015e02b84830409015e327803d099e09ba01ec21d007a0a8c092837305be539c01e8125038615c410e82a3141e52a201ec2a300ae002c2248125038615c428a818b02b6025c07187a528860224a2f803d02c60efc0e5839305b20c4492c416380ae025c07181250f4a1c9c0058449038615c428a815b28be0aec0d881ba812f002c2248145027a142c0e0943312e6062c29c405786e6066c0ce805705460b8c97a809680af066c0ad8163028a04f428580570bd9058e2ba806102c5092e09e807911ed0926055812081a31aa406890a0814f188405381250f3d0916142803b0a7e571ca2941d9846a483200bc17903b2005a121ce5d0fc638b2120c2451a45045e83681171fe502161668084846f0b34c53907a843b02ac10e423584f647ea115c0cf057d03ce0798a08843f067401f96de812b4d3c04a421d826e0482108c2371c71083e079802c83fb07a407041df826a4ce41de9714838b07740f492fd0d2a2eaa0c4c241164e07740f48c4b001e2efa0b5ce891f860f4c7c440f5828203d2077c2d50f960b4a070c16b186d002607080ef00120e8c908400980120384165920081df002407082cb2099038600482b50012090ca7a905101c2428202cc1bd087d0026004805908520a3a02cd051038a03bc32780591f921f4c3cc800323aa0e840c48362838b06a4077c0590992432406a8059021e417426480092192042c32780ab01b6186481688fb01664cb413b826701de5214ab4867d141e0b7c4bc8373143103be09e810b0772035c056802680b3414400483c92421002607780091fb23e4c31185fa801303bc0e2800903be3f240ea92c10992131c9978a090036068c02c41df9f9212fc14a82fa80130714264800901aa42fa0e2c1df001207148f541df801203bc7e481df03fa0a54976832d2431077e07781df03fb006c90e4059a2aa433c91c91852476441c02c925d25c5077e2b980ef1f924874976828b047100260778fc92086416c7478623087e110c09e8009265a4dac25f816281df03bc82841d581a6050c25f92dc83a312fca02829525ea094a0d1c143097e14c2077c1d103460d847e48fcb2422075425f829525ea03ba0eacfcb1f92050c25f8a090a6203be077910083470d8490881d5265e45ec26484c72192035c960922704a2452c0d18841106a00ac46380cd04ae0e0a0eac36124223f2c7e4814503aa04f4285838a83ab543c85084c9019a43220e8c66104bd06be03e90568357485c82c83a32419060609e950e82ff416491283d323f505c68fd837d20b105ae619876d1815014e02981d502e100ce09b803282a346a481483a9233904560fc931281ef03dc8d440eb89924b1c9c8405180ea132402840338066023401980eb009a04344ce8125022a4a949308ecd05a603b405e4115824a054435440eb806617d422481470133002c046404d806601342fa814701420232026c033133a0452019c033020254f40268ecd011d0136087810d006604943e98003009a026435481012a7a03ac0a8c023015103ae2fa86a901ae4d441bb824907421a0c18d8036813300cc08085f52a7a043c02687d30006069c1d08ecd006d01360cd809880671e640b5810d0bea00cc01b84c90fa6000c092810f0d52013407581cd015220dc13c805c815309f40f780a881d7063418983a0809b094c26783a1034e06ac0d287fd26a205447b3804c80671e643ca878f0bea4b04964953d0c52146407582530d4623ac267867f0066480c91190ff2442487c8a486410e7e) (q (ReplayFast.packedGroup 6 0x5e40a84003806206240018031011a006c04284c9015601dc0928369017a52140bf816f183a0aa407a83fa8007000c09283690062006c04284c9290a05bc02c80bd01564cbc03b8143098e3074504813d0552015407a82a7215e083467340038062021400d80030f4e04ac1188375098e28249608761072e5b840d198ba8007006c0428031011a000c0d2800f028612fc50480890a56143c2a38252800713240558143097e28249a881a70112143c36d813d0006069c03a94528063006c071836b04a200f404280ab00ee00c447d845d0bd64f8c0484031810a006c071837106d6094401e80ab00ee00c4048c09901220b4a04cc03d01da03da044c13d0156162c3d386db000500c6c0884c7007a1324055932f00620a9c16a80ef05b23e442fa82c8806300f416980ed006228ba042c0770036025c079808e809b00b405880cc8037112404c801b009a02b401980890011013600d804d0f1e112404c810f0fa6000c09b8125028a116c25f84c9098e00cc06b86d100120ddc34f945326a225fc04d404d803604940268299015a02a2026c4490132006c09b804d001201dc04787d30f1e049404281c902fa18da042c07706ea021416a82d302ce00549a840858012023c960817b03920a041048181008a2434c0b93950471006e00d820500361324a42803d01ae02ac0d8836906de112404c8077010a29542a693ad2ae600d4b1781c50011021600d81b106de00f42248099035204f409a8252803702142248099028a01dc06b80d90036023c0888273005a4b240c080d325ea002452a89d5095e045a06cc0770156112404c826701b20374001805914aa3f540ea40dd84ce02ac36d40d98db605fa066c2430faa088a042c077028a021406681bd01a5033610e826714aa1b6c02c4085815a0b1c224809904ce033c0bf407780ee08743cc8ecd007a03343c8837101c6021436d8143140e1f343e4817307120e5431d82d30506188cc5380c2810b033403b8799007a087476680e302860b1c3c8864f0cfa189406c932d11d223ec06e87cd0f9205cc16c84c70109037601e80db843a1b6a06cc077019a1e641638267015a033e01e821d03421f5403440cd80ee038c10e87990f2e016400d818d044a3b34976800902e2193c26484cf2c76022203bc08d0f32035c03e807720b1031610b935080ef1e443cc8077018a035c0a1811d02164d440a1811d021659141dc40c58f3201dc766802d011a002406b807d0f2206bc0a182e106d20a7c12a81bd25da0de40629485025207f2062c1c501ad01de3cc824880bf038c06b405980b2004c046405d8126110202cc059003706ac0f2801b03d6416200dc01b03da4bb202cc05902fe4164912805d244a0ea49068fd5000607543cd405da0b20ea49068fd50006132432c81d1219a01dc22e405980be11240b880ab00b20aa402e821b246d0166311814500b102f601e80d680bf416490684c9219a017c9968077858e23ec06690a280bf44cc055864f017a25642a080ab00be283c91b405fa46a193c3b2873f0f3e01dc02f918280ef01dc79980d6817b01f482c405d8a8644ca01cc00d00720a4200fc17f021e04348278e8b02d600dc0558033099212fc263805d0ce6002416b86df01fa007c01e81f730da068200fc4c9015601d40e692fd003e2c7203ac07501d502de7e28e8b07523e92053cfc31f460ea4744408b806e02340458251006e036c07382bf040e0aea04bc0e30119022e097808b006e02f4055808d05a60944048d2a50151022e01b807f807a023200bc03705aa005c0a84071a9fa51640ef405b8f8604fa02ac40b0239012e66993f0805b00bc3e980ab005600b41208869036500b6016803d01ae00ac0558d2303d21f54618403b877a0dbc1f082db0f02084c0a582631cdd00b601e80d70056102418084cd290900ae3e982c6801719840bb8007001600c402d80550532023c03f803b2272184c015802d00e100eec08804b296218c4a85837129260f0c0b28271024e08f4ad7850f2b7600ec0cc407f80aa0a64005803d27ee5e4c0544071a2b6036407290ad0e4241d202dc031000e198410e800b00b601c4096808e80e3198423e902706f61bcc0ed902c80b700f410e81f703e501560968031800e00c400584c900b900c68148361234100be3e98120805b18f402a807f2e59002e0038661005a0542003c007043a002c00983d10106098406e90b28017001c273829900f5001e003812d2341001e07191a1000e019410f4007800e02f426384c90016001c05e81470c6a4cbc1a682a90026063c038802f232e46ac308915d235a42cc85791b10dd60c7c0ff86810ece00c2017d199236e42d48dc915f231a46d419181ff00b60a4c1178841108623e40174071843a17d2017c6150d02221c3b386bc8017001c032800b016e112405e400780ca00f407180070552002cb83946b0892064c03880ff005e146a003d46b0116001c032803d232e025c0488026812f022c2a0919701c6462c0038065007a087404b851b02321e4c3c491b32c8a090204bd793007a025c3c9853b02a61e3409591b103de038204bc03d236608041fe8152812b054c07f409183a61e4c29d408b891e468403584870106139c14c809501d241ea035c21d07a101960c58012807701d410e817502be05340b2937b067250aa016c12d0369) (ReplayFast.packedGroup 6 0x248c2148027101200e4096804f0766015c0828c7f0206425c90883c306e2048c7ac934f014206da003c00f000a02a410e8019002206b4002800f254a001c60f8c2100130cac5f4400782860874952801f0032004403c811d006600040d68005014607a406b80ad2f260aa41ab80091c7208442d987bf1256207c0278105000e0402004c695000e0022010c32b129a5d4c6c7401f843a0064002800f064d00660f78011035a003c00c801f254a003200fc21d03c607bc00f8ba706562eca00fc21d03ea035c0f780ad2f260aa400f8bf517ce5d4c53d401f83de0cac022401983de2f32008c00f000a0f7c06b802303de2f0a003c03f000d003e03c8029011a00440a1821d0052035c03e8005037a00cc828800f010100460a1821d0052004403c80d704b2047408d8033003e00644468087048a019c2ac878d07b60014040401f828608740088079023a00cc01480d700fa09648288005000226040408143023601e401d8029034a4a9409486ff039a01444ad80208023007c03c821d0052035c12c807d03ba31440088245254a40fc0f381f520520274168401f828600a403c811d0236035c12c807d03ba007c02f806d011a0de2036c1ad1965017e01480d700fa0044122837903ea06b4712401f843a00a406b81dd00fa00cc12c801f1a4601b41228378803f0aa401480d70a12032c03e803304b20014000806d048a017c1bc801f207240fc3c981f5030a26c411d86e103e101b6002806d03ea3272036c21d023202048f940658f46018e16f804680c34ebc13284cd04fd017e01982450011008610e802105a2030a02ec1bf0035016609e82c280ab08747664053827a02ea01cc12d0565006600c8038809f1684031404b843a3362024c21d0435011e10e867c808b08745e5403d807a008a021c12b0eed00fe10e82d2807701840394029807a07da006c1e31745001600282a3000100160a18125037a0a8c0a180bd000a049412a803d001a0874014804b026a334c038815d25620a7410d804e805302f403f8980802b0d34045400d807a02f40468125000605fc0478037005a1324a42807d06f207746284005824a00143c082e305be1e7c10e82a3007619f4327822907990016092800504920052002c143001a001405e812504aa00f405988fb139e00a446e835301e1005609298690286003400280bd024a0954354801500a6428200ac84d0552005414b802c801b050c05e83e10462049412a803d290a09ac0ae8411043a0aa40e783bf0e76034407d8343052e0c640b48d22800b010c0928149025a08fc0228221001a00fc4758004801b00f40064045824a00f4036816d24de273c021812d047e1aa400680058286049412a803d07de00140fc80bd007e061c96681330059010e01e8115017a00144c0403f87c2049416f87a505c618b41a08037011e04b4a1d4005828600f40fc812504aa09d498286fb008e001201ac013033500c610e8d228047002c71281f7025606cc05a98570241002e0fb81b3005a07dc60b85a107765e4c6f383d9006224ac48d87b30e9e087469187b50d1a1a4c4978807017204c40cf8a8b00464a946ce86b50016055c12584e71b921c243a98403048e198409e97930f7202b403c82a9000205542d987a1093e206415c85070a724adc29a400b843a348c9528d9d0d6a00b40fb8c170b420eec018892b12361ecc3a787b5013e24bc40380b906b60f0c1b896d700161c24212831505a601942f8974e801702e410e82d30015008e01681f7182e16841dd80311256246c3d9874f043a348c3da809f01720804090835b09ce0dc401196d70d6a05346ce4031af261ee441382ea804700b410e8d23125624bc48d88070f660d6c384874f06e2622a00bc03d043a4a8c1688021058e02cc83d4015828244ca006d80b09a5000e00092ed01a61e92000c077000600040da820f025d0006006803d03ee003400092a500f50036000800d002a005c062401b91aa1f8c0834017802a00340018077012e0004a4281252aae00dc05580d70036014c15a4015800601dc04b8037002a04940e3804500b9005604b8001002e4a9400a401780ee000c2fe8036802b000c03b8097006e003400d8001002a005c06b401b8156050c341947c802f02ac04d82b4801b000c03b8097006e0004006801b016e042c053803701564b040a184c3018e030401182e5002e005411685f2802f00dc3549863002d006e0e3804330c500360018077012e006c0a88037001a00041f18125016e029c05581430986133406480c705ca1e6c9e8929325fa1aa4372401b800601dc04b8037001a00041b48125044e0b1406b805d03764a9402493ad022d003600080c926a1000600180770062000407197112b8e04a401f808a800301dc00180310156015402c8131016e029c01b84c30046000c03b8037014e02dc01880ab00aa016409884c305ca000400684410a1e00d2000c077000600c4055805500b213341328129098604c40538037003610fc2f7851705ae1e6c000833f04a5006e055826b0035016605b80a7006e631c93781430986110409e936b0a625c2c1294001a6f6000415c40318062017c01880ab01ae01560018077007a006a018c0ab000601dc0bb8031290a023401b8055021604f496481c5056901560188125035100c60bb808d0156000c03b801b85a6))) (q (ReplayFast.packedGroup 5 0x23481440098fa60ab400287d300060024014803d016601bc04a811921150026002800901ae01f400680b300de02347f9400d81ae01f400287d3066e02340078231004e00e2004c7d3000a002400682c700dd003e00287d30006008a004c7d3055a0014133800901ae000cc2d8022801b1f4c156800504ce0034001908b023200b2004c00504ce1f4c1568003001100366ab8e2d014a003a004c02900de02cc01e8011003e046484780090019000600387d3000a00c400a81a7066e00ac01a801d015a0004001809d01ae00b400d8023023227b484540018002014c02c401d8fa6024c00287d3006a0cdc0018021003a00b400d801f0232422c012823328a65014ba840258fa6000c0028001049a4d3c0118041033a035a00ec7d30006001401a8001066e1e8c3cf86610e9e00b400d801f003a046405f908b015e60d40208100803b01ac016801b003e0464012801d217900863e98003000a00d40358001066e00dc330802d0036007c08c91e7099a42f4010879f0e9e009400ec89501aa0072010c4cd254a4e241f58020806f00d4000808b0f46510c32c940509ae518c3c240358002099c13296450ee218ec0c882df13e2000c045402b805e001a00ac0070fa60ab400380010fa600543d182df000a011c02180da802b00043e9802b006a00dc01d8267002a0b7c1848055027500de000800313e2632a01ac7d3006a024c0014035806a012401b4035805600d201cc05b202900c600387d300720b1c3e9803b008600c40dc800100c900c6017803b006200d402182670fa600040018063011500d601794050002001401a93508077033c00293508073001c030801280631f4c049402f825a00ba009c0050fa60cdc0f78012801b00c434d800c80670b0415e804a804f099c118816e804708740264021843a4f0a00fc21d0199006e10e805c803308741054013843a006a008c21d0d51003e10e8e2a801b08746ae400b843a0b42004c6990431001e0028009000e087408581f28013001c09e810b0012002c0f7800f1799002e0048007027a1634085800b001a003e030827f025604b4001802723f5003600684f318425c0c71680690d2a0eec37780b9051a493421481190cc21abc096808f0306020c1308012801b035c9a881e900c23082005c10b07be008c06b4009800e042c00481ef001a001c00481f501ae07bc08592a5015a5e4c1548bc303de29ec19581088013001c00792a50012002c06b400982160f7c0f480088017003c9528007001602b4bc982a9004200260858008801f001c085813d001e2ea408583dc801f08740a181b30d2a13cc07f93510146075c1dd894d0dde) (q (ReplayFast.packedGroup 1 0xa4004802d052e005c0098029019d000e00580090fa60014008802d003e00bc001811923e61f6400c400b8012035c3e98005049e00cc00582ad00fa) (ReplayFast.packedGroup 0 0x387d30126000400387d30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36683 : (runProg 6 (evenMask 217) (s36683,get4 s36683 0) p36683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h102 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,Z6753,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4262 u20 20) u84 84),Z7771,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1628,Z5123,Z1628,Z1628⟩,⟨(R u113 Z2517 113),Z5688,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z3632,Z6982,Z176⟩,⟨Z1144,Z4499,Z1144,Z1144⟩,⟨Z1848,Z5237,Z1848,Z1848⟩,⟨(R u49 Z2682 49),Z5994,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R (R Z7273 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1341,Z4915,Z1341,Z1341⟩,⟨(R u103 Z2064 103),(R (R Z5358 u20 20) u84 84),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2860,Z6192,Z2860,Z2860⟩⟩,⟨⟨Z573,Z4124,(R (R Z7616 u44 44) u108 108),Z573⟩,⟨(R u29 Z1475 29),Z5011,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),Z5505,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3035 124),Z6537,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z6817,(R u65 Z31 65)⟩,⟨(R Z932 u84 84),(R (R Z4292 u20 20) u84 84),(R (R Z7820 u44 44) u108 108),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5147,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5720 u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3674,(R (R Z7017 u44 44) u108 108),(R u8 Z261 8)⟩,⟨Z1193,Z4538,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5262,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2773,Z6046,Z2773,Z2773⟩⟩,⟨⟨Z498,Z3877,(R (R Z7346 u44 44) u108 108),Z498⟩,⟨Z1368,(R (R Z4938 u20 20) u84 84),Z1368,Z1368⟩,⟨(R Z2159 u44 44),(R (R (R Z5385 u20 20) u84 84) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2878,Z6352,Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4155 u102 102),(R (R Z7660 u44 44) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z5053,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5536,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z6573 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,Z6842,(R u65 Z66 65)⟩,⟨Z1042,(R Z4336 u102 102),Z7850,Z1042⟩,⟨(R Z1760 u102 102),Z5189,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2587 49),Z5779,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3735,(R (R Z7138 u44 44) u108 108),(R u103 Z342 103)⟩,⟨(R u8 Z1221 8),(R Z4604 u102 102),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u103 Z2006 103),Z5302,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2816 103),Z6082,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z519,Z4056,Z7522,Z519⟩,⟨Z1402,Z4959,Z1402,Z1402⟩,⟨Z2189,Z5432,Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z6416,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,Z4194,Z7689,Z724⟩,⟨(R u93 Z1529 93),(R (R Z5078 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5593,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3235 u61 61),Z6620,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,Z6882,(R u1 Z103 1)⟩,⟨Z1114,Z4407,Z1114,Z1114⟩,⟨Z1819,Z5211,Z1819,Z1819⟩,⟨Z2628,Z5856,Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3774,Z7238,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u93 Z1292 93),Z4706,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),(R (R (R Z5331 u20 20) u84 84) u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2842,Z6132,Z2842,Z2842⟩⟩,⟨⟨Z551,(R Z4087 u102 102),Z7573,Z551⟩,⟨Z1440,Z4981,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z5467,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2988 124),(R (R Z6466 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4227,Z7733,(R u16 Z784 16)⟩,⟨(R u93 Z1580 93),Z5098,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z5646,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨(R u62 Z3278 62),Z6676,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R (R Z6757 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z883,(R (R Z4270 u20 20) u84 84),(R (R Z7779 u44 44) u108 108),Z883⟩,⟨Z1647,(R Z5129 u102 102),Z1647,Z1647⟩,⟨(R u113 Z2521 113),Z5694,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3641,Z6993,(R (R Z190 u72 72) u84 84)⟩,⟨Z1148,Z4516,Z1148,Z1148⟩,⟨Z1856,Z5242,Z1856,Z1856⟩,⟨Z2731,(R (R Z6002 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z471,Z3847,Z7289,Z471⟩,⟨Z1347,(R (R Z4921 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R (R Z5366 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2865,Z6202,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z582 16),Z4131,Z7635,(R u16 Z582 16)⟩,⟨(R u93 Z1484 93),Z5020,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z5516,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3080 124),(R (R Z6542 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R (R Z6822 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R Z958 u20 20),(R (R Z4296 u20 20) u84 84),(R (R Z7824 u44 44) u108 108),(R Z958 u20 20)⟩,⟨Z1712,(R Z5158 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z5733,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3707,Z7030,Z281⟩,⟨Z1198,Z4551,Z1198,Z1198⟩,⟨Z1934,Z5276,Z1934,Z1934⟩,⟨(R (R Z2784 u102 102) u126 126),Z6056,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z502,Z3881,(R (R Z7377 u44 44) u108 108),Z502⟩,⟨Z1383,(R (R Z4942 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2170,(R (R Z5399 u20 20) u84 84),Z2170,Z2170⟩,⟨Z2882,Z6362,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4168,(R (R Z7667 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z5062,Z1500,Z1500⟩,⟨(R (R Z2381 u102 102) u126 126),Z5546,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6582,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z6855,(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),Z4356,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,(R (R Z5196 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R Z5798 u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3756,(R (R Z7153 u44 44) u108 108),(R u103 Z346 103)⟩,⟨Z1236,(R Z4620 u102 102),Z1236,Z1236⟩,⟨(R u103 Z2010 103),(R (R Z5313 u20 20) u84 84),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2820,Z6090,Z2820,Z2820⟩⟩,⟨⟨Z531,Z4066,(R (R Z7546 u44 44) u108 108),Z531⟩,⟨Z1409,Z4965,Z1409,Z1409⟩,⟨(R Z2212 u44 44),Z5442,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2934 113),Z6428,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z767,Z4200,Z7696,Z767⟩,⟨(R Z1552 u126 126),(R (R Z5083 u20 20) u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5599 u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3258,(R (R Z6634 u44 44) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,Z6907,(R u65 Z117 65)⟩,⟨Z1121,Z4443,Z1121,Z1121⟩,⟨Z1825,Z5218,Z1825,Z1825⟩,⟨(R Z2651 u20 20),Z5938,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3799,Z7248,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1316,Z4719,Z1316,Z1316⟩,⟨Z2041,(R (R Z5339 u20 20) u84 84),Z2041,Z2041⟩,⟨Z2846,Z6148,Z2846,Z2846⟩⟩,⟨⟨Z558,Z4096,(R (R Z7581 u44 44) u108 108),Z558⟩,⟨(R u124 Z1446 124),Z4987,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2306 45),(R Z5475 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3012,Z6476,Z3012,Z3012⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4236,Z7742,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1590 93),Z5104,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z5656,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u124 Z3296 124),Z6712,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,Z6770,(R u65 Z23 65)⟩,⟨(R Z905 u20 20),(R (R Z4275 u20 20) u84 84),(R (R Z7798 u44 44) u108 108),(R Z905 u20 20)⟩,⟨(R Z1655 u80 80),Z5134,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R Z5708 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,Z7001,(R u65 Z221 65)⟩,⟨Z1161,(R Z4520 u102 102),Z1161,Z1161⟩,⟨(R Z1865 u108 108),(R Z5249 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2742 62),Z6014,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z486,Z3857,Z7323,Z486⟩,⟨Z1354,Z4925,Z1354,Z1354⟩,⟨(R u109 Z2121 109),(R (R Z5372 u20 20) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2870,Z6218,Z2870,Z2870⟩⟩,⟨⟨Z605,Z4139,Z7641,Z605⟩,⟨(R u93 Z1488 93),(R Z5025 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z5522,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3087 124),Z6550,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z6826,(R u1 Z42 1)⟩,⟨Z979,(R (R Z4300 u20 20) u84 84),(R (R Z7829 u44 44) u108 108),Z979⟩,⟨Z1733,(R Z5164 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2558 113),Z5739,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3715,Z7110,(R (R Z296 u72 72) u102 102)⟩,⟨Z1203,Z4563,Z1203,Z1203⟩,⟨Z1943,(R Z5281 u102 102),Z1943,Z1943⟩,⟨Z2789,Z6066,Z2789,Z2789⟩⟩,⟨⟨Z506,Z3885,(R (R Z7381 u44 44) u108 108),Z506⟩,⟨Z1388,(R (R Z4947 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2180,(R (R Z5408 u20 20) u84 84),Z2180,Z2180⟩,⟨Z2886,Z6384,Z2886,Z2886⟩⟩,⟨⟨Z696,Z4174,(R (R Z7671 u44 44) u108 108),Z696⟩,⟨(R u29 Z1505 29),Z5068,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z5571,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6596,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,(R (R Z6864 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z4378,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1796 103),(R (R Z5201 u20 20) u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),(R Z5807 u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3761,Z7169,(R u8 Z356 8)⟩,⟨(R Z1251 u72 72),Z4659,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2016 103),(R (R (R Z5318 u20 20) u84 84) u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2827 103),Z6098,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z542,Z4072,(R (R Z7550 u44 44) u108 108),Z542⟩,⟨Z1413,Z4969,Z1413,Z1413⟩,⟨Z2235,Z5450,Z2235,Z2235⟩,⟨(R u62 Z2952 62),Z6436,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z774 u80 80),Z4207,Z7709,(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),Z5089,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u16 Z2455 16),Z5604,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3263,(R (R Z6645 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R (R Z6925 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1132,Z4455,Z1132,Z1132⟩,⟨Z1834,Z5224,Z1834,Z1834⟩,⟨(R u124 Z2659 124),Z5964,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z372 8),Z3813,Z7257,(R u8 Z372 8)⟩,⟨Z1323,Z4906,Z1323,Z1323⟩,⟨(R u8 Z2045 8),(R (R (R Z5343 u20 20) u84 84) u102 102),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2851,Z6156,Z2851,Z2851⟩⟩,⟨⟨Z562,Z4106,Z7591,Z562⟩,⟨(R u124 Z1455 124),(R Z4993 u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z5489,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3026 124),Z6500,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4250,(R (R Z7748 u44 44) u108 108),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1594 93),Z5109,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z5662,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3300,Z6723,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3401,(R (R Z6799 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z926,(R (R (R Z4280 u20 20) u84 84) u102 102),Z7803,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5141,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z5713,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,Z7010,(R u65 Z233 65)⟩,⟨Z1180,Z4532,Z1180,Z1180⟩,⟨(R Z1869 u108 108),Z5257,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2750,Z6028,Z2750,Z2750⟩⟩,⟨⟨Z492,Z3873,Z7337,Z492⟩,⟨Z1358,Z4931,Z1358,Z1358⟩,⟨Z2136,(R (R Z5377 u20 20) u84 84),Z2136,Z2136⟩,⟨Z2874,Z6256,Z2874,Z2874⟩⟩,⟨⟨(R Z615 u108 108),Z4147,Z7646,(R Z615 u108 108)⟩,⟨(R u93 Z1492 93),Z5043,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5531,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3096 124),Z6560,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R (R Z6832 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R Z984 u84 84),Z4316,Z7833,(R Z984 u84 84)⟩,⟨Z1752,Z5178,Z1752,Z1752⟩,⟨(R u49 Z2577 49),Z5749,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3721,(R (R Z7121 u44 44) u108 108),(R u8 Z305 8)⟩,⟨Z1210,(R Z4595 u102 102),Z1210,Z1210⟩,⟨Z1948,Z5294,Z1948,Z1948⟩,⟨Z2809,(R (R Z6074 u44 44) u108 108),Z2809,Z2809⟩⟩,⟨⟨Z510,Z4051,(R (R Z7505 u44 44) u108 108),Z510⟩,⟨Z1393,Z4953,Z1393,Z1393⟩,⟨(R Z2185 u108 108),Z5421,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2890,Z6396,Z2890,Z2890⟩⟩,⟨⟨(R Z719 u80 80),Z4187,Z7676,(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5074 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2409 109),Z5580,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,(R (R Z6604 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3545,(R (R Z6868 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z1102,(R Z4387 u102 102),Z1102,Z1102⟩,⟨(R u103 Z1808 103),(R (R Z5207 u20 20) u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z5843,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3767,Z7218,(R u8 Z360 8)⟩,⟨(R u29 Z1255 29),Z4680,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2023 103),(R (R Z5323 u20 20) u84 84),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2833 103),Z6118,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z546,Z4079,Z7567,Z546⟩,⟨Z1425,Z4974,Z1425,Z1425⟩,⟨(R Z2239 u108 108),Z5458,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2975 124),Z6454,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4215,(R (R Z7715 u44 44) u108 108),(R u16 Z780 16)⟩,⟨(R u29 Z1566 29),(R Z5093 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2482 u108 108),(R Z5624 u102 102),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u62 Z3268 62),Z6656,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨Z139,Z3614,Z6974,Z139⟩,⟨Z1137,(R Z4479 u102 102),Z1137,Z1137⟩,⟨Z1841,Z5230,Z1841,Z1841⟩,⟨(R u124 Z2668 124),Z5984,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3821,(R (R Z7265 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1332,Z4910,Z1332,Z1332⟩,⟨(R u8 Z2049 8),(R (R Z5351 u20 20) u84 84),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2855,Z6172,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z566 16),Z4119,(R (R Z7612 u44 44) u108 108),(R u16 Z566 16)⟩,⟨(R u29 Z1470 29),(R Z5003 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z5495,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3031 124),Z6524,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4256 u20 20) u84 84),(R (R Z7752 u44 44) u108 108),(R u16 Z796 16)⟩,⟨(R u16 Z1623 16),Z5115,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2513 113),Z5668,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3310,Z6740,Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,Z6754,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4263 u20 20) u84 84),(R (R Z7776 u44 44) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1637,Z5126,Z1637,Z1637⟩,⟨(R u113 Z2518 113),Z5689,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z3633,Z6984,Z182⟩,⟨Z1145,Z4511,Z1145,Z1145⟩,⟨Z1850,(R Z5238 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z5996,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z3827,(R (R Z7276 u44 44) u108 108),Z455⟩,⟨Z1342,Z4916,Z1342,Z1342⟩,⟨Z2073,(R (R Z5359 u20 20) u84 84),Z2073,Z2073⟩,⟨Z2861,Z6196,Z2861,Z2861⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4126 u20 20) u84 84),(R (R Z7617 u44 44) u108 108),(R u16 Z576 16)⟩,⟨(R u29 Z1477 29),(R Z5012 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z5509,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,Z6538,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,Z6818,(R u65 Z32 65)⟩,⟨(R Z933 u84 84),(R (R Z4293 u20 20) u84 84),(R (R Z7821 u44 44) u108 108),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5148 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z5721 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3675,(R (R Z7021 u44 44) u108 108),(R u8 Z262 8)⟩,⟨Z1195,Z4539,Z1195,Z1195⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5263,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6050,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z499,Z3878,(R (R Z7355 u44 44) u108 108),Z499⟩,⟨Z1369,(R (R Z4939 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2160 u44 44),(R (R (R Z5386 u20 20) u84 84) u102 102),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2879,Z6354,Z2879,Z2879⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4156 u102 102),Z7661,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5057 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z5537,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z6574 u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,Z6843,(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z4347,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1761 u102 102),(R (R Z5193 u20 20) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2588 49),Z5782,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3737,(R (R Z7145 u44 44) u108 108),Z343⟩,⟨(R Z1223 u20 20),(R Z4607 u102 102),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2007 103),Z5303,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2817,Z6084,Z2817,Z2817⟩⟩,⟨⟨Z522,(R (R Z4058 u20 20) u84 84),(R (R Z7524 u44 44) u108 108),Z522⟩,⟨Z1406,Z4960,Z1406,Z1406⟩,⟨Z2209,(R Z5434 u102 102),Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z6418,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z729 16),Z4195,(R (R Z7690 u44 44) u108 108),(R u16 Z729 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z5079 u20 20) u84 84) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z5594,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3237 u61 61),(R (R Z6630 u44 44) u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z6889,(R u1 Z104 1)⟩,⟨Z1117,Z4427,Z1117,Z1117⟩,⟨Z1821,(R Z5213 u102 102),Z1821,Z1821⟩,⟨Z2634,Z5859,Z2634,Z2634⟩⟩,⟨⟨(R u8 Z365 8),Z3793,Z7240,(R u8 Z365 8)⟩,⟨(R u93 Z1293 93),Z4707,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2028 103),(R (R Z5334 u20 20) u84 84),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2843,Z6136,Z2843,Z2843⟩⟩,⟨⟨Z555,(R Z4088 u102 102),Z7575,Z555⟩,⟨Z1442,(R Z4982 u102 102),Z1442,Z1442⟩,⟨(R u45 Z2299 45),Z5468,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2997 u126 126),(R (R Z6468 u44 44) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4231,(R (R Z7734 u44 44) u108 108),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1581 93),Z5101,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z5649,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨(R u62 Z3279 62),Z6680,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z6759,(R u65 Z20 65)⟩,⟨Z900,(R (R Z4272 u20 20) u84 84),(R (R Z7780 u44 44) u108 108),Z900⟩,⟨Z1650,Z5131,Z1650,Z1650⟩,⟨Z2522,Z5698,Z2522,Z2522⟩⟩,⟨⟨(R Z191 u84 84),Z3642,(R (R Z6994 u44 44) u108 108),(R Z191 u84 84)⟩,⟨Z1154,(R Z4517 u102 102),Z1154,Z1154⟩,⟨Z1857,Z5243,Z1857,Z1857⟩,⟨Z2734,(R (R Z6004 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z472,Z3848,Z7291,Z472⟩,⟨Z1348,Z4922,Z1348,Z1348⟩,⟨(R u109 Z2110 109),(R (R Z5367 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2866,(R (R Z6206 u44 44) u108 108),Z2866,Z2866⟩⟩,⟨⟨Z593,Z4132,(R (R Z7636 u44 44) u108 108),Z593⟩,⟨(R u93 Z1485 93),(R Z5022 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z5517,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3082 124),(R (R Z6544 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z6823,(R u1 Z38 1)⟩,⟨(R Z959 u20 20),(R (R Z4297 u20 20) u84 84),(R (R Z7825 u44 44) u108 108),(R Z959 u20 20)⟩,⟨Z1723,(R Z5159 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z5734,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z3708,(R (R Z7088 u44 44) u108 108),Z290⟩,⟨Z1199,Z4552,Z1199,Z1199⟩,⟨Z1936,(R Z5278 u102 102),Z1936,Z1936⟩,⟨(R (R Z2785 u102 102) u126 126),Z6058,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z503,Z3882,(R (R Z7378 u44 44) u108 108),Z503⟩,⟨Z1384,(R (R (R Z4943 u20 20) u84 84) u102 102),Z1384,Z1384⟩,⟨Z2171,(R (R Z5402 u20 20) u84 84),Z2171,Z2171⟩,⟨Z2883,Z6368,Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4170,(R (R Z7668 u44 44) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5064 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R Z5554 u102 102),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6584,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R (R Z6856 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4367,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1773,(R (R Z5197 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u113 Z2602 113),(R Z5801 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3758,(R (R Z7154 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1242,Z4651,Z1242,Z1242⟩,⟨(R u103 Z2012 103),(R (R Z5314 u20 20) u84 84),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2821 103),Z6092,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z533,Z4068,(R (R Z7547 u44 44) u108 108),Z533⟩,⟨Z1410,Z4966,Z1410,Z1410⟩,⟨(R Z2213 u44 44),Z5444,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u113 Z2939 113),Z6430,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4202,(R (R Z7698 u44 44) u108 108),(R Z771 u80 80)⟩,⟨Z1553,(R (R Z5084 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z5601,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3259,(R (R Z6636 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,Z6909,(R u65 Z118 65)⟩,⟨Z1122,Z4447,Z1122,Z1122⟩,⟨Z1828,Z5221,Z1828,Z1828⟩,⟨(R (R Z2652 u20 20) u60 60),Z5954,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z369 8),Z3800,Z7249,(R u8 Z369 8)⟩,⟨Z1317,Z4720,Z1317,Z1317⟩,⟨Z2042,(R (R Z5340 u20 20) u84 84),Z2042,Z2042⟩,⟨Z2847,Z6150,Z2847,Z2847⟩⟩,⟨⟨Z559,Z4099,Z7588,Z559⟩,⟨(R u124 Z1449 124),Z4990,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2310 45),(R Z5476 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3015,Z6480,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z789 16),Z4238,Z7743,(R u16 Z789 16)⟩,⟨(R u93 Z1591 93),Z5105,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z5657,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 Z3297 124),Z6713,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z6771,(R u65 Z24 65)⟩,⟨(R Z906 u20 20),(R (R Z4276 u20 20) u84 84),(R (R Z7799 u44 44) u108 108),(R Z906 u20 20)⟩,⟨(R Z1656 u80 80),Z5137,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),Z5710,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3652,(R (R Z7002 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1167,Z4527,Z1167,Z1167⟩,⟨(R Z1866 u108 108),Z5251,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2745 62),Z6016,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z488,Z3861,(R (R Z7325 u44 44) u108 108),Z488⟩,⟨Z1355,Z4926,Z1355,Z1355⟩,⟨(R u109 Z2122 109),(R (R (R Z5373 u20 20) u84 84) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,Z6224,Z2871,Z2871⟩⟩,⟨⟨(R Z612 u80 80),Z4143,Z7642,(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5028 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5525,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3089 124),Z6552,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z6828,(R u1 Z43 1)⟩,⟨Z980,(R (R Z4310 u20 20) u84 84),(R (R Z7830 u44 44) u108 108),Z980⟩,⟨Z1735,Z5172,Z1735,Z1735⟩,⟨Z2574,Z5742,Z2574,Z2574⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3716,(R (R Z7111 u44 44) u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨(R u8 Z1204 8),Z4571,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1945,(R Z5284 u102 102),Z1945,Z1945⟩,⟨Z2792,Z6068,Z2792,Z2792⟩⟩,⟨⟨Z507,Z3886,(R (R Z7382 u44 44) u108 108),Z507⟩,⟨Z1389,(R (R Z4948 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2182,(R (R Z5411 u20 20) u84 84),Z2182,Z2182⟩,⟨Z2887,Z6386,Z2887,Z2887⟩⟩,⟨⟨Z714,Z4175,(R (R Z7672 u44 44) u108 108),Z714⟩,⟨(R u29 Z1506 29),Z5069,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),Z5572,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6597,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R (R Z6865 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z4379,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1797 103),(R (R Z5202 u20 20) u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),(R Z5810 u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3762,Z7177,(R u8 Z357 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4671,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2019 103),(R (R Z5320 u20 20) u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),Z6104,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z543,Z4075,(R (R Z7551 u44 44) u108 108),Z543⟩,⟨Z1414,(R Z4970 u102 102),Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z5454,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 Z2953 62),Z6440,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z776,Z4210,(R (R Z7712 u44 44) u108 108),Z776⟩,⟨(R u29 Z1557 29),Z5090,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2456 u44 44),Z5607,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3264,(R (R Z6648 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R (R Z6952 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1133,Z4467,Z1133,Z1133⟩,⟨Z1837,(R Z5226 u102 102),Z1837,Z1837⟩,⟨Z2660,Z5974,Z2660,Z2660⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3816,(R (R Z7258 u44 44) u108 108),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1327,Z4907,Z1327,Z1327⟩,⟨(R u8 Z2046 8),(R (R Z5345 u20 20) u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2852,Z6160,Z2852,Z2852⟩⟩,⟨⟨Z563,Z4107,(R (R Z7598 u44 44) u108 108),Z563⟩,⟨(R u124 Z1458 124),Z4998,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z5490,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3028 124),(R (R Z6508 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4251,(R (R Z7749 u44 44) u108 108),(R u16 Z793 16)⟩,⟨(R u93 Z1595 93),Z5110,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),(R Z5663 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u124 Z3307 124),(R (R Z6724 u44 44) u108 108),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3427,Z6808,(R u65 Z28 65)⟩,⟨Z927,(R (R Z4286 u20 20) u84 84),Z7811,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5142,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z5716,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3668,Z7011,Z244⟩,⟨Z1181,Z4534,Z1181,Z1181⟩,⟨(R Z1870 u108 108),Z5258,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2754 62),Z6030,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z495,Z3874,Z7338,Z495⟩,⟨Z1359,Z4932,Z1359,Z1359⟩,⟨Z2156,(R (R Z5378 u20 20) u84 84),Z2156,Z2156⟩,⟨Z2875,Z6260,Z2875,Z2875⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4148,Z7649,(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5046,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z5532,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6564,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,Z6834,(R u65 Z63 65)⟩,⟨(R Z985 u84 84),Z4327,Z7834,(R Z985 u84 84)⟩,⟨Z1753,Z5179,Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R Z5756 u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3722,Z7129,(R u8 Z308 8)⟩,⟨(R u8 Z1211 8),(R Z4599 u102 102),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1949,Z5297,Z1949,Z1949⟩,⟨(R Z2810 u39 39),(R (R Z6076 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z511,Z4052,Z7507,Z511⟩,⟨Z1394,Z4955,Z1394,Z1394⟩,⟨(R Z2186 u108 108),Z5425,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2891,Z6404,Z2891,Z2891⟩⟩,⟨⟨(R Z720 u80 80),Z4188,Z7678,(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5075 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5587,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3216,Z6608,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,Z6869,(R u1 Z100 1)⟩,⟨Z1107,Z4402,Z1107,Z1107⟩,⟨(R u103 Z1809 103),Z5208,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z5846,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3769,(R (R Z7220 u44 44) u108 108),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u93 Z1281 93),Z4692,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2024 103),(R (R Z5328 u20 20) u84 84),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2835,Z6120,Z2835,Z2835⟩⟩,⟨⟨Z547,Z4080,Z7570,Z547⟩,⟨(R (R Z1435 u20 20) u60 60),Z4975,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2240 u108 108),Z5459,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2976 124),Z6456,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4218 u102 102),(R (R Z7716 u44 44) u108 108),(R u16 Z781 16)⟩,⟨(R u29 Z1567 29),Z5095,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5633,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3272,Z6660,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R (R Z6975 u44 44) u108 108),Z141⟩,⟨Z1140,Z4487,Z1140,Z1140⟩,⟨(R Z1844 u44 44),Z5231,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u124 Z2671 124),Z5988,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7266,(R u65 Z440 65)⟩,⟨Z1335,Z4911,Z1335,Z1335⟩,⟨(R u8 Z2050 8),(R (R Z5352 u20 20) u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2856,Z6180,Z2856,Z2856⟩⟩,⟨⟨Z567,Z4120,(R (R Z7613 u44 44) u108 108),Z567⟩,⟨(R u29 Z1471 29),Z5005,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),Z5498,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3032 124),Z6533,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4258 u20 20) u84 84),(R (R Z7753 u44 44) u108 108),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1624,Z5116,Z1624,Z1624⟩,⟨(R u113 Z2514 113),Z5671,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3314 u126 126),(R (R Z6741 u44 44) u108 108),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3333,Z6755,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4266 u20 20) u84 84),(R (R Z7777 u44 44) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,Z5127,Z1639,Z1639⟩,⟨(R u113 Z2519 113),Z5692,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3635,(R (R Z6985 u44 44) u108 108),(R (R Z188 u72 72) u84 84)⟩,⟨Z1146,Z4512,Z1146,Z1146⟩,⟨Z1851,Z5240,Z1851,Z1851⟩,⟨(R u113 Z2713 113),Z5998,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z3829,(R (R Z7277 u44 44) u108 108),Z459⟩,⟨Z1343,Z4917,Z1343,Z1343⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5363 u20 20) u84 84),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2863,Z6198,Z2863,Z2863⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4128 u20 20) u84 84),Z7618,(R u16 Z577 16)⟩,⟨(R u29 Z1478 29),Z5014,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2324 109),Z5510,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,Z6540,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z6819,(R u65 Z34 65)⟩,⟨Z934,(R (R Z4294 u20 20) u84 84),(R (R Z7822 u44 44) u108 108),Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5153,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5724 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3677,Z7022,(R u8 Z263 8)⟩,⟨Z1196,Z4540,Z1196,Z1196⟩,⟨Z1930,Z5264,Z1930,Z1930⟩,⟨(R Z2782 u126 126),Z6052,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z500,Z3879,(R (R Z7363 u44 44) u108 108),Z500⟩,⟨Z1370,(R (R Z4940 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2161,(R (R (R Z5389 u20 20) u84 84) u102 102),Z2161,Z2161⟩,⟨Z2880,Z6356,Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4163,Z7662,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z5058,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z5538,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z6576 u44 44) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,Z6844,(R u65 Z68 65)⟩,⟨(R u29 Z1050 29),Z4351,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1762,(R (R Z5194 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z5785,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3738,Z7151,(R u103 Z344 103)⟩,⟨Z1229,(R Z4608 u102 102),Z1229,Z1229⟩,⟨(R u103 Z2008 103),Z5306,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2818,Z6086,Z2818,Z2818⟩⟩,⟨⟨Z525,(R (R Z4060 u20 20) u84 84),(R (R Z7532 u44 44) u108 108),Z525⟩,⟨Z1407,Z4961,Z1407,Z1407⟩,⟨(R Z2210 u44 44),Z5438,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2928 113),Z6420,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z733 16),Z4196,Z7692,(R u16 Z733 16)⟩,⟨(R u93 Z1532 93),(R (R Z5081 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z5597,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3242,(R (R Z6632 u44 44) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z6893,(R u65 Z115 65)⟩,⟨Z1118,Z4428,Z1118,Z1118⟩,⟨Z1822,Z5216,Z1822,Z1822⟩,⟨(R Z2649 u60 60),Z5865,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z366 8),Z3794,(R (R Z7241 u44 44) u108 108),(R u8 Z366 8)⟩,⟨Z1304,Z4708,Z1304,Z1304⟩,⟨(R u103 Z2029 103),(R (R Z5335 u20 20) u84 84),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2844,Z6138,Z2844,Z2844⟩⟩,⟨⟨Z556,Z4094,Z7576,Z556⟩,⟨(R u124 Z1443 124),Z4984,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2301 45),Z5472,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z6472,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4234,Z7739,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1582 93),Z5102,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z5653,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u62 Z3280 62),Z6688,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z6766,(R u65 Z21 65)⟩,⟨Z901,(R (R Z4273 u20 20) u84 84),(R (R Z7781 u44 44) u108 108),Z901⟩,⟨(R Z1653 u80 80),Z5132,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),Z5701,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3644,Z6995,(R (R Z192 u72 72) u84 84)⟩,⟨Z1155,(R Z4518 u102 102),Z1155,Z1155⟩,⟨Z1860,Z5246,Z1860,Z1860⟩,⟨(R u62 Z2736 62),Z6008,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z475,Z3850,(R (R Z7313 u44 44) u108 108),Z475⟩,⟨Z1350,Z4923,Z1350,Z1350⟩,⟨(R u109 Z2115 109),(R (R Z5368 u20 20) u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,(R (R Z6208 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z594,Z4134,Z7637,Z594⟩,⟨(R u93 Z1486 93),(R Z5023 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z5520,Z2329,Z2329⟩,⟨(R u124 Z3083 124),Z6546,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z6824,(R u1 Z39 1)⟩,⟨(R Z960 u20 20),(R (R Z4298 u20 20) u84 84),(R (R Z7826 u44 44) u108 108),(R Z960 u20 20)⟩,⟨Z1725,(R Z5160 u102 102),Z1725,Z1725⟩,⟨(R u113 Z2556 113),Z5737,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3710,Z7095,(R Z294 u72 72)⟩,⟨Z1200,(R Z4555 u102 102),Z1200,Z1200⟩,⟨Z1937,(R Z5279 u102 102),Z1937,Z1937⟩,⟨(R (R Z2786 u102 102) u126 126),Z6062,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z504,Z3883,(R (R Z7379 u44 44) u108 108),Z504⟩,⟨Z1385,(R (R Z4945 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2172,(R (R Z5403 u20 20) u84 84),Z2172,Z2172⟩,⟨Z2884,(R (R Z6376 u44 44) u108 108),Z2884,Z2884⟩⟩,⟨⟨Z671,Z4171,(R (R Z7669 u44 44) u108 108),Z671⟩,⟨(R u29 Z1502 29),Z5066,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z5567,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u62 Z3169 62),Z6588,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨Z87,Z3528,Z6858,Z87⟩,⟨(R u93 Z1076 93),Z4368,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),(R (R Z5198 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R Z5802 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3759,(R (R Z7157 u44 44) u108 108),(R u8 Z354 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4655,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2013 103),(R (R Z5316 u20 20) u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2822,Z6094,Z2822,Z2822⟩⟩,⟨⟨Z539,Z4070,(R (R Z7548 u44 44) u108 108),Z539⟩,⟨Z1411,Z4967,Z1411,Z1411⟩,⟨Z2230,Z5447,Z2230,Z2230⟩,⟨Z2942,Z6432,Z2942,Z2942⟩⟩,⟨⟨(R Z772 u80 80),Z4203,(R (R Z7705 u44 44) u108 108),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5087 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z5602,Z2435,Z2435⟩,⟨Z3260,(R (R Z6640 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R (R Z6910 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1124,Z4451,Z1124,Z1124⟩,⟨Z1830,Z5222,Z1830,Z1830⟩,⟨(R (R Z2653 u20 20) u60 60),Z5956,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3810,(R (R Z7250 u44 44) u108 108),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1321,Z4904,Z1321,Z1321⟩,⟨(R u8 Z2043 8),(R (R Z5341 u20 20) u84 84),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2849,Z6152,Z2849,Z2849⟩⟩,⟨⟨Z560,Z4103,Z7589,Z560⟩,⟨Z1451,Z4991,Z1451,Z1451⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5477 u102 102),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3018,Z6484,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z790 16),Z4239,Z7746,(R u16 Z790 16)⟩,⟨(R u93 Z1592 93),(R Z5106 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z5658,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3298,Z6719,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R (R Z6772 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),(R (R (R Z4277 u20 20) u84 84) u102 102),(R (R Z7800 u44 44) u108 108),(R Z907 u20 20)⟩,⟨(R Z1657 u80 80),Z5138,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2528 49),Z5711,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3653,Z7004,(R u65 Z227 65)⟩,⟨Z1169,Z4528,Z1169,Z1169⟩,⟨Z1867,Z5253,Z1867,Z1867⟩,⟨(R u62 Z2748 62),Z6020,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z489,Z3866,Z7332,Z489⟩,⟨Z1356,(R Z4928 u102 102),Z1356,Z1356⟩,⟨(R u109 Z2128 109),(R (R Z5375 u20 20) u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2872,Z6228,Z2872,Z2872⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4144,Z7644,(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5038,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z5527,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3091 124),Z6554,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z6829,(R u1 Z44 1)⟩,⟨Z981,(R (R Z4312 u20 20) u84 84),(R (R Z7831 u44 44) u108 108),Z981⟩,⟨Z1736,Z5173,Z1736,Z1736⟩,⟨Z2575,Z5743,Z2575,Z2575⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3718,Z7112,(R (R Z299 u72 72) u102 102)⟩,⟨Z1205,Z4576,Z1205,Z1205⟩,⟨Z1946,Z5292,Z1946,Z1946⟩,⟨Z2796,Z6070,Z2796,Z2796⟩⟩,⟨⟨Z508,Z3958,Z7384,Z508⟩,⟨Z1390,(R (R Z4951 u20 20) u84 84),Z1390,Z1390⟩,⟨(R Z2183 u108 108),(R (R Z5414 u20 20) u84 84),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2888,Z6388,Z2888,Z2888⟩⟩,⟨⟨Z715,Z4176,Z7673,Z715⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5072,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2395 45),Z5573,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6600,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R (R Z6866 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1091,Z4380,Z1091,Z1091⟩,⟨(R u103 Z1798 103),(R (R Z5203 u20 20) u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),(R Z5813 u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3763,(R (R Z7181 u44 44) u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4675,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2021 103),(R (R Z5321 u20 20) u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),Z6108,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z544,Z4076,Z7552,Z544⟩,⟨Z1416,Z4972,Z1416,Z1416⟩,⟨(R Z2237 u108 108),(R Z5455 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 Z2965 62),Z6444,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u16 Z778 16),Z4211,(R (R Z7713 u44 44) u108 108),(R u16 Z778 16)⟩,⟨(R u29 Z1564 29),Z5091,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,(R Z5620 u102 102),Z2469,Z2469⟩,⟨(R u62 Z3266 62),(R (R Z6650 u44 44) u108 108),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,Z6959,(R u65 Z129 65)⟩,⟨Z1134,Z4471,Z1134,Z1134⟩,⟨(R Z1839 u44 44),Z5228,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u124 Z2662 124),Z5980,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z376 8),Z3818,Z7262,(R u8 Z376 8)⟩,⟨Z1329,Z4908,Z1329,Z1329⟩,⟨Z2047,(R (R Z5347 u20 20) u84 84),Z2047,Z2047⟩,⟨Z2853,Z6164,Z2853,Z2853⟩⟩,⟨⟨Z564,Z4108,(R (R Z7605 u44 44) u108 108),Z564⟩,⟨(R Z1460 u84 84),Z5001,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),Z5493,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3029 124),Z6512,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4252,(R (R Z7750 u44 44) u108 108),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1604,Z5111,Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z5665,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3308 124),Z6726,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,Z6809,(R u65 Z29 65)⟩,⟨(R Z930 u84 84),(R (R Z4288 u20 20) u84 84),(R (R Z7818 u44 44) u108 108),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5143,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5718 u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3671,Z7015,Z247⟩,⟨Z1184,Z4535,Z1184,Z1184⟩,⟨Z1871,(R Z5259 u102 102),Z1871,Z1871⟩,⟨Z2757,Z6034,Z2757,Z2757⟩⟩,⟨⟨Z496,Z3875,Z7339,Z496⟩,⟨Z1360,Z4933,Z1360,Z1360⟩,⟨(R Z2157 u44 44),(R (R Z5381 u20 20) u84 84),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2876,(R (R Z6268 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4151,(R (R Z7653 u44 44) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z5047,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5533 u102 102),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3100 124),Z6568,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,Z6840,(R u65 Z64 65)⟩,⟨(R Z986 u84 84),Z4332,Z7845,(R Z986 u84 84)⟩,⟨Z1754,Z5182,Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R Z5757 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z3724,(R (R Z7130 u44 44) u108 108),Z340⟩,⟨(R u8 Z1215 8),(R Z4602 u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1950,Z5298,Z1950,Z1950⟩,⟨(R Z2813 u39 39),Z6078,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z512,Z4054,(R (R Z7515 u44 44) u108 108),Z512⟩,⟨Z1395,Z4956,Z1395,Z1395⟩,⟨Z2187,Z5426,Z2187,Z2187⟩,⟨Z2892,Z6410,Z2892,Z2892⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4190 u20 20) u84 84),Z7679,(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5076 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),Z5588,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3233 u61 61),Z6610,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,Z6877,(R u1 Z101 1)⟩,⟨Z1108,Z4403,Z1108,Z1108⟩,⟨Z1815,Z5209,Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z5849,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3771,(R (R Z7231 u44 44) u108 108),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u93 Z1286 93),Z4694,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2025 103),(R (R Z5329 u20 20) u84 84),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2840,Z6122,Z2840,Z2840⟩⟩,⟨⟨Z548,Z4084,(R (R Z7571 u44 44) u108 108),Z548⟩,⟨(R (R Z1437 u20 20) u60 60),Z4978,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2241,Z5460,Z2241,Z2241⟩,⟨(R u124 Z2986 124),Z6460,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4219 u102 102),(R (R Z7717 u44 44) u108 108),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1568 29),Z5096,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5638,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3273,Z6664,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3619,Z6976,(R u8 Z159 8)⟩,⟨Z1142,Z4495,Z1142,Z1142⟩,⟨Z1845,Z5234,Z1845,Z1845⟩,⟨(R Z2677 u84 84),Z5990,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3824,Z7269,(R u65 Z441 65)⟩,⟨Z1336,(R Z4912 u102 102),Z1336,Z1336⟩,⟨(R u103 Z2061 103),(R (R Z5353 u20 20) u84 84),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2858,Z6184,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z570 16),Z4122,(R (R Z7614 u44 44) u108 108),(R u16 Z570 16)⟩,⟨(R u29 Z1473 29),Z5007,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z5499,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3033 124),Z6534,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4259 u20 20) u84 84),Z7757,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1625 16),(R Z5118 u102 102),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2515 113),(R Z5675 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3318,Z6743,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z6756,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4268 u20 20) u84 84),(R (R Z7778 u44 44) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1641,Z5128,Z1641,Z1641⟩,⟨(R u113 Z2520 113),Z5693,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3639,Z6992,(R Z189 u72 72)⟩,⟨Z1147,Z4515,Z1147,Z1147⟩,⟨Z1854,Z5241,Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R (R Z6001 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z469,Z3830,Z7278,Z469⟩,⟨Z1345,Z4920,Z1345,Z1345⟩,⟨Z2083,(R (R (R Z5364 u20 20) u84 84) u102 102),Z2083,Z2083⟩,⟨Z2864,Z6200,Z2864,Z2864⟩⟩,⟨⟨Z579,Z4130,Z7634,Z579⟩,⟨(R (R u29 Z1483 29) u61 61),Z5015,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),(R Z5512 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3079 124),(R (R Z6541 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z6821,Z35⟩,⟨Z936,(R (R Z4295 u20 20) u84 84),(R (R Z7823 u44 44) u108 108),Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z5732,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3679,Z7027,Z267⟩,⟨Z1197,Z4550,Z1197,Z1197⟩,⟨Z1931,Z5267,Z1931,Z1931⟩,⟨(R Z2783 u102 102),Z6054,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z501,Z3880,(R (R Z7370 u44 44) u108 108),Z501⟩,⟨Z1380,(R (R Z4941 u20 20) u84 84),Z1380,Z1380⟩,⟨(R Z2162 u44 44),(R (R Z5398 u20 20) u84 84),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2881,Z6360,Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4167,Z7666,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),Z5059,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z5541,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6580,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R (R Z6849 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u29 Z1056 29),Z4355,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1763 u102 102),(R (R Z5195 u20 20) u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2590 49),(R Z5797 u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3739,(R (R Z7152 u44 44) u108 108),(R u103 Z345 103)⟩,⟨Z1231,(R Z4619 u102 102),Z1231,Z1231⟩,⟨(R u103 Z2009 103),Z5309,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2819 103),Z6088,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z530,Z4063,(R (R Z7539 u44 44) u108 108),Z530⟩,⟨Z1408,Z4962,Z1408,Z1408⟩,⟨(R Z2211 u44 44),Z5439,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2933 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z750,Z4198,Z7694,Z750⟩,⟨(R u93 Z1534 93),(R (R Z5082 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5598,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3246,(R (R Z6633 u44 44) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,Z6896,(R u65 Z116 65)⟩,⟨Z1119,(R Z4435 u102 102),Z1119,Z1119⟩,⟨Z1824,Z5217,Z1824,Z1824⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z5926 u44 44) u108 108),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3795,Z7243,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1307,Z4718,Z1307,Z1307⟩,⟨Z2030,(R (R Z5336 u20 20) u84 84),Z2030,Z2030⟩,⟨Z2845,(R (R Z6144 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z557,Z4095,Z7577,Z557⟩,⟨Z1445,Z4986,Z1445,Z1445⟩,⟨(R u45 Z2303 45),(R Z5474 u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,Z6474,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z787 16),Z4235,(R (R Z7741 u44 44) u108 108),(R u16 Z787 16)⟩,⟨(R u93 Z1583 93),Z5103,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2496 49),(R Z5654 u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u124 Z3295 124),Z6704,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z6768,(R u65 Z22 65)⟩,⟨(R Z904 u20 20),(R (R Z4274 u20 20) u84 84),(R (R Z7797 u44 44) u108 108),(R Z904 u20 20)⟩,⟨Z1654,Z5133,Z1654,Z1654⟩,⟨(R u49 Z2524 49),Z5704,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3649,Z6996,(R (R Z193 u72 72) u84 84)⟩,⟨Z1158,(R Z4519 u102 102),Z1158,Z1158⟩,⟨Z1863,Z5247,Z1863,Z1863⟩,⟨Z2737,Z6012,Z2737,Z2737⟩⟩,⟨⟨Z478,Z3854,Z7320,Z478⟩,⟨Z1353,Z4924,Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R (R Z5369 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2868,Z6216,Z2868,Z2868⟩⟩,⟨⟨Z599,Z4138,Z7638,Z599⟩,⟨(R u93 Z1487 93),(R Z5024 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z5521,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3085 124),Z6548,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,Z6825,(R u1 Z41 1)⟩,⟨Z962,(R (R Z4299 u20 20) u84 84),(R (R Z7827 u44 44) u108 108),Z962⟩,⟨Z1729,(R Z5161 u102 102),Z1729,Z1729⟩,⟨(R u113 Z2557 113),Z5738,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3712,(R (R Z7100 u44 44) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1201,(R Z4556 u102 102),Z1201,Z1201⟩,⟨Z1940,(R Z5280 u102 102),Z1940,Z1940⟩,⟨Z2787,Z6064,Z2787,Z2787⟩⟩,⟨⟨Z505,Z3884,(R (R Z7380 u44 44) u108 108),Z505⟩,⟨Z1386,(R (R Z4946 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2179,(R (R Z5404 u20 20) u84 84),Z2179,Z2179⟩,⟨Z2885,Z6382,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z682 16),Z4172,(R (R Z7670 u44 44) u108 108),(R u16 Z682 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5067,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2385 45),Z5568,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6592,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R (R Z6863 u44 44) u108 108),Z88⟩,⟨(R u93 Z1077 93),Z4376,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R (R (R Z5199 u20 20) u84 84) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R Z5803 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3760,Z7158,(R u16 (R u8 Z355 8) 16)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4658,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2015 103),(R (R Z5317 u20 20) u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2823 103),Z6096,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z541,Z4071,(R (R Z7549 u44 44) u108 108),Z541⟩,⟨Z1412,Z4968,Z1412,Z1412⟩,⟨Z2231,Z5449,Z2231,Z2231⟩,⟨Z2946,Z6434,Z2946,Z2946⟩⟩,⟨⟨(R Z773 u80 80),Z4206,Z7706,(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z5088,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2451 16),Z5603,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3261,(R (R Z6644 u44 44) u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z6914,(R u65 Z126 65)⟩,⟨Z1127,Z4454,Z1127,Z1127⟩,⟨Z1831,Z5223,Z1831,Z1831⟩,⟨(R (R Z2654 u20 20) u60 60),Z5958,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3811,Z7251,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1322,(R (R Z4905 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2044,(R (R Z5342 u20 20) u84 84),Z2044,Z2044⟩,⟨Z2850,Z6154,Z2850,Z2850⟩⟩,⟨⟨Z561,Z4104,(R (R Z7590 u44 44) u108 108),Z561⟩,⟨(R u124 Z1452 124),Z4992,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),(R Z5480 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3023 u60 60),Z6489,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4240,Z7747,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1593 93),Z5108,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z5659,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3299,Z6720,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z6778,(R u65 Z26 65)⟩,⟨Z908,(R (R (R Z4278 u20 20) u84 84) u102 102),(R (R Z7802 u44 44) u108 108),Z908⟩,⟨(R Z1658 u80 80),(R Z5139 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2529 49),Z5712,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3654,(R (R Z7009 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1172,Z4531,Z1172,Z1172⟩,⟨(R Z1868 u108 108),Z5254,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 Z2749 62),Z6024,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z491,Z3868,(R (R Z7336 u44 44) u108 108),Z491⟩,⟨Z1357,Z4930,Z1357,Z1357⟩,⟨Z2133,(R (R Z5376 u20 20) u84 84),Z2133,Z2133⟩,⟨Z2873,Z6248,Z2873,Z2873⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4146,(R (R Z7645 u44 44) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5041,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z5528,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3093 124),Z6556,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z6831,(R u1 Z45 1)⟩,⟨(R Z983 u84 84),Z4314,(R (R Z7832 u44 44) u108 108),(R Z983 u84 84)⟩,⟨Z1737,Z5177,Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z5746,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3719,Z7113,Z300⟩,⟨(R u8 Z1209 8),Z4588,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1947,Z5293,Z1947,Z1947⟩,⟨Z2802,Z6072,Z2802,Z2802⟩⟩,⟨⟨Z509,Z4050,(R (R Z7494 u44 44) u108 108),Z509⟩,⟨Z1391,Z4952,Z1391,Z1391⟩,⟨(R Z2184 u108 108),Z5420,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2889,Z6392,Z2889,Z2889⟩⟩,⟨⟨(R Z718 u80 80),Z4186,Z7674,(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5073 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),Z5577,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6602 u44 44) u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R (R Z6867 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1095,Z4384,Z1095,Z1095⟩,⟨Z1800,(R (R Z5204 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z5838,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3765,(R (R Z7208 u44 44) u108 108),(R u8 Z359 8)⟩,⟨Z1254,Z4678,Z1254,Z1254⟩,⟨(R u103 Z2022 103),(R (R Z5322 u20 20) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),Z6116,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z545,Z4078,Z7560,Z545⟩,⟨Z1419,Z4973,Z1419,Z1419⟩,⟨(R Z2238 u108 108),Z5457,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2970 u60 60),Z6445,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4212,(R (R Z7714 u44 44) u108 108),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1565 29),Z5092,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2475,(R Z5621 u102 102),Z2475,Z2475⟩,⟨(R u62 Z3267 62),(R (R Z6652 u44 44) u108 108),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,Z6966,(R u65 Z130 65)⟩,⟨Z1135,Z4472,Z1135,Z1135⟩,⟨(R Z1840 u44 44),Z5229,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u124 Z2665 124),Z5982,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z429,Z3820,Z7263,Z429⟩,⟨Z1330,Z4909,Z1330,Z1330⟩,⟨(R u8 Z2048 8),(R (R Z5348 u20 20) u84 84),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2854,Z6166,Z2854,Z2854⟩⟩,⟨⟨Z565,Z4118,Z7606,Z565⟩,⟨(R u29 Z1468 29),Z5002,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z5494,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3030 124),Z6516,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4254 u20 20) u84 84),(R (R Z7751 u44 44) u108 108),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1606,Z5114,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z5667,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3309 124),Z6736,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3452,(R (R Z6811 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R Z931 u84 84),(R (R Z4291 u20 20) u84 84),(R (R Z7819 u44 44) u108 108),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5144,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z5719 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3672,(R (R Z7016 u44 44) u108 108),(R u8 Z250 8)⟩,⟨Z1190,Z4536,Z1190,Z1190⟩,⟨(R Z1894 u39 39),Z5261,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2764,Z6036,Z2764,Z2764⟩⟩,⟨⟨Z497,Z3876,Z7341,Z497⟩,⟨Z1362,Z4936,Z1362,Z1362⟩,⟨(R Z2158 u44 44),(R (R (R Z5383 u20 20) u84 84) u102 102),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2877,Z6272,Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4152,Z7657,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z5050,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z5535,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6570,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R (R Z6841 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z988,(R Z4334 u102 102),Z7847,Z988⟩,⟨(R Z1759 u102 102),Z5183,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2586 49),(R Z5760 u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3733,Z7132,(R u103 Z341 103)⟩,⟨(R u8 Z1217 8),(R Z4603 u102 102),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 Z2004 103),Z5299,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2815,Z6080,Z2815,Z2815⟩⟩,⟨⟨Z518,Z4055,Z7521,Z518⟩,⟨Z1396,(R Z4957 u102 102),Z1396,Z1396⟩,⟨(R Z2188 u108 108),Z5427,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u49 Z2895 49),Z6412,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z722,(R (R Z4192 u20 20) u84 84),Z7681,Z722⟩,⟨(R u93 Z1528 93),(R (R Z5077 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),Z5591,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3234 u61 61),Z6616,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,Z6880,(R u1 Z102 1)⟩,⟨Z1111,Z4404,Z1111,Z1111⟩,⟨Z1818,Z5210,Z1818,Z1818⟩,⟨Z2626,Z5853,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z363 8),Z3773,Z7233,(R u8 Z363 8)⟩,⟨(R u93 Z1287 93),Z4695,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2026 103),(R (R Z5330 u20 20) u84 84),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2841,Z6130,Z2841,Z2841⟩⟩,⟨⟨Z550,(R Z4086 u102 102),Z7572,Z550⟩,⟨(R (R Z1439 u20 20) u60 60),Z4980,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2297 45),Z5463,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2987 124),Z6464,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4220 u102 102),Z7726,(R u16 Z783 16)⟩,⟨(R u29 Z1569 29),Z5097,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2485 u80 80),Z5643,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3274,Z6668,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3620,Z6977,(R Z165 u20 20)⟩,⟨Z1143,Z4498,Z1143,Z1143⟩,⟨Z1847,Z5236,Z1847,Z1847⟩,⟨Z2681,Z5992,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z3825,(R (R Z7272 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1337,Z4914,Z1337,Z1337⟩,⟨(R u103 Z2062 103),(R (R (R Z5354 u20 20) u84 84) u102 102),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2859,Z6188,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z571 16),Z4123,(R (R Z7615 u44 44) u108 108),(R u16 Z571 16)⟩,⟨(R u29 Z1474 29),Z5008,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z5502,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3034 124),Z6536,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4260 u20 20) u84 84),(R (R Z7769 u44 44) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1626 16),Z5121,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2516 113),(R Z5676 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,Z6747,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36683 ok36683)
