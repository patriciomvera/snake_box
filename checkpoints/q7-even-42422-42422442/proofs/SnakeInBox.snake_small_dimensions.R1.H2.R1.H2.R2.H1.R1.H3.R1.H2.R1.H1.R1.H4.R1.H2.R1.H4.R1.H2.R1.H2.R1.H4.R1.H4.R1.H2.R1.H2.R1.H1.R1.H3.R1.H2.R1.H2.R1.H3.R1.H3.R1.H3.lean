import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s31584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 9076545763175022510100) (lf 57349)) (node (lf 6509813789) (lf 7895981166252251250712) (lf 1107999865461997648) (lf 6509813789)) (node (lf 12953575599) (lf 7896107279136445759534) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 1130500274633703462) (lf 15638241477) (lf 15638241477))) (node (node (lf 1122313) (lf 963859940656201752) (lf 8781695096670051434518) (lf 1122313)) (node (lf 11611234443) (lf 7895918118056491204636) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 954863184077553718) (lf 48933166948361) (lf 48933166948361)) (node (lf 139654017630382) (lf 1044942876092203076) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 96766553849992) (lf 783720897659125804) (lf 7305703377987562766374) (lf 96766553849992)) (node (lf 4362477613) (lf 954848890426392604) (lf 4362477613) (lf 4362477613)) (node (lf 134705007206597) (lf 698134917183275016) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050675347516) (lf 6493992579054663139336) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100615985488007) (lf 1144024264971190339) (lf 8707800048277673082928) (lf 100615985488007)) (node (lf 4362543159) (lf 8265105202209998159902) (lf 4362543159) (lf 4362543159)) (node (lf 6241820701) (lf 1071941932995690510) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 7305649320498383061004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3457393) (lf 8560226080294565445652) (lf 1597575)) (node (lf 1368227) (lf 7379517368183718068248) (lf 1368227) (lf 1368227)) (node (lf 106115624304816) (lf 7822239241346715402292) (lf 106115624304816) (lf 106115624304816)) (node (lf 6912794663) (lf 1130534359494672422) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 819744752848519196) (lf 7674638258362913259556) (lf 13624254603)) (node (lf 130303739125925) (lf 7379481341585722294300) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 12885819456) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443662547) (lf 1071965573368102982) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 864786796906020910) (lf 1107976775717552166) (lf 46732801155093)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1130511267736879112) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114603713) (lf 8781397851398063046664) (lf 17114603713) (lf 17114603713))) (node (node (lf 5972893719) (lf 963886881576763476) (lf 1107993268392067128) (lf 5972893719)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130533258775068692) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 6051198666989325418510) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9002749780780306956310) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 109961363914776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 123157382692916) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449976939) (lf 1130533260654116912) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246853) (lf 1134996726765027356) (lf 7674728330355460833316) (lf 10537246853)) (node (lf 26941189316623) (lf 9371756723147742019612) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970471896088716) (lf 123158724870216) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443416757) (lf 138004682096728) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136316053) (lf 98966986162228) (lf 9076734924254977064998) (lf 117110136316053)) (node (lf 99517816152213) (lf 7822230222052832739358) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438565960) (lf 1130538755527983112) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3482023) (lf 1044909887320424456) (lf 3482023) (lf 3482023))) (node (node (lf 10268885140) (lf 1144052854756982908) (lf 134148203937848) (lf 10268885140)) (node (lf 4362575917) (lf 7822320301741961707564) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 137998776336406) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162439) (lf 792711603501269006) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 774708756306296856) (lf 936831191234314262) (lf 1543626759)) (node (lf 7046897703) (lf 9298122867041077215256) (lf 7046897703) (lf 7046897703)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484269) (lf 127553751547960) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671480971) (lf 13087522846) (lf 9076734923155465437220) (lf 10671480971)) (node (lf 131403384971431) (lf 9371810766343270563868) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 14362214486) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 7231763262812585050120) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517438318590189256710) (lf 12885450816) (lf 1062946276330897456) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 8265006123018195828766) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 1130485979371716622) (lf 1810587) (lf 1810587)) (node (lf 3195157) (lf 936823495189987336) (lf 3195157) (lf 3195157))) (node (node (lf 990895282651873428) (lf 6346391613663047041048) (lf 1062957271447437380) (lf 990895282651873428)) (node (lf 12684992669) (lf 98967723868206) (lf 12684992669) (lf 12684992669)) (node (lf 1925315) (lf 936838892849070116) (lf 1925315) (lf 1925315)) (node (lf 3424599) (lf 6493992585651732906004) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3228003) (lf 882786895388934164) (lf 548871)) (node (lf 4362313753) (lf 7084333434206809341976) (lf 9076861048134287851600) (lf 4362313753)) (node (lf 12819292319) (lf 123156980039726) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 1130511269750145062) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370119) (lf 1008913529116033048) (lf 7231871364596804927524) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 9371657643955939688476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 9298122883533751631926) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913489) (lf 1071964473856475204) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114361021612168) (lf 864785690951942188) (lf 8707655927592038826022) (lf 114361021612168)) (node (lf 106114751783085) (lf 963856089681149980) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364884) (lf 1130484879457419272) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980484285) (lf 738665111585325064) (lf 16980484285) (lf 16980484285))) (node (node (lf 6715326495144419672198) (lf 14362001475) (lf 1071953475720118320) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 1008893185466564638) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 1130493676355878932) (lf 15101304989) (lf 15101304989)) (node (lf 3440941) (lf 8781388846397831544844) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3277173) (lf 9076861015148939018260) (lf 1597587)) (node (lf 3557138469) (lf 8264961083723387158552) (lf 3557138469) (lf 3557138469)) (node (lf 680003) (lf 7822284277342989189172) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 138000520904752) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 10940022812) (lf 8781442902787499622436) (lf 1155085)) (node (lf 130304812916909) (lf 783712104586002460) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044949476249747592) (lf 8265096213702441074752) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007157) (lf 138002668650576) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 11678277678) (lf 8560172046994641551398) (lf 83418980840614172431630340)) (node (lf 31339638579221) (lf 9297933719155262193694) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108003719927611542) (lf 74772696489992) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1843393) (lf 7231916385199915925512) (lf 1843393) (lf 1843393))) (node (node (lf 1677893641) (lf 1144030862041055299) (lf 1062958370958917688) (lf 1677893641)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 738675561106538518) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 6493992582353198022670) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 7305658333195195957270) (lf 10000375941)) (node (lf 1035927981531652258) (lf 9371846792941266337816) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 56630687899719) (lf 7896161325630509187124) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726059) (lf 1130537658700693552) (lf 15906726059) (lf 15906726059))) (node (node (lf 1286285) (lf 774708756708950046) (lf 9076680879959936892964) (lf 1286285)) (node (lf 61026049810471) (lf 7822239228152575868956) (lf 61026049810471) (lf 61026049810471)) (node (lf 184724396580936) (lf 8265096218100487585864) (lf 184724396580936) (lf 184724396580936)) (node (lf 13798732086116386390102) (lf 1062977065811017832) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 6641530511650192507012) (lf 1144013269854871604) (lf 1098969576328855590) (lf 6641530511650192507012)) (node (lf 846776247694688404) (lf 9297969747952281223198) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12691792317210304249880) (lf 747682759690207244) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211529) (lf 1107960283043135496) (lf 3211529) (lf 3211529))) (node (node (lf 237595) (lf 6420169582758764707864) (lf 1071986461069115448) (lf 237595)) (node (lf 4094074909) (lf 123156845821996) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 1130534358420930582) (lf 942183) (lf 942183)) (node (lf 3293511) (lf 1107963581578018830) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 810731500307120152) (lf 1107967979624529942) (lf 4765048839)) (node (lf 7046832165) (lf 9371954879332323426328) (lf 7046832165) (lf 7046832165)) (node (lf 57729259987013) (lf 109963377180726) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929839) (lf 130852286480440) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11745353871) (lf 963877533244899358) (lf 1098968476817227812) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 8265042150715703230492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 138553498501216) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 6493920521460625080328) (lf 2023669) (lf 2023669))) (node (node (lf 87421443301523) (lf 1008911880586788928) (lf 7305793455477668479024) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 7896107270340352737310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826971) (lf 792718756098211854) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 1098953083654438920) (lf 3391773) (lf 3391773))) (node (node (lf 2080563215) (lf 7379409281792660979736) (lf 936857580050448454) (lf 2080563215)) (node (lf 1564735) (lf 100067235512366) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 90168208588836) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 7674584206371291693076) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1062930883168108564) (lf 1106053)) (node (lf 1297089471254331416) (lf 9297942723055982067736) (lf 1108019656671527000) (lf 1297089471254331416)) (node (lf 17114325151) (lf 8265096203806836424750) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 1130517866820010022) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 1144003925751349272) (lf 8560036937906308562980) (lf 13490135177)) (node (lf 26941055082509) (lf 7379472334386467536924) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 109964048269376) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722695729) (lf 1130517868967493702) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 963864889196724268) (lf 882796790993584166) (lf 10134659219)) (node (lf 105564995961004) (lf 9298167905236374257692) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426915254343) (lf 1130493675550572552) (lf 65426915254343) (lf 65426915254343)) (node (lf 14093884496544902398014) (lf 6494001586253917896712) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7896026205551489900678) (lf 1335408) (lf 8781713125362212110384) (lf 7896026205551489900678)) (node (lf 499755) (lf 1144001175227334686) (lf 499755) (lf 499755)) (node (lf 2072797) (lf 85222083723284) (lf 2072797) (lf 2072797)) (node (lf 3408175) (lf 792710506137124876) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409359877) (lf 3277175) (lf 6493992586751244533782) (lf 1409359877)) (node (lf 125906229502117) (lf 7379562404179991855128) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9371810779537410097204) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1130512369932877872) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206988890263601156) (lf 954870333855924252) (lf 936838887815708708) (lf 1206988890263601156)) (node (lf 6936768500368374268044) (lf 7084360458003596869660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 963875880890449984) (lf 1663115) (lf 1663115)) (node (lf 13724904574675183108148) (lf 1130537660848177232) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235091) (lf 1144009973803499566) (lf 891803991590617126) (lf 117108257235091)) (node (lf 64325255864357) (lf 7822203200455068467230) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603593) (lf 1130531058946473992) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 8707655911099364409352) (lf 3227907) (lf 3227907))) (node (node (lf 48932092846101) (lf 1135024764781297750) (lf 114355115524152) (lf 48932092846101)) (node (lf 1466523) (lf 105564659515436) (lf 1466523) (lf 1466523)) (node (lf 1144037465621446814) (lf 1130500273559961622) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3522881) (lf 7674584203072756809742) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 9076545764274534137878) (lf 13221666949)) (node (lf 3288653861) (lf 10201464856) (lf 3288653861) (lf 3288653861)) (node (lf 98531217821732469624815622) (lf 9371900851529957670964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 138001863180344) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 810737553727979550) (lf 8781541981979301953572) (lf 11610988677)) (node (lf 91277957880799342247591950) (lf 9371765730346996776988) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15101206729) (lf 9298167929425630068808) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086115580952630) (lf 1130538761970434152) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7822230220957683957892) (lf 1008906383028650038) (lf 9003083055948826001446) (lf 7822230220957683957892)) (node (lf 1098981675319459988) (lf 8264961087021922041886) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761883) (lf 891797947766325260) (lf 761883) (lf 761883)) (node (lf 3195149) (lf 8560172030501967134728) (lf 3195149) (lf 3195149))) (node (node (lf 1269907) (lf 7379400274593406222360) (lf 1108019656671526968) (lf 1269907)) (node (lf 8389107741) (lf 8265096202707324796972) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 792723704772952100) (lf 1990885) (lf 1990885)) (node (lf 3178833) (lf 936826793724870670) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 864774695835664408) (lf 7674737329858134196246) (lf 13355786375)) (node (lf 3825606665) (lf 6346391615862070296604) (lf 3825606665) (lf 3825606665)) (node (lf 44535120453641) (lf 9371846809433940754486) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 135250333057080) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026924173) (lf 89620801781790) (lf 9076843009546522525732) (lf 14026924173)) (node (lf 8781505959233624260750) (lf 116558702215196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 139654889193596) (lf 64327135043605) (lf 64327135043605)) (node (lf 16510779624) (lf 9002677715489687502856) (lf 16510779624) (lf 16510779624))) (node (node (lf 100615985504407) (lf 1135012667535679552) (lf 8781532981377116962864) (lf 100615985504407)) (node (lf 1107989974220161190) (lf 10604118046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 891797947900542990) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 9076897037348888281096) (lf 3440927) (lf 3440927))) (node (node (lf 122608365592727) (lf 8264852997332330070040) (lf 1044943972181147718) (lf 122608365592727)) (node (lf 8523358271) (lf 9371765740242601426990) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 1062939682415673380) (lf 7047258149) (lf 7047258149)) (node (lf 3391835) (lf 9002749779680795328532) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 7674728321559367811092) (lf 1597573)) (node (lf 319523) (lf 98966247473176) (lf 9076897093423981297774) (lf 319523)) (node (lf 4362543153) (lf 9298167915131978907694) (lf 4362543153) (lf 4362543153)) (node (lf 7986864231) (lf 1130531060959739942) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885787659) (lf 774708756574732316) (lf 9076545771971115532324) (lf 2885787659)) (node (lf 90673421238059478307651620) (lf 8264916049926136627228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 9371846814931498893376) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577312605488510795824) (lf 1044943975603830854) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 1144008874291871788) (lf 1044926379994841126) (lf 7748434236364146507923)) (node (lf 7717969971) (lf 9372080982320913285148) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038939215151174) (lf 1130500272620437512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9408965512754617893054) (lf 7674593206973476683784) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31337759301653) (lf 17046683683) (lf 936856480001851448) (lf 31337759301653)) (node (lf 417835) (lf 95669054717996) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 137998642118676) (lf 6510338135) (lf 6510338135)) (node (lf 3522869) (lf 1107962482066391052) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 7674584207470803320854) (lf 2483134469)) (node (lf 1026919682161262724) (lf 8265006119719660945432) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940559313576148996) (lf 8265042163909842763828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161865) (lf 138000521166896) (lf 7584161865) (lf 7584161865))) (node (node (lf 1155211) (lf 1008913529384468508) (lf 1071946878650089508) (lf 1155211)) (node (lf 8707709974640019669132) (lf 7896017197248293535772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472298791108) (lf 9371954901322555981888) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16980549845) (lf 129752774836312) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516339658901) (lf 12080930868) (lf 9002902911963730853926) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 9371729702649489375262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106505241) (lf 1130534357481406472) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326211) (lf 882780298319167496) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846089) (lf 1135030262339436640) (lf 1107999865461932088) (lf 48932092846089)) (node (lf 2056347) (lf 864785693971841068) (lf 2056347) (lf 2056347)) (node (lf 6510321753) (lf 891797948437413910) (lf 6510321753) (lf 6510321753)) (node (lf 3227973) (lf 9002749776382260445198) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 878287699444989976) (lf 8560081966206000955414) (lf 1006706695)) (node (lf 3825606695) (lf 954846691403137048) (lf 3825606695) (lf 3825606695)) (node (lf 1035945575462789314) (lf 9371954894725486215220) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16980484331) (lf 138002668585016) (lf 16980484331) (lf 16980484331))) (node (node (lf 1215988393071165446) (lf 864777994370547742) (lf 8560226089090658467876) (lf 1215988393071165446)) (node (lf 105015240155303) (lf 7896071240443822080028) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 123159530176596) (lf 5839167571) (lf 5839167571)) (node (lf 17114783959) (lf 1108016360619688046) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836387863) (lf 1144014371850010678) (lf 891809487940681776) (lf 47830836387863)) (node (lf 65424767508519) (lf 7379562407478526738462) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 1130531059214909452) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 8560181037701221892104) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663780156267462668) (lf 8264843990133075312664) (lf 8707755023276515573828) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 9298167914032467279916) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 882795697320525860) (lf 1990887) (lf 1990887)) (node (lf 3391829) (lf 9076897040647423164430) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 9076734915458884042774) (lf 11208417415)) (node (lf 1400875) (lf 7084261378811794538524) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 12214730806) (lf 48933703852101) (lf 48933703852101)) (node (lf 139654017663206) (lf 1130517868833275972) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11879424137) (lf 1144001175226703902) (lf 9076870031144286797860) (lf 11879424137)) (node (lf 62125695688749) (lf 138548935098396) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726246480931749908) (lf 1008923971792142422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089211) (lf 7305586267904576503816) (lf 2089211) (lf 2089211))) (node (node (lf 118209782161559) (lf 13423370312) (lf 8781541988576371720240) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 8265096195010743402526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 137998239465486) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 6125057699778824273932) (lf 3277089) (lf 3277089))) (node (node (lf 999903581552459918) (lf 7084324427007554584600) (lf 9076861042636729712710) (lf 999903581552459918)) (node (lf 4228243487) (lf 864786793483468846) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 1107975678689460260) (lf 7852564517) (lf 7852564517)) (node (lf 3375457) (lf 7231871355800711905300) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 792714902036152340) (lf 90117)) (node (lf 4362330137) (lf 8264916047727113371672) (lf 8707908152260916215888) (lf 4362330137)) (node (lf 12953575583) (lf 8265042160611307880494) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 91269867438118) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205143286557491204) (lf 963853888912908312) (lf 9076861016248450646038) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 8264852999531353325596) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 9298113876334496874550) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 1130531062973005892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114358739894408) (lf 810742501865848876) (lf 7674638259462424887334) (lf 114358739894408)) (node (lf 7583703085) (lf 9298113862040845713436) (lf 7583703085) (lf 7583703085)) (node (lf 134704470204565) (lf 1130480481410842632) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675216444) (lf 738665109437841416) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118208171532423) (lf 14228414548) (lf 8781587024572645507120) (lf 118208171532423)) (node (lf 35737953558553) (lf 963857189192777758) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 1130534357884059662) (lf 8389369885) (lf 8389369885)) (node (lf 3244331) (lf 7674584201973245181964) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1062930883168370708) (lf 1204363)) (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1130537658029604902) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 864780749122306076) (lf 792723700276658212) (lf 11476787339)) (node (lf 103915728511141) (lf 95667980976156) (lf 103915728511141) (lf 103915728511141)) (node (lf 936859236700815496) (lf 138551351017536) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443662515) (lf 1130534361642156102) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 864786790463569966) (lf 7305793449980110340134) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 7822194193255813709854) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 891797947497889800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072801) (lf 9002758780282980319240) (lf 2072801) (lf 2072801))) (node (node (lf 31337759301641) (lf 1008922877850550356) (lf 936857579513495608) (lf 31337759301641)) (node (lf 1548443) (lf 8264952087519248678956) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 1071941933398343700) (lf 8523603999) (lf 8523603999)) (node (lf 3391803) (lf 9076464695083194810382) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 9076536757075279380502) (lf 10000343173)) (node (lf 100617059360903) (lf 7822320290746845429784) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295801989) (lf 12080513076) (lf 14295801989) (lf 14295801989)) (node (lf 7315742763) (lf 1071953478740197424) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988677) (lf 1134992876326379548) (lf 882795692824231972) (lf 11610988677)) (node (lf 61026184060967) (lf 7084369465202851627036) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472298741900) (lf 13422690376) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 9298262528114529304756) (lf 138005084799064) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516339626117) (lf 98963563241524) (lf 1044926379995103270) (lf 99516339626117)) (node (lf 134702322573461) (lf 7896017198347805163550) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691792317210438565912) (lf 698139315498287116) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3514795) (lf 1062924286098341896) (lf 3514795) (lf 3514795))) (node (node (lf 84122707067016) (lf 1144052852273938499) (lf 135247849783352) (lf 84122707067016)) (node (lf 4362575901) (lf 8265042159511796252716) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 1130531059885998102) (lf 843877) (lf 843877)) (node (lf 3211591) (lf 792711605648752654) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 774702703288090648) (lf 82469278122006) (lf 2617368583)) (node (lf 7046750217) (lf 9371909843336049639448) (lf 7046750217) (lf 7046750217)) (node (lf 1646665) (lf 864791191529979958) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598572) (lf 138004279394360) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745222795) (lf 954849988058832926) (lf 1044925280483475492) (lf 11745222795)) (node (lf 131403384971407) (lf 109961632350236) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 138552827412566) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 5534689829625983565832) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84023517546404981246148614) (lf 13087801408) (lf 1071953475719856176) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 864777997390446622) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 738675560569667598) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 8560226073697495678984) (lf 3277077) (lf 3277077))) (node (node (lf 990895282651873420) (lf 6420178589958019465240) (lf 1071964470836396100) (lf 990895282651873420)) (node (lf 16980091053) (lf 7822230230848925761582) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 1130517866685792292) (lf 1925283) (lf 1925283)) (node (lf 3490135) (lf 738671706507608084) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3260771) (lf 891794094777892884) (lf 155659)) (node (lf 6509797401) (lf 7379481339386699038744) (lf 1062977062656868440) (lf 6509797401)) (node (lf 17114325175) (lf 11677859886) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 891803996086911014) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778629) (lf 89620399128600) (lf 7305658340891777351716) (lf 10268778629)) (node (lf 1417261) (lf 6420241642551826022428) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 1008906379606097974) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913457) (lf 1130534361507938372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114361021595784) (lf 11544059948) (lf 8781442903887011250214) (lf 114361021595784)) (node (lf 11879702701) (lf 9298122869240100470812) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 698140414741495816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9335178535360133824700) (lf 8560027915313891016712) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7895918115861830975622) (lf 15033720928) (lf 1107982273275953200) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 9298167906335885885470) (lf 3825639449) (lf 3825639449)) (node (lf 1810645) (lf 1130494775867523092) (lf 1810645) (lf 1810645)) (node (lf 3457325) (lf 7305658327697637818380) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 9076870022348193775636) (lf 7158066364012550996100)) (node (lf 6778363941) (lf 819738702581776408) (lf 6778363941) (lf 6778363941)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 882802294390292528) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888523) (lf 10469531676) (lf 9076590807967389319204) (lf 24740957888523)) (node (lf 130304007577741) (lf 9297942725255005323292) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 9298113881832055013440) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727329415221) (lf 1130531063778312272) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 83418980840616371656237060) (lf 1008901984982138926) (lf 8781532975879558823974) (lf 83418980840616371656237060)) (node (lf 64325255864371) (lf 9371720695450234617886) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 85221278679048) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139654889996480) (lf 7305703361494888349704) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 3825410069) (lf 1008923977362178134) (lf 1071965570347876408) (lf 3825410069)) (node (lf 1564827) (lf 7822239236948668891180) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 1130493676490096662) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 738668407972724750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 7674593214670058078230) (lf 11074117765)) (node (lf 1035923583015338118) (lf 116558433779736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504451858498) (lf 8265096207105371308084) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040943819) (lf 1107982275759226928) (lf 16040943819) (lf 16040943819))) (node (node (lf 1417357) (lf 774706001822973982) (lf 7674737337554715590692) (lf 1417357)) (node (lf 61026049777679) (lf 7896026204447548293148) (lf 61026049777679) (lf 61026049777679)) (node (lf 184725470322760) (lf 954873079682203720) (lf 184725470322760) (lf 184725470322760)) (node (lf 13798732086116386390070) (lf 1130533264412213352) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7822122132367603810436) (lf 864791194952532022) (lf 1107976775717814310) (lf 7822122132367603810436)) (node (lf 1098981675319574692) (lf 9371756724247253647390) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778333) (lf 792718755963994124) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 7305793433487435923464) (lf 3260681) (lf 3260681))) (node (node (lf 253979) (lf 6641530511643681980440) (lf 1108015258624950328) (lf 253979)) (node (lf 8389107765) (lf 11543642156) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 1107970730551590934) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 882783598196326414) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 819744752580083736) (lf 7305793441184017317910) (lf 9597689991)) (node (lf 3825508361) (lf 1134990677303492632) (lf 3825508361) (lf 3825508361)) (node (lf 40136939708425) (lf 7896107283534492270646) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897071) (lf 138004682096696) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 783713206178758790) (lf 1008895937332641822) (lf 1107975676206186532) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 900805694897848348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327403610181) (lf 139653010145376) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896681) (lf 666607515399782408) (lf 16577896681) (lf 16577896681))) (node (node (lf 100615582834835) (lf 1008913531800387648) (lf 7674728336952530599984) (lf 100615582834835)) (node (lf 100617327796375) (lf 116558836432926) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 1130500273023090702) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 1107960283043397640) (lf 3490077) (lf 3490077))) (node (node (lf 4228112399) (lf 86871619387416) (lf 8560226107782356140102) (lf 4228112399)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 137999715860516) (lf 7315726437) (lf 7315726437)) (node (lf 3293529) (lf 738671708655091732) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1071938082557067284) (lf 1138821)) (node (lf 1297089473536049176) (lf 9371729699350954491928) (lf 8781713156148537688168) (lf 1297089473536049176)) (node (lf 9371810785588483047582) (lf 9298113871936450363438) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449944167) (lf 91269867700262) (lf 7449944167) (lf 7449944167))) (node (node (lf 900803497552822404) (lf 1143997876692082712) (lf 8707610890496253411364) (lf 900803497552822404)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 7822320312737077985344) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722499121) (lf 108857557303323) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 1008900885470511148) (lf 891803990382542886) (lf 12013707411)) (node (lf 1466419) (lf 9371954881531346681884) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 747682759421771784) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544365527102) (lf 747672308692598792) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7896026205551422750854) (lf 917571) (lf 9076861030542101807152) (lf 7896026205551422750854)) (node (lf 516147) (lf 9372080983420424912926) (lf 516147) (lf 516147)) (node (lf 1810589) (lf 137998641856532) (lf 1810589) (lf 1810589)) (node (lf 3457327) (lf 891789696731381772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483101701) (lf 3309943) (lf 738672806019235862) (lf 2483101701)) (node (lf 810742502000967812) (lf 105563317338136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 109963242962996) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 936845489918836784) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206988891270258692) (lf 963859940924637212) (lf 90165859516452) (lf 1206988891270258692)) (node (lf 8707709976289488486564) (lf 7379508363183486566428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906513093) (lf 9371909865326282195008) (lf 15906513093) (lf 15906513093)) (node (lf 16443662549) (lf 1130538760359821392) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339626131) (lf 819754099167117364) (lf 8560181054193896308774) (lf 99516339626131)) (node (lf 64325255864341) (lf 7895990176750040891422) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603545) (lf 1062934733338279944) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260675) (lf 8781442887394336833544) (lf 3260675) (lf 3260675))) (node (node (lf 3825410057) (lf 1144031961552699459) (lf 1044949469739221048) (lf 3825410057)) (node (lf 2056371) (lf 7822284272944942678060) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 85222217941014) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 738668410120208398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 792716001547780118) (lf 13221798021)) (node (lf 3825524773) (lf 138548666662936) (lf 3825524773) (lf 3825524773)) (node (lf 12027736550504384708614) (lf 8265105214304626065460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930605) (lf 108862053597240) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11611119757) (lf 810734798842003486) (lf 9002902910864219226148) (lf 11611119757)) (node (lf 91277957943850287122169870) (lf 7379562406379015110684) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712329) (lf 9371954905720602493000) (lf 1712329) (lf 1712329)) (node (lf 17114783987) (lf 1099008061853302892) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230220957885309060) (lf 100066497790006) (lf 9076870032243798425638) (lf 7822230220957885309060)) (node (lf 1499191) (lf 819742001116659742) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 1130512367516958732) (lf 778323) (lf 778323)) (node (lf 3244301) (lf 8707745983091911983112) (lf 3244301) (lf 3244301))) (node (node (lf 1269899) (lf 85772107743256) (lf 7674737355146901635140) (lf 1269899)) (node (lf 12953559221) (lf 8265105209906579554348) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 1130500274499485732) (lf 1876163) (lf 1876163)) (node (lf 3244369) (lf 1044913185855569934) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 878307490654584856) (lf 891795195497594902) (lf 10134610055)) (node (lf 7046897713) (lf 6420178592157042720796) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745223) (lf 116560447045686) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503521126143666995246) (lf 138005219033144) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11879440521) (lf 86868935335966) (lf 9003074047650059616292) (lf 11879440521)) (node (lf 1450033) (lf 117658213859356) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 1008922872280514644) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1024123) (lf 9076464691784659927048) (lf 1024123) (lf 1024123))) (node (node (lf 118208171548823) (lf 1144019869408149568) (lf 7674737344151785357360) (lf 118208171548823)) (node (lf 1107989974220161174) (lf 138549069316126) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 1130512367651176462) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 6051171644292049518604) (lf 3473695) (lf 3473695))) (node (node (lf 855771350710796430) (lf 711652311524687896) (lf 1062958370959065158) (lf 855771350710796430)) (node (lf 4228309039) (lf 7379562416274619760686) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 1071946881670430756) (lf 7852630117) (lf 7852630117)) (node (lf 3440987) (lf 9076536755975767752724) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 9076680871163843870740) (lf 1138823)) (node (lf 352291) (lf 7896017195049270280216) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 9371954891426951331886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927751) (lf 1062940781927301158) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885804043) (lf 783715955829489692) (lf 792723698129174564) (lf 2885804043)) (node (lf 90673421238059478307651596) (lf 774704905331245084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 116561118134336) (lf 114912455598217) (lf 114912455598217)) (node (lf 13577312605488242360368) (lf 1130531063107223622) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220629) (lf 1144008871808360492) (lf 1062940778772758566) (lf 1220629)) (node (lf 12282405043) (lf 6420241643651337650206) (lf 12282405043) (lf 12282405043)) (node (lf 103366625961301253300994070) (lf 85221278416904) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089213) (lf 747672310840082440) (lf 2089213) (lf 2089213))) (node (node (lf 48929945346069) (lf 17046986878) (lf 107758045659192) (lf 48929945346069)) (node (lf 94905178124558540946620442) (lf 8264925065921484406828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 1044920335634071572) (lf 8523620447) (lf 8523620447)) (node (lf 3359031) (lf 1062926485121859596) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 738672808166719510) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 864774698855563288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 900818889037381684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040712) (lf 1044931880975925296) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95118293049483) (lf 89620667564060) (lf 1098968476816965668) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 8264952078723155656732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990906280788394124) (lf 1144019866925006912) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16980549813) (lf 138004547862616) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108525703317) (lf 12080144436) (lf 9076689888258703278118) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 7084360459103108497438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332425) (lf 1098963530357309448) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 891787497708126216) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 1144037461594194016) (lf 127550328864824) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 9298023798844391161900) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321745) (lf 1130512368188047382) (lf 6510321745) (lf 6510321745)) (node (lf 3260741) (lf 9076536752677232869390) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543577607) (lf 734173610880778264) (lf 8781442895090918227990) (lf 1543577607)) (node (lf 3288653833) (lf 9371900836136794882072) (lf 3288653833) (lf 3288653833)) (node (lf 963880284776317062) (lf 105565330604086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726061) (lf 5906038811) (lf 15906726061) (lf 15906726061))) (node (node (lf 1215997189164187654) (lf 878307491057238046) (lf 8707800041680603316260) (lf 1215997189164187654)) (node (lf 97318524477583) (lf 8265006121918684200988) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 14227996756) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 1130538762373087342) (lf 17114783927) (lf 17114783927))) (node (node (lf 47830433718279) (lf 900825483422752832) (lf 936845484885475376) (lf 47830433718279)) (node (lf 65424767508503) (lf 105563719991326) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 1062934733606715404) (lf 1810643) (lf 1810643)) (node (lf 3211535) (lf 8707754990291166740488) (lf 3211535) (lf 3211535))) (node (node (lf 103914386137229) (lf 702645112269930520) (lf 936856480538820676) (lf 103914386137229)) (node (lf 12685058221) (lf 9371954890327439704108) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 1130511269615927332) (lf 1892547) (lf 1892547)) (node (lf 3424597) (lf 6051207677487115059220) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 1062931982679998486) (lf 13355901063)) (node (lf 3154485291) (lf 7379409283991684235292) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 138550679928886) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712696983726) (lf 107758045659163) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14026907785) (lf 1144003926154002462) (lf 9076897052742051069988) (lf 14026907785)) (node (lf 4362477615) (lf 139648446742556) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400518164) (lf 9371954913417183887446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056435) (lf 7674521149379438624776) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 963880284506996808) (lf 9076689893756261417008) (lf 100615985488019)) (node (lf 35737953558581) (lf 954849989938020382) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 1044920335231418382) (lf 8389402717) (lf 8389402717)) (node (lf 3326245) (lf 6493992581253686394892) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140077751713934) (lf 7379472332187444281368) (lf 1044949469739286608) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 9371810776238875213870) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 1130538757407031332) (lf 6778560549) (lf 6778560549)) (node (lf 3408225) (lf 7305658332095684329492) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 8707655917696434176020) (lf 155653)) (node (lf 6509813785) (lf 774702706307989528) (lf 8781695128555888640080) (lf 6509813785)) (node (lf 17114341567) (lf 116559910174766) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 137999849816102) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778631) (lf 963877532842246168) (lf 6494001601647080685604) (lf 10268778631)) (node (lf 11745452171) (lf 711654510547943452) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 8265105215404137693238) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856946257) (lf 1062957274601717828) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 936845489046913160) (lf 819749701120606252) (lf 792724799788285990) (lf 936845489046913160)) (node (lf 62126769446957) (lf 9371900838335818137628) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269653364932) (lf 698136016694919176) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020088513050138345532) (lf 7305649318299359805448) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782210711) (lf 14227767363) (lf 1044931877553242160) (lf 118209782210711)) (node (lf 3825655833) (lf 9298122870339612098590) (lf 3825655833) (lf 3825655833)) (node (lf 15101305045) (lf 1107970730014720014) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 738667310608580620) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3178869) (lf 1071938082557329428) (lf 1597579)) (node (lf 1466531) (lf 7822239225953552613400) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 7379562419573154644020) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1130538757541249062) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 864776894858919964) (lf 8560081973902582349860) (lf 13624270987)) (node (lf 97318390243469) (lf 7822203199355556839452) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 139650862661696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577880275) (lf 1130537660177088582) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980732527781374738436) (lf 900815593925050414) (lf 7674728331454972461094) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 8264916051025648255006) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 1130512367248523272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072769) (lf 9076545756577952743432) (lf 2072769) (lf 2072769))) (node (node (lf 48929945346057) (lf 116555749425219) (lf 108857557303352) (lf 48929945346057)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 1130534358286712852) (lf 15101321431) (lf 15101321431)) (node (lf 3473723) (lf 6051207674188580175886) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 6494001593950499291158) (lf 11074084997)) (node (lf 127005875364007) (lf 7896107267041817853976) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 138550545711156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 1130534360165761072) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155205) (lf 1144003926019784732) (lf 8560172045895129923620) (lf 1155205)) (node (lf 61026184060943) (lf 7379517370382741323804) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 139651399532616) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 135250333057112) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 1135006073083625524) (lf 1062940778773020710) (lf 117108525670533)) (node (lf 103915996881045) (lf 8264952079822667284510) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691760790363645214744) (lf 1130484879725854732) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3547567) (lf 1071931485487300616) (lf 3547567) (lf 3547567))) (node (node (lf 10268885128) (lf 5829873772398985314328) (lf 1062977062656868408) (lf 10268885128)) (node (lf 8389140541) (lf 116559775957036) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 1062934734277804054) (lf 876645) (lf 876645)) (node (lf 3227975) (lf 1071934784022183950) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 783715955561054232) (lf 1044917583901818902) (lf 4764852231)) (node (lf 3825606693) (lf 1008889886931681304) (lf 3825606693) (lf 3825606693)) (node (lf 44535120453701) (lf 9298023804341949300790) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 129752774836280) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 963859941058854942) (lf 1062939679261392932) (lf 10671480967)) (node (lf 131403384938639) (lf 7822320292945868685340) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 139652339056726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310192311) (lf 6051198663690790535176) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84023517546408279848181766) (lf 954868679756505152) (lf 1098975073886732336) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855654) (lf 9298023791147809767454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 747682759824424974) (lf 1827019) (lf 1827019)) (node (lf 3326229) (lf 1044909887320686600) (lf 3326229) (lf 3326229))) (node (node (lf 8117414155484147122316) (lf 6641539518842936737816) (lf 9076861041537218084932) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 8264952088618760306734) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 90165859352603) (lf 1990819) (lf 1990819)) (node (lf 3178841) (lf 7231862348601457147924) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3309923) (lf 936830091722686484) (lf 286739)) (node (lf 6510092317) (lf 95667712540696) (lf 1071984262045827160) (lf 6510092317)) (node (lf 12819226783) (lf 138550143057966) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 1130512369261789222) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004101) (lf 83570400452632) (lf 7674593222366639472676) (lf 13490004101)) (node (lf 24741897609229) (lf 6715389547731715719196) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 9298167919530025418806) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856716849) (lf 1130537660042870852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 11543273516) (lf 9002803832771928522790) (lf 1204243)) (node (lf 12953460911) (lf 9371909845535072895004) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653250196) (lf 1130485978969063432) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089087) (lf 8707601867903835865096) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551489900690) (lf 15033172035) (lf 8707908134668730171440) (lf 7896026205551489900690)) (node (lf 4362543129) (lf 9371954882630858309662) (lf 4362543129) (lf 4362543129)) (node (lf 16980353237) (lf 792718756500865044) (lf 16980353237) (lf 16980353237)) (node (lf 3506477) (lf 747674509863337996) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3342709) (lf 9076897043945958047764) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 9297978751853001097240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 864790092018352180) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1130511270421233712) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997285959254020) (lf 13087506460) (lf 882795691481956388) (lf 9887652997285959254020)) (node (lf 130304812884133) (lf 9371729701549977747484) (lf 130304812884133) (lf 130304812884133)) (node (lf 1486246156182241290) (lf 9371900858127027437632) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 68727329300533) (lf 1062963871671484496) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 86321931657363) (lf 95668451278894) (lf 9002893904764476096550) (lf 86321931657363)) (node (lf 64324987412517) (lf 6715398556030482104350) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 137997836812296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 792708307113869320) (lf 3162371) (lf 3162371))) (node (node (lf 5972893717) (lf 117658683834454) (lf 1098987168514752568) (lf 5972893717)) (node (lf 2056383) (lf 8264961094718503436332) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 1130494776001740822) (lf 14967038111) (lf 14967038111)) (node (lf 3375425) (lf 7231862345302922264590) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 747680007421476886) (lf 13221601413)) (node (lf 1035927981061849222) (lf 117657945423896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027664485213765386246) (lf 954862084565925940) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943787) (lf 1130538758212337712) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 783715955963707422) (lf 891802892078989348) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 8264961085922410414108) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513271053890756680) (lf 9371900862525073948744) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13798732086116386258998) (lf 1130534363923857512) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7822230220957885309074) (lf 864791188510081078) (lf 8707908129171172032550) (lf 7822230220957885309074)) (node (lf 1098981675319574676) (lf 100066161770526) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 761939) (lf 85221546852364) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 7674728314962298044424) (lf 3326217) (lf 3326217))) (node (node (lf 1286299) (lf 6715317487938654404632) (lf 1099009158747635768) (lf 1286299)) (node (lf 4094009373) (lf 138550008840236) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 747687708499165220) (lf 1892581) (lf 1892581)) (node (lf 3244363) (lf 8560172033800502018062) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 819738699561877528) (lf 7674728322658879438870) (lf 10134560903)) (node (lf 7046897701) (lf 1143997876692451352) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852103) (lf 8265042165009354391606) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574767) (lf 134150821412920) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9597722761) (lf 1008913529518686238) (lf 8707908128071660404772) (lf 9597722761)) (node (lf 8781505959783715651726) (lf 9298059818845317169180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972254741) (lf 16912449648) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023657) (lf 7231790284410349322248) (lf 2023657) (lf 2023657))) (node (node (lf 118207768879251) (lf 105564055928896) (lf 882802289893998640) (lf 118207768879251)) (node (lf 135801968320663) (lf 117658348077086) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 85221681070094) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 9076861008551869251592) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572064459407374) (lf 7822131139562495524888) (lf 8781587036667273412678) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 8264961095818015064110) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 1044925283906158628) (lf 7852597349) (lf 7852597349)) (node (lf 3342681) (lf 8560027921910960783380) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1098959680723943444) (lf 1204357)) (node (lf 1297089473536032792) (lf 7084360455804573614104) (lf 9076861061328427384936) (lf 1297089473536032792)) (node (lf 1581121) (lf 9298122879135705120814) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 137999850078246) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 734173611149213724) (lf 8781397866791225835556) (lf 1138699)) (node (lf 59926672416781) (lf 7822194192156302082076) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 7896107289032050409536) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454063665) (lf 108862053744710) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 94568939651116) (lf 936839987327336486) (lf 14161191059)) (node (lf 3691421747) (lf 1134992876326748188) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 1130494775062216712) (lf 65426915254295) (lf 65426915254295)) (node (lf 115457101795695841518534718) (lf 7231871349203642138632) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1253401) (lf 16912769148) (lf 9003083061446384140336) (lf 1253401)) (node (lf 516139) (lf 6715398563727063498796) (lf 516139) (lf 516139)) (node (lf 16980353181) (lf 891797948303196180) (lf 16980353181) (lf 16980353181)) (node (lf 3391797) (lf 1071933684510556172) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7231862349700968775702) (lf 4630585349)) (node (lf 1026919682631049378) (lf 7822284261949826400280) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940565910847266882) (lf 7822320306140008218676) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9076870068535266164902) (lf 1130517867491098672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537246859) (lf 963877533110681628) (lf 1044925280483213348) (lf 10537246859)) (node (lf 8707655931444491223180) (lf 98966515908636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027366541) (lf 1008911877164236864) (lf 14027366541) (lf 14027366541)) (node (lf 16443662517) (lf 127553751547992) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525670547) (lf 864790095440904244) (lf 8707755006783841157158) (lf 117108525670547)) (node (lf 64324987297813) (lf 8264925058224903012382) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 1130533257969762312) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 9002803816279254106120) (lf 3285391) (lf 3285391))) (node (node (lf 5972893705) (lf 123156241973344) (lf 1071971067906097208) (lf 5972893705)) (node (lf 1400987) (lf 7896071249239915102252) (lf 1400987) (lf 1400987)) (node (lf 6510338137) (lf 137998776074262) (lf 6510338137) (lf 6510338137)) (node (lf 3178821) (lf 8560027918612425900046) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7305703369191469744150) (lf 7231862348606289805445)) (node (lf 2617548809) (lf 139648178307096) (lf 2617548809) (lf 2617548809)) (node (lf 118210990497927) (lf 1008905280094470196) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792429613) (lf 138001997414456) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171471) (lf 819744752982736926) (lf 9076689887159191650340) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 105563585773596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1843409) (lf 1135017065582559304) (lf 1843409) (lf 1843409)) (node (lf 16577880279) (lf 1108015261108060268) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 9076897053841562697766) (lf 1237015)) (node (lf 31339772796967) (lf 9297978755151535980574) (lf 31339772796967) (lf 31339772796967)) (node (lf 778267) (lf 85221547114508) (lf 778267) (lf 778267)) (node (lf 3260685) (lf 7674737322161552801800) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 7822122132363240767512) (lf 891820484265033796) (lf 1286173)) (node (lf 12953559213) (lf 9298122878036193493036) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 90170355810340) (lf 1876131) (lf 1876131)) (node (lf 3342673) (lf 1071934784022446094) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208351879) (lf 900803493190197272) (lf 8560181045397803286550) (lf 11208351879)) (node (lf 7046832137) (lf 6641539521041959993372) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964745) (lf 117659958689846) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485231) (lf 891820488761327684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026924169) (lf 1134996726899245086) (lf 9076861023945032040484) (lf 14026924169)) (node (lf 3288719405) (lf 123155772080156) (lf 3288719405) (lf 3288719405)) (node (lf 102762089264516544363790356) (lf 9298167936022699835476) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1040507) (lf 6493929528659879837704) (lf 1040507) (lf 1040507))) (node (node (lf 100615582834823) (lf 1144019866924638272) (lf 891809489148756016) (lf 100615582834823)) (node (lf 1107986125593821334) (lf 139648580960286) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956932425629850) (lf 1130517865209397262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 666609714423037964) (lf 3490079) (lf 3490079))) (node (node (lf 999886538786652302) (lf 9297870665461944008728) (lf 1071965570348023878) (lf 999886538786652302)) (node (lf 4228309023) (lf 105564793733166) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 1098968479434702884) (lf 7315693637) (lf 7315693637)) (node (lf 3490139) (lf 6494001592850987663380) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 7674737328758622568468) (lf 1204359)) (node (lf 417827) (lf 8264952076524132401176) (lf 417827) (lf 417827)) (node (lf 12953575601) (lf 7084369478396991160372) (lf 12953575601) (lf 12953575601)) (node (lf 7986798663) (lf 1130533259983028262) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033287691) (lf 878297595318222876) (lf 7231916400593078714404) (lf 5033287691)) (node (lf 97318390292645) (lf 9297933718055750565916) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 117660629778496) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577312604388730732592) (lf 1062958374113345606) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 29139004497941) (lf 810743601377476654) (lf 1071947978161717286) (lf 29139004497941)) (node (lf 12148170899) (lf 6715389548831227346974) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 137997836550152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089185) (lf 8560036922513145774088) (lf 2089185) (lf 2089185))) (node (node (lf 1677910025) (lf 17046683715) (lf 1044942872669356088) (lf 1677910025)) (node (lf 1564861) (lf 7084360466799689891884) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1130531059751780372) (lf 6510338079) (lf 6510338079)) (node (lf 3424567) (lf 9076861010750892507148) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 8560027923010472411158) (lf 4630683653)) (node (lf 1368103) (lf 9298023787849274884120) (lf 1368103) (lf 1368103)) (node (lf 14295834821) (lf 9371846808334429126708) (lf 14295834821) (lf 14295834821)) (node (lf 15638257865) (lf 1130531061630828592) (lf 15638257865) (lf 15638257865))) (node (node (lf 10537246859) (lf 85769423708188) (lf 1107975676205924388) (lf 10537246859)) (node (lf 1433647) (lf 810733702350274588) (lf 1433647) (lf 1433647)) (node (lf 1062963874826322060) (lf 9372081002112122585152) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16443547861) (lf 130849266401307) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516071190661) (lf 963869282075697204) (lf 936839987864404006) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 7379508364282998194206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332377) (lf 1130537656016338952) (lf 53332287332377) (lf 53332287332377)) (node (lf 3416479) (lf 936823494652919816) (lf 3416479) (lf 3416479))) (node (node (lf 84122707067016) (lf 138549404860528) (lf 129749620555832) (lf 84122707067016)) (node (lf 1548349) (lf 9371810775139363586092) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 1130517865746268182) (lf 6510288977) (lf 6510288977)) (node (lf 3293509) (lf 747675607227482126) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 711652308504789016) (lf 9076590800270807924758) (lf 2617319431)) (node (lf 7046832167) (lf 8265105198911463276568) (lf 7046832167) (lf 7046832167)) (node (lf 1035937878814244998) (lf 7822284278442500816950) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484325) (lf 10402594872) (lf 16980484325) (lf 16980484325))) (node (node (lf 1215997190170861574) (lf 10940039198) (lf 8781587017975575740452) (lf 1215997190170861574)) (node (lf 131403519221927) (lf 864776897878818844) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309199059) (lf 139652204838996) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 6124949611188743929864) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447000599) (lf 900827140743299136) (lf 96762929283120) (lf 47832447000599)) (node (lf 30239992635415) (lf 7822284265248361283614) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810635) (lf 1107970729880502284) (lf 1810635) (lf 1810635)) (node (lf 3244303) (lf 8781541966586139164680) (lf 3244303) (lf 3244303))) (node (node (lf 846763051944411276) (lf 9297861658262689251352) (lf 8560226106682844512324) (lf 846763051944411276)) (node (lf 12685058205) (lf 1135001672419770412) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 891802896575283236) (lf 1892515) (lf 1892515)) (node (lf 3359063) (lf 675621311724306452) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 954852741401444376) (lf 1071939182068957206) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 86871887822876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 139650191573046) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407344877742) (lf 107762542116932) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14027202701) (lf 1144001175226966046) (lf 792724797640802342) (lf 14027202701)) (node (lf 7583703087) (lf 7896161312436369653788) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319301) (lf 1144037459111051360) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056427) (lf 675614716802023432) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 1008916278633300040) (lf 936845485422542896) (lf 118208171532435)) (node (lf 3825655861) (lf 9298113863140357341214) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 1130531059349127182) (lf 6510321693) (lf 6510321693)) (node (lf 3260711) (lf 738667308461096972) (lf 3260711) (lf 3260711))) (node (node (lf 2080612377) (lf 94568200896536) (lf 1062963868517204048) (lf 2080612377)) (node (lf 8523341855) (lf 109962840309806) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 792724804284579878) (lf 15906709733) (lf 15906709733)) (node (lf 3440993) (lf 747678907909849108) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155655) (lf 3195235) (lf 8781442893991406600212) (lf 155655)) (node (lf 6510092319) (lf 9371720692151699734552) (lf 8781713142954398154832) (lf 6510092319)) (node (lf 12819292335) (lf 117659421818926) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 882796796832153638) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004103) (lf 1008895936929988632) (lf 747687701855387684) (lf 13490004103)) (node (lf 15772016811) (lf 9297870667660967264284) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 963870383332311094) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856946225) (lf 1130533261996294212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114361021612172) (lf 864785697394393132) (lf 8560081975002093977638) (lf 114361021612172)) (node (lf 7583834161) (lf 8265105201110486532124) (lf 7583834161) (lf 7583834161)) (node (lf 990909030104334484) (lf 698139315229851656) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549869) (lf 7674584199774221926408) (lf 16980549869) (lf 16980549869))) (node (node (lf 118209782145159) (lf 14362632278) (lf 1062946276331159600) (lf 118209782145159)) (node (lf 4362543157) (lf 9371909846634584522782) (lf 4362543157) (lf 4362543157)) (node (lf 1843421) (lf 1130538755930636302) (lf 1843421) (lf 1843421)) (node (lf 3391789) (lf 8560027917512914272268) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3195253) (lf 9003074038853966594068) (lf 1335443)) (node (lf 1351717) (lf 7896026202248525037592) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 96767425577008) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 878307490923020316) (lf 8707655926492527198244) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 8264925057125391384604) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 7896161332227578953792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224480056519836713138) (lf 1107994370387132486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371656237074) (lf 900815587818102830) (lf 882796792335859750) (lf 83418980840616371656237074)) (node (lf 31339638579237) (lf 774706004842872862) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951382) (lf 1130517864806744072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980385985) (lf 792708304966385672) (lf 16980385985) (lf 16980385985))) (node (node (lf 48932092846103) (lf 1135023662652096579) (lf 1044943972181000248) (lf 48932092846103)) (node (lf 1564851) (lf 7084369473998944649260) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 1130537656821645332) (lf 17114603743) (lf 17114603743)) (node (lf 3506491) (lf 6125057700878335901710) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 747680005273993238) (lf 13221568645)) (node (lf 819750800901554310) (lf 8265042148516679974936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 139650057355316) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1098975076504469552) (lf 15906726091) (lf 15906726091))) (node (node (lf 11611119757) (lf 1144000075715338268) (lf 9002893903664964468772) (lf 11611119757)) (node (lf 25841409253391) (lf 100066027552796) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 7896161336625625464904) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826975031351) (lf 138005219033176) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136348821) (lf 1144013272338382900) (lf 1071947978161979430) (lf 117110136348821)) (node (lf 134702322458773) (lf 810734801861902366) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210438467608) (lf 738675560435449868) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178761) (lf 1098953083654176776) (lf 3178761) (lf 3178761))) (node (node (lf 10268868744) (lf 6346382606463792283672) (lf 1071984262045827128) (lf 10268868744)) (node (lf 4094074925) (lf 117659287601196) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 1130533258909286422) (lf 942181) (lf 942181)) (node (lf 3260743) (lf 1098956382189060110) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764917767) (lf 810737553325326360) (lf 1071939182068695062) (lf 4764917767)) (node (lf 3288637449) (lf 9298167903037351002136) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964805) (lf 9371810780636921724982) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574827) (lf 138004547862584) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11745222791) (lf 963857187447791646) (lf 1071946878650351652) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 7896107269240841109532) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 15033303136) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 6124985639985762959368) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84023517546408279781031942) (lf 963875879145463872) (lf 1107982273275691056) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855638) (lf 109961766567966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 1130494775464869902) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 1062924286098604040) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 7084261376612771282968) (lf 9003083072441500418116) (lf 1302559)) (node (lf 9298023808193998979228) (lf 7084369475098456277038) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8929278100447367282850) (lf 90170356072484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211609) (lf 7305649324896429572116) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 81369766494228) (lf 77978150488493595035746308)) (node (lf 6510092313) (lf 8264925054926368129048) (lf 1108015258624950360) (lf 6510092313)) (node (lf 17114325167) (lf 139649654702126) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 936839992360697894) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370117) (lf 1134996726496591896) (lf 747687704002871332) (lf 110511187370117)) (node (lf 59926403964941) (lf 7084324429206577840156) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 9371954895824997842998) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722695761) (lf 1130538759554515012) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 13087637548) (lf 9076590809066900946982) (lf 1543675923)) (node (lf 12953460909) (lf 1008892085954936860) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 738675560167014408) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 9076536749378697986056) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7896026202252887867526) (lf 15033983072) (lf 8781695110963702595632) (lf 7896026202252887867526)) (node (lf 11511056563710617616408) (lf 1134993975838375966) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14832803997) (lf 1130500273425743892) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 9076545758776975998988) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3252619) (lf 6125057705276382412822) (lf 872488965)) (node (lf 99517413499013) (lf 9371765728147973521432) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 9298023803242437673012) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 891809493645049904) (lf 16577781959) (lf 16577781959))) (node (node (lf 1206980094170578948) (lf 954852741669879836) (lf 891802890870915108) (lf 1206980094170578948)) (node (lf 130303739076749) (lf 6715425576528734748700) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 8265105220901695832128) (lf 1925323) (lf 1925323)) (node (lf 68727329169461) (lf 1130534362313244752) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190675) (lf 1135002774548742190) (lf 7674737338654227218470) (lf 99516071190675)) (node (lf 31339638464533) (lf 95668115193886) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 1044920334828765192) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 8560081958509419560968) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 117660831318102) (lf 1107994367903711288) (lf 48929945329673)) (node (lf 1466539) (lf 7379562415175108132908) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 792718756635082774) (lf 17114587295) (lf 17114587295)) (node (lf 3408193) (lf 7305649321597894688782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 8781397859094644441110) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 123155503644696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 9298113875234985246772) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224444023324234301610) (lf 107762541953080) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246853) (lf 783713201077731358) (lf 8560181053094384680996) (lf 10537246853)) (node (lf 91277957943850287122169894) (lf 9297978754052024352796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271053890756680) (lf 1008916275210747976) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13798700558169410289718) (lf 1130537662458789992) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230218758660702340) (lf 954863182198366262) (lf 9076861025044543668262) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 7822239229252087496734) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007709) (lf 882790748511567884) (lf 1007709) (lf 1007709)) (node (lf 3178765) (lf 882780299661443080) (lf 3178765) (lf 3178765))) (node (node (lf 1302683) (lf 7084252369413516525592) (lf 1108016358136594488) (lf 1302683)) (node (lf 8389107757) (lf 139649520484396) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 1130494776941264932) (lf 1925349) (lf 1925349)) (node (lf 3293515) (lf 891790797451083790) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 864780748853870616) (lf 8560172038198548529174) (lf 11208302727)) (node (lf 7046733833) (lf 9372080980121890029592) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874311) (lf 900819988549009462) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324271) (lf 138005084799032) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879440525) (lf 86868935073822) (lf 8781695104366632828964) (lf 11879440525)) (node (lf 8781505959783715618958) (lf 9371846795140289593372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327403610133) (lf 17046683760) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007273) (lf 666607517547266056) (lf 2007273) (lf 2007273))) (node (node (lf 87421443301511) (lf 1135012670153392192) (lf 8560172052492199690288) (lf 87421443301511)) (node (lf 855784546461073558) (lf 123155906297886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 882790748645785614) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 9003083039456151584776) (lf 3408159) (lf 3408159))) (node (node (lf 105014031999119) (lf 7895918115857467949080) (lf 9076734941847163109446) (lf 105014031999119)) (node (lf 4362592287) (lf 819750797209681966) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 1130531060825522212) (lf 7047258181) (lf 7047258181)) (node (lf 3359067) (lf 8707601874500905631764) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1107966880112902164) (lf 1335429)) (node (lf 303139) (lf 7379508360984463310872) (lf 9076870070726705397868) (lf 303139)) (node (lf 4362592313) (lf 1008901981559586862) (lf 4362592313) (lf 4362592313)) (node (lf 7047274535) (lf 1044926383417786406) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 878288799225069596) (lf 9002758795676143108132) (lf 1006739467)) (node (lf 59926403915789) (lf 7895981168451274506268) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577312605488510992432) (lf 138001997561926) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 91265371144230) (lf 12013723795)) (node (lf 3691405331) (lf 1144000075715706908) (lf 3691405331) (lf 3691405331)) (node (lf 65426780905495) (lf 792718755695558664) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718399) (lf 7305658325498614562824) (lf 17114718399) (lf 17114718399))) (node (node (lf 1677910037) (lf 16912449603) (lf 891820483057057848) (lf 1677910037)) (node (lf 516123) (lf 7379481350381815316524) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 1098955282677432332) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 7305649325995941199894) (lf 1409392645)) (node (lf 1026915284114751620) (lf 7896071238244798824472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953868501719538221060) (lf 7896107282434980642868) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 96767425839152) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 1008895937198424092) (lf 1062939679261130788) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 7822230220953321111580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906414733) (lf 9298167925027583557696) (lf 15906414733) (lf 15906414733)) (node (lf 16980549861) (lf 138004279394392) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657349) (lf 864790088998453300) (lf 8781541983078813581350) (lf 86321931657349)) (node (lf 93089501971846011145191444) (lf 9297942726354516951070) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348761) (lf 1071941932593037320) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 9076590792574226530312) (lf 3318163) (lf 3318163))) (node (node (lf 5973155865) (lf 123158389456992) (lf 1098992666072973368) (lf 5973155865)) (node (lf 2056363) (lf 8265006130714777223212) (lf 2056363) (lf 2056363)) (node (lf 6510338129) (lf 1130511268676403222) (lf 6510338129) (lf 6510338129)) (node (lf 3195205) (lf 8781388847497343172622) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 734172511369134104) (lf 792716003695263766) (lf 1105927)) (node (lf 7046750245) (lf 8265096191712208519192) (lf 7046750245) (lf 7046750245)) (node (lf 127008023044231) (lf 9298167918430513791028) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429734148749317144620) (lf 114359611818040) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961448981879698046982) (lf 864780749256523806) (lf 936838888352776228) (lf 9961448981879698046982)) (node (lf 97318524510375) (lf 7822284264148849655836) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206729) (lf 9372081006510169096264) (lf 15101206729) (lf 15101206729)) (node (lf 16577880247) (lf 1130538762238869612) (lf 16577880247) (lf 16577880247))) (node (node (lf 30238650343447) (lf 1135007169977540662) (lf 882802288551723056) (lf 30238650343447)) (node (lf 31339772698647) (lf 9371765731446508404766) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608356753915930) (lf 1044920335097200652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326221) (lf 891787498916200456) (lf 3326221) (lf 3326221))) (node (node (lf 1946329101) (lf 7895909108658213191704) (lf 8560181070686570725444) (lf 1946329101)) (node (lf 12953559197) (lf 1008900882047959084) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 137999715598372) (lf 1925351) (lf 1925351)) (node (lf 3375445) (lf 9076861011850404134926) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 936831191771381782) (lf 13355835527)) (node (lf 7046897673) (lf 6715326497336932417564) (lf 7046897673) (lf 7046897673)) (node (lf 57729259986953) (lf 123157516910646) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452463) (lf 1130512371275055172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202703) (lf 1134993975838007326) (lf 9003083054849314373668) (lf 14027202703)) (node (lf 35737416622125) (lf 10469900316) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632852) (lf 9371954912317672259668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072827) (lf 675614714654539784) (lf 2072827) (lf 2072827))) (node (node (lf 118207768879239) (lf 13423108168) (lf 8560181059691454447664) (lf 118207768879239)) (node (lf 1107989974220062870) (lf 7896161313535881281566) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 85221681332238) (lf 1810525) (lf 1810525)) (node (lf 3244321) (lf 6051207673089068548108) (lf 3244321) (lf 3244321))) (node (node (lf 999903581552459926) (lf 9371657641756916432920) (lf 8781695123058330501190) (lf 999903581552459926)) (node (lf 8523341879) (lf 8265006131814288850990) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 1130537657895387172) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 747678905762365460) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 936830092259754004) (lf 1335431)) (node (lf 1351843) (lf 7084369463003828371480) (lf 1351843) (lf 1351843)) (node (lf 12953559217) (lf 100067638165556) (lf 12953559217) (lf 12953559217)) (node (lf 7986798631) (lf 1071947981182058534) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 810737553593761820) (lf 7305703376888051138596) (lf 9597722763)) (node (lf 130304007577771) (lf 9371720694350722990108) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 123158187999296) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986913395) (lf 1130533262130511942) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 819750800632234030) (lf 1098969576328593446) (lf 46731190542357)) (node (lf 16308936883) (lf 7084324430306089467934) (lf 16308936883) (lf 16308936883)) (node (lf 122609976533143) (lf 882790748243132424) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089153) (lf 8707610875103090622472) (lf 2089153) (lf 2089153))) (node (node (lf 3825410071) (lf 963886874261880899) (lf 1098986069003108408) (lf 3825410071)) (node (lf 1548467) (lf 7379508371979579588652) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 1062934734143586324) (lf 8523604055) (lf 8523604055)) (node (lf 3277113) (lf 9076897039547911536652) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 8781388851895389683734) (lf 4630814725)) (node (lf 3691372583) (lf 9371810764144247308312) (lf 3691372583) (lf 3691372583)) (node (lf 13490495621) (lf 117659824472116) (lf 13490495621) (lf 13490495621)) (node (lf 128108541542600) (lf 1062946279485440048) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11610988683) (lf 107212853608476) (lf 7305793448880598712356) (lf 11610988683)) (node (lf 26941189349415) (lf 9297969746852769595420) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472298791052) (lf 117661166649416) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16443547829) (lf 130852286480472) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108257235077) (lf 1008905283517022260) (lf 8560226090190170095654) (lf 117108257235077)) (node (lf 93091568025198314593222676) (lf 98966650126366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287234073) (lf 1107970729612066824) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 74772696727560) (lf 3449251) (lf 3449251))) (node (node (lf 84122707067016) (lf 139648916504688) (lf 130849266401336) (lf 84122707067016)) (node (lf 4362575925) (lf 109962706092076) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 85222218203158) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342661) (lf 747675609374965774) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 878288798956634136) (lf 891795194289520662) (lf 4764803079)) (node (lf 3825524745) (lf 963853890657894424) (lf 3825524745) (lf 3825524745)) (node (lf 8486466154191170060422) (lf 7896071254737473241142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676909) (lf 16845045816) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961448981879698046982) (lf 10603749406) (lf 9002947946860493013028) (lf 9961448981879698046982)) (node (lf 131404458762415) (lf 9298023790048298139676) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 123159664394326) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 9076428662987640897544) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447049751) (lf 12886237248) (lf 1044931877552980016) (lf 47832447049751)) (node (lf 65424633258023) (lf 7896071241543333707806) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056413) (lf 698139315632504846) (lf 2056413) (lf 2056413)) (node (lf 3260687) (lf 9076689871766028861448) (lf 3260687) (lf 3260687))) (node (node (lf 990878240020267148) (lf 9371648634557661675544) (lf 1044942872669519940) (lf 990878240020267148)) (node (lf 16980091061) (lf 7379508373079091216430) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 1130512369127571492) (lf 1990891) (lf 1990891)) (node (lf 3408215) (lf 6125057704176870785044) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7305658333200028598407) (lf 954846689523949592) (lf 1107967979624792086) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 7822131141761518780444) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 8265096208204882935862) (lf 57730333745221) (lf 57730333745221)) (node (lf 139654017663150) (lf 138001863344196) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14027202697) (lf 783720904101576748) (lf 7231916401692590342182) (lf 14027202697)) (node (lf 62126769446959) (lf 8265096193911231774748) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 9372081019704308629600) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 6125057697579801018376) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 1008916280780783688) (lf 8560226095687728234544) (lf 118209782145171)) (node (lf 31339772813337) (lf 9371900839435329765406) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369941) (lf 1062934733740933134) (lf 8389369941) (lf 8389369941)) (node (lf 3309863) (lf 7231862344203410636812) (lf 3309863) (lf 3309863))) (node (node (lf 4362330141) (lf 7822194189957278826520) (lf 1071971067906162768) (lf 4362330141)) (node (lf 12953575607) (lf 7822320302841473335342) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 792724802137096230) (lf 16443580645) (lf 16443580645)) (node (lf 3490145) (lf 9002758786880050085908) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p31584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5843e2800b105e1d7406b4445885611129a7c1b721ad4d3616592db2697036c98487c4a693163c0ef53478b9e19f29a2c56b0aca148a9a1c42107420b9a9a0c25f21191e663e487990d9d195e3208656a67f0b6c953533d8bb61774015477f8efe1f2299dc61b25b54ce60bc81c48da7191433c86d30bcd4cde02f9324889f113c86c5333891e18fa997c1a50c3a4cba403c50f08c11ef641c88070b951e663fb8832889f113c99947378e6e1ef2227c44f21ae42c43138221049609c40dc90a105b63ec402c93370f32430299bc03501061d2441c87b72596437e37790dea66b1b8423046d18da2020a227d0cb089e18a4999d08d2663097c858444fa1ae42c402f842504be09c40dc908d214208841259323057a0b6c86e8fb10c36113c3e087c5106e20bc3a3875d0106000c06d532f80be109428984510f821f1c41b881b0e8e1d9c041800502c54cb6322867ca5a70d4c12646d1a5a61eda0edc1db02a11b3636885c90d994cae01a92caa65307a47d8532784420932992c4250c3a1444228532385ba4a9a990d0a105ba092a98fc411263b16bc0fb531ba4da1f0a3bfc7f70efd4c662b284b8a62f4b0440752cb884617dc275843a8a5710b424892ca8a5314a42b1852aa62b01440de531380fa4a1a988c4db0a4d4c3e276843a8d0310ac3404161884a11440b093070f8d4c362898a44a61701b404943778c5e01c422f437586ea0e9c1bb5309905e1d7222cc42d08b14c1e40d876686a301dc22e434f86a20e7c1a753058b0a4c0e2d285c0a4d701f4935530182e616b429352ff8276163c2844ba5832230bc1e78b9c83230f141df83c1174906360c8801d03194bf610f804b04654bee0888148a5f316142e052f7804602f491a482390861e2e411878aa5eb1ba486f423b8c1e08ea127c409081a093a979c40706dd4bc6088818aa5df17342e7867aa45b0b4c37a922ca5d706dc0d6900c8f0f4bac3c352ed8c0e494a0a7c111029d46068c091830d0645fa964c39b259220ea975c83f10991ece42a87a987361ecc3d4436786ce4ba6427879d906a1e720f1c1cd03c51c5e38b84010cf54b9e2d485c0a5cb1f0c413c839104d4b8e111828100554b862008420a5bf007c2f352dd8c424b6e212844e85bf0b7c38b867aa5b3109403484509053206c41452d786360eea96ac2210c5a179a969c8390e914b4696087d09b4f39bc1978da6a59f13cc966c8410fb720d43ed52258de64892965c04708891a962f386fb0d4a15d2964c84b0f414b1e1f6841aa58b0f143804439884610e2961c42508954b0641b87c0a57f15842b984baa57b2b4c53d820313a11c0637987009fbb06a40ce81b31fb94aee37983cb0e011a8637d86a0a573108c2f7847b08711a863508574a56f04440a5522f881248ba95ac58b087a12ea0fbc1cf03ed16362bc853b0b7d054e37b858d0d721c2a0a6c14d002a054a959c00b000a02ba958c07b25614a5e91087f880130c2492740018012000494b52b1885a14843178460a55f103c38c52ad8c0618fa955c22104954aa616d8501844218cc12544fd89fa14042ba52a7844218a412552a58d821bc2951c31b06e11fa6028814e8e6b1cd43f485448e331be438c479f90361e7a950c221048d4a7e215821f00a600aa415c4db0ae91e66247929a800f001c00087988ec320e43b04819906e206239bc737105536066c18d810ae91e6609487990a894a76249929b8c4e4a4a3bdc4ed14851cee39d877a8ecb1cec3b2529983a6029a16bc2d905ae0eea94bc54524c210ea94ac81b0fd1116e216845aa52710b422e5287885a4a1a948c3a105d94a3e2c1857d17b14a360118188a517191433c52898df2093c31686310e314a1e319845ca50b18c412652838442093a940c1110311134626885c0a4ff0f840f0527d828a04d4015527b826204fc01541e18b1e078293cc58b0a0d49de2168460a4eb10b43198460a4d307349345273844218cc12752718b0e134425d526f8f721d4e4178752a4cf0734933476390361d8a40bc82f102d497e2c384ba8f33497c3b047458e8a1e62936c8390f6d49ae319824c8fbb212c3ee47e3907e1e1a3f0c8010fc51cfe39f87e0a4b3073492c52698b26499e1eb81e2a4cb0f5492452638a8a49863db925f90721f9a92ec59301a549662ca9258a4b71edc41c8810a4b30f940f152578452429292ac73d24a71914331469990421a62424c797106a210241ec27f05d1207e2ec85df0cf11cf62e685cf0cf11a7641e86530e7a207c34e48219092212c40e47418e82208291fc3cd247d4946910883aa49f0f54210524d819e078a925c223044a0eea924c27f056d491e37b83e30cc21c2a919c6f324651da641f8768a48b48e420d4795907e1e52921c4d90a394906329829aa47f160c3298704a47b0c6c91dc27f07b60eea91cd2230f5d48de1ee8139243548d60f181df07ba053a919c5830e0548c60a081c6a45f073c0b881f68d03182c222467f8cfe175c340480590aa106c3d8c7450f611cbe39788050b9548b6389922b90a21e4e41187928f1f212c3c75229822200aa0fcc1cf03f1489e26d8508a44b1a64382881f244720fc41e476d90961db23bac8010ee948864258848a43f0e7c1b8521d87a610823b5c84910961eb2069c1cd01a60f840f147438e861daa0f0c1cd0276078290dc1cd03c1) (ReplayFast.packedGroup 6 0x9220eec1cd03b9077e0e681de83cb07340f24239843e08e211ac21f046908de10f82368c9f1bf4327445f885a117a191c2250645139621884e48467087c11941f5839e07d20fdc1cf03f507ce0e781f28e171bdc385480787a248ca3dbc0792509148631785208eff01d499f470980fa49ca28fc591248d092e03280691f4d06661d783a906e1043e01585db0495029e05390cb021e01947d88f07033242c4139877e849b05a401540a7849a029a06fc7590f69029e0538f0701be01b4943937288c3075c4e842d78d721caa053cf0726e2423431987b701be01b421680430442044401590b12562118428f8f83037637840cc8de304e6201c935824b214243741b58185050a4abc07c830d05ae029c2ae85c10e1228ec532820713e51c260cc868321b61c243954f8383323c1c15d9334900f088478380df00da066413993208f6f3c1c86b9371211a18cc0cc84912182118c21680df00da3fa4276930f0f6e20e43f388068f030384015477f81e6428206fd03901be019c8658f0726e601847d88633269e0aee037822105b6092a06fcf0726e601bc08780df0c661dfa15ac2b507420aea3b3c49125251d6e341863a82cb155c1cd87810fe9037e0cc90b125a63c1c08780710c664a4c3ad934f0442043c3198f0700e2092c16d8fb105b20af4935835321ae40e485881a7085a023c7c190e106e61454190802b012a07a40b2876710361d7c06f4f838442043c3198f0700e24ca4935475b9e0e043c038875b2182011c24880928eb74d3c110810f0c663c1c038824b05b63ec416c82bd24d6435c81c90b1034e378407c830d03e63e0c0f480970076035c4f3875b070e20e44f287b706364b2c97a8372a69f0664858933584e64282994c42d2669201e4038544a61f00f4987523d80e248d6315929296d3101c91e47a7808e024a3c0c8010f4d043e087824da69e42c20b0c7ab0f01043e0cc90b125a642c4087936d2141043e783806f044206648658615084a435c239810f02c206ec81c851308a21f1c40d876716d218c4126824b06a60b6c994816496d33c1c86b8199219611cc0878161037640e42898615084a11443e3881b0ece42c4870835b16d205920b0d37102c24232123c1e9012e03620b0cf0700de08840cc90cb21ae11cc0878615084a42c491a90390a2611443e3881b0ece4db485080f31f6205840f482bd02ca0d4c1235235a1623c1c0378043033218dc6f0811126da4284049928509421bc407c8503256e164c91a475d8f8a20bc3ae80d8a6eb16ac9575373a11a4dc60cc82612161043e865819921ae42c408792d384c24232087c199216211cc7f48615084a3c1c110806f26e2438431893732072144c22887c710361d9c969810ea6e73fa4858937121c23c1c0379284a6e3066423993250f8620e43a88f0726da428407c80f31f063ec401b936f83ae025c057536d84e606629b5c06f01254a16110836d2509093e110824f03e53c1e0cc8f0704ee42c29b4c2bd01b54bde2c992f68f831f0441b874701051f6641f87d8a61f108c2f7930ea1b3109486c536780fa49d29b2c1150ae94cc62898cbe8877108c21d50d98a2611420b1c0a10ae9043e087819b02c51dfe23192928a4310b403d852108bd11762c5850888a7189c216845c8333114c86c86270332118c216877f08bb01c422e477f8efe4cc4846477fa1b2114c313842d0332118c03e845c88a7432c212819908c6436485890d708ea119c78390c10c024d940798fb100ca18fc30886290c46189484690dd21c20864165851106b209043bf8452a6cb436485890a126ce18a49b253678332435c23390c121b2118c9b1536584b242329b1c6010c7d4d862fb84f10d614d7e0f3818aa6bb02bc165874f26b7036c3acc8370eb125ee01180ea8f43212c3d0839a833306644bd807d211a01c4998d3311e0d4d660d08160a1bf27a486f8a0a92f743644bd8198a6af06bc2778544a6834d2c99d50df881a07ca4bdd0cb084a015c858897b00da01bc0359039211a3ec41ab862121ae069c28984510f8e206c3b381e902c925ee8588f07268242c403c90392196435c783897b21bd4cbe34f8798889b1094226530d8bbe19f24bdc35b265d112e21181b10895113e211844a8333113c78390d9033220ce2168627092e11723f5c22124d5171e37083748a1b06ec0494199889e3c1c0cc90d88a17142c2ad850c889713b401e85450fce1fac41c87f70f6e20cc21d85c70d9d066686581992162435c225908d12f6437e37690e092f71884034851106b225ec992444ba1ae10941108629049a0d4c1b690e10c3a1444225897b8f921fdc41986cf0d3e437a0ccd0b12196109481c806721ae069c2898199211a18841ab930c833325ec86590390332435c28990b1034e18f46f08221049a092c9a8840714be4d5c850933f1f6207cc0f489eea6af10641818a37001228029aac3d5056125ee0488199a07242c44bd819503323fa4021809292f740e4865897b211a42c41ab862100ce109486b8513261b11443e3881b0ece059412c90a116d303cc994497ba072432c1108629049a25ec86b9351261925ee3148221049a432c9a8903921ae144c4bd8629044209341258407011607045b480e30056044c9a9c6ed06e52da681c8de11f6207cc0f48b68a6a31b84294416180ca109428981e908a2)) (q (ReplayFast.packedGroup 6 0x35c7b98fad1f4a3ecc1bb8faf00ce144c9c78fb5014e13fc9c4538f8076185495c931b08a120de283856b0975035e06b923f014e0b6427f883f106e433481d8cbf0a2e4d2637690ea906f029c16c84ff014e16f466084cf8b0e12ec109c5650b81037e037908c81af4e0c05382d909fe065441f934900c2035c99880de81af018485f90cf1f024e1401d92b9012e07a43da87b90eb21d4c3bb87d301ae02c410984cf057a0a2c20a8311106d4e06289851521a94d267bb903b207a40d42de8fe980764ae426482478fa61ee206fd0c321c63e14123803b01be4ae227fcfe900e2202c9a490c308f6438a16cc83f05b213fc0538fb327023ed49c4cfb3107e3e9491f93311f5d4e067d2819506ee3ebc03385130c2a11443e3929512ef16f42a343779f4a01c41bb880d1f763e9c1b0851506ea31aa16cc4ff05b218040538047088a162c215883f038204c44bb8085020e00ac9c084b119824a649c483a903e62d9a9c6c1e916cd3f6e7ed8f76a5bb4b74859538b9eee144c7c2538783fe3242969c5a903e941067c081d71fcd3f6e0eb8fda848f3e14123903a85b3029c9c184ff008e20fc0e08503270e01bc083908d05b22d9c9b992d300ca18540f492db208240fc96085ed0d12203c31d538983d216f481d5387907e4e0c27f9387197e212c289903d206609848175387a19e42bc130908aa70b16f4866484b909642ca281c5030d014e0e038845aa6f73ebc2368fb2a47f01c440544ff810a13fc08345b18b5e07ea27fc04726f6202c30084450b1610ac41f80a7247e04c427f93810b6207cc0fa83a90aca4a6401585dd0c7d4e062e085650c7e12fc39185dd0bae198c015829f25314dfe857846d216516c631f85dd0056074c2589299076e0a14140857506221c7c2d8537da07611b481b537b814e4dec038881aa6f7029c22d881a85b307cc16c840925414de62589298a6ef37746ef8574a6e707a481e537183d240ba9b6c1e920654d3e1ab835920854a169368436a4e710e42e1c5c325b520fe9a7806d107e00540c7818b08124a140218041014e07e42d49272a50b01b4942880b107e011c7f480a6a6c7422c8578259213d4a169a7806d107e00540c7818b0812029c0238041250a010c52081f90ab216a40ef8cc104162b8a97ad2f5215d4d76867908b04ba427a9a7c08b107d4a16036845b250a433c23d90bea693121423c90c4907f01b4053883f08b64d2485990af08da32fc28886ed21794d26036845b107e029c40d90b31f5642d4857933f8b7a019430a933ba5b64cde3e287d309914c8696884cca61f3ecc2428fb4a1df1a5434690eea50b11bc23290c4a4d7101c1b8483f80da029c22d8093037649ac41f930f26421ca494253358c4618fc38e873ca50b32fc648928508321edc858909ea64333042de90a308320964648908f0c524aac993840102e210845b383d704022b8a987ccbf21421edc97a90b104e6438c28890f0a16342c485152f5a13e09cc86752dda1c64abe13990a2907f01b422d8093037649ac05380f9107e49cc3778729069e32441c38c32a50b4a14648483f88b6029c41f87b7211a49cc8608cbf25a62b8c9578feb03ae3e12957c51121e24abc87c52d3a19e4344957c689198549ce66085bd1fd63e140eb927315c520fe053883f250a4a263948c90a50b0e1c1c08c3318d20d3c18d86e906920e741b8483f907e49ce0ef81dd0ab20e741eb81f9198232441038b66a4d7029c40d8fe9247e4904926c62926c54906920846d248f428c12c908ea483427c12c908aa47f206c7f4860101f21ffc87092338c5218fa870d23321163ebc7f38f8121a2018c8705233849611b47d9908f1fd63e1487390e1812e075c01b935ca1bb02d401550db909a488c3fa50d782224bc40c78409219716a40fc50c18b12077a40dc81b219a11bc87150b18a2242aa850d0a1214a096484850a184c209cc842508d85ba40e631692aa9fd33fa4866846521853fa623c846d217d20fe41f884ba11e0984871483f8b7a206c574883904c23fb40eb8f8690733f7c0eb8f78906f427c34a90ce906b0d4c0c6400f8ec6003a418ca3913e207fc4ec482f93b6083451d481b890a11b4867480d8c66117a405c62708bd093e0e7824e901308849444801879e49023ffc6230c7d1fde2c9924c845b085c11641d98392076221ac423086910de211843683db072c0f6424184320902228c42508a11c3e37a870e8e2b1bd438a47118dea1c423fac6f3247d1c0e37987028e0b1bcc38247138dea1c4a3f9c47f261d1e9640087a48f5720043ff47398f561ce23abc7ab0ead1d363d5874c8f071fdc3c147c98fee1f223cbc8350f2d1e8e41f87a28e6720fc39947cd90961f323cdc84b0f351fc640d88308ef3206c3bc44ad905e12b213ec82f04f91f4e41787d28eef20bc3bb475190721d42396c8370e59172e40685ca8fdf202c2e547cf9012172a2abc7f30aad1f363f785568f4b1fd42ab47a38fe2155a256c7cd09591e0e3e784ac87371e941cd47338f460e6a13ec78304f9003e399800e8e631cc4007472d8e5a003a39cc739001d177e2ef86629f6307349a44f8380ca4cea783c58925cd0dde21683769bc711d499b4351885a0d4211dc21f0475378603492dc8013100400449d18c524ab208cc1d102311a9e37d86a68513088c14442498442) (ReplayFast.packedGroup 6 0x364037937f1f0e20d4867849d21c220e40db90ae9f0f0364037908d014e3dcc8688689215e06dc5284247848e4ae27c0d25b0c753dce06c883580de49d23a7d275213d03663a78fa701b23ea412c8faa8e9f1d3c053937f01b2035c41a90851ee6424484786ed210e42640db851114993dce03284630c2a1a5496d87c50fa613342de908e906b029c06c874f26fe035c2318f7300ca18846f087c526121f2c0b082c1106a09649b680dc9eff16f42664f7d83d240fa7bcc1e920693dce7f690a29097188c9964835906a037241cc0a7270a1d4c85f90cd014e4e147f384ed149e292c2c292f90ac6141a3a7c0d701b21d3c24b9362906b079c41a8240903707a406e474f81b23f6a39cc25d21c5091e12384ca8e5b433424890c28497144c0d08a4c81b3035c3a7849701b23e9c7d7824b0c42035c24b8faf1f66118c053872d1f4a144c3dc935d08a11cb605380d71f6616f424e8fad092e3ebc231872d01f23dcc01d92dd00da358c39c84e709da3e8402190d70222052c443888925ee00aa39cc54924c210da396c19503763e8401e84ed0a921f9c3f2926d25824b2c9928fb90dd63eea06cc0d70e9e125c06c908b00ca029c84784630e5a40bc289844d26ba1ee2396c0d701b21d3c847849d2112029c2de809108c601b407c8f79012e00ec7be88390ead170e01e84ed0a921f9c3f2926d2582170c21d40d98e9e036439644c989da10da06cc0d708c6029c6f087c7252a1f143e993090f861d443e5806304321ce440d80f91f0a025c01d80af01b20804264481b814e035c2318fec8f7316f40d085468ea7435c5274739884a127423190c30b7a1d4c04380f91efe025c06c81e703d240d4978818b1fca043439c4753832a15242a385130a2240d486481bb1fca13bc37590c68e5b018c10c80d70e9e127424b8463014e433485f808d0122021c07c93851f02025c01d881b1efa40dc0d0872d10963e1a396c03b08461ed43dc87bb0e5a1d4c94a8549021a4acc27381d502953e1e857903721aa0dd486f4f7da5e204440c7840903f215642b284ba90974b2c37590d290373e0401d8fe7208213b4057926f086d1d3e425874f1efa3e9c7d7881b04963e1a9aed2950f8d3e1e05380d708c63e1a99fd325266f14449c952dd836e3eaa7bec0d70e9e118c0538f7d21224cfc8454f879f0e4b6a39cc0370e714386053903703d24382920c3a103c53df63a780d708c6029c7be90cf1fdb37847c3c7c50fa616f42644f7d8e9e029c06b84630b7a098485787d5a66e37823a7c0d708c6029c248874f2122423c07c85bd21123fa47bc474f81ae12440388463014e1d3c7da8fad0c2e17bc07c8f73257249b4408863b0d124d7c7db4757899202bc3ab87d48e9f018c10c80d7092201c423180a710964df49bf8f7d216a03e47c3874f207a069c1ab92dd24811d3e01d809708464dc49ae84e709da1d3c7f680af0086075495b53718846025c9ae93709efb098407c85bd1ef94dfe04880d69efb3fa47be537da18a098485653718f6a10da9afc62b24ed4d763ac872d01b204349af50df834e0d6c28a8a269eef1ed49608de0907f104427fc5af03f10b662c384b882cf059c7f581b71fc5059e0d581ad2165035e0b380d709fe20fc86f416782ce01bc27f80d7107e024c0238041008620347bb82d8a57300ec95c4167907e059c27f80d721bf3ddc7d2416781ae20fc27f81671eee4e522f4c5f70875059e27f80d7107e059c7bb902e82cf20fc06b84ff02ce48fc86f806501f237843e187c524da4c242f48f77948232fc0ae815918d24e3c5b345e99eee025c06d82cb207e1ffc2f48601206a4c1e01d8438a1bf40dc6ee908b03d24dfc86f416782ce3e9c7da82611f55059e41f84ff2706059c9c880d726ba29040f481a1211e01846f087c52612037416090a2a1bf27a486f81f3047e1024510416781ae03e49c184ff107e4df4030938d02ce42449b88f790c2a025c1bb4167907e035c27f938326fa03e49c68a4100c237843e287c726124c1c9cb80d901ba002c04b823f2716059a9cbc4ff02b232fa9c6ca4126ff0684866537d81f24e0c27f883f206e40bc7bb80651bc2025c3e2930925ba0362987d0a30a2a42aa96ed37326da09849b8524193d64e3c511481b8c2e188486744ff81ae029c27f881b261d13fe27f804726d5438686693850342293c96989ea9037029c27f883f01ae4e0c9bf9241014e4dfc9be81e9033e011c40d8601088a162c07c87ff0126438400e850313d607cc1d3839d03c60d2c0a45289866630ca939c1f308121034950524787ae486a850c40303e5035e9c180d71f5e20fc7d28fb30a26428465f40d7a5ba428406b883f01f2491c939938d014e40ec81990310b7a10649448cc0a48f035c41f90a1270603e49cb924721654e5e9b19331272b40cc817825920614b769c190a101ae20fc07c939525ea4cc496e5395a06640f41399030a7271f1c94a8546a72340bc81e825d20614e3e20481f2a6f70c7408c50a1814e428427f530fa6f601c4405930ea713301c0af8be8a143035c2158041014e4e0c850881b26fe18042228131010a03e405c9241044200aa939c06f0c52093a850c83f03813f6e85090b5210e097484d43778eba4b6a16ccf77206e40d47ed809700760194057874f0ea64b043dc927281af0b6441f80a709fe))) (q (q (ReplayFast.packedGroup 6 0x1dfc9538fd7057a016404b881b01064d6c3a3481b80c23db48e581b9241d02c690b80611eda206c7ce80b11bd21d3e3a790f50c06483c23180611eda11d48fc87c18c4e18fa3a7c0611eda118c1378255242a453c3a791f900fa4a6a3a7c0611eda11d490740b180c23db40588759242a20cc0308f6d1dae3b543e090831bca01e43a747c180c23db40d191ca8eb301844bb8f6c816301847b6802f0f8247e441c8fd700b2020c3a487470ea21d640588de9a42a25de13b91ca816301847b6809700b202c487a8255229e01f49b492a6816301847b6802f0c0608dc14580b0907301847b68977242a20e48c9877f1bcb453c5b4c25f239525de03b80611eda098c13a914f2552464a3e0c0610f823db241cc0611eda3b5c76a825b04ce453c87a80750e9d20d601788188f83186c02f802f0f824b6a40cc0591031206e0308f6d103620ce87a826b2395206e8e580611eda09c413b9193242a0a943c048198f823e0a405c7db0aad1f5630682388fa70c6c20383728ebf156429347538b9a4a4a030c06123261d7c3a947d187b649223e2c0cb09791de60b681188ebf3b5476b875f21ea1ee48a780610ef2464a3dcc04500de1d3a3c0c603046d1d4e3a992148ef309648e547778ac617023afc0610ebe464a3b0c4ed08751d7e13291ca8ebb494438947578a2611b4228475384e6472a3a7c6290c061cd699392ab04722da411b44c38c1e08e21bbc3d5084208561d482b6815b1ecc387406181fe4824907806108c602b48a7848508f2485492691e4842318a424f863e81b7183c11b406180c203e47ce406181fe482403085bd241d0186030902903ae03cc7eb9209006e025c3ab40ad80c240a40798fd7241e03fc07c92091f3a06b40eb85bd015a420c06d81e90eaa1de410840ad81e63f5c1bb80ff241203e47ce920f00c240a40d681d70b7a00dc05691f900da130c06d8755252a472c1308547242a143c40540db80c240a407c8f9d006e03cc9b78fd6815b025c0318de10f861f143a893090eee02b406d821505160af420a83108e5b0a9411b46738336171606b85130b871cd43e345bb808a08ca1bbc37708c6483c242846d242a114c8fc4061a41e03cc7eb804300c2420c0dd85bb23f2019403680ff01f248247ce85bd08da025c2e1914f01be485c7c187c526121f4c06d84cd057a1a2495392148b8711b43ea45bb80da03fc07c92091f3a16f404984c3a412118c248849723ca3fa490a406180c20dde07f920880c30ddc90a80f31fae07a407c8f9d012e01848fc844d80e220ca030c06108da144c3ae844c86ef03cc7eb81e900c2121407c8f9d012e130c8fc861506ed130e0aa80f300e2130c8a780df24e6485c3448b708b6f1eec3b181d7025513a609c84cb87ba13262c9921a898709848e544bd897a1574261444f807a1322194c2e50c5a4a0a143c1110f024bc2127c2e52071092e204837281af019c86c400380063dcc7d7937f01ae3e941258fb281b31a7c96586cf0fe21eea06bd37f00063dcc7d780d901ae029c7d987b71f76187403784630b7a14441278fb50c5212749938fad1f560d4c0db8a5d089e435c7d0424f8f6e3eec28885bd0c3a093c06f8fa904e63eaa127cfb70d124c8496141eb8a2640ca0f3c0651f060b149a541678d2a1a248544125850e179a06ec5c50995026e408863a801707a428b8b6c8007059c39680a701ae118c127800300ca1bb4875861d2675000e06c806f049e18a499383532556101c15e816701ae127486190b31bd637a46f38de50e5a019405384630b6e16ec2e190a3083202443a982e10ce61f0c3e287c70ec24c243cf874f01ba036c81d81e7040a07ac10080030016027404d836b25e20e3c1dd8feb077a049419484e902c91d4e85180a721ce0bb434683a108423282339c06525b618749a445c380de18a495582bd00ca0bcc2e18f830f8a4c2406d809701f23e12127c16721c6059c39680d9049e035a2e1d0a3211a439a127c065014e118c30a92db0f8a1f4c03790b3255e423487386890995059e06c806f01ae1cb422380a7049e10cc250862925560af423185bd0ce61bb40b385c3208519ce289875f0e9d170e032861d267e4d640db903282cf01940b390bd036e170c7f981bb0ea5059e0328511267e06540b390d719bd093e06b80d90e5a029c339806500de118c2de824f0c52127495590ad057a06dc99f90c90f6e3de481a80dd0a261d7e3af92950f71093e05385bd00ca42d40db87d1267e43c43db903d26e6093c2898b6c8fa3184431892db266e43c2339c72d014e111c06c80d708c618dc25080470856019430a92db0f8a1f4c33986951efd19ce30a806525b61f143e986730d123dfa339c06525b61f1c94a87c5261201bc110867325560af406e80db03ce025404b802b0fa23df4846935920611f460378673264e1edc0b592f102ce1f4485889768fa301bc84680f91f1119ce3168631217243e40db85bd0a22151a2e2c6130fa21f4c40c88130ce6171431d472d81ae206c41a872d04e642ca40dcf73215e4dfc06c806f10363dcc8678629036e20e481b824f03d227bc37693809073206c06b8f73036e4dfc06c90cf00de127441c481b8e5a18dc7b982f325e91d3e030881a8e5b035c3a7872d106b433424b90e28e5b18dc06b874f0e5a10cc7b984a08e9f0364037874f01ae) (ReplayFast.packedGroup 6 0x192c2ba538f8b1e029404f8575074a078a9c6c17d030600aa9c5c59b0dea07242be87a2a70f10ac21784b8a70b10242d6818503ed4e062cc859b19654dfe25584a30c4e49da9bec40902e207ca9b9c5ad02e607d29b8c5ad02e607da9b7c409030207ca424c85b040e221a19ecb67067a080c4248a4093d31bcc4f4535b85f219b48c8433d867a3242424c33d16ce4d6c42443e58b2a0f92424c84919214db609c834e9093081c660429b87820bdc14d433f90920cfa990c59526410bbe35484f685d70bbc1d482eaa6d304ec7d852bd87ba4af29adc33d16ce4e1c9ad429b84f60a6a9b1c1d90152040a9adcc6d15c527a64f4870499a71b9466953598276141a636c58909aa17042b28c6ca6971ec41c3841a98db16240648c6d21814d264f490f4a67705dc0e24c6d826e04ec63653378b1248da999c84f0e214c8609c83e4a61b032492c43e587ca486a575c0c903bd0cf65b3833d0e522baa667c40105d12bae91f8ccf04022baa984c63104914bd603a92a0a5e709ec96ec23f059d485690a8840a4af19b46684cd382f20dca668c3fd0b461c4a5e1c30324ad0cf65b3833d0e522f0c6688ae304023302668c3d724ea2ff25e1d23f0e3e1c946698bc305f233441e783cd15d94af609c81dca567182411b4cd18cda0fe49598ae919a24abe2c192aea56719b41fc92b297872f0c1008a9099a72bbc1008cd2a5670804576857b255f194c9268704a45310049144b6984f62da2954d2e90e2949fe1eb927588020c3421052738f421e1414c526f80f24a82931c6090469496e11f82cca49b09ec41d88430f1e1e2c3a082cf0532095c34b523f819249a2914c30d2439485e13d82f9053548563ed84f6a41f090c97952098116042a8fcc3f10e2147961c392c6a1eb0f2c3578702867b0cf45b3495d8fc2147219ec33d12ba32427dbc3e1018e077409681371f6e1574042802b25c61c9c0799298818713542c385c0816f030c05b50d9870e0c1c20d4cc98cda1c4a05bc0b7005531c618d834c92ff159425f495d83fe257419e90f512fd31b625f8c398976291e303844493d31e94422495d867a27a461d895c92fb4914381495d87c2081c1f781ff12ba436452381e324b2077493f857719a2046c09c8137025a332461c86af070e0f1438188470f6221043cb897d06760cfc20d8315044e0bcc6368c7105f6300a8e5c31523271abc19d514f883648e438250f598762b8a86fd2e90e2143260a0850886770f2c19d87028ee31e743b84cd78c5a092261dc3e1187533362d385c0992f137c08c4c7184fe101c15880b7005630f612180e705cd30ee2c48fb692ff4324569820715d125764ae820712fd0cf61ea830f067a10142104727818e077487a82b6867b30ec64b833d0e52334a19ec72719ae0c3c1ea82010af62bbc0f080c7199a077408d8139187a0f2c357870310821e5c21083a907fe0ac46388227062a0cf266ad0e105611c9e3938cd3040243c45774c3b8e5230ec187800919aa300c100925d1541335639285a307fa19b4389884d10a2488c3c990df19a943d6158813721c3182411c50df84020f5421083ff24ba438457680cb0af60ddc3288705072208fc17e82ce99ab334492e80cb15d20ddc1e88583199719443824c6f89b6149261dcc970e520f5487a8cd5199e0c3c100842115d60ea41ff81e1018e0adc1588c6f199607743288227023604e461d831507961abc86f92baa1eb333c1008aeb21e3031c92c50e198da080456250df90821e5c19e4365847e0d9286cc0c715d1435e10984bea1ab05041a646998cda1a6264bc9e914812d6642287ab0b7d27a60ca8203040a27a43948cc093d327a45ac8589192d1a6634c8712a1a30ffc2104b5996b23edc4f44b5987aa0f844f4d2bd16b208240ff89e896b328c40fe8b58a19716a491750c9840207fc64b50c790460a621cdc315047e0e6c858c793059d40f637a86c7062a40f2814c40d20510cee424833aa10702a40ec5043a4a2201a820c147243513ce3ed84f2a07f2dc40fe8af6a07b1ecc38a503b88020bb281cc589248d40de3638710a06b158c2825033862a1e82817c12303b140a607490ca9fdb49443884fe981d20bb27ebc73d0ffd3eee31482489f73011404947e18fc2214a7dbc0c703c53ed602782329f5f0ff40f6871102aa1b141b94fad8c0608d27d5c2350466173400892aa9f4f01ec22d4fa583764bc27d0c1b109da00f4931843a9f3b180c7c4c045046d3e1e24b923e9eff01cc914432980ea0ca24bdc07312f6064a7b6c5ad03ed17a603b923489e313c42f4424f80ea093a0edc04903b6054492590dc96d31e843c2829a8163176498640618162453c0308b691ed93df602582369ef3183411a4f738c024cca41cc60f107102c68e580611eda02c413891929daf16b40fc4de9802208e2351c6a30645076e02481da868f013c3068347047137963ef851892ef0ffc90e428985120eea326c64d051102c605882dd0c5a4d1c05882dd0c5a4aac008824900c23db40588ed71daa472c13590f5046e08e4151829d06360eec205867e9073014c2224833a4b610e2281c0510a05206e03d929a8c9f12bc327475986360dca3a7c62706a102c60308f6d01621d6490a874f10363e740258832903701847b6881b232609c48e5481b8eb24854016801100c23db46f280611eda)) (q (ReplayFast.packedGroup 6 0x14026abc2711c0524961c789251a0a01d468993ad1a2d35562fe87fe801f003c094492581aa040245fc64507560ec42fe92d50dae0dca1c7c90b124a12cc1c7489d917e2274234847f1d2922fe73a8e8108e639f244ecd651d311d1e2e985d500550e3e6ae8747117e0e3c6ab8045113a35743a38d55071e073c046833c9aab3554134847f1bcd377628989a09aaf22743a381d303a200ac216892509a609cc0e7833d1ca611a4727489d871e355c6a8889c9aaf35743a388bf843e08849cc489d9aba355c492838f0e8e242c07a8ddd273a0ed40e881cd0756074c30480450472392c01588bf05fa0c1c44e88a705ce25dc993539d9bda09947304ddd83a2074c0eb8d9b008600ac2168e9900863a046ee84d3012537760e78091067a35962338eb49abb24941c7874712160ed41d185fd093e18fc2eb86230c52392c02280f50562359433183b507560ba45cc830306021c945fc48e1839a073c45688e103fe258a492c38f124a08846ae4d559d0209a46ec4d4982f21b841b94925a73e0ed46aa874712160eac17389251aca212c9cc49258e8e35241d583b505ce24941d18d5505620e3c9ce85dd11fe0a446ee8767257d4e761c78d5da57e35460e881d30856011c0154d499aaa35243a349259aaa1d1c6a483b5273e15cc6ae83a31aaa0ac46a8838f0e8e158425d83ab076a0b9c9d181d103a6011c725802b0bc6249433e8d64924b4e7449253a383a2074c23293a3008e392c01585e30cfa359449453a39bb235bc703829105822e629cfcd550e8e4e64485838f0bfa4ed495f849d0c7d35266a482511a8d35762b98561085612ea6aac1d303a24a7c95f4d519c1e1d1c12c8e56921f0114487485f84e239a23cfd3a31ba90e3e085885f071e1e7a6a7c2711ca5350e6a78d511aaa35746a1805f246713b42e1438f871e242c26985fd076a0eac9cf923305d14ee65db8a8f04022c7a9cac26704e23752723c3a307623eb4487804f06990e3e4858645071e391c2fe86630c461c6c33c4e4790be1e7e3a389af1a5d0e3e42f8747071e1e7c4d7c2711cc11e7e311890b07460ed4158860927290e3e3a3885f121619141d183b50562182472381d303a24a7c10f85610ade347c6978623253a34ac1c7802b0bce013c1178d070a0e13b43cf93ad1a251e7e6958d23039a15a42b79327049e1b5c6828d3f0a46019428885c31892047457e438fa53a348c311860900324eb468993270472093c1928d0500ca1bb468d83531a56348c0e8856907560ec42b781cf1a7e148c1b98511264a062c4d787c7032a0c1c3cf838ea75b096468d4e4783a6074494f8463246a391c3ff8d2e9c8f118c723846b0ffe3a62723c4630ffe3a02719c48b090639f20f3c09703cd38ae1348d0e9b1b014497d485f90be1d1a458c05f08a1217e13a885e90e707440e6804f0295217e1398d1a90b3191496a47478e8e38ec713885904ee345a42cc7471c76389c42c821f10bd21663a38e3b1c6e352c4398e2707460eac210885890e71d1c71d8e37121638cc9d84859836e07440e988b110b200ac022885f84da374242cc1cd039e216442f81ff10e522c60e881cd0ac215bc0e9808f005610ac2e98e2b04da374411c8e471b1a141c0eb84ed1161391e2168e2f085638ac2b481bb068e05046d793931c8e144c27589a0a67b374412b8dfc9c6711fc2428e2b096638ca6b4c22f05611d1e2b981d10ac2074c6b4933d005610ac25d8d4b03a607446b4933d0056392c48585fd0c7e10b4717849f1a2e017c2158e2b1c6e119c01d8746a72f23ac0ff8968a67b08846fe821f1ba2094c7134e4b83a2074c99e4d699216352c9cb8e2b275a345c71b84811ad24ee23a3c747036a020a3a3c4810e921d1c93692c12656378c72386eb1c9535a62fe8d69272b134c31f4d69876a0eac31186290c4e390c6fe82e91c5e01749ca8d69012e0b2c9a053b9a72e4afa9dbc5fd0c7d4ed61da83ab03a6073c311862905d203aa9d6d397121638dc71580431b1a15842b784ed0a0e4afc2fe85690ade127c31f86270c4a38bc725852308ce14446635397921610fc0238d17096638dc71984872761242e4859397275a38ac0238d1700a637441358e26a76709a476453b1839e0cf29d7c2711cc94eb62b98561086613029d5c2711a994e9e35a834ca72f15842b9890b272e099c13884c100a637529cbc90b272e4e9c21993a52753099468d53a78ae6158426053a5a74a014c0238d0ea74b347c0228dd8a74706e46f3539fa72a04029cbc5610ae6242c02384c09c3f387c9cb8d5a9c3f0a4414a8df09acb359416282c11c3d35962b985690ac215bc6b282c31b014e560e981cf01d5242e1d183b5056e15cc0e8856103a6242c71f8d4b272a374414b939f09814e8612a8d16a72b0e8c1da82b7121f07440e9890e92174e541d183b5056e07440e9890b05260a546a3890f846e087c2e9802a92170e8c1da82b703a2074c485890f00554e7e215890b00554e769cc849d27374e6c12882671a254e6e6e6825b1a1d4e669cc826904ba37329cccded04a2385a9cac3a3076a0adc0e881d31ab64e54015821f1be20a44485539587460ed415b93991c364e541288df0a73315cc0e8856103a60884015842b09814e5e1498d46a72b174c11b45c38a22170c9925393886210b429253918c0e1814282464b8dfa) (q (ReplayFast.packedGroup 6 0x1d1c22785b710e623822dbcd1b112e34ba227c747044e182428082a7009e012c0168053046a0c9445380f7089e4e9468d8d071a0234bc69581b10fe613b42db444f921e01644b58eb51cc23a046cd84810372020c3a687bf089d25ae02c8e3304ee36447278e5d035e1b443f948a7914e4d3408148a7914e34bc68982611a35243e6bd82771ad923b64768d0f1a26094c68d48b98e6e4d82453c8a7117123b6476826b04be3732476ce0304aa3752470ce6104de3752439c27710e522e673082631c05229e13b825f1c2d225e13682771a1d21ce697826b1bd91d1e0e78873067a1d1c424822100de3544943889c909318a49db4747839e21cc19e88490e8e242c6bf8d9f0f82225c7058e1308da119c70784b31c0d225e2b48747121621246bf8d9f10e61f040e7833d05e615cc2b0856f04a64ddc6e2846d08ce029c2598dd890e721243a3890b10e635fc6cf849f093a15cc2b080f9097521ce3a3806f08c6229c2b4856101fe21ca424c747039e225c110806f1aa2212445c833d11c203fc25048e1885a02349de48b99cc201bc1108d511c9e11fc72e48a780de0e8c93a808d1c964aaa424c06f074615a42b085fd0c524a9c31f8463093e395c2e08e5d0b7a263c93a8848912f225c6b6806b1ab5225e3a3890b1afe3984453806d01aa380c2b983b50756158407f80f9112e0bc473482cb1252354425d48a78e8e242c6bf8e611b6607a444b80d51c060ed41d581cf05e239a41658b2e912f03e407f85fd0ffe127495f47478e8e02141d583a308424eb2157c609055e08da3a3c3ab074610842b48561071e01043a3809308c603ec439c5c1039a212445388968e8f0e3c02087471c96243c0e881d3117200ac11088db10e522e61d583a308422382453c8a703fe081c45c48a7914e08044b548db812218fa44bc1cd039e236c44b820d11d9371671b890b1bcd367e6f682531c2d35fe6bf826d04c237326bfcdd504ae380a6adc0ed01e60e3a699c2cb16374e24597490f855e243a485c0450a011f062fe87c08e8f07440e9874690e74e6499e8e3a8ec314245234501854e4aca03fcd5b1d5a01fc2808df10ec234cc24f8ec904d203fc71f4761a75e140658d8e8500fe118c6ad8ead0ec20044016804b008a013c4858d331b3e21cc74e84931d723b240d787f30f7e1d3413180831c36016428082db1afd21ce75c8761008a34cc02f804f1b3e00b403f8463035e020c3b0807f008a111c58d84a71d0a013c6cf84ed1a6606bc02f802d08c61d2493684f11b8a3b4a3b0c873068e01fc23187611d92356c7568eb909263a7424f8d3300be21cc6cf81af16363a142768dc58dd6170c03048738ec23b2430183a307624a7c03f8d5b1d5a3ae42498e9d093e34cc2318b1b1d0a3b4c99587b52582378c76a87bb252a13ac2b785610a0a21cc732819504be151470d851325251d8610f8b1b1d0a01fc6ad8ead03a215a42b0856f03a6387c69984951d723a7494e8ed30a0a13ac3b08873011206ec0158dc5272637723b0cd5b1d5a01fc70f8d331d724a7458d8e85092a3a7430a85ef043e118c0e883a30762074c6cf803d0ec21ed496080d71b8a01b401585d3253f0d3411c529d80fe356c7568e1f1a66125474e8eb916363a142f784631cca0d1c6cf8fa104c214442898e1b1daa4a4e3db8dc49c3f18dc70f8e9d085a4ef49cf4e1f9636020431b807f088e129a58dcd5b1d5a01fc24d8d3309323b2413b8e6480ff4a4c9d8807f1afe01dc035929e80ff4ec4949807f1b8a01b403d929e80ff03549d98e1b253a3a1494980111ab63ab41da83a30756073c03f8d3301f603fc71f82e7056e0b0406d81e91c3e2c6a03fd3b302aa4a4c06a808100fe4a74742939f1ee7189c7b953b3a7624a4c03e806f253f3a7494f8d32a53b073c19e929d1a66120475c529da52601c474e84671d714a4e94e890b25263b246ad8ead039e03fc699833d09163ae294ed2931d92356c75681cf01f634cc19e8483096a3a12949cd5b1d5a4a4c699929d1d3a073c19e929f88ea3ae2949c0fb01fe242a6add3bb1ab64ed407c93b5278a4a7c6f881cf1c7e4a4c19e849d27654a4e9df93c52776356c02693b5092201c494953bd83a2074c110807d00554ed6699929f275f37c41358e64a53f13142b981d10ac2074c9de93bb1ab6012c9e2860f253e37149e1872d1c7d4a7e9da929f275e386c9dd8d5b02aa4f1c6bf807f01f24f0471f53c7a776356c9e380ef1c7d4f1e0358d33275e096c70d53c5898a15cc2b084b8a7874ebc70d806d04b634ca9e0c3b507560354160807f05ce021c5fe53b580e234cc9d78e1b2776356c26293c1054a096c71f529fa76a4a7c03893bf9d3a11b475c529fa776356c025821f03a2074c94f802b085a3a142328e9ca75f4eec6ad84c5277e01bc69993c1054a4ebc71f53c1809615cc2b080db09714efe0e981d10ae613142b093bda53e12e29a6c2db26994ed69da8d32a77713142b98561015212fa9dac4871d714a4e7259292a75b07340e793a315aa29f410189d2a7474e8c5ad81fd14654e8e10481ff13d54e7e70d82631d914e7600880eaa69b074c0e7807501d53a662c183d10e0939f646e895f040e262a424c1d103a6073c19e808d012221240154d65812e186c032934c909307340e788a9109221bc0fe88d6909308244244d5d80fa) (ReplayFast.packedGroup 6 0x1a9e18f86a6917322e42784d4d86960d344dbc04f046d26d64da89b70bcd352e36c93749a8f0c740154d0b8b1610f468585049a8704cc0154125a49604941dd4d3f87de0fac5a8404b80961e025f6c3ed17d934ee03a932697db0fac5f64d37863e0eea697c80f25823e0a695c023031d348e03792a09a3f10f425c48298b5e104438c47ef8d6220a43f74d1b8afe194c38241e5828e079268bc6770bcd23862c788e08c9f0a0c3274d1388120eea687c40d05e11cb6025872c924b0f744924d0b8ad612e2122c5e70dae09141b846d78dae1b7c2f3424b8636092a683c3dd243534163878fb68eb7122c3ad40578902015a680c1cd271d334e00992f699930fec664485f8b32217a369c6130da530fe2058cd28eaf136c9ac406780ce1d5a13ec21b04f912b621384ac8f07109c3c148bf8b4622fa453c3f7114d28962bf90f4935f120499544f1807a13c24b5c06d1f4924962c79040901b491495d47f7839a1fda351c3d703c10d0e1a186a281b7014c06d407d80fa203211dc0530475243e201937091c3486c0f1809f24f922fe1fe8710914f167c81b48978d821422387c0c725791556064936886bf1b6c1b94097a4421c4c387855506be1e82007c097006e003a42fc52f248520d62ac856310331b0486447bf82e210241b7479f83f20cf23bdc59303c516c620885b08d47044c351475b8bde3e0499546d38bd61d6a229c49d08a5186601f85fb087516de03681110376063a2b7c62b0cf1140633386c8889f16cc39543b180e603aa1c7c2c518150d4e01092de8337083410389c480ff08044e74057835e1dea019c07f0066015c0cd80570e8e249468b8d2f055e38aa0cdc19b04ee09d4713419b935e38ea02bc5fd0336087c157838f00420ec431286d303360abc3a3892500ae217c72140578e8e066c1578925071e0d4c03e8501089e015a280cd4f1c5d113e23189d080af186c3a3819b055e2494280802f071e015c96d87cb0e9a113c0414501a756352a227c19b055e0e3c3a3892506a601d403e844f114e09c40d18dae87630ec4227c74703360abc1c7807302010ec61d8819b055e1d1c492862906a50ec62fe819b055e0e3c008823900421d1c492821f076a0eac1d8856f06e60d4c03a824905da19142f386b50d4d0d4e1a98d571bf90d4e12d825f1c4d0abe02582ae83371d1c0cd8d171a1e1d1c9d4419b83364e546e8419b84d6099c71340fda73637f49d08dd0806701fc227803301fa1d1c47640fd8066140402787bf0bfa0a9c11a80fd0bae1aec33140fd8a02187c02593b709a64afa019c19b0ae61584424803306a616dc07e842d091e124c9de8e6904d637cc02584ba8b6f0d4c019819b0dd6225c28082a70022391a07ec03306a6066c07e889686a718a484682dd004201e445f824881fb2124231934d0ae615a42b0856f0a02013c30f80112646360475f8ea11db2368c7448e6900b206e4919403386a618a44248463269a066c0e8856907560ec42b781cf00661404153804f0096187c008802d264e4afc72384930dd6148c1b9818b032a350c07e8d6d1b0a35dc6b88d6f1abe1864288844a81fb016441a80831d2a365473a874909da4a12019c62910924d340cd80330f6e03f403e93290fd503f623187470ae615a42b0856f01fa229c1358d630f3e2382019c66506a62124231934d03361d1c2b98569075615842b787190066379c6b18df900b216dc29180fd26ee351c288809719c2339433693408b6f37e430c8de708c618a4216807d091e49dc9de8dd90a1e00b406c86ef1be900ce1a986291092118c0cd826b006616dc03e848f24ee143c7388e5d1c9e186406c86ef1cd916de0cd826b1092118c9a6874703a215a42b781cf0a4603f42db8079031635b47298d4d032a20d22dbc747109203f40cd826b08c64d3445340fd81fa12dc25143539092118c314934d03360d4c3f593270492004403c82dd0a0216dc44b86ed1d8a37e46c28dcb1d4e0694019881891c34ddc41a8d46914f36cc6b68e531cba35340d28834912f37cc1358e688b6f15a41a9862904920b7499380110a022124231819b0e8e0eac36287190c520d4c993807900ae00443f585b70d8e225c6d4826b1b65225e2b4856f0a4a07441d181cd07620d6c7298e5d034a170c3778a4d09ce0d2c0a881c28b6f15a42b78525112e16dc74a851519c9225e2b4856f0a4a36fc6dc851119c916de28b8ce48337066c314884908c61d1c9a68d2b0ad215bc2db8d0b00f21edc99193271a7e34dc1a98619112e143c291842d091e4ef468f802d01b21bbc69d48979a0a18a493b8d230a224c8c69b86191a46019499287c70fe21b3c377869f1a7516de3a38d1b033618a469583a30ad20ec42b781550b6e0d4c1be835b0fd64c9c69f8d230a4a004437585130a020d2c61f45b782aa066c3a38d2b0ad215bc2db87eb1a4614942898c748b6f05541d583b126a5066e3a38d2b075615841d8856f1a2616dc68588971a0e066c68d88ed06de070c12983570a02187c9d2850709da289244bc747112d16de3a385b7112f23b4439c04f0a0116de3a385b711da187e02985008b6f1d1c6838d2b1a3e16dc3df88ed0a0200443758d1b1a2607441d583b1039e0dc469f819306b2187c287844a8f7f1d1c1d183b111da0d341538fac8b6f1d1c695846308ce1f04691444f80fe))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc86f8368a7af4f5c51a8537194d4f5e29e852f146d3d0683191c306c2445a78ecd5705711ad635a8f1d04ba09cc7894f1d8d6a3c7412c8f40a7ab031401553d38c123e223bcc31d0ef14f4641484110a4207da9e7c3db06994f3646b820111452256103820d11294f2e2bd857d0af22c0a85ac39d0e313546020810694f301246a8419ba3d247ec23b8f6080ff066c03f819b13ce082c53c419b841e066a03fc20500fd42460218d5101253c2e1e183c1078a2a7240bcf0b216a424412b826f102d42d6785827704c2205a848cf0304c6421a785cf0b2122094c1358816a123446412a8f409e1742d4848825f1e154f269e490fd220e09dc78853c9a7923cbc1308f26a793098c12f915ea78f0c7409781189a8f0f740e6924b1a8e0eea9e2c2c50582451a9e1c2cb23111dee064877aa78308144374f919f220a5c85153bfa2ba3c9c0d790028a33166428c4d2b803634aa9dec58f01a54eee00e801102a14ed62d0815f03d93ede3598fb6a7670fb42d186f5060a0efc13d8cc9109a21543f1933d0f623df4193841aa7630fc41f78b8ca75f0bd49d74ea79d4e21421cdc3f706060f1c37a839aa1c30adc02790e0a5e70c0c33692f2a75f09ec16753ad8ca649ca9d5c1e906c54abe33683cd255d4ea606d926325fa12f29d2d27b038d4e861c58a64a73f2c940fe8a02a73749443825399862a4cf2974c22918553afe0ba824306e9353e75f8d4ea50717f492947578b1e1d5a38ac07925050336066813703b90d961fb86c70e2a4ba41b2502f879216048175395a542348c03c81bca72707240e58a82819f164c09b80ce900b2014453538f878a0dec5129239258d0b4691582d0a1ab1b0486a538984f64a129bbce370fe94dd60af923aa6c320ec3fa535982ee01ac0e247718ee207b29a9c3f70e294b7e08e92de97af16b498847a984522f5a146c3c7051a0cc419387a8a69b1b840c5439b8cda09ec1cd5347809e0ac2954d2a91881033e06781dea6830f1438246a58c5e1a92647c3f507fa323a99ec27b078e1cca196c7e30e660cb414c4ebf9d7e293a995c3e307754ca62218054a6471b6498853098db61c62819c3f320654bfe3729310a5530dec63b4339862a0ce21b3c3f70e2a1b1c0ae83669d5b0fdc95483688cf310342ee85e30cf23ab297bc5dd0bc619e219dc6af0afe048419d47158b3e1c5296fc12115fd4afe2018420a57733ac604866d19cd4ace0ae923aa53f0c841b9529d87d60fc46474cfb8b4233ea949c6270bcd06162048184a50f08f406a82e686471424171c4df09ba0c8a051c2e301454a161f9866d0b3e40f2921c23d059d48ee1fb86c706ce229a3d4c7a9108e1c026dcd37d02e236e43df52338562182416a520f8c0608e216ac04504710b4616a839505a1464e37081790b8e357429450f58c060ad2864c6bd0d66345a69dc6291a7542362c181232325410602984c2a06f40dc611838718c140de1be838118553ede35e85e69f4b15940fc4f7d87820a6268bc6751a2d18b631686789db30d34027834a9dab0f747404e759cea01141a44e8182723a0495e4ded9bda31841c28a389da70a1405e93789d9317f474493b69d8b180c2ff834e9d7f05740ab8b809d7310f493c4eb58c0a198a756c22304420ba2753c7410d2d3a8641187009ceb0d2473a82369d3b182433147158d8e1c5274ac4db0b1610f42824e898bae198a742c18102f600aa6a1ccd300f20b9a69bc6fb1a6d334e17682e7105718b4993464d8b1620aa051c0a30c991fde49283dd039a164c27487f719a6350c68341478d82163c0a34e819cea3df41a44e75869218341a64e7188120dc2736c59f19bd344e18d8d12828f051c9134e6981b61302732c34b0c123532730c0430295025e1fd878f012d0b4e1fd866d05a539762c584b8830b16b40c281fa9caf100c90e4e4f84da441a6dccdb906e5392e1fc83fb1719205e7898eff04da3c722cac56d0abe141a1aac62306a90aae2ca925905561c2a409c8171025391e0ba920e9c8718b433d46d580364a8235ac27104ea096c88c46a784b23c52270c4e10daa1ad43534e3f86360dba71dc1f700e607e271bc83b1c6748844534e2f9c5634741398d309c57346471482771c79387e7148e0104be34621aac6250e3102b61aa80ac9b7318c46dc4e1b909a229a70bc341077502b61f98359058e02b2709c31b0db60dc2707c06d031d381e17682e70c5a37f603793269bf3167c66441e58b1e07926fac011254137ce9848709254201e42944df1859a0e641b14ded871a0e045144127824e32326f3c3c50e0537761e183c1153137663608141069d374631185e69b9b304411f8c7e89ff10442d784fe825708f406a82cc824f08fc60c4005825600140934dcb8ab615ac2604dc5844a351a6dfc38112a1332e9118cca92ff15644bf4db980ea4aaa6d7c6fd05060eea118c3db04621afc1a54097812e0b3a126c16f049936a6329827b0531368e0b48c969b3f136c97f4d9b83a20c7491d4d958d7e1bc26c2c23f221536067e092f521f935fe34f88b89af716bc9174d778266050c0154d1f8b16347a6b8c0db0a1520261f683ef166913fe404807509fd35be2e693469adb18b46b1c0792555357e1c08c769ab708fc1c090fc824b0ebc1d083b50249355e1d783a106953546097802a9a9f28a4642815916a1) (ReplayFast.packedGroup 6 0x2fbc1d6856703f61bf437d856d043e043470c8d670c06179c312852d00163892086cbef075a0edc17386fd0df6159c1d9856d043e04346be8d6b0c06179c312862306f214b46c388311b05043637e86fb043e07a408682c1059638f472286031ba104361d683b705ce159c0fd89e3021a38f40cf8366821b096408683678df20eb42b381fb16721bf437d83b30ada087c30185e70c4a0de42968b2d166634cc1ae836697df0eb41db82e70ace07ec6b98e0d1b7638c416081e913c6067c72a4483810a003a086ce1904b2398a007c3b908c6003c21585d30bb650bc31f8eb71d36119c74140639d363a0c2328eaa801f0edc2b8800f1cf203ec07a9298801f01142318093032a0ee41db83a5075a0ecc2b6821f005604345f78e7901f603d42418325212204640b58e7519a60adc9ca84b3001e38e472f82591c29003e7548e0d1aa635cc73b8d970432018c21184ed001d3aa62338e091c5a09647284e7988c6011404983b90abe15b43a99041103220e25f7c5710abe2fba3a9c7531cf23a5c2328ea89cf311e42338e908ea739dc73c846d1cfd0ee62b8855f28921d4c1dc8bef92161a9607f80f9097d0ee623194490ea601140388093085a0edc2b8821f077203ec07a92990056120c3bc938289070edc1d282330472182415b43b988c6120ca248753289e3abc231848328921d4ca27842d0dfa15c41dc85670abe087c30794290c661a943158bef090a385412e8e35090a38e2a27c04500e2024c94983b7074a0eb410f8e8301b6183c82094290a561c3c319862b0282032c70c8ecd1b3a3564a278e3d05d20adc16184b31d561a340eb8aa8a89f03fca0dc5710abe187ca0d84bea893512494984831d06087c3078633289b386412f8e62a893120c231827704c651249898e08a893087c30786331c09510674e8e2c8ea7087c2418d210c1e18cc68a92931a62098468e4483a882120c3a9847f08f65124696544b9a2a097468c5449843e18cc75480ff1c72097470a4753a88211fc24184630ea601c4696544782c20902a20d29308c6510469880710ea64a4ca208d3108c601c4022842d043e18cc11c8e192886511675584791d6d510e10c83250126065421183b70ae203d407d8d7d1ab24a64031802b212204346ce800f09da3ada949c21f0c064a4aa20c4811d6d15be37e86f90add508e34f94228c671bf437d842d0c6550fe28892c2a87b1a543448e44a8771bec37c863106da1b9a693c6950d22349c2598d34a5271bf437d842d25253a7637e86f71d3950e637e86f70d0634d474ec2a71d3950de75b84771a5920c61b08517106150d6a1a8d2d1d2e11ac73f5435a86a348423a8e76a86b119c2408d249d5f3abc73f847b1d513ace72f84731ca93abe23f84851cf120c61618bea80ff01fc4188eaf040607f456d4eaf96c208245414bef876e0eb417483b306e23acc71a8e111cb23abc1ac868b05862fbaa19c6dd0a4550c6a18846f08f639daa18ce9108d239e2a17d42f08d211cc73f542f9d2e11fc73b542d892a0d42a15ce5500d23812a14c6fd0df6087c215860f0bcd3a362f785ed1d193e161498f84a84f0f5c0ee542589d617dc358461d8a2218743675423866622e2a10c1f7067917262e285130b921f9e2a286b1104e1f9a286c06d00861432a0fc2931795507606484bc9b7f36fc4b4541b854a036a017c02f010550660d285130a89505e152804aa5b3188496c472f8c361cbaa0acf3f03423bda116c03f0459504e8b284eb22ad315685d90ad09d642ca3d4c071012514863d48c5480fb0e741cf852100fa0dbaa08cf2908ce3caaa07c2290716426aa06c56b0aba14129d0d3a118a93c36a068f0d1e86094c78f540da81a09ac12f9092a81b42dc12a911aa817162c282540980de4aaaa03c07d0dc21faaa02c0cb061e0ad2406c3bf060a194c40654038b0a489a959c31525651c2e35d870aa8030c1420d53ff86f6106a3d9c6f504f61ecc6645215944a1abc90a53cd80ea4a9a9dac3fd03d937a612492a10b9a37a211ac233046a00442e6932685570f8c155524d87864f32736c3f52769368e2cd8e6c876b04c46d143a3876a00cc32883a3056d3ebe2d18faea07b0bf492649e9878a27a2393c3f720790a1e1f0872680e701cc14353c584d2094489f53c39512082c4fb4bf187e20fb41f58bf09fab4f6c0cd8fc39e9e11ec7b24fbfa7863efc7ea82c31f854f0e9e293c322094ff61e78702a7f7083c42d53c1840e4f029f2c17926a135c60a086c11ae237629e6c3cd27c9225644a93cc9e7314d429d89a0821f08840874779825e1de2353c6a72222096c79c46a784e21a9a9fccf2921fe097c8ab53f78b3616742cc8b868827104c1dd53f5992630562978c948c6718cc2f34c13982614bc60a53f3970a14bc5be4d2f9a5e1b4a9f8c7af08354f769ed8f4f27ba3d929f7c5cd08bd4fb62b5855d0a111c2e1ef870aa7d714d465353e9874e0e741a553e78272071a717c11502950ace10f82b29c5738bc71552e187a64b829f2c3d1177507961ee81e4a7c7137c0c953e18906476a689c1cf1a254f2641c82a5097938be717827104ea398a35ac6b527914f6e9ed91df08d647c2159c22305654f7e9ed8f4f27bb11a47ab53db88ee120c8ea53d98ca200ca3bcc4e30ef117fe2ff86030695437e3008444995715ec2bc8caa86d3)) (q (ReplayFast.packedGroup 6 0x3a6c01e82dd0c7a00f472a821f0df61bf430185e700321e04014802506a600f4138825f1c623834185810e85bb4ab415dce550c52097c70642a581364a4c74182a51cc6097c70c8eb72526357416d8d7d00b2087c319860d1d9e398c01a800b03721b444d742a5a526070e0408e2a8137026c16081c3007a0a947518e5504e6098415d42a580ae15bc69c41c383860a9215dce3105ba3832152c03d0575070e04d856f04ee39aa04dc2c10c6e0a9471582c1054a184c05986830386026c936838f04ee394472f8e6f0fe60d1c6c9438f858202cc3418613054a070c04d926d04ee39444d78e5e8137184c34185eb0016026a0e1c0b30bd6002c04d8d21016617ac005926d260e340c396860d1a5a070c69e42bb84ee3952152c0b30bd600f400580571cee3a5c369881124da1fcc6cb83471d4a070e275843480af002c2b383ad00ad02ce01e80b31d3e3a7471881c31d3609cc72a41c39d3a38c430481c31a4a096c70684d313a1070e71882111c1a096472a40b3843e10b494980b31d063b2c3048e9d0c6638f470c825b1a6201140388495288608e2059c0b31d3a03fc24140b3843e02cc3198609262612542e240b38016159c1d680b31c02098c02b84388167002c2b383ad04ba09d468a8057892a0e3a01ec2c1007a02cc223800b054a129c15d8e831a62017c1dc83470b2a367402b81af09da070c2e18e631da2097c3db8e18877302cc15d8e83054a34c401e800b1d9e13ac4d787b50f764b0494a8de328323b446e187b728990aee30a82a5007a002c15d8d2104c609d47048e2d05ba3a747458e870da6203c9608de301ae3a3c3db8db685770aec30a80b3007a0a941dc45c59a6a09d472043b99c56347474e8263090638141dc8e6f0eb61a0c16e8e6a877315c42af83b885771854059803d054a002c2b8855f04ee09847158d151d3a0aec1dcc60d0e5a130215dcd211a7a13ac1dc8d0d0f6e1bc2152c03d0166002c02282bb0c1a0d1c3ea8237064a17243a985ef0b8a364c13082731b16363c74e80df054a36846d28d450da600ec4194753801602cc01e804505760d1c30687d5064a172411b87630ca2003a2e2c00b016600f402282bb068e1f5419285c90c2a1fcc3da92c10b8a1ba4a1f8e728b8b002c059803d008a0aec1a387d5064a17242768273000e1ba42e245c99d06367473184ed000e1ba476840078362144400385c28577011401e80b300160e942af83b30ada141415d8e831d9e17246e18753069a08e41198609001d1d4e02283a50abe06ec95b80fb03c5172673184eb0bee111c1d28567075a15b40aa85130772069c29286210c36172470c8ecd070e037c2108ca685770aec737827301fe392215dc2bb0ea6381413980ff1c011d4e130825d01fe38a22e2c0ff1c99000628880010b850aee74682bb01661bc215dc615007a002c31887b70b8a035c6da82731b62037c15d8dc91f0635822e2c03d0c2a002c3e488150c761d4c3aa876309d617123b1ce511d0e09cca2047558c2a1a0c34885c509d63a2c06f8e2c8ea71edc6da82730ea636c434180df1b9117160d085c48ea736c474e8dc68773069c2e2403d801600f41dc8e5f1d8e09dc13082731a5a385471c86311d3a037c15d8ebb1d8234bc6bc46eb8c6218b612f8e18807b00f40598eb71d821bf437c8e5f04c218b470a42dd8dfa1be416e8e42887334d474e8d18807b0ee472f803d1d3a09cc71c403d8d8a02cc378800b07723aec369881124da39fc2f783471b3200f421c44839cce09dc69a43b99d6e02ce26986030ffe02cc1dc80f7255a18a424185f59c8a096c710448380161be4241852d998a19b466144838772002c19e80e917f90ee60058567075a1e7a059c00b0ace0eb4059849f071f03d43cf40b381663a742698d1913a2345412c8d1c81670de40598d3486f33e74007c3b7074a003a059cd210bea02cc1bc86ed1a810de669e8d210c06111c00586fd0df6159c2af856d043e1b142828d2d0a4613ac2888cc7134218f42f340b39a42002c1a38d091a5a1bac68e8d410a223e82005c0b306f250a431286292082118c41c800b0772159c1d683b30ada04340a083710a460e3c2418d4108ea3b1a241c4831a5a347468a8511036e0d64513448388ea397c12f8e14871f3494706825f1ca90de600583b928690b062b8855f09760abc25c410d8abe15b444b40b3821a002c1dc8d311d3611d4a1b400583ae06a405980050ec61d52086c3b90016043469284731a59043623b848b1d2d003e07d80ff056d002e1dc800b001e506c3a9400f8772002c3a983b9001e002ca1483ad076e01ac03782e700da1be433f810d1d2235cc7068e3105823a8a086c3ad076e0b9c37c867f021a0d9c6d68db11b7a35846e482c18d1a0b0460543678ace0eb41db82e70df219fc0fd83b30ada0d9c71e8d6b1c02391431283790a5a34ca1b3c6f90cfe0d9c7088d671c421a341c743678ace1be433f83ad03f60d9c6ba8d830d1a0b0e1618c0a86cf1be433f8567075a0ecc2b682c106ce3b3431283790a5a2c6a1b3c2c1181609643468e58821b11bc71a825d1c21002e007806b00da01bc1dc83b7074a120c07d80ff17de002c234810d01b612cc15b410d9c120974716400b8772003c035806f00da120c07d80ff17de0edc01083a50016370c7ce82b7096636dc2338dc08017) (ReplayFast.packedGroup 6 0x433c39a91328b8b126421684a70b8a119c23f847923d510e624c85eb0872129c2e24439893210e423985eb06f2118c2ed85d3085603fc2f6863f083245ba2f6c49908c6176c2e9863f0b9110e62f58379085a10ac21c9197085a10ac07f841922d110e62f58463093210e42e245eb8bd6126423c847f08ce0de4231842d087203fc8f545eb8932119c23f84630bb6174c21685eb083218fc8bb45eb893211fc23384630bb6174c216863f234d172621585c908ce11cc8ce45c9885a10ac8d3847f232d1716216842b0b8a475c24291d28b8b11cc23691dc8adf10349b844998ba6118c2ed863f0931126e12c913c8933126424d800b003200842ed85d3085a10ac44e87350ade477c12e91268adf0064010842b0ade126c00585d30bb610b444e8735093211a48a18259237515be00c849b001600842e985db085610b444e8735093247c4298c25d226112661bc842d0856129c24c91d522ea47c407f847b23d1126e23185db0ba610b424d85310c7e47c2298c42d0936433421591d506f211ec8f480ff04d245d224dc3790856126c2538499893203fc8c2846922d9129e23184398bb610e224dc4630bb6174c31f842b0936438c13291ba85230a447cd449b88d209a486144998932476c23491fa893311bc23291de86f3118c2ed85d3085a10ac1bc863f090512368b6846b22e9120e9ed8475091612048eb443588ce11cc7a8437986f210d221cc5d30c7d10d62e985db08c610ac21693df0c7e3d921bcc5d30bb6118c216843508ce0de221ac42b085a118c2ed85d31e963d3c239863f1ea10ee679c89ab0a62268a1c7c47f1eb10de623f863f1eb10d9e20681f886a7161c9c3421d88f2119c7aa421b8436087439942dd861a25da161c09109450b0635393f88577096479f42a5a316145c82b4263840a08044ed41c3a57211ec7c0410d8c8a192417640dd879e194c2bd870481670f5c470405784d2015a04dc0cb01b5015e014826d22b500a68d9826522fd009617e8698801f00fc21d400b804a00a40058e59283638d400782731d55003e0058029004a506c71a8e59285218a412c8e108017002c25980248017043400780b3004a036c145860f0856002c37e83b70df60e9425a82b7090609dc13085eb1a2a4b5469c94390da6204c32b403d81ba4102007c02501b6003c05980252852183c10f803d00ae4a4c319809a80af349415d8e9a807b02cc02b8025007a0d1ca14800b038620e424c84b51b3a34c46ac81b100be098c70c86311da2378c3e5874d005d098e12f8d308387009482086c1007902ce02b8025007a0d1ca14800b1b26043468e80b3035e398c94986250c52126415d8e732856043e41c84e70b85043601280db001f12cc00740b3804a410401e80b31caa123406ec6c1107102ce0128d1d00ae183c215800b0dfa1bec0598e731bc61f2440a82630966381424192d50da639aa059c025016650a202bc025208200f436080251cbe20e424d84991a5a09dc75b403d804a50a401e88390936126402b8e631a6203743164057804a00f441c8499093650a402b8d1d04c2345406ec6310de1015e012803d10721264a14827701661bc201ec02528524104192800b09ce00f424d8499091a015c68e8e631cbe39bc72a85ed00be01bc0598e7280af009401e8499093650a402b863101ba09dc08640dd804a50a4318809b8c5a34c202bc025007a126404d403d804a41041d2942901b60edc25984b5056e03fc02b803d01ba4a9401280db09660edc1d284b5056e03fc13b8025285218c4086c2611a29037607f803d1a3a4a94059c63104c6381202bc025074a036c25983b7096a0adc07f84e72852184400592930c46189431480571a3a39547338e5f1cd639cc70284250c82378c10c87c31cde17cc34f87bc80af0ecc1d686250c520dc402b85670ada148c68a8d411a4a34b41ac851118d5015e31486250576097c02f8e151c4a06e42e1403d9cc634c437592a48053015c01e8025285200a431880dd0c3e02ca014c02900ae18dc04d802481bb38741308e668053159c012860f005214ac2b69429021a18c42918057098a506c37e842b0df64b54a1e8ce101ba3a8c76d85111d81037602b80250c1e00a429584c5283650a408686310dfa10ac37d92d50ace15b4291943d19c2043c820800b03860af406e41c39a46302c17d89771941043e7188e4d0a2238e2086c025098a506c02b80b3816638a41308e00816709741398e0480df1a7c99292e50d61015e014802500de127401e8ecb0c3e38f475b80b31d3650a4307842b0dfa1bec2b3856d1cc6096470c92d50c623b3476885230d1a015a037c0290166131401294292082014c41c941b098a04340a0850d012601ac03783671b5a36d412c8db0816700942198491289d00a601e8025285200a430f8d351cce120c12f8ecb0c523872014c025285200a43148e2a80530094a1480b300523464693868d1a62188c69c40298166387c34a868d0bea009401494288167387c01294290166070c08740298c4600a20e1c25b04e23812087c3b7075a346468a8d310c460ba41618d38816718dc0e1944a807b009406d8651076e0e9401e80cb056d026e952904080af1444670403d804a1314a0d402984b63862012c03d058202cc328809b004a00a474d80571a6100a694983791a49009604d803d054a))) (q (q (ReplayFast.packedGroup 6 0x1d9e00c8a788ec700646bb475b80323eda3aac0191d09093600c824c8e5f006468b46fd8032432237dc0190fed049600c81248daf006447046d380322162122c01904891a9600c86d68c7700649c64633803249ea305c01924f9076e00c81da816f006405b460780323412039c01900e517c600c92e28bcf00642f3402b803200aa25cc4250e5d08b6038876681bf136406bc57f2429018e00c85f101be12e4116822100c618dc37e86fb0ace15b430586f10c621edca0385e70a4a1a9430386150c6618ec6da8e6b1cce035c98b86d28c671be439e460b8442159c2b6860b0dd218cc29187550d4b002c3528e548eab18ec4bc8e728c7709b465f800b0a1e14442898dfb287636aa2f8c5f100c5037e03180df0be3002c3b18dea81bf12e411680630eaa1d6c06f826d1ca1037e2f8826d1caa1854134826f1c52347406f8e6b0efe18ec34480ff1cb11dfe30a8811101e49b496087f301ae364c2868db48eb7002c6eb8567075a1d6c6e9879f04ee03cc688475b801609cc6eb4755a62608b225cc063045a1d6c00584b90eaa1d6e9898eb28eab11cc00593130d4b09b46ef44b984da37aa116c22d00c5098692888be845b002c130822d1bad0986005826d04c2373a116c26d04ae3812031c567075a15b403189ab045a1bbc37684b9134614342938f870d4a1d54a10875b08da03fc54c475b9cbe0cc476147559d4a0cc472a46a58016159c1d68deb1bbe508423680ff014d12e603189ab045a15c42af84b90d4a159c2af86010dfa1bdc37c866309661704187872a89730ecc03189ab045a1bb41d686ef0efe0dc400583a506961bf42b3855f0dee1be42b685050eaa30d46268c5118420fdc25c86510bfa1f0433185230eb6312461486c7070239ca3adc7291896131c2cd802506122f8a25cc55f0ae212e23aac75b144e1d542758e6f04a6388a513ce5104a6382225cc0ff09711dfe2b8855f0c5203e4424863f0c021302116c06300160e942af86f7076615b43bf8d1d1a2234b437686ef1a820d2c69e8331144e18a4424863f1a6a18042828d2109d608b46274a278016344468e82531a291dfe03189ab0016289c6eb8deb0efe120423a8ddb1ee6377a3bfc00b0ace0eb43cf877f04be373a513ca270c0218fc314826b04aa3812513c567075a09ac12a8a271c0a1dfc3cf4a999cb20cc47584a279cbe39442408d1c93571bdc1d683a50842159c2af86f90e5613542e049a38016268c6eb8df7066636224d1cda706620cd46c941e98c5237f2031c063001637bc73182651c79018e0058def1cc6018c1358d3080c7159c1d681e9134603cc9b580ff2626011c031879e9347002c6f78e6304a638620f4c0ff1d56002c6f78e63074a159c2af83b303d206ec1a48d9d24363adc2e0832f0b7a2aec0eb80f91ab107a61d68567284207dc6e180ff1d56002c6f78e63074a157c1d994451d063adc2e081c10b7a140c1a58ecf06622d140f480f31af9268602f8475267d263e217939f1531199e33387bc92fb4cf43d749798a2232fa031d43100c51f466728c070cda338239dc52d17f908b634f85f9284a20b439d8c4d0ca608b2261c3af07420d22029c05301b61f44261460d8c1a4ee454c896383fe2c92474c01901724f5245ac01901824372456cfdd1dd6065c77b4897a7ae225a44ec0190c12216244bcca9195e14cc51c460d8c1a08041038a8e8c1b29c41068b1e885f10bc538820b13c110be1008205138d00861df90d8803310bc01080190c1a263a444c27f10652216074937c90f709fc18582ec906710347f44831898e10e466445ef8b5a0d9a0e1c5ef038500860108962902b0f5418792be90270c3c92747d587fe1d623d9c59b19911bae2008309107910b606382b088573f6c215826504d2094488c442b8dd6094c72742c387f61eca010c2c309a60082161c42d085600841618019131e48fc43d820b11591f261eb90d08f6b06dc000476384da397a3adc00b1bd6376c2758df68eab38541298e5e8ea7032c25d47358afe136409092148e5b421c84d825b1e051bae87e825722bd1b46079800286cf03a41b34699a736334232bc40126851916a2387ca8c5b0f5c210461381d220fa217c0c924b210ba306c20d1159015e11480028053015c01445e18d8a174e20481710eb110be2f085d3085e10ac2c980c90982034c33145f588224dc22f6c59315d50d7e18d840b06bd17ae1e2897c8bb70c1c2e2c3cb248a28922dbc091038d129e2058e128933166c8fc4439a52e16fa218c6ed10510066391801886a70c24932401986a6006426b897886a710c42f085d306a649743314431885a10ac01084a301221ca44568963041221ea1dcc5a50a450de6134825122850a961529174804325e400cc0190e5210e200cc499131e14d400c83b9004210e435188b50b8a0de42158431040223a407a840326fa07cc2db92788043008444485391355008629a853f110900661bc84630042006425380928b93100c76b44a786f2171407f8499094e11cc23384630bb6174c216802108564f9431f93270b9245bc12c9128887310e44b144a7894e17141bc842d085622742f5842b085a475c73b85db0ba6008400c80ff22d217b485f873504ba448a2f6c42b085a09a48b445eb885a126423f8e9b085622742e283790bb6174c0108019234e03fc8bb826504b2) (ReplayFast.packedGroup 6 0x23d44aa892f0b360f1c0e58315058626f2163c72501fa100420284030bc617742ea87170cc60b1c46488f111f6233417c8566858f03f4460857b0e4a1004202859d118a246448188ff122a0f2c664884d24461c1491f8201058d23162f185d50e4a198c2ee80fd0e2e23042008405118a251c48e8c4d26b62502462c1cb01fa10041ff840507d223141e786f312b226fc498831501ba236e13d92c8918b178c2ea86630bba03f438b840107fe23144a9887d26b6247a462c59d039603f42008929062a0f3c161899091831c942ca80fd08020ffc20284030bc617742ea85e5122626ec4758951125624fc4dc81cb0b460c541e582c3136903f607e83a50841219e26b92f881fb1c9407e842107ae219c46085dd0baa1ca446d88c49183088410f842a90cf03f421083d710ce087c110842b0bc617742ea85e50c7e1ca40488c211182194c45d820b13692306460820b137121f64aa865312a503f643382210446089410f887d01fa0eea43ec3d707a60884112821f0856165438f86ed06e221f40e2815512de240c44c890512262464100837d062a232491d890f122125be110821f12e6194c4a0896f12a525ce110821f128a25544b7c22906fa1cb243ec017004e0524462889f1841047e00b802702a2047c0e3889f10f9219e43385e30baa088410f86631e1924e607482e690cf00cc92583d707a6219a462c8991226082c43047398e72423a456c6ed06e1219e43385e30baa088410f8663216e446c128916090cf088410f842b0bc617742ea86630dde236c00b8027029222b410f81ab10ce0cbc19990f2915b087c81188ad036e219a45bc25f210922ce39688af9e4e095487e48ada022409c1988fee9143440c12b917e823f165408f88a1115a24e244ac895272e22da456c8ad038e221a456c9a3043e22b4100820d038e216c43781cf0806492c1ec83d5111e218435782291fe122b60e388569143047c0e388a110cd228e456820f0416228a456c8b7041225a208fc11f043e22bc4568ee504a63baa457c2211dce06d47fe48ad836a09547f548a18246215a44fc89f035a06d40db8eea913f227c79f81ab1ddd227e0d981a9201d222e4458fdd115a067c77e488b835a06d40d08ee28e8f06cc0ce90628b2b1ca415f418b8442007c0138225031639c40c742bf857e1d1c4af820309aa16523a3c747057d21964b7820911811d1e454820912bd0afe15f88768b2b3c1c46e456d8b0e435a2b3c66d0ca646421d9c221044a49aa163c8c10ca6226215fc2bf0e52257a15fc2bf058d0dbe7fe8fff09d63fe2163c72313290afe15f82c711b90b7e2ee85d50442087c215909b21fa18fc12a80911e4d0b1e4c8871d0b520c1c16384d525f10b1e81490cb17e20f14163841b21b2432c164c38112650b1e3d792231306289449c42bf857e0e1c49c42bf83fe0fbc16389390b8a0afa163c30711760c0461d8914857f22a42aa8982823f047c090889e845b0df41c3894a83e305e42e341ef989e07bc433889f03e2082449a41f1989e07bc44f886704161ca449f41ef83de1d1c0138017189e05241b78223044a0afc1dd822d03e20824163811d0bc6177410581fd059225a446b902912da248433d866d20250b26394840311d50b1e10489730e52082c4dd41f1845a07c4462422d880a33120f8c31503e222bc19d88c10e4a1c8c16388a283e34acc45984db08ba136c2ee801f004e1ba437782df03e208b428385590592149c4518403031107c600f80270a52148c0f8818885bf088410f881685931614163c20f116d0afe2ea85e50ada1be42b38d931346018c08e83b30dd2231472f8595256606bc4598d1d0922148a0f7c747004e005c627814906de088410f8857114221bc1f581ef24961bdc6c98dd71c0a223c19a858304a217aa0f7c8a110de0fac42b83c903920c543a38027002e313c0a48cc511221bd4628840d10ca2f5c0aa81ef11161eb43cd87a106c6178c2ee82c7057e0b247e082df1f89222e96382ff11152f5e432823f0442087c7fb908702460cd443e911f0dd244845eb86c7110131464378c5110ad3316208871d00fd330e2d5932298a307fc42d4c49841a221a450c8571142100c42d87290402221a450c027002e313c0a4836f0baa1794925856d13460ecc75c80628e8f0df4627838510cd0dbe0e68c4f06de009c00f81cf0312005c0e681490e8e21ac4508933071604746c84747839e1d1c43388d1070a055c6d947478442087c4768747004e005c0e6814904460df47018dd51b2209441148c491c4e03e415c436f8756073c1b74c4f802e009c112821f06960d24360814a86df088400f8027044a0dba626c9450ca62502624c90310c2047444c436f86de4d341b84c219116194c4474bef85da1b4c1734be38be601ba10ec4831faa087458dc4351e952bae20680e903e52a6617b92c694f3038400c4a2783f238ec36b489d84fe0b9c924889d05610ab62848d8d0a090a8615082ad077526ae2d3867e91c30d6c1ab910e811f41741ac90448113023c044802a887700ec21d409f813e012400c485983f220461ce81e28bf7036c9e984bc801f17ec276800e8d4301dc22d44fd8d4213f4361480f89b2166428d43b387661bdc1d2800b06921b0a3fbc16b02ea23a200cc0191efd02ce00c80b28fe700646e247c180324e923bfc0191a8d)) (q (ReplayFast.packedGroup 6 0x179444a8016803f088400f822d0bc617741128371080e102c33d4027823e157a00fc22d0316047c1108223044a007c1748371004e005c2af85e4803f047c110821f08561bbc0c593e90b2a0b1c0138017003e1794204841c803f047c1ce885b01f9005e08f8221043e10ac377822d0316005c00f83ab22ba426c87e91670126127424b941308c6455c437861900d24c6c99242c7823e088410f842b0dde4fa42ca818b0802103420e422d823e088410f86ed0855009e08f802711ae0a2c07e418b915a0b1c16f822d07be0f74454818b073a105408f8221043e10ac11286ed06e208346df42df915a21dc08f82de845b0b1c1ce88ad082a047c110821f0856089411642c7915a21dc08f8221043e10ac11282df12061bbc1c38381069624fc49982c7040e2342456c11f12be157e07e80cb0abd08b6456822c91af21dc49082f5004d22560138877060625b2443c1dd03be0e742ac81f690ef0c04013486b84b2099477f45e590d617944a5486f823e088410f909f2202094c8ac45e5870a21ba2eac6d9105115ce1fd922c883b107446b457189a6042a2afc11f0446087c9aa80fc883b23d447588d72782080c44342bf87ba1dea08fc5e3057e0c3c2ea841f083a1c942af8663023e03fc07c85710ae6492a2b8c5d50bc6198c2b884be823f17542f187250cc617741108225043e239440b924b0c7e1bbc2b8834b247e134c68f811e8ae715cc25f42bf92be179448182bf0bc61774110821f10ee225441f861301e619f441486ed102d21de15f925d1cfa184c18845e590ee083c4c5871d057f4bdc47f895f057e497443b820311b90afe4af88ff0bca1c8c15f48ff92be23fc454820d1206262a47fc9031316497497b820711bb237447f831092071c8c2ca9337057d23fe110822301d2343a47dc38108350b4e13d82d291eb4f049fd48d791ae4f044b448ed8dde205a472c221043e23b2435c381071a21aa2afc55f0ac2492a457c57b16b228921d5c221043e1cb41d588ae8eb71d6c47248f181b6013c28548e58b1e182c91348d5845e1fca08ac0430a1a00ac08a8526919b3ddc278481183ea07cc2ac881091930054008818e917701149b540298052029a451c091038922462d5889091030fec44042878e1e0a1a1d5c2f30755203e297880e8543002c150443588ea10d244dc37f256522460bc92fe8cf30be433c47b98b464ed2092c3a90249193e00587b885ab180c16a44958cb6193a196c49524790a5e1e3832c851b0a5c14640ad859602b204bc6f5012d09162038244911f072c9d9488185f24aba43ec3c727111c9e2cf872690c30a9c9e446f787e64bca33cc3cf1b510ede2d793d0824b0edc09242b3a63a29e441f402785e6218401386f710c20bcc42d82f324ba0f541ed82b324ba19e42ca88948567226c490820d057e24aa013c3e30566009a37bc6f710c1009e1118225004d1bde37b82fb12bd1bde1ea82f310b5009e01386f72655219620783ba885b0f84216486185e603f448383071229216e111821f10af032c15846bb862a4dd22f2c857114621ba013c39d0e4a1bdc1108225043e10ac37787230e360d2c98685dd0baa087c110842b0c7e22544518409045a009c1d5809110ae21ba1d5c221043e099e396825104ce3c4a013c3ab073a0b7c01342c98d76147a116c22d059224d21d9cea719a10b1e11082250f7d0afe454820910ee062e45481ff11ba105415f818b0b4a177410f937102e64dcc9f481c50dd214a4293855b285a4b9a0c5c71d03150ace9ec82b283170b1c1d9818b071a223a0c5c5e507e2105415f83b3189e0f6c1ce88a90412216c43088651102062c74c859f0d8a3fb22f2c2c707660e3444843b3933622a44ca8415057e0f0c1f881ff0766179443e884c876722a4163899503fe0ecc20a82bf078640a443e884d130e24a46fc899090fb160c10f876924461c0c74c86a90ca20d3c08d81d9015217ae26a856c8767105415f8221044a087c472859f11e217ac1b883b327d223343549043199117ae1c088d48bcb17742f286c50dce1c44865859f11c90b1e45485e30bba179445d81ff058e26c44e088f5219640a43738955125e19ec4de86c70cda473a163c8a9117607fc20a82bf078623ec1f885eb058e432c46488f1060e49143fa42c79152105415f88bb03fe23ec1f882c70bd7160c1e18223044a087c1ed834b06921aa408d87030bd62114179874321060ac2163c3f10786105443e841b058e40a418388f090fb1eb43d7922124463a6443e88a712221fd44d648fb8b06105415f83c3044a087c47d90cb20522fc449889bf05fe4b1c2f587af0d52488c1a587f507b6246245dc8a9041221da42dc20903fe216c2d481f6913316a4061486190c2082444c4865984221941048653117521f643e890491c34be42c2903490af228c6248856918b0c5419d48c18af6379a38bc2cb215119e61108223081a24e22b3c59b0e2507be37a827b0cda025a013c5e30bba19e433d8027002e05241118225043e0eec20481ef1266247c4a989590cda159a163c2c711fe2484182892c858f0b1c48382ff12290b1e17b82f912d9023e1638717011e414a38bc36111c243f2163d16711c2417207ec0fd058e0e741108225043e0d2c377842a8acf42a4803832f22c50b1e07e840107fe1014201872511820b1c48b89c1128a) (q (ReplayFast.packedGroup 6 0xd6c2fc825f04b20d6431983750a1a3cd431d8f2c8c0f1e6499245f986b6017406c8069005e1bbc31e86290c4617e43038f2722ba459412a8de30e5a1f0c93689af22ae20e427381b50b85181e034825b04a23cfc7a28f470e5a4c9434686870d3e10ec3e18f3d1e860c9441384b3284a1a9a2fcc35b01b200bc02e863d0c4a18a431186270a1a0dd429486330c0e023c11f8f4120ce1444346867b20c10d6e06c802f00ba18f431286290c46189c1ad91672386473c17e825b0d1a3d248dc850d0cf6144c834435b8c7a1894314825f04b23cdc2868375011e18ca06cc02f00ba18f431286290c46189c06c914b22a6443c890868d05fa09c48a08f250cf61434289905081b300bc02e86ef0c7a189431486230c4e173430886a501b214341ba8633011e0d6c17e904f209a1a34288867b209503662fc86671e363c8c788851104ca1a343438eff1e323c7c02784b3055e1bf43538edd0bee00ec06c83850001199e02f866704e2443488281b90b86139c275883905811a9687e9117223e447417e85110d1a1a1c88a911b0cf63c4c6f187c3096649b44d786a68cf7143429480f505d63002333c26b211e06e437d45f9a23a454c8a391510cf63c8402f81b90b86139c275883922550d867a482552179060610c82551e8a3d1c34f85f90cce1b22017c05d0c7a189431486270b9a00bc4db818106c214341ba85290c661a947a08979266241a2352c253269d0d8602e86ef0c7a189431486230b9a184419e834106c2094c12f81b71e1e0d6428886a486c30d040348219084a0d847a28f471e923c0c34f93250a221cba1b0c069036a095485e85c309ce1b5c62a434186823cfc12a90b28683094c12f8f088303173401789b700ba18a41a081811e36085e847826b222d060631486250dde01743678181084a18442888361223e3c4c843869f1bc6085c397c5f90a031f0c3e387bd0fe214021b0c5110c7a18a419e86250b9a06dc1b0863306fa1bec77f8f230bf21a7c3f384eb0dfa014478a46fd89ce13ac2228f148df7017c13585c3212e139c27590890daf014422246cf9e4a42641359120868318f431286290c4e14341ba852901e618cc1a0914b224241441c08513067a428464a4341997e145c288904c830318f431286290c4644748a991470cf60cf40db85110a1a0d8437d904e805f0bcc02e863d0c4a18a43118341067a0c3c185802f223a454c8a381b70a220604352c63306c30dd40b89385148906061c0835b146232540b9904e805f18f4311862500ba0cf40c0823f17e60e048df91cf0a2200bc1b08c0120ce4dcc2868a0b036a3d120c0c63d0c4618a431286ef00ba0cf430886370c660dd40cc8409030205ec28692a306e202dc21d839f0572194434b881d24421b2c35290f904a6473a352c0690d4a4c92365d1bf04a6439a352c7c70f961fc40b082410d4a1a7c8e6825f1edd1a963678df90d9519ee88e8f2104d64252017c0690a220d8496c90670f96143404f874d1e8a3e540da802e868318f41a0833c8877013c90743418616189431188290c7a1cea155c57f045f0df48e5405d8c7a018c31286290c46189c117867b08761a9402e91131c1644dc135908b009e483c3c08341068a0a741dd833d1052103439d405d8d4a189c314822f0cf610ec31e80630dde189431182ab04be095472991a5235a46bc857869f282e21cc0278f932352483c3c086410be60d041a2829d0776017410c863d0c220cf40da802f081a344c3a486330f7a08fc49346a58c4e18a4117843b0c7a018c3128f3b1e2e3d7c12983591e0a18cc0278199241e0d14689833c8cf71a9433d443b845e18f421d42238636088a21dc1c7113e2902155d1ab04be3d72117c6ef0c7a189431486230c4e10ec36b86fd045e0dd4319823f01e60cf441490a125a607cc395840d06222fcc60182ab041a2a82117c6ef0c7a1894313850d00da1cbc1a78f9d282e0a7411783db069a03cc63883a7022e1fcc94c8565268a07e40c9472f8c7a1434377862705aa1cbc8d6900b215e1cde19a8c328e5f094c86992891fcd1bf631386230c521894377843b0dae18f48899139226e1bf42868ffb25120d3c48591350d0a03fc89746fd8c4e1894314913b222641241ba86fb86b618ca21dc6fb222644e489891372276099434f868d0d0e422c897913505aa12cc1578325224610ec7c546fb84b209448d591a5235a46bc857868d0d0e1a7c16a91a323520c9425982af232e3e4c21dc5f709d6509439b843a8daf1bbc31e86250c52189c8ac910122f6094c1ac909f0c660b547ce837506360f6c286834c8d4b1a948ac825f22011a9612d8271222519ee79586459e76096478b463b8a224cbc99246338c7a31a230cc0690c8a3782305d05f20d21444831460786c231ac28a85172349181619a8d7e8bcf1814323802a802f005c3ad4115802e0452159c0170565027e00b809e8113005c04445e5802e1fda2f1c017144d177600b88b48b2b005c4744019802e0062059c0170165157e00b87c0883b005c3b343ab802e1d8a16fc0170ea9093600b824c858f005c3974245802e1bf2116c0170df5089600b86d68447005c1224221802e1a9210fc0170c75062e00b8632823f005c30540b7802e02da07ec0170c0d01ce00b80728057005c2f34027802e00aa00fcc390bd5005e0c58027003e) (ReplayFast.packedGroup 6 0x174212802f005a00040038005222e470c80791bf04321a7c466919b001a0d3c39b90b2801b410430f8839064a46f427385f30c821fba002c6ef000e18f431286290c4600148a3914b1ffa1a7ca118333224e003ca0b904101b6187c41c8f8d05464514273803718e217cc32086b10c662094416838509721d940068128801f0d3c61940058c4a188c3088253000a0d0487586cb06b203cc7d982cb0c31001612f86ef000e18940078f6b1dde508c1ac8f4f000a18ca007c6ef0c7a18a431182d51f3a0a7415180f318e20d3431983a7047e0e04178830f17e5001e312862922924704908825304be0d6487480311ed10006016802f00ba1094377863d0c4a18a431185cd0c22000402f8007223e47448e680690a224c943e187c724da1fc403090bb001e06048cf8047088a139c339841e80c301a4a0b8f9700c23d1c0d785c309ce13b441c919e80c303cc6b28fc6800f0004016805d0dde18943148623000e455490c825304be43ec7b894171f3e03cc6b28fd8800f1bbc017802d0002017c0d8805d0c7a189431486230c4e18442888061000e0d3c84b832f186e285c29481730679001e288805f0c7a18a4037837d000e139c2768839225901be31486110c66112c8968005a082001406d40618a2206c4034825306b24b642e1844b0f8e1f2c27387f102c21b34120866d21ee20e48f3405f8c4a18a480a8fff205a094c12f83591fe23bc4018c63305aa3e74002c2a318e10006016802f00ba1bbc31e86250c52188c2e68611000a0004018805f1fee405c775806904aa3f8c820861f10720c9480884e717c5017e02f900104be3bca02fc0611dce017c13581b9021e3f7a018c0f3008e111422e84db006201bc4bc900080df094c030902b1fe63e8c06d82cb06162ff2030c0690a221a7c1ac8606806325e480b4001800a00b4017805d084a1bbc31286290c4618442858001006208640348061202e404c80485110d3e4c942fb850080c31894129806109d63f9480d82d51f3a0d641518c710c65018612980690c7a18940f28c3505aa0e2c2e18ff280633fdc1b790011ff217dc3da400180623fdc1b790011ff23b9c2fb81b9000100c6034806109d600c403790171dd64c9498d89ae80df01a412f838b0b863bca030ceed04be4022018c06900c2097c77980311dd9018680b9009006317dc0374005805a00bc02e86ef0c7a13bc030800504a6097c06c8333036200c42858c351486071c0f2c34f0c7a18a43118f9d053a0a8c0798c71069a18cc1d3823f05e22ffa018c02d005e1bbc31e85cd006203cc023844508ba158c31e833d0f3e0e9c1ce8409081a0d34319823f17bd00c63128f0f282e410441c8edf03ca48c4230400580ba018403484ef0c4a079c11185cd0c46189431e86ef00ba00bc01686110ce6107c1b08f49282e410406d80311f320c941458004883f01a40798047088a4fb422e84df035a170c83491cf1f9201b4165802717fa0d6e07c82852531079e03484ef03ce088e0d685c283cf23348d0406189de00b402e863d0c4a18a403091210d3e079c88885f7117218140008325210e06bc16a8f1283cf18a431291210a2218442778673208e079c3e3929526ae1514789819500da1e9a0f3c6230c52447430888b11f063c4c0798fbc80c30174277802d005e18f431286290c46036419981b122a60184296863d0c4a188c414833c80c31bbc31e86250c52188c0308415070218cc0cc81e7069e1b3c5ef840701e60bc20f3c63d03ce0a8c63890410a1630d20f3c5d70b9a17647d6822306210186030850b19262ffc61a8a430dd60d3c7ce81c680c3079c06d8839051601820f3c34f17be309420f927480c34fb4030834f282e036c30f8f8f08ba162c15184bf006e158c1a683a7000a1e7c07a8f2480c32f7c61286eb173d00b6017805d0dde18f431286290c4600b403081e7221a441487e80d91fe9079e183830305fa079c88b911f1fee4474277868d0d0e445488d835b0966142a1adcc9317fe1bac5e041e785fa0c1c030826504e20d6c0f38f2301b23b9a1add14722923ff43468687284644f48a284b3224d079e0f38fdf01b2425a0f3c2d51f3a0f6c1a683a7107a48745f94061a296454c887912120024554346868705fa09c4277914100c2079c792402d805e1bbc31e86250c52188c016835b22ce094c12f90ab1e6e0b547ce83db069a31c41d38633084220f411f838117e50d6e17e825b04b23d2480b91c3239e4744277868d0d0e46e403081e781ea12cc175850b17fd00b602e8069005e1bbc31e86250c52188c31385cd0c220d6c2fc825b04a200b48078f3f237e42cc8e0868d0d0e0b5434f91b1237a0c9445c84b3233500b617e93250f8649b40168f451e8e3bac346868709e23cf47a184b30d4d00b6288863b005a473434691b701ea03ec7e381e71f2d00b699287c324da00b404981950b86139c27784eb088a4022016c02d2596187231dc06b00da0bac2948c008c3b011402390ac8bf301a4801915d22ca13bc99285f90b861f0c0478195277e49b403684f10126011c8ab435b805e017437786230c22094c12f825906b218cc1ad85f921460b547ce831b279d17e60348511264a1f1c3e587f102c2187436682410d3e19b48ca435b9e6a3cb477480d989de0ccc003402f80ba1bbc31e86250c52184401780d900d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc29b820f040a256c4b3805f11b107864498871040e107c42e41659302017c4d94089814215ec37980310852109c2da808910761f340e5855509d20acc29d832f067a02440b240898aaa022410384e9056628940f0894885670cbc47141e18a5e289449e85f511a5060e20882b2817b4b3427c4089830602242fa80bd0b3a1c7c46c40bd8bea15ec3798429084e1c7c4b288d924ba13a40e58909126e1f341e786af10761c0a044c18312ea26a42c980cf24d214ec92380bd130204b4044933b004d060e0c1871f136614bc4d440a1806202844c485350a5e14dc91f80c906c20784103896526d221c21b0c77b073a0324197887f10ea08642698fa525690cbe2f680c90b260cba0f0c1e126d22172197c0cf025a0de20f0c8e70a5e238a0c1c9670a5e2592050c0a10b3615ec3798429084e060c0f08d9f073a0ef43549371065e1c0a0c1c0a1006226142788182865f20ec3e681cb11bd079609c8779257a17740bb8085037d060e29d833d012248fc0c181390ef24af40df81770bb9060e2cd857b0de610a421381650f9a20ec5128937040e234a0b2c4230852072c4698a250d5e21043ed84f90236071a050c03110f214fc29e8985040a02840f288de81431bfc0b2805f041e256a02fc5ad124a136c2c781cd00be489c90d850703be1af41ce83a5088213f40fb80a1043d017e2d684db026a05140b18d01043e009c22a805e82c716b426d858f039a07d40fc8859043e0eb40b14165841e2362018c0311156060c25c832f131205942f6859b0dea046c91f851b00a20dbc28c836109ba072c43c8139025a1404469436f8b1e04d409d836e8a37046c28d85190b1e1d5c09a814506df21c4103885d0b5a10940fa836f10b1146e2118e7b09b914664b2887f040e04dc09688e30a0310949b94165a47e05941b0820f057e24da0b2c16509e7083c4b241658dea15ec10289890b3610a4213820f124a236449b93850bde4ef41e5894d124624241fb837f062a09ec72d8164865f0cbc1f2c725132d0cbe19784b912c2083c43c432f830612e44558031131213cc1f2813b0236166c37a81cb065e26121f2c3e5132d13ce278930d11ed13c60b9937126e60e9c1ce84f1110e486c060855b02321092278c137025a109226ec429084e15fc4058423085215fc27a436f816a087a0c1c8ab006213744ce8161132e03644c682070af60dbc46f931f083e060c116893b06c226121b7c8e7083e0dbc4cf41e58b5a079226fc4e302fa04cc9bd44dd8e362672018c03111550e5e0b581750bb901ae212881080c31c7c47e403180d6164c2aa923f019248dc0f192590bda033c1cf839d025a0de425c811b00c20e5c018437983c60e7421281f310b205bc1bc824c884b039421244d1a6fa01bc212c0e1004d0e5e21488e301ae234a018c5990236108c214842511ee269c159857909ea270c3eb86f500621f7436286c70a36255c0aa837280c31664030820712e101860e5820712ca018449b43618afe0d82030c6f3084610a4213857f0d5e0182197c4230852109c2bc832e832f093498f406b80d621e20c0c06f0812163c0f981f902f615942ee800d089501be072936e8063166421484250a3200c439f8397266501ae45584b900de065c03584d081670ebc94c406b82b2237c0aa83d702ba100c85081f700d615640599267129e03bc868406b80ee01ac0ce84251ead01be0cb84b90302081421284290b32146c39f87fd0fbe488c10784dd0e4a01ba26ec4dd247e236226ec599247e25944b889250af624dc2df83cb098a1c14328877b019208641ce897f03f112fe2d781e4883f086441f41818302083c4524181897e060438f88c68303060420f44bf8af61c94461444b823e3ec21bcc56500190866072837883cb0f5c20185e2832f12e425f8423032e39ec25f819709ce143c212844b1d2608640f28d28889712fc0cb8425089607962bc8423085210940ce81a903ca203a225ce93092234a210cc07127de14aa0cbc5790b3e1bd42118429089608643eb819689a3083c4b044bf897212fc4ce4197832e13d225fc20f02c112e606c898c88c34c7c92c83e5013e20fa225c429084e1bd42cf87cc806310a42128030883f1bd42cf82188303072445540d981b2060210cc429084a08621dbc83f0bd20eda1bcc0e1023e17b2165c18b004e110c28340d981b20b2c636858709aa4b9c45581ff11bd0b2e43c82cb10f21354783820311bd0dbe3bd836107ba24f21b0c4230852289435792ce86a34c0429286dd06a100c60188de4865f202c27a40d981b216a409442cb841222aa12ac1730389036606c88de84470c6c61f421980621f7c28d41e78d521c143288d0a83cb1f7c3ec84f481b31c8c39480d9040625820d7c5890b81036639480d912c10606394896082c31c7c4b041298b0e134206cc71d01b207fc4cb86f3039610a42138161111a22f40489337128604a42bf9348825304a40e3416190f207fc4cb81cb0852109c4558c3b121a194c4f4857f0aaa2612094c9a5027622f2087c6e50a5103662d1899c80df4c34452406189e6155a02fc5ad18dd01761e992d6806f0de439c4031884e10a43d1402f8b161ae4a0685051cba137432c802a805b1a6c4108cd0801f4fa471f400d8bba490494c400787825002002c5150a22417a000c63d0c4a18a431186110dde) (ReplayFast.packedGroup 6 0xc140f78c7688531c6c5278749181248bc2cb937d01aa0c1413d842919d51f2e20d92c707e2306a3a4c74916dd1f1e9be8a4e811302c404447c18b4633ea28cce950a311d2698687488107118c04147bd87061dfa3dac20915e90de6204837886a30d449b947a7875e0c7c5f747a3962607fc5c6479f8e6a06f23ccc3c506f60a5c9f84625a45e4df42cb862487cb0c2c13f83e48733168c1fd815f0d8e4d4c7568851073242c23c1c22921511dfe1f888048ecf337c63b86c723f11d963838e648ec70c541bd9374887710ec0e3475f870e17123adc279248606621f2c88507c91d661c08b508817102c9844757810a009a3aacb6f0e9307fc57a474588164a8c3ac8d6d0e311ce61cb81c48e6f1c6c6754735825e04f4013473187a21a62397cc3b0e5b4e8c4e947158cda1a62384c38113991bf62c285088df7046c36a413387ba341c09985dd03c51bd618592488dd747748fd84811ec51b969ee848316351b8e4e78a350246285236bc4ab0c4e128a367c66d14a90eae0e683e10a55028e1ee86f9082216bc36b931f1c7620fc69588c90fe61dfc1d580a30a0e20a20a1d31f00de20fc0bd85dd02861092225c8a702ba1b3a1a2c285004d08961058a84830301bc0c080e1044a112c08f839f0182177416f8c9684970f6c0e78409063631c476c834b1b5e08c41a2822104951b5e1f080c70dad1b7617f8a9a8daf4c7c41f88c900e607721f2c40d0d79092e1f2824a8dab0efc18082291efa0e6419b46cf8d8e2572366c079254d1b2e71987f8870b0e1417e90528d93229c5f446bf861a100c13f86bd81d2350c57546b1914e2b1a353c8a718b51a961d08d428d3f1664672467b84520c0c32990a68ce71c7c51946678b36329232fc2071465196e0a281350cb3038c07380268c830fcc11f93ae8c7b082c551463b8a7622ba31ac20113b918ce4ef820113ed10b610089d287af0f5c063842d21c2509a317c3fb0dea4e622efc3d5061e43421a9c3d106a517661e883cb14e90b168ff917d058a3f422e5c5d90b95115e36e845683f70e040fd405f8b16017a280c6930bbd0d161a2850085a70be4169405d87fe0172299c5330e69170e1df85c28a7b0fbc29e428d8de60a32056c6f5015900961fd80248c4b03542b9461f87da0fc41f78b388c3b083c10389ea8a0b4104282458f8b3a2d6a144c2890b1913ce10784df841a274a10fc3c1153103c62d684db02c6340407280f10895058e2c785ad02c6030442c406b8b5a137c03580c1016a109410f81f480d716b426f814300d6087c21284f28c3308145ad4611946618261058ad482870f740a181dc8c0f19b465044f383f20ea427988588057138435f802a8c0b3c2c2e18ba480c34bd40304185a32637ca0bcc179014d01860c286d500c105e69e288a0821f35746f98179021d17e60d190768bef17f487a45f38ab24c6224dd17d093646c2141d32d0505171e6e5940a80c306146fa806085030a0494c4283850619f212bcaef0a762c1201bc0372146441412b9184868318aca1942178b8e0d0410b435387962af2184c30904fe0f5466a83528be33cb40d38ef48bd34bbc3ff45e3a302177c901868b240d177e34386912409171e1a08f1a88af115c036852885770aec78d42b1856e182415841878486061c2e345d99aba18a46b193508b971c2437686290e2a14a22e1c3cb07922b7a2d8c48b08fe3d322abc3370e8a200a223c4470945151626d852300f64c4229ec3f107d62d5a296c57d0af22b5a293c57d0af22bc228cc5270a4605dc91a40d18886034425e435182e616b41a844fd8c6a146205fc4fd017e009a141c283056d14ae37c827f10c91496989913c8a37156c3af45198cbe196c01544fd89fa009a283c6e9069914060058e1689fb17c49bc44f38aba4a6205dc0bb02ee13ca27cc4db0b162062279c16d004d13c63d98a5086ff0dfc46244dd8b361ecc26392970b1912fe11f82d185fa19b416887b285134a5c3d941138046044c14444b98ba2177a22ac315211910fe21f84bc819b0f84066444190462002214c66d0ae5108e3c1842285472b2c1be8ab8853b0a7415183ba806300c4398442780621f3a211c0310b950f9614082de875b0f3c68d4297a4461bcc9a092c50aa20a5a0f3c1e70e050de618d8db886df4bd4950807921410dae7698026800f1fd491c800686c30dac08b8079031d0ace1198f7911e108b618492e083f71e6c3c783eb05f608fc6f84161887e4dfa06cc58b0b2a110c41b40a18c5e0282018c031097208344b083e501b2058401884b9041621e43798403006212e42be81c90852109c9b88165132607ec3d28853108a1fd440a891b199224020fdc4b90b32166c4d9416588060c34575927501d222140b783a119a5058601884b9041a08042be81c90852109c46c88fd11e61bd42cd938b0f4a21344228cc9119e002439288cb0fea23da06cc031097208340b040a1a4ee4ac403b85b08113102c371871880c316b410f81fa806303644c688ab00624c344cb405f887a134ca0684ba806300c4050808900be01840b2853d0e3e26a2030c05f00c2224c438887f0a5e220c116820710b908b62d58411270a38ec436888d07d64974116886310d20c140f0c37b0b89018629e84f280bf1bfc02f806102cb1c7c44940618a7e14dc1028061097e059202fc6ff03c2)) (q (ReplayFast.packedGroup 6 0x1b4609586d104161c9451946d18256082c52a8a3308060f4c529842114a20c3c36846dd93f2037451d46d1910227f21dad22303cd04ae368832f0256083455a40d981ca03841da818b01b21092368c12b041e28620a1c4110b5e050a095c12b041a0afc551441d8b362bea095c12b0b5e10443688143907e4c7c71d80e10e6a107412640a38286028a361c2f70db910fe17b82ff17b906f626980e5084a165421f412b82560b240de43e78b7e092e579852f15e106f6125932109320f7c0de9321041a2a4c0fa83c10e11092e106930d0d8504ae095820d0496046457d86fb07ce07d41e281190e132bcc2148ac684970834107824b057e277a125c20d041e04ac52983c507da49744ed82ff0f66213442a92230f62230420d86a904961c222f0c6b115e504ae10686d1023204ac57d4499841a2bea095c6d1041a04ac08c8a9282571b4408c8f0b03ea09ec17b8119041a0fb4579849910a21e4c2148ac7063604ac9be44998932178435846fb82322be2368c2bf09e51b0e10789d2823348dc95e80c1016a04620fac1f5027a07d40b9808b037d174e1e08a92825704ac3df45198d8e229c3f0885e88530bec1c0877e882f2a7c4538a8c87cf0f6c0e784090636174c1188daf04410eee36d8744872b4bec024804302010e4e06785ed0ef604b41cf8e4707cd0ba62d58d4b0db219dc2a28016848b16ac6a586d9048a1462092c12505d10b2e2c582ca867f1794402859486771e1484d86370b763eac35a423ba5fa08ea19bca250d5e048c19f40d1988207bc6748ce705e60344187923f061a302457a8bc9064f0f2413d87f50452194c8634323a65a173492942998f16210c3fa429782d64a7a068c0d1193d07ee21e81fb2569034662080d1104907ee25784bd1d6a017a068c29924ba0e1c14c830b052e03441f883ed17da2a9c60d8d7b0412283a068c3bf05e617143da82f308361ebc91187ad03de1cac185931f103a20fc0aa80d501c20c8c74c86510f8a0c9c5078a5703f6034416f8a28864f05546bd824d08860c9a191c9d91af60c8a193cc1103f631fa191caa703f62b3214cc29705e60c4414c8389085240da14cc5ef0c260efc14c8bc90ca60c9c57a85ed02360cdc20d839307e24a74191833b10b50cde3d787e30f2a1b52193c6130412001c191c3f1253a22145344299877e33f467c83f10efe17146458cf3110a06044108a64851b09ec32986f310b20c9c14687e6852f0efc179829727620a6418583870f961eb4910832324ba2dbc3d181ff24ae2a9a14cc38705320a5c9d882f30b8a0eea14cc2f3052e4ec4191860d070e001c57a4297852e49743aa429785e60a5c1df83950726105c1f78b2517121b0c32982990f121e2c3cb8843066e1fd408d85ed15050a5e1c3829687cf009c0718ed2852f0bcc2e2829707770eec592883717a10eee2c982f3077e106c3d787950fc60c8c32983ba852f0bcc1df841b0f5e1e543f185c506460a5c306807f0452194c00386d515fe046c44881c701fe1b42191c75f0ecd0a5e1df82f3206e34fc20d85c50f5a1e6c14b830b24ba2dbc0ff8aa7159a2bfc11f831506c605540af8cc3160d0a5e1798d3f206e171414b8b2517a2080c50185550c190a5e188840f05e634fc1df903708361ebc3ca87e30b8a1be40f787670ca62034003914f052e1aa42bb827906460eee06486fb03bd0c8e81b83e715fe1b54019811b06460eea3b3cb8919e61d9c0ff8a650aaa2c3a0b1c21902c5216e0c08cf690b31bcc939832b1d420a6241bc2030aaa280a416c2970f5d209e0f7872a904b07bc67448239aba085a3a4c5b10e9120861048b0e903b03dc41f481181e620fa2d8c8110b621baa408c479090a121c7a84767996a080c5c4475b9ec6066c2398f548e933f0c7b046c384522c92058c0b11ade1b0a39bcb2504522d1235bc013273912b60468087004d0d1e077883e85730ae418382fb182d0ae65fb82fd196907be39281ee829300440a441ef993e1d240f7426f82ea05ac05b41ef83de0b2406586610a3e1adc527826f068e0ad2137c737149e07bc1f180cb0cc21bd4386867f0a3e1bbc39286b705920ae481b834719ce1d9c8e491c721721a3c8da80ff04de3d1215cc2f303de43c428f86e90e4a1adc1f180cb0cc21bd416491931b460d1c15c83af075236e43ad84ad161e2e240ff8cb4895b1d9c256475b97ee2a9c0ff8b34895b0fec664922b0eb50d1e1a38239083b022c0e3439985fa08fc1cc41f780f207120fad3730ef2109208cc24d0ab615640fb81f5074e0394212841d023100c62568030837b0c6c9be817100de038439a8e750379202e91586408f471e8c65c4805864204c464b46d18b761b42400c27905cd1f3e204806f03e61f3c08347fda5fa16ec08047f78dee48ac92b47f18c5e21323f7c311020d1f9e17c8b688f070c0c3c147df8ece33aa3ecc23f18111f5e26d82ac8f9f05ec2ca47cd89a6342a3c2d15f1f5a426a3b3c66d181107be3928c9f19ce2f240f78749a61a1ed20f7c305261a377438d81ef0e9217bc1b385970f0a4a74675876710aa1ec46af841a847708ec93184c08f8f024426981028f0b03a43e3442981d24df41c38a1c83df1c6c98684291bba1f349548c090b221f34182827b19d619b40f78785103a1c2c3288f7d04da1a5a3e6c3050f961eb46048ceb03df) (ReplayFast.packedGroup 6 0xc6417a8655013902ae13d83cf0b321bcc06e84411076210c42292210f1e1e2c6648679151223e45ab8b7f0456072405583f30c8213643d0866b0cd21e9418c84228a3b16645938b2b163a2c8c66486c70a5e136442788310e7e0cf4439851c8e170fdc3ae44dd89d20c9426e8573a45200c226ec71f0cee0c9491487251ae2050c0a38b29171e2a1c5c984dd0b3209ec17c83cd199219b419e8573109a16dc04884d301aa1da408d93628cef0afc103820115aa1c7c15f86768dcb0a1443a80e70b2a48240134677840e080456a832507a61b9427486768dcb49d41c24677864a48a40a1867704021d9c57d4677857e19da28cc15f0a3119de39282070fcd197e2638ae28a572d545c988a71709138604287f31ce90e8e5bd852f17050b1e26981608057138436c8d4b0cee19d4163802b1d8a1bc21b5c80727fa29c21add25127f90d16575816f02d20d9c2b2888501d21034045824d06b60d12158c6f9081e366c1ed830b01960ac41d1852a85630f6c13f830b01960a1432f82b705620dac0134285850a038c25880b92531120e26984ad0212042c0738594886b134c95a436b81ce1e9a16dc2db04860daa1c7d3dd0dca120c21a838e8d3f166c34f45ff88e247c22c8c5ff1a990f7e18d87090e560f7c2c887650e150d161a28cd28e8b41dc28b91e88e1303a420681cf061609fc1ed8889019634dc44e465f861609fc1ed8d68814301ec0504399850a4de21c2c1470da200c432f87250e12080438f83850e8a277c4ed866d1bf2213491189dd01ba271c2ef839913991d1691f865e8e130e144f9871f13ee37e44269223247e271439289f510523a64373c30f019619441bb465f870a197c1c2861d13cd0e161028709044a1b9c39282050e121c7c1058a890a1e37e44269223106e0c3c2ef818d14ee05741c24709a47e1b9e2d9812a8ba317442e686e689f32dec06e8b22885b10b4102820113ad10b64f7820b1501051e0a3870900622db41028201085a13e43878af289f348fc4eb442d96da08141008a4d15e60f4c3a292bd243a03e49f341478e121b440188147085a1c7c100859d09d213e418780cb10d20ddc19e865115ee131c0128afa90e3228c19e44f989d21c9427c93cb040221c457b48758212041c042859490e70554451487195f22bec38a8a92885b051c384923f040a10b2437cac9151a31e434d8ac48def13c452a41478e121b44018814709d21c7c27c872510de0c3c065837710d2194419e84dd10be2dc442c82890dee0f4417e922490170fec405856689bb2e3c5c984dd16f921be392871f10be2dcc5ba83fb0ace21349118b7101ba2c8234ec69d01b90a262638a8914fe166c144486d81161d5a42fc85f16e921a62db84d3012215c40848865813e07121c8c8371509051e38486d100621c940a3871f247e089443193c30f6619b41fd884d10a2488c3c980dd085e0c3c06585df06ee19443828e9905fa0e4496e8a76828f20840a3885c90c727d41058a86844b08944f9444184f60be422080dc90bf19b45b842f584f60bd492d485b90b62d6a42ec57b0afa2a1a42cc57d0af229fa384c03110b21c2242dc20d14f92166103820d057e29f241bca7101ba2a1a414c9c513c21fd44fa48218af615e45be47e784022b523dfc735069d1c260188b5b04021c223dac66d07651c5632983cf0e291e8e06582b48e2315f42bc8b008def131c5b346d197c2050e0a180310da115c604885708da32cbc10084e915451b2e29a857b098e0c5c2df86cb17291a6e29d83168c7b14bc29d8c008c4b1c94555409d813a108a18bc57b01ba131c5ac42cd8afa15e45524219840a082c539412b857e01fa08cca8b060a2aa2018c12b006208645f0811906f207d45fa84030e3e1c9490e830f1546301c6058b9917d230349bb8c0e843300c40a1cbe1141a0afc31e4031828600c462382cd102a00c418b82188c13134c0f3431798862e8433687b305f209ec42886250f261bdc60f4219859a00c491f8218859f0bf46c24219956a082c50c41818302086409a81f31c1e040a166c0310256309a0a1c03102561c7c613406b885616ec35a40318062050c03540a181424d7c41440a38e6a071a035c03102561c7c519871f00d6028c304406b8e3e01ac3044065898e324201cc2fd0c721a6a018c12b0da20de416787110f3e0554201921d061e0bcc48781190e4a35c457d93cb19ca31f41f98599039233bc5e7899919e2337432983cd04f608fc37987f509b220ec4218845207a1e943c787dd0f421e2c33482cd101e0c5c33c9217013a019401c80308e230fec2cd879f02aa100c90e8379061e243c08c87251ae21ed438887a3109e214439f879310be1f843df479f8806487485080e101ca03cc3cf47e199b61bdc5e247b58232100c90e830f0e4a0de43da86c7158e1f2e5d48c79110231ea3dfcc8115922eac4408c828f6b1c94201921d061e243c08c87a38ece33845e3888119c50b3e1678ca486bb14bc64d42cf8b661cac0fa938106f21c241648d71193a326c3c488510f26213c39f81c907f6316c6508bb10d8e19b41e6827b05f2217c161835d059d1e263d988a718c51e1629a85be8e8b0e9c74046d182561b443a28afb0e121d1420183d30e4a1084187876787f62be457b8a930cda194c1e7903d01b91d1691f8709857e2b5237dc7b315ed))) (q (q (ReplayFast.packedGroup 6 0x9ec3d0883b01ba33ba11dc32f15f505c606f84dd181d04662c5922f26fa01bc0b8856501c20cfc402823b004e062c045932881b34dc49b983a701b100be06f802f02321374018832f068a10fc1ef859b0896213424c81c909a218bc644890f18c913465ea890f1775126656f890f16150f7e1ef8ce4887f03040c8843f19e2166c22588550f624b1c1bd820d159d0d1606f84dd005e0464018832f068a31ec453884d15f207243178bcc868b00bc678411989ba3032017c0df09ba00c41978725005e046417787d1180e0d14565820d18bd0d1634f8315068a32cc5da8ad919620f1c0e482c2868b0fcc1df837b19ca159c42a820d0f621b0c96342ef89b60d4208cc0df09ba19fc018832f09a20464177857d158d0bbe2cc8c7d18d214d44188c7882330bbc2a785510afa046457083450fe22a3a08cc3f3062a0efc1bd86c302324b1c4be8a9e85df16641778499177a2ee45d784f38a6a20c224cc4990a6a324224cc27b078e32943038ebd0e4d0bbe2cc849909e614d417744f3841a0bbc54f8831153512661df82f702321262270c3bf0231134606f84dd00620cbc5fa84d1041a2a2a017c6b901221f3421e84d30dae197401744d189a2083455444dd86ce2bac142856302de05a416540df865e037a268c3bf060a303c08c8be887bf243c652434595c2229c56142d388121372163d22f0aca15640b8806f09a21654045931509750596045842482330dec3bf40df8a4e046438f8119068a1c9406f816519ba243c34f82c726fa035466d8cc910a21e4c1698bc4858f3374487869f058e336a0b2c0df02ca00c4487840307be13769be8171038a36e404583210849112e6648cec87bf048c34f81c907be0fec225852f0fa21c4c4269223144a32243178bd488971a7c0e4844b19c2048c26c80d719d9112e664884d244628946718bcd10fa31ea1efc3df0a5e33921efccf101ae136467242c7999221443c987e118e5037e0b28031121e100c1ef85af107e4c7c3928e3b01c209340458c0501be0b1c31e43df82ca301439281650062048c4878c0f07be05c422588a30c79112e603803109b2035c60643df8d3e037c2978c1317d61f443858a2481bf048c60680df180d0d1608c816500620d141ef883f1af61c9406a8af115262be4512883b0f1e2b1c17ac3f305e90f7e0b2890f0e4a2bec37d884d24460f7c5808a9501ba2c0a1efcafb0df621443c9884d244600c41ef937d01aa289454e82d316290f7e2f0884d2446289457c434582ca2a8a0ebc595020104660eb803102320d1410683df0bea112c64d43df83ae04640188345041a2fd41ef8c9b270a112e10681231946327420bc52f01bd0f7e1068c9b0062170c10683df26e20fa49b980d50392105c5d881c90062112c3c882f518b50f7e64d81c9082e0f7c5d8444ba44618bc5128c64882f32f46338bbd0de628941f9831511b50d1656a811903ae00c45518af115260fb417b875f15f104660eb8119041a1c6c1a243e78b3232721efcc5b193a18bc70d43458cce0d149be80d517ea32941fd86070e2621443c98bb105a632821a2c667006207245fa834526e64dc406a83e9194a181c389884d10a21e4c20b4345994a2fd433381c9068a213442888530ed21e4c3d583df205e02a41f380d5082f2ec431782d318c50f9e3e387ef098a0f9a1efcbb30c5e31721a2c6670f12332467041198e36075c08c937d01aa2bec18c88510f262a8c57b82d3152504660eb8ad500620efc5f88afb02320c649a5885486331bec551411985f604620ebc0c10ade0d143098aeb01d22214142815502de05a41268595018a040c08084c505e6075c1068319185232b46538c5d062a0df491d43198d3e0c641ef87f907cf16fc2c68c1487bf488420b4319818230c46338c99177a0c5409183c704520df42ab858c83af1a7c06083e703ae2b52151c5bf0b1a14bc57341d78ff2200c91087b106320f040eb83f108361ac415141d7962e2b4456083eb0041030615f84dd018216cc03f832503ad030619284dd070a48a419284dd070a17bc30984e1124a03042dc857d0a9a152c2d983df09e62b0c4e78ae108962b62270c4dd01820afc19283850b7215e42be854d0a962754107852d0c2617bc16e8b0515fa112c56444dd864a137401880c10aee48dc2bc857d09c235c40608577246e4f2c392852c89c3081c27044dd818248a426e8577246e15e42be84e1040e35c429644e19ae229fa26ec577246e0d9c41a8526888313cc51940c5818a134c04681028183030404e82bf09e61842211c53f0a6a28da060c325018200c41a28aeb02de0a1405144178d4e327218cc417152d0bbe548820d175d030617792bd018202d418c436b8b321a6a18cc13907ba13849f342ef8cee027442d422b96ca0834543409d864a02740ebd2290709050e1428482815729f410589ea813b0c942b984e9064a48a40a3814309ba0f4c33b871f1ae2027418d80ab16e2166406e84411076210442192210fb61e2c664867915122dfc11381d70a5e1364177834a815735c42cc8677164e2cac5918cc90a5e21344189223067a0dac04884d30d5235341a585910c1e12aa04ecd710e3e0c9491481470b32050c26e86f30cee14741e7827b015623bc5428b9116f62d4c0e483fb114e202c26c884d10a2214c338866f0f4a488c39987931d32) (ReplayFast.packedGroup 6 0x2b3c11483030a320df4186909a84972c641178ad083b714ec19e4013805e2dac017802700661c7c2a98859068607c4062853b067a02442db80c1038a05b40a8836b002610e41868482830b2d5419c830306fa426a019c033018a08041254033804e1c7c0178343078e2164062855327e613e44228743107648841d18653004e03040c28b7716fe14d46fc88a7067a2cc45a780910b6e10041869275038a4eec01983a502d6076c2b84185a7ee061429d852f205e0cf40548446830b2a042978a7e818b009c38f8027247e03140c281f1a67207c49f28091262506161e682e3018a13d427d818509f6072c2a980c1040214742c785191629147604884d32752085a28ccacf07362aaa27dc553004e00bc18688690b3a080419e84fb162a2c042a78c7889f70c0c18b915d06fa2b3a27ac3cd05c6154c1008b19160a153c56843cd85c6154c9e580c5004e00bc1e6919306d610e61e3822909ea10e427d8b5511022cb227dc1c904520f1c1be839b166e0cdc59844f5950a29cc27d8a76879b4f2c200830d24ea21a41cf833d1a920dac2cd856f078e08a41e68439971e2dec5a9837d066d0f3618b830316aa0df48ae436b97262a245bf8b57024608ba171c0270aa64f2c06082e308720dac36883cd0e2a080455e43cd84022b021b5c59d061a21a427a42e38aa64f2c013802f01822d245a38b4b0bb213e42cd883b062e488459e851d061a21a2151c59b10620cf2062c027247e154c013802f01820dac1e685190e3e4f2c15182010b3a03145828b010e2a15cc1718aa4818b289441d876d0aae16dc048811b038a105c0aa816b161a1ee40a880d50189155e2ce857315ed0a8e10093cb16322c5458182a30b6e024426981c502d617940a8857100a2013c186882309450a8e1fe83ff0b3a2bb4263883105462aac3fc830d24ea1db4910839f07423ebc2b380d50cca40ea28cc027005e03042ab871f0a31163e2ce886f0a9e2c042bac31715c9153e51286af10821e5c06b45198a9e08042ce886f0ae62c5c5808519161115ce18b833c8a9f08045858acf1632146458143cd804e1c7c1e644f584022adc55e869b15650f361b593cb004e03041e68439040216745608ab7157a1c5434d86d115660b8e186809105c615c221cc201157d0f3606082010a9d0dae013871f087200bc060836b067a16dc04881c502d60f340a8444797062e1c2b88cc9061a2cca1e6c5b7009e014404884d309464d9c10b436b805e0dac9fb857316e50dae9e5802f018229d45a18b4916820dac1e684d909f216dc26980911076210408d81c50fba1f6c27a81550866111c4074439804e00bc060855706d60cf438f84388ae715bc18b857288734fdc9e5856f08722e3c2b9cb8316f614ae091841688734fdc18b84c7087214aa2b7ca8514fe1a6c543436b96862d245a08b4706d62cf22abc5b701224eec0e281110325154e39280268a9f2b0455b8ab90a322aba27dc66d101513de2cc859d16bd035e1e3822901ad12661c386d487f70fac9ff433984522d2206bc37d0671009e1fd930d0aaa035c655802f0b1e17b4096811b019e03242c980c109ee328c64d8499184e1abc51288410fb6153c2de84fb0866507425d84b1095e009c331808500ee17f4252855180ca32822a7c3fb0aaa035c64d802f0b1e18ec2b9833c89331314269833d0c76126227bc0d7005e0fec2c7877b074217b409680cf261a03242aa87c70a9e0cf42628499194618ec64d40d7840e00bc59083fb005e1554986820710421dec1d083bd0bda04b408d80cf0192030406b855109f22dac42087db167e1abc2ab85530b6a13da2abc02f07f6155406785ed025a19645b580c90aae15bc19e457387f6033c2f6812d0cb203242b7c3110ae1155e34d8b708aa3081c5b940d7805e081c41080c10f8e153c19e84c516e613e442287ab16d614ec2c6855301ae2cfa2a7d3790eae040a2a6c85f165d13e606080dd0e0613e43578b468a970ff41fc8bfa8a7f04440a8452d8c721a72293c16b100914765a38b4b0f661b42171c5e50389074e0e982e2848b136c12244dd805e2c82268c02f01822cfa24cc0c1185230bc616869b1739112e0a881d126c910fe75f8407052e009a1b2c365040e083453a43fb805e0fce1b283df840e216a1b2cad5068b080442d4343805e030459f820115690bbe6e5927885c7162c2ba84b105950b4e171834324f108ee83c92010a2647ba06fc13f0886142a017c02f263e20fc070824d0116037c20885af1c76157a0b8c535062d046644282d2805f030406f811902e2036463a823b065e030406f84dd00620464017817101b233941fd87d10ace21345e392230c5e03740e48b088477037c06c817109ba301a06cc2ef09a603620b8c23b02e2030406f84dd0062046401783cb065e0d141b280df0dfe030408c87ca86cb037c19780c109ba04640178031079605c411d8345039216642bd8315114e2134911862f100e1c1435486510f9a0f7c29a873b06fa0d921efcbbf10622f2a1a2c5990a1e15ec2f0884d10a6488c3d587050e06194435487cd15ee197c06e8785152108ee06f832f0182137408c802f00620f2c0b88aa30d9216642bd884d2446201c38286a90ca21f3460586530d962e5a0b8c0c101be046463e80df01820464017817109ba00c411d8bcf07e60c540e483cb0de6)) (q (ReplayFast.packedGroup 6 0x229c3638369109a08f4400873285bf05cc18683670aca1564575828500de43440bd82df07421654221883324aa130213cc2c906720b340e483cb0af600941a28a3314aa283437b884d2446037438289fd0ca20f5418785df01960adc511827925090d160128a50859b00944e942c9804a0b3416480250e4a294a1a1c0e9061a1f3a19cc02509bd027601285b300fe29d404e814683031dec1ce85ed0192060219bc20b041e2b5218cc205041e2d92177c20510c50b8e0128a32813b002404e42d7828e019410089ca85a7009430e42d193da081c51a42cda61a294a164c02508810b1e51e820713e90a8e4f0820713f10a864ee820d14790a262d7840a82ef105c52541738bbe1afa098ca37041a275a07bca21114e292206cc9c9041a2822032c14700622792012c0250402004c013830f07aa10841d480cb056e19441f487250e3e49d495f802516e63a6441d92210a9a159c5ba405f83820714042818a80ab032c02f4027804e080401240278512004c06580d90616073c0138325054203dc032883f263e17d4208881d10220384072824d00aa05840988ca080cb019422740f788124df46dc80f706420b1a02fc09109a610f402f8435097a1b5c35985e680cb0094106806482cb181c65240d9802603641f2828881b303641448013004e20fc98f85f50e3603840728169049a02dc045810b05420592098cc9b07ce00940ea8123026205dc20b8c9482cb0f9c262855f194605944578c9a81b30a2400980cb004a075401383250ae2018c06c869f05422fd46528013004a0754013832500c603642be8c91194205cc418416586ba327206cc35126e60364271816485130a240124173992214d464e40d986a24dc49b985ad01b205cc2ad856b09c60e741d480e5089602dc9a342a1841a0092144c20d16b5098e18780cb0ae106fe3038bf482e705cc0df41db849a0ec2089c3bf05f64792016ce0702010096009802d00362bdc0168013004a006e187870f0c5a0ea400d4025804a0c941318013005a177c1ea830f257e1c7c089828903b62b44567866d019615ec1e583770ca21a620edc013005a098c012832507aa0c3c95f871f02260a2457d9257109e1e740ed4289861e2a1c42e8a890bb2032c3d9837719962132089c2a11545009601682a10da20a241508013004e098c01683d5061e1c7c21083a9019615c415b86510cbe167436882c90af60094089833d0a6a0a8c57d4025804a2b02164c02516310a26009802707aa0c3c53a921d0e3e032c1d3857121aa0a2453d42a18026002401642638e4a00b20edc31507f20df411f93ab05a1074e42387b1004105de263863a827f1be42d584db198605b40bb80df83a60b2a016c01324ba2b54009925d07be004c92e802d0196073c01381db064a20fc98f84111af60384126808b00aa2b54009925d004e0f941318af680ab04fc22180df00aa0bbc16982a084c72a8c17f8af1271e2b1a112c26304490a761e48336852315fc8e5401b861e0f5a006c01b0019095e1df83fa84ab002c14e424b87de152a117c88506f108ae2ce87c083a31b445f24147864a0e12089c325028d008e0e88112801b008c00641db805a054e37f844e805b00b4098c20d194608341a280658e36004c33080cb07c61bd428f857d0b660b5c374822f02a63284333806517ea04c42df93f50b1a4faa0a9c17326e609542d693590382038408a41318ff248843d98ca4805b00b457c8131040e2b52098c013026229f40ed85790026032c1f186610dea054c38d8711059a2c1408c83190ed6092a0edc0130cc2032c1f186f502a61c6c1158119045e076c57b422f812216dc3e381c5022206f20edc41d0cbe16fc12b822f0df621543d8824b0a762b4c0ed8c6884972b5c0ed8ac8845f2a9429d8aa084571fe491080130cc2032c1f186f50e3604641158319162d08ae40187b10ff2488418c822b15c1076e1df81da84570efc5568ad103b70bfc1fd4131804e0d92016c013064a009c1648adf040e08aa013c3e50061004e016801304021372009c02d004e004c3518a92805b009c009802d0e4a02440e285b70262076a10bc401061a4a4493a41db89a610f40fd84a300f61652017c639178500b60ed802f0402009c00986a315c6004c06082b3004e004c351802f0aa603041178af703960c0c26386390d3a2c64171802d03e219b458586250a6a085a117cabd157e2acc18184c70a5905c62cc8170805f00bc0edc71f004d061636681c4805f00bc5b881db004e0c342a984d10182031410b85bd01820314268802f0452029c12583030a6a18e434e8b8503e2061210bc30d04520c0c85141db805e009c00986a309a2154c0ed885d0182031410b85bd0452029c117824b89a60cf2117c535060618e434e8a87166e2e140e4839b03e22d5210bc22f08c602440e28229042e42cc7848d6304ee0004871422f8b360cf41518317166d076e5448b39172600ce17c8326802700cc00981db04022a4a0edc01309b905460a88f91052a3e120a8d0e50522461a062cfb50b76071a024c865038d004e0098033a47e009a009c033002608045784033818a15e400980330686009c01780c10e3e07c42a981db0b6e228c08d815502da0544024804f0402092c63c822f1629092e04885790396092c17180dd0e2a20ec3b687b901aa04041868aa285c7) (q (ReplayFast.packedGroup 6 0x5400b889903fe2dd200bc01702ee00520becdf90d9105de44c81ff1642032c2f58651167e2dcc74c83f103a502f62c1812309b202f200bc015002e33bc81483c3181604642148c78802f00540ff8b70802b22645798a7d156a005c57d8763152613542c385c10aca032c0a9830b0bd61b942b88015148e149c563401795ee2bec2d083ef002e2a8a0b8c28d000d01de03b935e82a7161c3a9414f80262e8c5ec8a2517a105360098ba317b217145e841478e9216c40a386eb08fa477a0a3c48927c104c600992e9176d04ae00987368243004c66040cd99aa0dda05dc0cd07c2486c0ee80bb0a3502f635780bc823f11742858563096a1702089c3eb01ef1abc40640d980260f2c5d68bd117b61abc2bf80d881bb39b4943836281b338dc38140c180263102058cbe7114e2fea055c01319b102760098bc88113004c38f8c9e80cb004c63b406180262dba018c0130061013e0098ce8802f19b400b87128073004c604403184522eb2013c01319d5009664f801380260834107802513a6009c0128013041e081c15f803100ca04ac4f24031804e0094009820f040e047c01c803124ba009c0128013041e283452689fd05ee058c9c28a4b271e288a01cc0250c3a004a018d30d004a004c1078a52804f0094009820f040e10542d980f713e601fc15f930d019217b492e89e50236013c151401790aa1ec4089401380260094013820b002e03dc06c4017804a009c0ea82c88027009c1058025141a00c40128027041603dc01c8a4d270a005c0ea82d7039213c44268013145618bc502401380620094013820b002600e40ea82d707a207241ad89fc8073022440a8031804a009c0ea8225004a009c0ea8031085a080410589e30112005c16b814700261ecc42692231d32201c51287f50ca21aa44f6842f280a136c2c585048063009c100820b004a278c00b81d505ae004c1e8857d0a5608944f687b30062213419e92230c11005e00b8025004e082c0ea863301ee298c9c28a2f147e100c50982d700260f440e48a6d0cfe0d6c3678a07061e018416740318b3213ca009c027004a082c0ea8013006217bc07b81310e4a2982009c027004a082c01c8089013a1c94009409d81ee005c2ef8725145a29bc5088a6b14c2172406a84be8113009c10582e280730754018c5b300fe1c941774027829a00940a9814f0062009c55a80090181009e01889d3007217bc57981210a66009c44d8ac7002e05cc20e86ff06860b7c2698b010aea2a5201cc9d3040a02aa018c57b13a6081401c8031013900e655189d302fa009c04483cb028e15ec37d884d2446289438187050d52194401c8af3068a05c458080dd152900e637d88510e82032ca0290411b961f14a0584c509a62c04572866d0071022609081770a662a8c00b841d079615ec05886fb106216fc4268ae301122bc20bec3cb13a6081410c80171512166c2bd86ff150a332442692230e0a1b9c1c841718b161f5a0a9d23f029d05461be86ba829f053400b8152829b053457c8725029a0094308414da47e4c34651412b8bde286a090c53701ed047e4f580d98bde2932058c7f92442082c37d40a182c60602044c4c50769009e57d8017802e0224013871f0b6600940954027802e009c044c6130061009e0128017004e081c10789e4804f009400b871f1676081450a4017804e005c38f8336804f005c38f86f90112073c2d7883f004e0d9c07b80d902621b642ea871b270a0b3419482a10162028410682ff139a4e3c4ea40a18142287a058c64d095e4d14315867c81430c544e782a1064a048451a814d01621abc846902d06b23ffa013c71f004d022600b871f07e5005e00b80250192083c2f6930d24ba02242d78367263e03dc41f81830222014452686d90baa0c8c0de8dcb076e148a044c2d3002d013e01282c7082e05c416881fb0679005e19280250192164c02785ab0db2005c044846106ce4c7c41f85d524ba17b40be83230fd206f426083b72689005e36c85ab039a1be426d864d0a4612bc2588545002e047c31590b50991022638f861905c5013e2c980c9004a0734192871f0b660c5c2d7841108c2107c1b3931f107e38ec92e88970bda0284088814f031e1fa4021804f0512022419184e5037a5074325881d0cfa05441aa838f175d0c5e06480250e3e13dc1ae871b063249740fd833d0aa2108c2bd85bf0ff6488c36e820516c60c5c58f41fb89a607ea1aec0250e3e4c342f6811b06320d741028b5f082e2d721aec2d1082e28da18cc31914790d6e07b86f301ba09ec41d9033149a4e1451140138026294a1a8d2fd1f6a077a1a2c4031ed90ce63bd807e85df0bbc31a8862859b20bc105820f15b90b2610080aa82431b8c090820b156107ce22d8fa700ee07ca090c11d02422b5a156d38308b601dc0804279974e08a460e417781ee082c57b40f7804a03dc0188a190e12030207bc025059203dc13c841f0bda046c0bb4279867203dc012867281ef03dc91f8153059103de19c82c907961bfc37983250b32009416681c90a5609e4074836715d6158c2ac834505c60c340b9839506a203dc4fe82ad144503de2bd802514b6281c0b880f6855b38dc06e40f7855a3ae435489fb06b603da1a8c1730dfe00941a182df09a627fc0b88a42868b2bac0aa80e9081a28ec5368a59061a0b7c515831507ee) (ReplayFast.packedGroup 6 0x602109c1ed061e00920f9c81b038907b6185806300aa02cc0ebc4d5019615b426781030d6e291a0e0c44f051a0fe41c841bf830200920b2c1ff02ed05060df816517f501560e0814101a2135402a413b83fe2a8a02ac1c1028203442c2830b0e3a19fc03181c502aa04ec18782f3260a4b9c2e081cd0ac6165c3918ca303ae09bc08180d500aa15b426784950ca24e4428182210de207b45b18cbb15ba2fe41a986070b061a620f6c63716b607b43b7877324461d0474c8697037e2b820f6c24b03d9075e185897b0196040a0e0c063038d04be39181ee80c7075c09780f301f203fc0428117050207cc0c581c100c617aa0f9c0f901fe04bc048808b03e6291c26741f381f217ac09741178aba084a031c2a9053e024403180f301f2022c185830f03e615742b0828110da093408b41f385520a7c0488063025e03cc07c80ff06160c3c97385c10aca15a4140886d022f05ac08b841283af1c74097c0d107b603cc07f80910116021405f812f063a0d2486a886083a30c1c18182d0816f02dc2fb413d827a0b4417f843881d307cc0e880d10a5a03a40598aeb00de100c352842080df2bac074806f02f6075c03783670aca1564074840321a20e84049903b05ce0104023873d103e1b4c26041f38a5a100c0e880d10242136433f8305071e0ebc8bc918f03e617248c4848b090a3ccc07a9182871f19fc26c80d1071e0ebe17e8038871f463c2399188860b19fc26c852d0806074406880b30dde10841ea80391f5a0bf48549189232a458c19881b706b507e6104844083a307bc2968403247e487427c81d102ee013c440802683a30c3c04e4197841208920b7c02502d308941048176827b0be4182828c81672264059871f263e05a441f80e110da071c09bc83f01c2065c2fa813d023304dc10040b3913207bc059890f0e5502ce090852f080607cc08c83d3243a1e7c187816902de03e4079850d10da07e42958565016505be3cf816902de100c90e830f07a6071c09e8735084a07e42ac85650b2a4a641d781d10696399473441d18dde140c1c74119913214bc08c80d1257e0e841ea80d10806031435e84d90cfe0dbc0e882fd22c642a4129910a83a310e43c181d08a5f2264296c1ef0e5514ae73a81c68a431bbc9f4448d891a5044796448d891a120423a91688243226409043eb8ca60f3c1f583050706453a28fc5a910cd14762c384d526051466329809c85af07bc16b450b81da0122282cdfd03ee4c9a280c57f054513ee91f8176875b310c19b83ad06a90b6e16d82f089f30c3401c44f789ba1a6227ac5cd1d1105760ac815d16a513ce10c836503fe10a2278c28d047e0fda272c5010bc61a3434a9212853b0df414e431f863e4e9a271c0852555138624e80470889004e009880889bf004c96f44dd80264aea26cc0130fbd134600987d88573004c15c40d1802603420f7c01303dd133600987588993004c4d044c780264e82262c0130a4112fe0098d4e896b004c81b44b180264e4a257c013191d120e0098dec88c3004c725444f802634fa093c013024d112e0098bec888f004c6424443802627c2220c013140510e60098b9a886b004c59a442f8026283a216c013183110a60098b108847004c2a1441d8026151a20bc0130999103600985408817004c2a4440980262b321fdc01318450fde0098c6087e7004c64643e980262de21f3c01314ad0f960098c7e87c7004c65443df802630421ebc01319e90f360098cf6878f004c5e943c18026337a1dfc01317010ede0098b06876b004c65743b1802633e21d2c01315050e8e0098b508737004c5a2439180262d821c2c01317110dae0098a3886cb004c65b435d80262e8a1adc01314390d560098c4a868b004c6294343802630aa19bc01318ad0ca60098c58864b004c52e4319802628a218bc01314d10bde0098a6485df004c4ec42e38026299a16fc01317590b5e0098bd885a7004c59242d180262eda167c01317a10b360098ada8597004c58942c980262ba2163c01315750a8e0098afe8543004c553428d80262fda12bc013161d08960098a4e8433004c5c54215802633f2107c01319fd08360098c1a8417004c5ed411f8b0a17ac0c5811e83d742cc0f590ae840f2b741018a84825316940944205873a0852100c1cd004903760af876d0f3603720edc0131a7e076c1bd81ff16a1076e009800712c5073600981bd002a1d520dec013002a07bc6748013039a00540de8c4100264c7c309883f01c2076c04580d50b5e104471d8d7b01a2004c5f6855f060e40dc2e28dcd1b0107760098bd3173637e45ed41d380262e045c68df9166907360098015104d06f600a818f8026339a0c0c01702ef004c57a41758026209200bc1ff00c1005638e8723002a05d40bb8181031e005c44c8b92802f0c1432987f51082210c42387970f161ec444c8b4b04ae2d5c0de8285002e2dfc1c381230da906f618281c90782187c0b88b38831f00540ff8174830307fc44c8b9082ef00540ba818102ee07fc0c78305188a13845b9811918f5063e1f880070fea20ec91088a7070e2cfc08c8c1e830307fc44c8b7082eb2bec5798175113229f20bac3f115ee0c1455a84e102ea0a1457c8ac7002e1d7c578417595f22a8c329888e802f135429392f900be158c0ba82ca802b005400b817783fe22645b640178e46))))) (q (q (q (ReplayFast.packedGroup 6 0x33402a921d0bbe08b40c7811d0d6a1bbc9f483a704620f5486a82630c7e20e40f98001075e123208ec05525ea032c08040cd823a03341ea92750bbe01546f4843b0d69002e005810a823b204c1d4805507aa215a066c81307520f5402a808b01960332072c0c104520272070c409047e0a82018c03107f501f61ce82ec80df137c060406380c60394070819b1ead00be0b390a480131ca4004400b8a160422004c30d0f92002403782dd061a002c376806b06da1b840a181750d8a10042108aeb005e263c0a5811d074a095c1db830302b2414a017c06b06da1b140fc80c5038a024403e833d005e13140f583b0805f00bc31c83c720ca469c28991ba8297110c13082f6823b06540fe817b131e04ac1c2811d0606052c84d41438db601ba04cc17106b9002e0058885061a100421083a1029e0ef4004862d02ea01bc36282dd0dbe1b6c37086ed018a07e410a809905a6050c1c24215818a082c10a814380d600bc1b688708133221425883fd117e21349118a2501322a4c15182570a4e00bc0a182c88133488c51286f304361da415e8583100e3a64195833306621aac356873303b20a14321809901520a3c13e8571078e0b3c213833d08be062c2248fe683f3310c163839b06ba087c194400b861a0024200862d02ea01bc36282dd0db6131c00581f904c20e2c0bd426185de110418b821f84c21fd20fcc39b0716110a0a5c28b24c63eb47da92fd0466052c7ba82952005079e8c68685231d07766218229164d01be18684070c5a01bc394817680df01bc394818e80df0c340379275074240ec06a8407073e0dcc0aa883307b200240ee81e703f21ee43b792230fea1ca404e41f98e520a7a0f3c72900c10776394804e837b0d6c17184410cf60bda0b8c3370ca6310a037c30d0cca101c31682dd24ea0e7c1de83d907aa0dc41b982e50ffa0a143948171072a06f430987cf09a601ba0dec98f037a0bbc17182f70886160c32986990e3e0c5a0dec17b04520e2ca078fe30606047412b417b873607f416341718bca0a5c436810082c7058c0b890a704e643b20b8c26d04ca46320b1d161238a09a485b414f880e30f20a5d161238a09a413a90b7008a3d0a09ec2e1033104de011821881e303c483991a503463d5a078c0f120be069479d40f1834e06e477c40b387060e241fd40a186860d941f1837f07ed025e1bf84088047025c0118209044a002c05981370a59008e0bb82bf0016008c0a5813d03de053c0b880a1088210e4168835d07da0e24104814d02c62a4a050c00b004a05ec0ba865302e2002c0a78023029604f40de938501e20fec1f5857f01420d52078d38508960e240b985c507be028607880a082f705d432981710016053c011814b027a0dac217835b270a0fb413d8799063105c60a7800b03de17d4395414f82ea05ec0058023029604f40a7820102e206f41468343064e0b320dec65304120a84163838902e70fb413d882d043d05c61e7842f05de0d6c1b583ed039205c20a7c17502f6194c0a7800b0046052c09e81ef065e17b498f818311920a241918173044905ee0a7800b0046052c09e81ef08720b441ae83ed02f60cbc20f8441071205320bdc2d1037a07e4549417381a205cc802818300863cc40da918682e703440d69186829f002c2964137826e16da0a5c00b004a0154065814b032e49740bb414b8ae202ca074c38706b5025e00580248047002c0f786130e55002e0f7804f012e1c7c0058023054e05cc04e40238e3e13e407485df087205ec575400b8e3e03a491f840303de0af415393850bbe0774549928f109a0f4491184d30e061aa40f3814f07a60c6c63883791db20d2c6a6814b0016173c0114097a47e025c0bb42a789f6025c01c867f09ba0274032805505fa0dbc268910a812f025c1538064812f0aa401c8097107e03549b0878f05e9025e01c827b05f20f4426e8027012e4d82154c5ef0c260f049bb8026854f0a9c27c80390c262bac074817b82f6050a153d38507821fd441d92211bf20a7e38f802683db024426b810a839f418479e81a52361066e072846f1ec9039603180e1090a11b47ac40e18912121c2ff40638eb6066c245847523d501560f680d107b60154187833906160a7c0f680d10b5e20fc07281cf0822038403183db068e0eec27f8811102e10c442586ef1e390a7e0f6830f0a5907b602a830f187607b444c826e82a713540a9428183fa2b52137d3a314fa080c56a412182420cf212ac54d04060502126c24d036e067c83e424da37e0684833424b8ab61dda109ca470bd507b644c81ec840f44c48a585172099001600291ae83db0c3c02a872e83af081c10481fd16c5018e46a825480ab0154125821303ae018c18581c509ae161c06587c7260625ea02ac05507b6084c0eb84d700c60c2c18d81c504de040c0f6856d054e23b41a540bd99661ed45af405584261474109871d18760c2c18781cd028209340eb830f0426135c3918c3b039a328c38e824b022e0154065856d24e2194421980bd16b6309c64d8ad50b86160434c40bd986232b457080bd1449093618782131876073464e424b9132084e0f781d7061e084c2db81370e55084e1098060844308f411f84a70745084e18780d10e1e059401241ed9aba4f3425441d783da0c2c0318055031e22640eb41ed83da034438782130166) (ReplayFast.packedGroup 6 0x154068821d004600ac2bf8705107648840f282d105a6495c38f820a83cb0594093802303ca11841fc871f0721079609380d100aa08740b2802b004a15fc38282bd0e3e137481e416581a2008c0c04127824e008c0304127824e03440b2412789f20092068c2bf01a100ae06880550056004c0f284f9031e049c6b880d1124a07d210ec3d1079e2a4a0fac18f004601840bb81fd0449079601580d100aa08746b881e503ea0882015c02b031e008c0688055044e35c41f184e904e9089e015821d831e008c134818f004609b2015c71f09f203441e9818f004607bc02a8461024e24943608d7109620874113834b062608ac107820b00560b2a115c22b045e10a2115c22b05a622041d2422b896208ac4c783cf0585049e01181ef07ae0b3c1f483cd0e2a48fc093421d843a2a4c21483a5059619e43c39256843b0874117c21903fa0b8a10ec21d131d065e117819684eb0fa40ff82a284430a8c1f181ff07d10196012838100c9038627880e103fe088421a426984d20f9a136c0d1124a01fa134c3e304060fa2131d17f022645da102c3a924660812130d0e3219e037c8624257997632c46218b630d76318a109c213016d091e06185630b0e02dc2f587070ec109168b7917701be4612111d16d027245a20bcc4db08b900de01b81790182005c894916f04a243120fcd1052202037c87f41e388c610720f0c463082d077e231843683b7118c20641cf88c6102a0e6c46308a1072e23192da8383118c9614121890204820d3c6390241061e23f812082d311f4090416788f604820b0c4870241052629c8120827f11dc090413d88ea048209cc4730241048e2388120822b11bc090411388da0482087c46b024103de234812081bf119c09040c788ca0482060c485024102ee0d381f8805f43bc01740b789aa133a059c47b048d02ae02a80b6814310540e6408980aa1e8a01cc60109c100b60088160803b328465283b316b5006e00e814880271c74009401788f20482009c71f014a006c03f81f10e3e006c052807f0e3e00940098245014a006c0ba818f002e00b40ff8038805b113c1d2840906f600b200bc017018100e601c81da805b07fc016403980720e8a016c5db0545009e1a183f707c61154166401b82ea004c20780a5002e034438f801b004e022406480cf0bda1dec09683a10cb200b2044c18f03de022492e80a10166030422780ab05be03dc1f240ab86fe02aa059c0a106b611041f38113063102860598166811302841b540279a9619d42d586d90aaa4c442a2928d05d1006e0098d4b0b56103c00b80d10db2061c09e801b02fe009c1728371073e1dea013c5dd0202041c19693450a464a642ad84ad022a077a00dc40f06e60e7c19085dd0a36078a009c1ef009e006c00b80d10b561b64013871900260f8406380d30506156c1a04013802e037c0c7810f01760294044801302460bfc0ff82c703c20a8a091c1ff0541009e00b801b004e037c8c98089014a1c7c09141278afe160c151412387520f1400980d1096a0ae4143841b0f5e488c06582050ca24d0474c8500821f009c8c9806481bf04fc01340bb814a018201cc0a5002e0e6c1bd83150db20fa4148908d023602ec1d240278e3e029400d925d00fd006e05281ef002e1c7c01c9193096a070400d81390322037c21680270872453c329818e81bf005c0f7801b032204e438f80a50072464c0e084b50b561b6437c841b0f5e488c04e810f01be0eb2087c27b0e3e02948c981c1002e12d420d87ad021e07bc06881230432049c1f981cb1bfe40ca091c143031d006e38f80a50072464c0e081ef002e0d941fb8391051a0b441a181cb062a006c0c740398e3e0ae400b80d100720dac0988123067500e6052801700720e6c101835a8073029438f81ef009e00e415c818f070e050c111413986020bec21c4017839e005c38e813902d1088e220820305a505a62658168839f1c7404440178e3e1c7400b802480570f4437988db0fe9005e38e871f0bea04e40158223031e079400b840905420bfc6f9816d1ab504e638e871f031e008c0e78139037d073e38e81cf031e1c7c06641cf8e3a1c7c0c7802307ba0ce20b9c173039d05b602a831081bf136c2a2931102da037a118c2a50a26144482e421fa0aa0a9428a917a831304440c486e125e1086e8c281b722bd079e27285e30436079a10ec2990cf1086e2f186890d1e464210ac09f113d07e68e391b30d1a457a0d1c5f10372068c82b417382e606e42fc41f38a9a05643e840498092042a0a3c147095604820f5d05720ee1a3483e41a783d6069c8ad41eb8d2a1a2c8da41a78d12458a0cdc68d0d2a471a0b9cf61034e3bea0b8c729176103a609180e906d5059e18c837b06b5053e2e88d9480c712a403181208297129410e81208287194c0b94123871a0e2c1a1406f80de0bbc1ad812307cd04765af81fd15b103ee0ab8064819b008c03f40bfa0520296011818e804f160c150857f0aaa0f7a00dc2fd07961bcc13d82292759000600080cd045a177c04292a10122022c02a921d080a0ea41d383d50cfe006c07d80f5056e4de405f87350ef20d3418f8507055a1bbc27e401b8002022c02a80cd243a0e9c20281ef046202441ea90d5088a08b426e80850752395c00d80cb056e041c32880eb014a12ec2bb8177009e009c39880608003)) (q (ReplayFast.packedGroup 6 0x18a010c01d017e07941048b5a803f1c74015401d803a00ac016871d14aa007c1f884d5019215b452886510bda046c15f805513fa008450c402d817e00744f5801d13a607fc00fc1e51466007601584d500aa1c7408b802d057e044400f80e7014602a407780b9003a06e40b2812f038a071c2f2811b0e6a01ec03c80630dde355c9f482f10cca04b41fe8cd1109a21543b487b101623c3402a8a9305e604ec0b881e501ae2b720b8c19711f504ee63c8653159d04b60f28f0d025a32ec0ff8b16825b015406b81ff1526194c58c40d78056079402a81710ca6328a058c1e500aa49340ff81d90b06328a00ec02b09aa1c74088801f014612dc0a385fd00aa1bbca0b86370ca203bc05480e70b0e4c0c05f81e505e604bc06b81c527d2355c92988490bca0bc400e884d0fc6488c058812d154502c60ff8e99194500760f281c7023602fc02a82f3003a04ec058401d825a1e343a1801d032e07345798af702fa2bea096c12d053600760a0801c825b07d45e540b181623272051c111003e0794051401f8056135408b858701f20244045801e822301546b840e783ca0444051c16d00561354081828501ce028a088c0bf0152014402a8197038e046c088802b0e3a02fc17987690f5e07142f2853d08360e045a64111839a29f2028c0bf03ca2d6a016c02b0b0e135498181e500a20244016816d022217b4064812d0cb21f1a088c051012200ac26a85872606035c21e802b00a202442c384d5260600b40e2853f038d035e251937f00f60712028c0d7039e00ac26a81170b0e07940b686ed050a07140e381110bca10fc02884ba8223035c0e7802b09aa07140e381110b0e4c0c63680a103ca1c8c651805502e21bbc38e816d022e059405f819301ce01e49dd810311c212dc786865303ab318c621837d04ad073e01580bf03ca03cc07c808b010a05b410983990dda1bbc21f805f0316016206bc02b0b0e13549818c6d0142092c0f28055039e03cc07c85fb01160214001816d0ada084c1cc865110da062c29386fd048e09e4354860519461c0442087971762035c61341cf8056161c26a930300c63e9c0e241cd83b207fc2c08b6a8397072c7ad8f6701be3d4a0e5c1cb23c204f48ec41cb8242043c8f941c38b763e740a78f8883831c8c01540bf817e06e60f2816c832f0f0c2e9418181da08520bdc1e512ed049e0bb8127032e0602093c177041208940509385030103ee012816f1af6060204bc1fd00c1008e01180fb00c101be0c781b900de049c04b82a303fa008c5b54127804605ea04bc127012e10a2093c18f03fa008c093837f074501be037831907ce0d6c15582e283731c940b741838e5208920bfca550e3a0892010c0210f5e1f8c3ca849881cb3cb4087916c816704f406f8f28815f091411180f7030e45d204aca5f1402020e1818229006901de072803480e7186c346807680d308ec3a285150a2241c202dc52124390166a0193e30df900ee41e8d55056900d601d8f01213600d413b90a4806b00ec78080592062016c85181a50dda42ac98784c9213e01a40f1848f0fda42743a68035010501a6851803b1e02016481881a50dda42ac264909f21364c4c45b405980763c0485180590372426a02cc03b1e02016484f90a300e64294264824e80b3428c01d8f01036a428c01d8f0100d242740908073214a124c08590a300763c04034909d024200d404a81cf00763c0401a90a3024213b47f0809f1f5201640414095a14600ec7808069213a048403990a5092601ec3a5929503c6143c9bf407783c2072a034c073214a00ec78090a300d204f440d909e80d300ec7808069210a097c84d406980e64294247909f00763c0485180690f6e0882039c03b1e0209dc84d403b807601a603490a28077084401d8491213e1274852861500e6428c0f187e525820702033c24103b500ee1178211214600ec7bd809101da000c0338069836e426a033c129044900ee8518211213a00ec11780a704d23f840548073020e01dc84f84a1043a01a481880670342089a034c211043a0244021803b00e6044400c8659012a4f348428069039a1f0c936875103be02bc27381d51cc101de054822f020e084404880872146427401d80a704d23f840218073092e429495c80b30f7600bc347929500ee18ac85381e325164cb40d081830cb240c40bf928080e708bc05382112146143c001808d012203b47bd822b213a00ec1348fe100e640c4289909f092e4d9c03b90a5210a00bc30b81c284d313b40d681cf839e090693081de84570844851849d0922429484f85110a2642ac81887b704564212117c4d30423426c851822f213e04e485280df213a180437690ab0226029c10890850c4201a41ac8269048203d43ff87171f5109a6851822f213e04e485280df213a1bb485585110072139c3be9295036e108a127c6ed215508be038929b214a08bc053832d2152428c0c3909d0966429c341818f045e1354053422fa146005c060909d08a64292115c637047a10aa113d35d03c5078696881e084431324855421d8c361884854824f210907de9c186a1021107d65e787b516410796394802a800b182c00291a50a2e470a002c5130009059606d82d9055e497a09bcd2303ee4a82093c1ef026e063a068c3f30fee083a015c1ef009e063c015865300aa0272015c165024e) (ReplayFast.packedGroup 6 0x284098402380aa1c7c02a804b00760b54006921d0802008c000804500624c2c2f4805d030500c6018804b00760b5402a800d243a0e9c01183db0dde0d34376840112ee000422680a5093e021c9408529030612fc33f818f001a09340f5868d036e4182018c04b00760b5402a800d243a0e9c01183db0dde0d34376897700021134052805b010e4a04294803080b70154006804b00760b54376897700460004226804501264ab4985845700610156025803b05aa015402d84a70a59016e01180a5001a14b424182b10572004c08240558096008c05280fd037d00ee02a802300760f54025800d1026032c10240558076003402d403b80464974025800d0a5a05bc0488013089a00ec15c8201006a376402a403b801a09fc20782e701da00ea02ec4dd049900fe0c7800d078e020c1a24031801a023c07984468047012c7ce800d00fe02d401f86ed00ce00d4377871f22ce45748b2802300b602c402e80310d8e023c0dd9003066a13bc1a2817906a901761ff921f21a1008e0068e291c4e012c7ce803502ee0294011819900ba03e40fe812a8047012c0c7800d00da414c0478023063101b6052806d031a4a041a7817900dd019e0c782fd007e01fc0258f9d001a07bc03380a9216e17f494186630606192466784388153063c17e800d0d26029c18180f50cae10e2033c18f05fa012c006806705261a4c21c8251222a03d432b4067831e0bf400681ef0606094421c911b080217f4087403f816a01fc01f871f04ca012c7ce81ef00ce024405f8ec9015102fe0258f9d031e1a1c12c8fd72129019e0c780a50606263a01fc04b1f3a00340f78035017e17f427a863f0096127424b800d0dde1bb4129910121fe4414886910f0a2200fc2758066817f012c7ce800d006a01fc0f780bf04a61bbc886833101320f4c9f48420817f012c7ce800d006a094c88440b5a47e01fe02580a5001a01ec092852d002601fc05a80bf020b12fc0c69052817f012c03f8f9d0dde4db405f40b5890612d40458085257a02d408e407f8096049429680131f0e3e74006807b006a01fc24184b5012235c402ac03900a901fe0c780a5009614b40098f8700f63e7400686ed0c1a020c377807f22ce45648ae8091020a1444286834f068904960f7812501f703ec3954125809604b47ce800d00f600d40c781250a3205d205fc04b025a3e74006807b006a02fc098412d8b2603240f785fd09ea198c31f8647093e127425d40bf80963e740068035014a04ac1f781ef024a026405f8555040606f2092c00d2212094c8b0410f89ea4a0c25c8124820b00348b39053011e145408240db814a063425f800d0346414a066c18f014a07bc0e584f30ca61832025c12d0c06012c31f86270276063c006810f01b6026c41c904124ba0ddc91880cc825b003409e8035025a22ca09ec26704e221aa09dc5fd001a012c157863f0216189c259810f858204d409d827104b6043c889413b8c8a037c15d4135805a02cc0908f2a825b094c1358f1080970034269810b0196012a093c00d0211003e1a7896b001d04763f98ed480ab015412981f8809b437c0068047009902b606a83c903920c5491d86c7114e0da4426823d015a488c173842d0fea10e208dc1b50e8d04460b08113002e3d2a026c04d0215041607d8013088d025e04b8176820705546a1836301aa1dc200fc0f1003e05cc091819f1e7d03fe0938024812b04140a584b7012903e61ad8229088103be8ac80ef20a503ce118821e81df144c8ae40e78566020a072cf291e5603dc79740d7a2b23c9c09f915e81a73c1c05240bf870e08a40a640b1841608a419440a984b2099484940a3801a042a04ac1e7031d01ee0e8818e80af45e48b880df231101568ab915901be4572028c05123b63d3409e91d280a30144090810f23d101467aa80df1ec100b6072917480431ca400ecc9d09aa1624069801d0e46015c00e92f90b5231b40288a4c803b003406485ed0216010c109800d0192042c15f858901a607b478385fb16da080c04a8a1a801b0084006801d017e00b4028c20316d900b600681e500423272015c11d0406082454040218a3a00aa00fd07320ee048c77e400d801a0afc00e8195017e0794137400d83ca05b400e80210382080c0ac850f00f60144051800d003e00740ca805509ea00b43bd80c90bda07ec94580f3073a0e840a2936b05e1003600e800d015206dc0da8f4281533d9c0d991bc801b00ac2c4850f003a02fc07980f901fe430408b813512d6003483d84ad0291028e0158651019217aa016c02b00aa13d426a80c903f600b202bc0c903f5014602881e5184d01460f2801d0042070402880570a66007203dc01d0042080c010801d03ca0a0202bc1e5193501461018ca28043008405f81c116e5008601080bf14fa01ec028802b0b12143c00e80bf00aa0bcc26a80c90bda33340518b4b17222cac1c481430a662ce45b5865b06a2015c08140a3805617b408d80c900aa1bfc0288191003a0bcc1f880a31796310c1c4841b0f5e17ac3f187950ca21262051c055017e2c84179801d0056015437f805103221ef406480a9014617aa054c01d017e2dac2998b3e8147015437f84f500561dec1d0839d0b12135466685ed003a02fc1798145026a4a2c59f8b4d0712050c597865b05b501ee01082bf017e29f2016d3b708b2))) (q (q (ReplayFast.packedGroup 6 0xf43df80a0807b00346518ca117620c0c3298057096e4642017c033010a0244037804b08b600fc00680590e7a00bc415803d1f1210aa01ec0cb002900be00a80cb00de00fc39e8033025e005404280910aca022c929833f088a023a00ac02f001a00cc083801501c60214048806f0096116c01f85590ac6016c01e8059000e2064050814080b3016402f91ff027247b202fc0c1022a47d202cd20d23ee044c902403d805e00340198107002a038c042809100de012c22d803b007e15642b18637000e1bb4377881908ba02840dd805d0ca232845fa82fd01e602f2017c0910116022200ac06f010a00ec0068033020e03ac43680910096116c045801500fe0224293805f03160164377803d08560b94014c0bb034e00a4017826504c6461200ac00710da01bc025803b007e15642b1809101160214044852703161424360801503a902a68d291b1018e466a052d17522fa031c8b6409d813a476c8ea811523bd027604e91e901ee47ea04ec0c702ce47c204cc0a7018e433200ec26504e60982000c01d000100860108000812f0594000405980b2000204ac1290001023e16c80008113084c0004083835e000203fc0b7000101ee125800080f3045c00040778a3e000203ac11f000101be061800080db2264000406782a60002032cc6d000101862b6800080bb17ac000405b9356000202ad0390001014e8608000809f4cd4000404b8b4a0002022c585000100fe2d38000807716a400040358e420002019c4d5000100c62e08000805b162400040278b0e0002012c017232d00560008091011631b40618213106a0052011ca510046000400682bf1876161c1a889fd01062862011c0011132060c396401b80021354006810b093a02da00cc3b90001004e38e80008023046ca0a40078e52000600380250002029491f8096800f0294030820300030894000925d019e13a4003807b001a08cc03b4007a47e0006003801101fe05dc0c781ef001207c438f800102f6004c1078329041a00cc105401383de013c000871f0012063c052801303a6436c16940138b06003486883bd00021c7c004818f002610e432984f68027063c38a809c8023001c0bb818f014a07bc171844302fe160c0b783ff001210bc38a88130881001e009822502ee02940f78011000e1c7c0008401245249d41d080270032006c10c820f02a20cda00cc019031e003416f83fb00d608d4041401b831e003400d82b3004602c410583030069008e0c780a5001a07bc453859f109a214c91187750fea0b4c022835d015a39b200dc01b0045009e00c800d007e08d4035401b831e4ddc00d402381620ca414e83cc803703641ae4007802200ec00d804b000e009200dc0110a5a103c01d8177031e029400680a1096a0d0c1fb83b5004e0c5400d80e70c19006e052839107ea003413f80dd10763a6440386510d52032c04480530b8d00460bb80a50022000415c8061003600c40ff84f080370ae400c87eb1a46006c26984a88037003400c806501ad004600c800d00360ae41008d71004600c43f582491a464bd49508cd70b9a025400884d3046e1114072802d01ad00c600c818f001a1ad48838091034d008e29680a501c1006e00c800d0e3e04dc21581c30d69004e00c818f001a004c29682250002006c0118df308561ad404893d3034e45348c682592389008e00d80130a5a000400c800d03de48a4062806b02c613d4282401b80260034434801b0a5a000416b81ef07e6029410c8019031e00340688303034e10b48af922906fa026200dc0130a5a003400081ef10d200640c780a50ca60b4c16f820b095e168c00d8401245249d404c83a1062a03141be842b047a1fac2828631020614a200dc0130a5a000416f84391be600640c7800d05fa08fc0d39106803300640118629001a00c402a83ff00124aac6b1862d00b6006c3148d632812222c0c1405b8dda1f5202ac031004600347dd8d3b0802015493f805d243a016a02ec00d03de17f4086866280b7008c3149327002201543c0807903d2006400681ef0036222c0de4055804618a499380111f7600c411680cb061100c600c805501d21bb40188023014a07bc395801326ce016c03d805d000a0d840c683ab01fd01760c783070769016e011801900aa03a437681ef0e56004c9b3870d02fe0294006916722ba456428883b504060efa018c01900aa03a40118629001a50246ae8d6305723c9c82985cb01de00c48ae4055804618a402a8fbb1ac60d7c29640558032008c0f7804b00f61bbc3958013044a01540f480da80ab0c6c07f83dd0b21012e158852c80630694192402d84d600d200cc04b004607c4018807500b60024071802d012216dc0e2873502320062016c04b03e2008c018805b26ce038c00480750c52003402a863f02d61804055886d00f600b202dc031279a008a016c02d026a02cc8b44031804600c431484e3030900c601888a300ab008c0258243080e0024314800d0c7e274437687d3052e02ac03d80768063012c0188009001a07bc04881010e7203ea018c023009607c49b3816b04860024314800d0c7e4edc4e88601015601ec01a80551d8a0e4c0184055801a06ec06683970201012e01186290a09011605282d305be057c1e3403b814a07bc279400782ee029400381ff0999001e052844f02ee063c003860c8063) (ReplayFast.packedGroup 6 0x3c006801d22ee47dc3468009000a021c036800b0046075c016925d02660d4462190cf03ba08a41018bb88013003c00e91f7001a45dc346806d0016060c01a8013001207cc00b907512d60152009c18d002641d200ec007001e002c011800d043601b4005802300020014043800d004a25ac00e81d7005a04cc621838b20ca471c0ad8072803b00740cf819a804b002c011806d0bda075c0cd868d00ad00860338662803f2dc41018ca0802b00cc00681090302042a007c033001e007c00a819f2361005600781a1003d003e019801f001e00840128f3d2362005497540258066007c00780251ec200540284025836e007a010d061036e41da00ac005011a002c019801500ee034c95b4015800a0234043800b00664bc4025808303120052007c00b004606cc019802120c20204019800d0212042c04f800e8043067400fc00b0045005e2a681fd002d007600e90590d12416a00ec68d0d2a420200cc491008e002c049401780762bda00ac01f0031004e0ae8c8702ae2e0a007c1a903664032002c00500da00bc00b800f004605240108007004d001600b802f2706001400a8047001e0034009917523e24dac2984013804a00140198017002603b406480cb002a12dc036800d005247ec8c2801d207d00a60198017005e003c006811522fa47f4348825d227a22eca0f8002804b005c0078022802700340198015002e011c0448061020e01b40078007004609bc00b800f004600cc003812f002601b40179383000a005492e85ed25da196c12a8058800b013c00b806d005e00944b58017001e008c036802f000e1bb41268001002e003c00a804726d60dd4011802f1f0e00cc0068149000a01a4079820708321a340148c62804f05240154025802a005c01c806f0ac61bbc22e401f89b638ba00bc033001a042400a80330146009c0188063009a01ec00686ef00921174011809f01e205cc089801e802b00cc00a803d004e00c200ac03f0066005c0128015089a016a00bc0430066002c011801700ca028c0c08172801700cc006800f0015005e01280150066005c0b08043007a1d3c7704025802a00cc0a38037004a005c060803f1f99009601b8033028e003c01181b7004900de0198147002a00dc01f8fd0806f00cc0a38015006e00fe076807e806f3f4c0b38fca802b00dc02f8033007e0054038800f1f7100de020803f006608f40068036807f017c2268075255a01140208033001a00fc03e8251218501f6019800d007e01d495680450082094404c407580ea0114020823d01aa00cc00686270c4600fc1758fbf18161a348fa80c723c501d60228041047a00cc006849a80bf0354032404581aa00cc006810900870114021800f004600cc03a90190362017a03ac045008601d406f800f004606b4019844d203901d60218045001e008c01981ad00e9010e022800f0066010c03e87a9002901f6019844d010a143483680df20e1011600b811300fa011422680850a1a41aa042c00f0342008a022c07d0086030400b800f006600540118031034200b402292b720dd01f60078023036e005c02fc00f004606b4804404181aa00cc020805f00fa021400b80c1022644a42269122810b00cc03e9125030e037c89f844d225d01f603e912502423c6203ec01702c23c5202fc05f00c901d680c81872041017e0078033001a35449b5404180660104292804100be059c03a9313228501d606a8041089a0196019812680bf01049899126808300cc00a803d001e017c020912680bf017c019803d001e005406380412261017e019803d001e005489e80418c524dac9db80410979016e7e58fcf018e3f42018c033001a00c402581f680af06dc0d59024807700ec57d4001800200aa028c1ab203d005600a809c807f015c052403d80a20444028803d1e9e031c7ab403d80a2048c0b491d4807719b4551402f809601ba014cf4106ae0d6483f401d8d2a1a4c9054015803a030400a401d803a044c00b91d6803b00748ee4025a33246cc0c391b0803b037c8f54015813a04e40c391d2801f0244032806f007e00bc0078015000e050200ac00f0066024400a850b010a01bc025845b007a00bc332800d003a085c332802919410076006802f0cca005428582eb003a022c11c85bb0b9a21ec2038504803b003c0198091002a0214037804b08b600f40178665001a00ec04e80af004a007415785f28077022c042800d096e079c06580b90fe61cd473a83d31941003e01e802f0cca00542858033010a0244037804b08b6158c045800d0142016c04d800f019602e42ca87f30e6a4f1c73a84c30bca01f4937400f81220054006808500de012c22d8033007a016c04d80a1007600fc0458835088a1a04007814e80b702740578419004900f600a80910116021401e84b721be02e43778074807b0034048802f002a142c019808500de012c22d803d00b6015c02f800304ca009604781130049023e8cc80df2345017e03780150a1600bc01e800d000e199401f85690c9e0bac0a0405b801a001c3328569014a02a402d82c517ea0bac132864f014d016e00680a5000e1a34650403d80de012c00a8033010a159401e405780ae044c00b916880af45cc06f916a807b028437780cb0172025c3df402f802a00cc037804b0aca00bc0038091009e04bc37780850122116c06580b9012e)) (q (ReplayFast.packedGroup 2 0x4002808724ee175c2e69367006601e400c800d0042079c0eb802d24ba04cc0354001800a0254003800b004600240078005010e01b4019800d0002004c016925d02660d44250800300a625ac00b80ef033e06dc82b40178d2a007a001c033001a03b425b800303ce2f2c1148c42802701b4005826e8013) (q (ReplayFast.packedGroup 1 0x6000800b0046000c00580230366067c0db80151df9000e00a80108003001c0058023000201b413780050192006a000c12f005e002c011806d000e) (ReplayFast.packedGroup 0 0x16008c000800324ba0324986805d25da01fa001c0070025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31584 : (runProg 6 (evenMask 217) (s31584,get4 s31584 0) p31584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h72 h80 h84 h92 h102 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s31584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,Z7225,(R u1 Z3 1)⟩,⟨(R u16 Z781 16),Z4960,(R Z7801 u108 108),(R u16 Z781 16)⟩,⟨(R u93 Z1581 93),Z5545,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),Z6404,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z141,Z4098,Z7384,Z141⟩,⟨(R u93 Z1076 93),Z5067,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,(R Z5689 u120 120),Z1833,Z1833⟩,⟨(R (R Z2838 u103 103) u120 120),Z6546,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4315,Z7569,(R (R u72 Z400 72) u80 80)⟩,⟨(R u20 Z1212 20),(R Z5174 u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2179,Z5954,Z2179,Z2179⟩,⟨(R Z3180 u64 64),Z6794,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z555,Z4587,Z7662,Z555⟩,⟨(R u20 Z1418 20),Z5298,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2336 45),Z6154,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3506,Z6950,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,Z7266,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5591,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2591 49),Z6436,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4142,Z7504,(R u65 Z227 65)⟩,⟨Z1128,Z5105,Z1128,Z1128⟩,⟨(R Z1865 u108 108),(R (R (R Z5728 u39 39) u103 103) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2927 113),Z6586,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z475,Z4378,(R Z7586 u92 92),Z475⟩,⟨(R u93 Z1292 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,Z5992,Z2235,Z2235⟩,⟨(R u128 Z3300 128),Z6814,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u16 Z572 16),Z4652,(R Z7695 u92 92),(R u16 Z572 16)⟩,⟨(R u93 Z1486 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6216,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3589,Z7039,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,Z7317,(R u65 Z62 65)⟩,⟨Z962,(R (R Z5013 u39 39) u103 103),Z962,Z962⟩,⟨Z1753,(R (R Z5627 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2682 49),Z6476,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4182,Z7523,(R u72 Z284 72)⟩,⟨Z1154,Z5126,Z1154,Z1154⟩,⟨(R u102 Z1975 102),(R (R Z5763 u39 39) u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z2988 124),(R Z6640 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z501,(R Z4454 u120 120),Z7610,Z501⟩,⟨Z1341,Z5240,Z1341,Z1341⟩,⟨(R Z2263 u60 60),Z6024,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3335,(R Z6833 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4730,(R (R Z7715 u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1502 29),Z5466,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6268 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3642,(R Z7107 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4062,(R Z7345 u92 92),(R u1 Z99 1)⟩,⟨(R u20 Z998 20),Z5045,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1817 u103 103),Z5658,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2780 102),(R Z6510 u92 92),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4224 u39 39) u103 103),Z7544,(R u72 Z328 72)⟩,⟨Z1187,Z5147,Z1187,Z1187⟩,⟨(R u109 Z2121 109),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),Z6738,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z534,(R (R Z4523 u39 39) u103 103),(R Z7638 u92 92),Z534⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R u109 Z2317 109),Z6108,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3413,(R Z6856 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z720 u80 80),Z4922,(R Z7749 u108 108),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2516 113),Z6370,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3719,Z7203,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3769,(R Z7238 u92 92),(R u1 Z11 1)⟩,⟨(R u16 Z789 16),Z4968,Z7810,(R u16 Z789 16)⟩,⟨(R u93 Z1591 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z176,Z4104,Z7491,Z176⟩,⟨Z1091,Z5072,Z1091,Z1091⟩,⟨Z1837,Z5696,Z1837,Z1837⟩,⟨Z2846,Z6554,Z2846,Z2846⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4327,Z7573,(R (R u72 Z404 72) u80 80)⟩,⟨Z1229,(R Z5179 u120 120),Z1229,Z1229⟩,⟨(R Z2185 u108 108),Z5964,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 Z3199 128),(R Z6799 u108 108),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z559,(R (R Z4627 u39 39) u103 103),(R Z7669 u108 108),Z559⟩,⟨Z1425,(R Z5303 u120 120),Z1425,Z1425⟩,⟨(R u109 Z2359 109),Z6180,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3530,Z6955,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,Z7285,(R u65 Z32 65)⟩,⟨(R u20 Z894 20),Z4997,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5601,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6452 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,(R (R Z4158 u39 39) u103 103),Z7508,Z247⟩,⟨Z1136,(R Z5111 u120 120),Z1136,Z1136⟩,⟨(R Z1869 u108 108),Z5733,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2946,(R Z6604 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z483,(R (R Z4390 u39 39) u103 103),Z7591,Z483⟩,⟨Z1310,Z5220,Z1310,Z1310⟩,⟨(R Z2239 u108 108),(R Z6001 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6819,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u16 Z576 16),Z4671,(R Z7700 u92 92),(R u16 Z576 16)⟩,⟨(R u93 Z1490 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6238,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3596,Z7083,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,Z7323,(R u65 Z66 65)⟩,⟨(R Z984 u84 84),Z5020,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1773,Z5632,Z1773,Z1773⟩,⟨(R u113 Z2714 113),Z6484,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4194,Z7529,(R u102 (R u72 Z288 72) 102)⟩,⟨Z1161,Z5131,Z1161,Z1161⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),Z5769,(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,⟨(R Z3020 u60 60),Z6654,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z506,Z4467,(R Z7615 u108 108),Z506⟩,⟨(R Z1354 u92 92),Z5245,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2268 u60 60),Z6050,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3352,(R Z6837 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4907,(R Z7723 u92 92),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z6280,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3649,(R Z7126 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R Z7351 u92 92),(R u1 Z104 1)⟩,⟨(R u20 Z1002 20),Z5050,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1821,(R (R Z5664 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2791,(R Z6518 u92 92),Z2791,Z2791⟩⟩,⟨⟨(R u72 Z334 72),Z4232,(R Z7549 u108 108),(R u72 Z334 72)⟩,⟨Z1196,Z5152,Z1196,Z1196⟩,⟨Z2145,(R (R Z5830 u39 39) u103 103),Z2145,Z2145⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6752,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z539,Z4534,Z7643,Z539⟩,⟨Z1386,Z5271,Z1386,Z1386⟩,⟨(R u109 Z2321 109),Z6122,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,(R Z6866 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z729 16),Z4927,(R Z7769 u108 108),(R u16 Z729 16)⟩,⟨Z1553,(R (R Z5524 u39 39) u103 103),Z1553,Z1553⟩,⟨Z2522,(R Z6375 u108 108),Z2522,Z2522⟩,⟨Z3729,Z7207,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R Z7243 u92 92),(R u65 Z19 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4977,(R Z7830 u108 108),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1595 93),Z5567,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2575,Z6420,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z185 72),Z4118,Z7495,(R u72 Z185 72)⟩,⟨Z1107,Z5092,Z1107,Z1107⟩,⟨Z1848,(R (R Z5709 u39 39) u103 103),Z1848,Z1848⟩,⟨Z2853,Z6572,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z434 65),Z4346,(R Z7578 u92 92),(R u65 Z434 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5185,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2197,Z5976,Z2197,Z2197⟩,⟨(R Z3234 u64 64),Z6806,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z563,(R (R (R Z4634 u39 39) u103 103) u120 120),Z7678,Z563⟩,⟨(R u29 Z1470 29),(R Z5309 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6190 u92 92),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3538,(R Z6975 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3855,Z7308,(R u1 Z37 1)⟩,⟨Z927,Z5002,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5607,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z6460,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4164,(R Z7514 u92 92),(R (R Z270 u8 8) u38 38)⟩,⟨Z1142,Z5116,Z1142,Z1142⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5739 u120 120),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R Z2970 u60 60),Z6620,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z489,Z4418,(R Z7598 u108 108),Z489⟩,⟨Z1322,Z5228,Z1322,Z1322⟩,⟨Z2244,Z6008,Z2244,Z2244⟩,⟨Z3321,Z6824,Z3321,Z3321⟩⟩,⟨⟨Z581,Z4686,(R (R Z7705 u92 92) u108 108),Z581⟩,⟨(R u93 Z1494 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2433 u103 103),Z6248,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3619,Z7087,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,Z7330,(R u65 Z70 65)⟩,⟨(R u20 Z990 20),(R (R (R Z5032 u39 39) u103 103) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1789,Z5637,Z1789,Z1789⟩,⟨Z2734,(R Z6496 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z292 102),Z4202,Z7535,(R u102 Z292 102)⟩,⟨Z1171,Z5137,Z1171,Z1171⟩,⟨(R u102 Z2067 102),Z5781,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z3024 u60 60),Z6668,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z510,Z4494,Z7627,Z510⟩,⟨(R Z1359 u92 92),Z5253,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2301 45),Z6066,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3373,Z6842,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4911,(R Z7730 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z5489,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2508 113),Z6354,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3689,(R Z7145 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4079,Z7362,(R u65 Z118 65)⟩,⟨(R u20 Z1006 20),Z5058,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1825,Z5671,Z1825,Z1825⟩,⟨Z2805,(R Z6526 u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z383 72),(R Z4238 u120 120),Z7555,(R u72 Z383 72)⟩,⟨Z1200,(R (R Z5165 u39 39) u103 103),Z1200,Z1200⟩,⟨Z2156,(R (R Z5837 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6761,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z544,Z4547,Z7648,Z544⟩,⟨(R Z1408 u92 92),(R (R (R Z5288 u39 39) u103 103) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),Z6134,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,Z6881,Z3463,Z3463⟩⟩,⟨⟨Z769,Z4932,(R Z7776 u108 108),Z769⟩,⟨(R u29 Z1557 29),Z5531,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),Z6382,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3735,Z7212,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,Z7249,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4983 u39 39) u103 103),Z7849,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1623 16),Z5579,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2586 49),Z6428,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4130,Z7499,(R u1 Z200 1)⟩,⟨Z1117,Z5097,Z1117,Z1117⟩,⟨Z1856,Z5716,Z1856,Z1856⟩,⟨(R Z2864 u64 64),Z6578,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z455,Z4366,(R Z7582 u92 92),Z455⟩,⟨(R u29 Z1267 29),Z5192,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2210,Z5984,Z2210,Z2210⟩,⟨Z3263,Z6810,Z3263,Z3263⟩⟩,⟨⟨Z568,(R (R Z4645 u39 39) u103 103),(R Z7689 u92 92),Z568⟩,⟨(R u29 Z1477 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R Z6208 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3570,(R Z6990 u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7312,(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z5007,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1735 u38 38),Z5612,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u20 Z2647 20),(R Z6468 u108 108),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4172,(R Z7518 u92 92),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1146,Z5121,Z1146,Z1146⟩,⟨(R u102 Z1971 102),Z5746,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u124 Z2984 124),(R Z6634 u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z497,(R (R Z4438 u39 39) u103 103),Z7602,Z497⟩,⟨Z1329,Z5234,Z1329,Z1329⟩,⟨Z2251,Z6016,Z2251,Z2251⟩,⟨Z3327,(R Z6829 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z585,Z4702,(R Z7710 u92 92),Z585⟩,⟨(R u93 Z1498 93),(R Z5460 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u16 Z2448 16),Z6258,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3635,Z7092,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4052,Z7337,(R u1 Z89 1)⟩,⟨(R u20 Z994 20),(R Z5038 u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1812 u103 103),Z5646,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u102 Z2768 102),(R Z6504 u92 92),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4211,Z7540,(R (R Z322 u8 8) u39 39)⟩,⟨Z1179,Z5142,Z1179,Z1179⟩,⟨(R u45 Z2084 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3031 124),Z6694,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z519,Z4510,(R Z7634 u92 92),Z519⟩,⟨Z1369,Z5258,Z1369,Z1369⟩,⟨(R u109 Z2313 109),Z6080,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3382,Z6850,Z3382,Z3382⟩⟩,⟨⟨Z696,Z4916,Z7736,Z696⟩,⟨(R u93 Z1530 93),Z5501,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),Z6362,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3708,Z7170,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4091 u39 39) u103 103),Z7375,(R u65 Z128 65)⟩,⟨Z1042,Z5062,Z1042,Z1042⟩,⟨Z1829,(R (R (R Z5683 u39 39) u103 103) u120 120),Z1829,Z1829⟩,⟨(R (R Z2834 u103 103) u120 120),Z6540,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z391 72),Z4249,Z7562,(R u72 Z391 72)⟩,⟨Z1205,(R (R Z5170 u39 39) u103 103),Z1205,Z1205⟩,⟨Z2161,(R Z5853 u120 120),Z2161,Z2161⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6770,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z548,(R (R Z4560 u39 39) u103 103),Z7656,Z548⟩,⟨Z1412,Z5293,Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R Z6144 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3472,Z6946,Z3472,Z3472⟩⟩,⟨⟨(R Z774 u80 80),Z4955,Z7789,(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5538 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),Z6394,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3758,Z7217,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R Z7227 u92 92),(R u1 Z4 1)⟩,⟨(R u16 Z783 16),Z4961,Z7803,(R u16 Z783 16)⟩,⟨(R u93 Z1582 93),Z5546,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),(R Z6406 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z163 u8 8),Z4099,Z7390,(R Z163 u8 8)⟩,⟨(R u93 Z1077 93),Z5068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z5691,Z1834,Z1834⟩,⟨Z2841,Z6548,Z2841,Z2841⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4318,Z7570,(R (R u72 Z401 72) u80 80)⟩,⟨(R u20 Z1214 20),Z5176,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2182,Z5956,Z2182,Z2182⟩,⟨(R Z3181 u64 64),(R Z6795 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z556,(R (R Z4622 u39 39) u103 103),Z7663,Z556⟩,⟨Z1419,(R Z5299 u120 120),Z1419,Z1419⟩,⟨(R u45 Z2339 45),Z6156,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3521,Z6951,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7273 u108 108),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4994 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5593,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6440,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4146,(R Z7505 u108 108),(R u65 Z232 65)⟩,⟨Z1132,(R (R Z5107 u39 39) u103 103),Z1132,Z1132⟩,⟨(R Z1866 u108 108),(R (R Z5730 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2928 113),Z6588,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4379,Z7588,Z478⟩,⟨Z1304,Z5215,Z1304,Z1304⟩,⟨(R Z2236 u108 108),Z5994,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6815,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z573,Z4656,(R Z7697 u92 92),Z573⟩,⟨(R u93 Z1487 93),Z5438,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z6218,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3591,Z7051,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,Z7318,(R u65 Z63 65)⟩,⟨Z979,Z5014,Z979,Z979⟩,⟨(R u102 Z1756 102),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2688 49),Z6478,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4183,(R Z7524 u108 108),(R u72 Z285 72)⟩,⟨Z1155,Z5127,Z1155,Z1155⟩,⟨(R u102 Z1976 102),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2997,(R Z6644 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z502,(R Z4455 u120 120),(R Z7612 u108 108),Z502⟩,⟨Z1343,Z5241,Z1343,Z1343⟩,⟨(R Z2265 u60 60),Z6034,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3337,(R Z6834 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4731,(R (R Z7716 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1503 29),Z5468,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),Z6272,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3644,(R Z7111 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4063,(R (R Z7346 u92 92) u108 108),(R u1 Z100 1)⟩,⟨(R u20 Z999 20),Z5046,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1818,(R Z5659 u120 120),Z1818,Z1818⟩,⟨(R Z2782 u120 120),(R Z6512 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z4227,(R Z7546 u108 108),(R u72 Z329 72)⟩,⟨Z1190,(R (R Z5149 u39 39) u103 103),Z1190,Z1190⟩,⟨(R u109 Z2122 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,Z6748,Z3038,Z3038⟩⟩,⟨⟨Z536,(R (R Z4524 u39 39) u103 103),(R Z7639 u92 92),Z536⟩,⟨Z1381,(R Z5264 u120 120),Z1381,Z1381⟩,⟨(R u109 Z2318 109),Z6114,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,Z6857,Z3417,Z3417⟩⟩,⟨⟨(R Z721 u80 80),Z4923,(R Z7750 u108 108),(R Z721 u80 80)⟩,⟨(R u93 Z1535 93),Z5514,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),Z6372,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3722,(R Z7204 u92 92),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R Z7239 u92 92),(R u1 Z12 1)⟩,⟨(R u16 Z790 16),Z4969,(R Z7818 u108 108),(R u16 Z790 16)⟩,⟨(R u93 Z1592 93),(R (R (R Z5562 u39 39) u103 103) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2556 113),Z6414,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4106 u120 120),Z7492,(R u72 Z178 72)⟩,⟨Z1095,Z5088,Z1095,Z1095⟩,⟨Z1838,(R Z5698 u120 120),Z1838,Z1838⟩,⟨Z2847,Z6556,Z2847,Z2847⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R (R Z4338 u39 39) u103 103),Z7574,(R (R u72 Z405 72) u80 80)⟩,⟨(R u72 Z1230 72),Z5181,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2186 u108 108),Z5966,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3209,Z6800,Z3209,Z3209⟩⟩,⟨⟨Z560,(R (R Z4630 u39 39) u103 103),(R Z7671 u108 108),Z560⟩,⟨(R u20 Z1427 20),Z5305,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6184,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3531,Z6962,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,Z7288,(R u65 Z34 65)⟩,⟨(R u20 Z896 20),(R Z4998 u120 120),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),Z6454,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z255,(R (R Z4159 u39 39) u103 103),Z7510,Z255⟩,⟨Z1137,Z5113,Z1137,Z1137⟩,⟨(R Z1870 u108 108),Z5736,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2953,Z6608,Z2953,Z2953⟩⟩,⟨⟨Z485,Z4402,Z7593,Z485⟩,⟨Z1311,Z5221,Z1311,Z1311⟩,⟨(R Z2240 u108 108),(R Z6002 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6820,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u16 Z577 16),Z4676,(R Z7701 u92 92),(R u16 Z577 16)⟩,⟨(R u93 Z1491 93),Z5447,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6240,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3613,(R Z7084 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,Z7324,(R u65 Z67 65)⟩,⟨(R Z985 u84 84),(R (R Z5029 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1786 u39 39),Z5633,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2719 113),Z6486,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4195,Z7531,(R u102 (R u72 Z289 72) 102)⟩,⟨Z1167,Z5132,Z1167,Z1167⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),(R Z5770 u120 120),(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨(R Z3021 u60 60),Z6656,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z507,Z4470,(R Z7616 u108 108),Z507⟩,⟨(R Z1355 u92 92),Z5246,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2297 45),Z6054,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,Z6839,Z3355,Z3355⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4908,(R Z7725 u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R (R (R Z5484 u39 39) u103 103) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),Z6286,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3651,(R Z7130 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,Z7353,(R u65 Z115 65)⟩,⟨(R u20 Z1003 20),(R Z5052 u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨Z2794,(R Z6520 u92 92),Z2794,Z2794⟩⟩,⟨⟨(R Z352 u103 103),Z4234,(R Z7550 u108 108),(R Z352 u103 103)⟩,⟨Z1197,(R Z5153 u120 120),Z1197,Z1197⟩,⟨Z2150,(R (R Z5831 u39 39) u103 103),Z2150,Z2150⟩,⟨(R u124 Z3080 124),(R Z6753 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z541,Z4536,Z7644,Z541⟩,⟨Z1400,(R (R Z5285 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u109 Z2322 109),Z6124,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,(R Z6867 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4929 u39 39) u103 103),Z7770,(R u16 Z732 16)⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R Z6376 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3730,(R Z7208 u108 108),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R Z7244 u92 92),(R u65 Z20 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4978,Z7833,(R u16 (R Z802 u8 8) 16)⟩,⟨Z1604,Z5570,Z1604,Z1604⟩,⟨(R u49 Z2576 49),(R Z6422 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4119,Z7496,(R Z191 u84 84)⟩,⟨Z1108,(R (R Z5094 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1850,Z5710,Z1850,Z1850⟩,⟨Z2856,(R Z6573 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z440 65),Z4350,(R Z7579 u92 92),(R u65 Z440 65)⟩,⟨Z1254,Z5186,Z1254,Z1254⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨(R Z3235 u64 64),(R Z6807 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z564,(R (R (R Z4635 u39 39) u103 103) u120 120),Z7680,Z564⟩,⟨(R u29 Z1473 29),Z5312,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6192 u92 92),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3540,(R Z6983 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3856,(R Z7309 u92 92),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),(R (R Z5004 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R (R Z5609 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z6462,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4166,(R (R Z7515 u92 92) u108 108),(R (R Z273 u8 8) u38 38)⟩,⟨Z1143,Z5117,Z1143,Z1143⟩,⟨(R u102 Z1962 102),Z5742,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z2975 124),Z6624,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z491,Z4422,Z7599,Z491⟩,⟨Z1323,Z5229,Z1323,Z1323⟩,⟨Z2246,Z6010,Z2246,Z2246⟩,⟨Z3323,Z6825,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z582 16),Z4691,(R Z7706 u92 92),(R u16 Z582 16)⟩,⟨(R u93 Z1495 93),Z5457,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z6250 u92 92),Z2435,Z2435⟩,⟨Z3620,(R Z7088 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R Z7332 u92 92),(R u65 Z71 65)⟩,⟨(R u20 Z991 20),(R (R Z5034 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1791 u39 39),Z5638,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2749,(R Z6498 u92 92),Z2749,Z2749⟩⟩,⟨⟨(R u102 Z293 102),Z4203,Z7536,(R u102 Z293 102)⟩,⟨Z1172,Z5138,Z1172,Z1172⟩,⟨(R u102 (R u72 Z2069 72) 102),Z5782,(R u102 (R u72 Z2069 72) 102),(R u102 (R u72 Z2069 72) 102)⟩,⟨(R u124 Z3026 124),Z6678,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z511,(R Z4498 u120 120),Z7628,Z511⟩,⟨Z1360,(R Z5254 u120 120),Z1360,Z1360⟩,⟨(R u45 Z2302 45),Z6068,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3375,Z6843,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4913 u39 39) u103 103),Z7733,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5494,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),Z6356,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3691,(R Z7152 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4080,(R Z7363 u108 108),(R u65 Z125 65)⟩,⟨(R u20 Z1007 20),Z5059,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1826,(R (R Z5680 u39 39) u103 103),Z1826,Z1826⟩,⟨(R Z2810 u39 39),(R Z6528 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4239 u120 120),Z7558,(R u72 Z385 72)⟩,⟨Z1201,(R (R Z5166 u39 39) u103 103),Z1201,Z1201⟩,⟨Z2157,(R Z5843 u120 120),Z2157,Z2157⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6762,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z545,Z4550,Z7652,Z545⟩,⟨(R Z1409 u92 92),(R (R Z5290 u39 39) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),Z6136,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,Z6887,Z3464,Z3464⟩⟩,⟨⟨(R Z771 u80 80),(R Z4933 u120 120),(R Z7777 u108 108),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),Z5532,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z6386,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3737,Z7213,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7255,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4985,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1628 u64 64),Z5580,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2587 49),Z6430,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4134,(R Z7501 u92 92),(R u1 Z206 1)⟩,⟨Z1119,(R Z5098 u120 120),Z1119,Z1119⟩,⟨Z1857,(R (R Z5725 u39 39) u103 103),Z1857,Z1857⟩,⟨(R Z2865 u64 64),Z6580,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z459,Z4367,(R Z7583 u92 92),Z459⟩,⟨(R u93 Z1281 93),Z5208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2211,(R Z5986 u92 92),Z2211,Z2211⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z6811 u108 108),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z569,(R (R Z4646 u39 39) u103 103),(R (R Z7690 u92 92) u108 108),Z569⟩,⟨(R u29 Z1483 29),Z5426,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z6210,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3572,(R Z7017 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7313 u108 108),(R u1 Z42 1)⟩,⟨Z934,(R Z5008 u120 120),Z934,Z934⟩,⟨Z1736,(R Z5613 u120 120),Z1736,Z1736⟩,⟨(R Z2649 u60 60),Z6470,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z281,(R Z4174 u120 120),(R Z7519 u92 92),Z281⟩,⟨Z1147,Z5122,Z1147,Z1147⟩,⟨(R u102 Z1972 102),(R Z5749 u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z2985 124),(R Z6636 u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z498,(R (R Z4439 u39 39) u103 103),Z7603,Z498⟩,⟨Z1330,Z5236,Z1330,Z1330⟩,⟨Z2253,Z6018,Z2253,Z2253⟩,⟨Z3328,(R Z6830 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z593,Z4706,(R (R Z7712 u92 92) u108 108),Z593⟩,⟨(R u93 Z1499 93),Z5462,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u16 Z2450 16),Z6260,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3637,Z7093,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4054,Z7339,(R u1 Z90 1)⟩,⟨(R u20 Z995 20),Z5041,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1813 u103 103),(R (R Z5655 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u102 Z2770 102),(R (R Z6505 u92 92) u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4212,Z7541,(R (R Z323 u8 8) u39 39)⟩,⟨Z1180,Z5143,Z1180,Z1180⟩,⟨(R u109 Z2110 109),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),Z6696,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z521,Z4515,(R Z7635 u92 92),Z521⟩,⟨Z1370,(R (R Z5260 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2314 109),Z6082,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3384,Z6851,Z3384,Z3384⟩⟩,⟨⟨Z714,(R Z4917 u120 120),(R Z7741 u108 108),Z714⟩,⟨(R u93 Z1531 93),Z5502,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6364,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3710,Z7174,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4092 u39 39) u103 103),(R Z7378 u108 108),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z5063,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R (R Z5685 u39 39) u103 103),Z1830,Z1830⟩,⟨(R Z2835 u120 120),(R Z6541 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4250,Z7564,(R u72 Z392 72)⟩,⟨(R u20 Z1206 20),(R (R Z5171 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2162,Z5856,Z2162,Z2162⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6771,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,Z4568,Z7658,Z550⟩,⟨Z1414,(R Z5294 u120 120),Z1414,Z1414⟩,⟨(R u45 Z2332 45),Z6146,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3496,Z6947,Z3496,Z3496⟩⟩,⟨⟨Z776,Z4956,(R Z7797 u108 108),Z776⟩,⟨(R u29 Z1568 29),Z5541,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z6396,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3759,Z7218,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,Z7233,(R u1 Z5 1)⟩,⟨(R u16 Z784 16),(R Z4962 u120 120),Z7804,(R u16 Z784 16)⟩,⟨(R u93 Z1583 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),(R Z6408 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4100,Z7489,(R u72 Z172 72)⟩,⟨(R u93 Z1082 93),(R Z5069 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z5693,Z1835,Z1835⟩,⟨Z2843,Z6550,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z402 72),Z4322,(R Z7571 u108 108),(R u72 Z402 72)⟩,⟨Z1216,Z5177,Z1216,Z1216⟩,⟨(R Z2183 u108 108),Z5958,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3182 u64 64),Z6797,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z557,(R (R Z4623 u39 39) u103 103),(R Z7667 u108 108),Z557⟩,⟨(R u20 Z1421 20),Z5301,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2356 109),Z6162,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3527,(R Z6952 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R Z7274 u108 108),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4995,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5598,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z6444,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4147,Z7506,(R u65 Z233 65)⟩,⟨Z1133,Z5108,Z1133,Z1133⟩,⟨Z1867,(R (R Z5731 u39 39) u103 103),Z1867,Z1867⟩,⟨(R u113 Z2933 113),Z6592,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z481,Z4382,Z7589,Z481⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨(R Z2237 u108 108),Z5996,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6816,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z574,(R Z4659 u120 120),(R (R Z7698 u92 92) u108 108),Z574⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6220,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3594,Z7054,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,Z7320,(R u65 Z64 65)⟩,⟨Z980,Z5015,Z980,Z980⟩,⟨Z1762,(R (R Z5630 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2708 113),Z6480,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4186,Z7525,(R u102 (R u72 Z286 72) 102)⟩,⟨Z1158,Z5128,Z1158,Z1158⟩,⟨Z2030,(R (R Z5767 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2999,(R Z6646 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z503,Z4462,(R Z7613 u108 108),Z503⟩,⟨Z1350,Z5242,Z1350,Z1350⟩,⟨(R Z2266 u60 60),Z6036,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3339,(R Z6835 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4904,(R Z7718 u92 92),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1504 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),Z6274,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3645,(R Z7124 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4066,(R Z7347 u92 92),(R u1 Z101 1)⟩,⟨(R u20 Z1000 20),(R Z5047 u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1819,Z5661,Z1819,Z1819⟩,⟨Z2787,(R Z6514 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z331 72),Z4230,(R Z7547 u108 108),(R u72 Z331 72)⟩,⟨Z1193,Z5150,Z1193,Z1193⟩,⟨Z2133,(R (R Z5827 u39 39) u103 103),Z2133,Z2133⟩,⟨Z3044,Z6750,Z3044,Z3044⟩⟩,⟨⟨Z537,Z4527,(R Z7640 u92 92),Z537⟩,⟨Z1382,Z5266,Z1382,Z1382⟩,⟨(R u109 Z2319 109),Z6118,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3420,(R Z6863 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z722,Z4924,Z7761,Z722⟩,⟨(R u93 Z1536 93),Z5516,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),(R Z6373 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3725,Z7205,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3773,(R Z7240 u92 92),(R u1 Z15 1)⟩,⟨(R u16 Z793 16),(R (R Z4971 u39 39) u103 103),(R Z7819 u108 108),(R u16 Z793 16)⟩,⟨(R u93 Z1593 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),Z6416,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4107 u120 120),Z7493,(R u72 Z180 72)⟩,⟨Z1101,Z5090,Z1101,Z1101⟩,⟨Z1845,Z5700,Z1845,Z1845⟩,⟨Z2850,Z6560,Z2850,Z2850⟩⟩,⟨⟨Z406,(R (R Z4339 u39 39) u103 103),Z7575,Z406⟩,⟨(R u72 Z1235 72),Z5182,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2188 u108 108),Z5968,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,Z6801,Z3211,Z3211⟩⟩,⟨⟨Z561,(R (R Z4631 u39 39) u103 103),Z7673,Z561⟩,⟨(R u20 Z1430 20),Z5306,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2361 109),Z6186,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3533,(R Z6964 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3849,Z7290,Z35⟩,⟨Z908,Z5000,Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5604 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),Z6456,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4160 u39 39) u103 103),(R Z7512 u92 92),(R Z268 u8 8)⟩,⟨Z1139,Z5114,Z1139,Z1139⟩,⟨(R (R Z1894 u38 38) u39 39),Z5737,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2964,Z6610,Z2964,Z2964⟩⟩,⟨⟨Z486,(R Z4406 u120 120),Z7594,Z486⟩,⟨Z1316,Z5223,Z1316,Z1316⟩,⟨Z2241,(R Z6004 u108 108),Z2241,Z2241⟩,⟨Z3317,(R Z6822 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z578 16),(R Z4678 u120 120),(R Z7702 u92 92),(R u16 Z578 16)⟩,⟨(R u93 Z1492 93),Z5449,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6244,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3614,Z7085,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R Z7325 u108 108),(R u65 Z68 65)⟩,⟨(R Z986 u84 84),(R (R Z5030 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1787 u39 39),(R Z5634 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2720 113),Z6488,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z290,Z4198,(R Z7532 u108 108),Z290⟩,⟨Z1169,Z5133,Z1169,Z1169⟩,⟨(R (R Z2055 u8 8) u39 39),Z5773,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z3022 u60 60),Z6660,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z508,Z4471,Z7618,Z508⟩,⟨(R Z1356 u92 92),(R (R Z5250 u39 39) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2298 45),(R Z6058 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,Z6840,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4909,(R Z7727 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5486 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3665,Z7131,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,Z7354,(R u65 Z116 65)⟩,⟨(R u20 Z1004 20),(R Z5053 u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1823,Z5667,Z1823,Z1823⟩,⟨Z2796,(R Z6522 u92 92),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z380 72),Z4236,Z7552,(R u72 Z380 72)⟩,⟨Z1198,Z5155,Z1198,Z1198⟩,⟨Z2151,(R (R (R Z5833 u39 39) u103 103) u120 120),Z2151,Z2151⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6754,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z542,(R Z4538 u120 120),(R Z7645 u108 108),Z542⟩,⟨Z1406,(R (R Z5286 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R Z6126 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,Z6876,Z3460,Z3460⟩⟩,⟨⟨Z750,Z4930,Z7772,Z750⟩,⟨(R u29 Z1555 29),Z5527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z6378,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3732,Z7209,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7245 u92 92),(R u65 Z21 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4980,Z7835,(R u16 (R Z803 u8 8) 16)⟩,⟨Z1606,Z5575,Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R Z6424 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,Z4122,Z7497,Z194⟩,⟨Z1111,Z5095,Z1111,Z1111⟩,⟨Z1851,Z5711,Z1851,Z1851⟩,⟨Z2859,(R Z6574 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),(R Z4354 u120 120),(R Z7580 u92 92),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),(R Z5188 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,Z5980,Z2199,Z2199⟩,⟨Z3237,Z6808,Z3237,Z3237⟩⟩,⟨⟨Z565,(R (R Z4642 u39 39) u103 103),Z7682,Z565⟩,⟨(R u29 Z1474 29),Z5419,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2365 109),Z6198,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3564,(R Z6988 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7310,(R u1 Z39 1)⟩,⟨(R Z931 u84 84),Z5005,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1733 u38 38),Z5610,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2626,Z6464,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z275 72),Z4168,(R Z7516 u92 92),(R u72 Z275 72)⟩,⟨Z1144,(R (R Z5119 u39 39) u103 103),Z1144,Z1144⟩,⟨(R u102 Z1963 102),(R Z5743 u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2976 124),(R Z6630 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z492,Z4426,Z7600,Z492⟩,⟨Z1327,Z5230,Z1327,Z1327⟩,⟨Z2247,Z6012,Z2247,Z2247⟩,⟨Z3324,Z6826,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z583 16),(R Z4694 u120 120),(R Z7708 u92 92),(R u16 Z583 16)⟩,⟨(R u93 Z1496 93),Z5458,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2442 16),(R Z6252 u92 92),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3632,Z7089,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z3886,Z7334,Z87⟩,⟨(R u20 Z992 20),(R (R Z5035 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1800,(R Z5643 u120 120),Z1800,Z1800⟩,⟨Z2752,(R Z6500 u92 92),Z2752,Z2752⟩⟩,⟨⟨Z300,Z4206,Z7537,Z300⟩,⟨Z1173,(R (R Z5140 u39 39) u103 103),Z1173,Z1173⟩,⟨(R u102 (R u72 Z2071 72) 102),(R Z5784 u120 120),(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R u124 Z3028 124),Z6682,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z512,Z4506,Z7630,Z512⟩,⟨Z1362,Z5256,Z1362,Z1362⟩,⟨(R u45 Z2305 45),(R Z6074 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3376,Z6848,Z3376,Z3376⟩⟩,⟨⟨Z671,Z4914,(R Z7734 u108 108),Z671⟩,⟨(R u93 Z1528 93),Z5497,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),(R Z6358 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3696,(R Z7154 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,Z7364,(R u65 Z126 65)⟩,⟨(R u20 Z1008 20),Z5060,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1827,(R (R Z5681 u39 39) u103 103),Z1827,Z1827⟩,⟨Z2828,Z6534,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z386 72),Z4246,Z7559,(R u72 Z386 72)⟩,⟨(R u20 Z1202 20),(R (R Z5167 u39 39) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2158,Z5845,Z2158,Z2158⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6767,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z546,Z4551,(R Z7653 u108 108),Z546⟩,⟨(R Z1410 u92 92),(R (R Z5291 u39 39) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2328 109),Z6140,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,(R Z6906 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R Z772 u80 80),Z4935,(R Z7778 u108 108),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z6390,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3739,Z7215,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,Z7257,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4986,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 Z1641 128),Z5587,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2589 49),Z6432,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4136,Z7502,(R u1 Z207 1)⟩,⟨Z1122,Z5100,Z1122,Z1122⟩,⟨Z1860,(R (R Z5726 u39 39) u103 103),Z1860,Z1860⟩,⟨(R Z2866 u64 64),Z6582,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z471,Z4370,(R Z7584 u92 92),Z471⟩,⟨(R u93 Z1286 93),Z5210,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,(R Z5988 u92 92),Z2212,Z2212⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6812,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4647 u39 39) u103 103),(R Z7691 u92 92),(R u16 Z570 16)⟩,⟨(R u93 Z1484 93),Z5432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6212,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3575,Z7029,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7314,(R u1 Z44 1)⟩,⟨Z936,Z5010,Z936,Z936⟩,⟨(R u102 Z1749 102),Z5616,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u124 Z2662 124),Z6472,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4175 u120 120),(R Z7520 u92 92),(R u102 Z282 102)⟩,⟨Z1148,(R Z5123 u120 120),Z1148,Z1148⟩,⟨(R u102 Z1973 102),Z5752,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u124 Z2986 124),(R Z6637 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z499,Z4447,(R Z7605 u108 108),Z499⟩,⟨Z1332,Z5237,Z1332,Z1332⟩,⟨Z2255,Z6020,Z2255,Z2255⟩,⟨Z3331,(R Z6831 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4714 u120 120),(R (R Z7713 u92 92) u108 108),(R (R Z612 u80 80) u92 92)⟩,⟨Z1500,Z5463,Z1500,Z1500⟩,⟨(R u16 Z2453 16),Z6264,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3639,(R Z7096 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4055,Z7341,(R u1 Z91 1)⟩,⟨(R u20 Z996 20),Z5042,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1814 u103 103),Z5656,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u102 Z2777 102),(R (R Z6506 u92 92) u108 108),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4222 u39 39) u103 103),Z7542,(R (R Z325 u8 8) u39 39)⟩,⟨Z1181,(R Z5144 u120 120),Z1181,Z1181⟩,⟨(R u109 Z2115 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),Z6718,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z522,Z4516,(R (R Z7636 u92 92) u108 108),Z522⟩,⟨Z1374,Z5261,Z1374,Z1374⟩,⟨(R u109 Z2315 109),Z6094,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3385,Z6852,Z3385,Z3385⟩⟩,⟨⟨(R Z718 u80 80),Z4919,Z7742,(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5504 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),Z6366,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3716,(R Z7177 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R Z7379 u108 108),(R u65 Z130 65)⟩,⟨Z1065,(R (R Z5065 u39 39) u103 103),Z1065,Z1065⟩,⟨Z1831,(R (R Z5686 u39 39) u103 103),Z1831,Z1831⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6542 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z395 72),Z4251,(R Z7567 u92 92),(R u72 Z395 72)⟩,⟨(R u20 Z1208 20),Z5172,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2170,(R Z5865 u120 120),Z2170,Z2170⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6772 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,Z4570,(R Z7660 u108 108),Z551⟩,⟨(R u20 Z1415 20),Z5296,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2333 45),Z6148,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3503,(R Z6948 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4958 u39 39) u103 103),(R Z7798 u108 108),(R u16 Z778 16)⟩,⟨(R u29 Z1569 29),(R (R Z5543 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2549 113),Z6402,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3760,(R Z7220 u108 108),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3767,Z7234,(R u1 Z9 1)⟩,⟨(R u16 Z787 16),Z4965,Z7808,(R u16 Z787 16)⟩,⟨(R u93 Z1590 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4102,(R Z7490 u92 92),(R u72 Z174 72)⟩,⟨(R u93 Z1083 93),Z5071,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,(R Z5694 u120 120),Z1836,Z1836⟩,⟨Z2844,Z6552,Z2844,Z2844⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4326,Z7572,(R (R u72 Z403 72) u80 80)⟩,⟨(R u20 Z1219 20),Z5178,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R Z2184 u108 108),Z5962,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 Z3195 128),Z6798,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z558,(R (R Z4626 u39 39) u103 103),(R Z7668 u108 108),Z558⟩,⟨(R u20 Z1424 20),Z5302,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6164,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3528,Z6953,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,Z7284,(R u65 Z31 65)⟩,⟨Z883,Z4996,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5600 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6450 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z4148,Z7507,Z244⟩,⟨Z1134,Z5110,Z1134,Z1134⟩,⟨(R Z1868 u108 108),Z5732,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2942,Z6594,Z2942,Z2942⟩⟩,⟨⟨Z482,Z4383,(R Z7590 u108 108),Z482⟩,⟨Z1309,(R Z5218 u120 120),Z1309,Z1309⟩,⟨(R Z2238 u108 108),Z6000,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 Z3306 128),(R Z6818 u92 92),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z575,Z4667,(R Z7699 u92 92),Z575⟩,⟨(R u93 Z1489 93),Z5443,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6224,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3595,Z7082,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R Z7321 u92 92),(R u65 Z65 65)⟩,⟨(R Z983 u84 84),Z5016,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,(R (R Z5631 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2713 113),Z6482,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4187,Z7528,(R u72 Z287 72)⟩,⟨Z1160,(R (R Z5130 u39 39) u103 103),Z1160,Z1160⟩,⟨Z2047,Z5768,Z2047,Z2047⟩,⟨Z3018,(R Z6648 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z504,Z4466,(R Z7614 u108 108),Z504⟩,⟨Z1353,(R Z5243 u120 120),Z1353,Z1353⟩,⟨(R Z2267 u60 60),Z6046,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3351,(R Z6836 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4906,(R Z7719 u92 92),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1505 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),Z6276,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3647,(R Z7125 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4070,(R Z7349 u92 92),(R u1 Z103 1)⟩,⟨(R u20 Z1001 20),Z5049,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1820,Z5662,Z1820,Z1820⟩,⟨Z2789,(R Z6516 u92 92),Z2789,Z2789⟩⟩,⟨⟨(R u72 Z332 72),Z4231,(R Z7548 u108 108),(R u72 Z332 72)⟩,⟨Z1195,Z5151,Z1195,Z1195⟩,⟨Z2136,(R (R (R Z5828 u39 39) u103 103) u120 120),Z2136,Z2136⟩,⟨Z3051,Z6751,Z3051,Z3051⟩⟩,⟨⟨Z538,Z4531,(R Z7641 u92 92),Z538⟩,⟨Z1383,(R (R Z5269 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,(R Z6864 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z724,Z4926,Z7763,Z724⟩,⟨Z1552,Z5521,Z1552,Z1552⟩,⟨(R u113 Z2521 113),(R Z6374 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3726,Z7206,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R (R Z7241 u92 92) u108 108),(R u1 Z18 1)⟩,⟨(R u16 Z796 16),Z4974,(R Z7825 u108 108),(R u16 Z796 16)⟩,⟨(R u93 Z1594 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),Z6418,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z182,Z4114,(R Z7494 u108 108),Z182⟩,⟨Z1105,Z5091,Z1105,Z1105⟩,⟨Z1847,Z5701,Z1847,Z1847⟩,⟨Z2852,Z6564,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4340 u39 39) u103 103),Z7576,(R u1 Z408 1)⟩,⟨(R u72 Z1241 72),(R Z5183 u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨(R Z3233 u64 64),Z6804,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z562,(R (R Z4632 u39 39) u103 103),Z7674,Z562⟩,⟨(R Z1436 u60 60),(R Z5308 u120 120),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2362 109),Z6188,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3536,Z6969,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7307,(R u1 Z36 1)⟩,⟨Z926,Z5001,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5606,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),Z6458,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4162,(R Z7513 u92 92),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,Z5115,Z1140,Z1140⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5738,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2965,Z6616,Z2965,Z2965⟩⟩,⟨⟨Z488,Z4414,Z7597,Z488⟩,⟨Z1321,(R (R Z5227 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2243,Z6006,Z2243,Z2243⟩,⟨Z3318,Z6823,Z3318,Z3318⟩⟩,⟨⟨Z580,(R Z4680 u120 120),(R Z7703 u92 92),Z580⟩,⟨(R u93 Z1493 93),Z5454,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z6246,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3615,Z7086,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,Z7328,(R u65 Z69 65)⟩,⟨Z988,(R (R Z5031 u39 39) u103 103),Z988,Z988⟩,⟨(R Z1788 u39 39),Z5636,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2731,(R Z6494 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u102 Z291 102),Z4199,Z7533,(R u102 Z291 102)⟩,⟨Z1170,Z5136,Z1170,Z1170⟩,⟨(R (R Z2056 u8 8) u38 38),(R Z5779 u120 120),(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,⟨(R Z3023 u60 60),Z6664,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z509,Z4487,Z7625,Z509⟩,⟨(R Z1357 u92 92),Z5251,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2300 45),Z6062,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3372,(R Z6841 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4910,(R Z7728 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5487 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),Z6352,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3668,(R Z7138 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,Z7356,(R u65 Z117 65)⟩,⟨(R u20 Z1005 20),Z5056,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1824,(R Z5668 u120 120),Z1824,Z1824⟩,⟨Z2802,(R Z6524 u92 92),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z382 72),(R Z4237 u120 120),Z7553,(R u72 Z382 72)⟩,⟨Z1199,Z5156,Z1199,Z1199⟩,⟨Z2152,(R (R (R Z5834 u39 39) u103 103) u120 120),Z2152,Z2152⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6757 u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z543,Z4546,Z7646,Z543⟩,⟨(R Z1407 u92 92),(R (R Z5287 u39 39) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),Z6130,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,Z6878,Z3462,Z3462⟩⟩,⟨⟨Z767,Z4931,Z7774,Z767⟩,⟨(R u29 Z1556 29),(R Z5528 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),Z6380,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3733,Z7210,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R Z7246 u92 92),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4981,Z7844,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1612 16),(R Z5577 u120 120),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4124,Z7498,(R u1 Z195 1)⟩,⟨Z1114,Z5096,Z1114,Z1114⟩,⟨Z1854,Z5712,Z1854,Z1854⟩,⟨(R Z2862 u64 64),(R Z6576 u108 108),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4362,(R (R Z7581 u92 92) u108 108),(R u65 Z446 65)⟩,⟨(R u29 Z1266 29),(R Z5189 u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2209,Z5982,Z2209,Z2209⟩,⟨(R u128 Z3246 128),Z6809,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4643 u39 39) u103 103),(R Z7688 u92 92),(R u16 Z566 16)⟩,⟨(R u29 Z1475 29),Z5421,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,Z6200,Z2382,Z2382⟩,⟨Z3566,(R Z6989 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7311,(R u1 Z40 1)⟩,⟨(R Z932 u84 84),Z5006,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1734 u38 38),Z5611,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2628,(R Z6466 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z276 72),Z4170,(R Z7517 u92 92),(R u72 Z276 72)⟩,⟨Z1145,Z5120,Z1145,Z1145⟩,⟨(R u102 Z1969 102),Z5745,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z2983 124),(R Z6632 u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z496,Z4427,Z7601,Z496⟩,⟨Z1328,Z5233,Z1328,Z1328⟩,⟨Z2249,Z6014,Z2249,Z2249⟩,⟨Z3326,Z6827,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z584 16),(R Z4696 u120 120),(R Z7709 u92 92),(R u16 Z584 16)⟩,⟨(R u93 Z1497 93),Z5459,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2444 16),Z6256,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3633,Z7091,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z4050,(R Z7336 u108 108),Z88⟩,⟨(R u20 Z993 20),Z5037,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1811,Z5645,Z1811,Z1811⟩,⟨(R Z2757 u38 38),(R Z6502 u92 92),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z321 u8 8),Z4210,(R Z7539 u108 108),(R Z321 u8 8)⟩,⟨Z1175,Z5141,Z1175,Z1175⟩,⟨(R u72 Z2074 72),Z5788,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z3029 124),Z6684,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z518,Z4507,(R Z7633 u92 92),Z518⟩,⟨Z1368,Z5257,Z1368,Z1368⟩,⟨(R u45 Z2312 45),Z6078,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3380,(R Z6849 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u16 Z682 16),Z4915,Z7735,(R u16 Z682 16)⟩,⟨(R u93 Z1529 93),(R Z5499 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),(R Z6360 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3707,Z7165,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4090 u39 39) u103 103),(R Z7370 u108 108),(R u65 Z127 65)⟩,⟨(R u20 Z1009 20),Z5061,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1828,(R (R Z5682 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2831,Z6536,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z389 72),Z4247,Z7561,(R u72 Z389 72)⟩,⟨Z1203,(R (R (R Z5168 u39 39) u103 103) u120 120),Z1203,Z1203⟩,⟨Z2159,Z5846,Z2159,Z2159⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6768 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z547,(R (R Z4558 u39 39) u103 103),Z7654,Z547⟩,⟨(R Z1411 u92 92),Z5292,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2329,(R Z6142 u108 108),Z2329,Z2329⟩,⟨Z3471,Z6918,Z3471,Z3471⟩⟩,⟨⟨(R Z773 u80 80),Z4936,Z7783,(R Z773 u80 80)⟩,⟨(R u29 Z1566 29),Z5537,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z6392,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3756,(R Z7216 u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7265 u108 108),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4991,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 Z1647 128),(R (R Z5590 u39 39) u103 103),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u49 Z2590 49),Z6434,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4138,Z7503,(R u65 Z221 65)⟩,⟨Z1125,Z5101,Z1125,Z1125⟩,⟨Z1863,(R (R Z5727 u39 39) u103 103),Z1863,Z1863⟩,⟨(R u49 Z2895 49),Z6584,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z472,Z4374,(R Z7585 u92 92),Z472⟩,⟨(R u93 Z1287 93),Z5211,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2233,Z5990,Z2233,Z2233⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6813,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u16 Z571 16),Z4651,(R Z7694 u92 92),(R u16 Z571 16)⟩,⟨(R u93 Z1485 93),Z5433,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6214,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3585,Z7034,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7316,(R u1 Z45 1)⟩,⟨(R u20 Z941 20),Z5011,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u102 Z1751 102),(R (R Z5626 u39 39) u103 103),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6474,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4176 u120 120),Z7522,(R u102 Z283 102)⟩,⟨Z1149,Z5125,Z1149,Z1149⟩,⟨(R u102 Z1974 102),(R (R Z5762 u39 39) u103 103),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u124 Z2987 124),(R Z6638 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z500,Z4450,Z7606,Z500⟩,⟨Z1333,(R (R Z5239 u39 39) u103 103),Z1333,Z1333⟩,⟨Z2260,Z6022,Z2260,Z2260⟩,⟨Z3333,(R (R Z6832 u92 92) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4718 u120 120),(R (R Z7714 u92 92) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u64 64),(R Z6266 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3641,(R Z7100 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4056,(R Z7344 u92 92),(R u1 Z92 1)⟩,⟨(R u20 Z997 20),(R Z5043 u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1815,Z5657,Z1815,Z1815⟩,⟨(R u102 Z2779 102),(R (R Z6508 u92 92) u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4223 u39 39) u103 103),Z7543,(R Z326 u39 39)⟩,⟨Z1183,Z5146,Z1183,Z1183⟩,⟨(R u109 Z2116 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),Z6729,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z531,(R (R Z4522 u39 39) u103 103),(R Z7637 u92 92),Z531⟩,⟨Z1375,Z5262,Z1375,Z1375⟩,⟨(R u109 Z2316 109),Z6102,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3386,Z6854,Z3386,Z3386⟩⟩,⟨⟨(R Z719 u80 80),Z4920,(R Z7748 u108 108),(R Z719 u80 80)⟩,⟨(R u93 Z1533 93),Z5511,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z6368,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3718,Z7202,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z139,Z4095,(R Z7381 u108 108),Z139⟩,⟨(R u93 Z1070 93),Z5066,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,Z5688,Z1832,Z1832⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6544 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z398 72),Z4314,Z7568,(R u72 Z398 72)⟩,⟨Z1210,Z5173,Z1210,Z1210⟩,⟨Z2171,Z5868,Z2171,Z2171⟩,⟨Z3158,Z6793,Z3158,Z3158⟩⟩,⟨⟨Z554,Z4572,Z7661,Z554⟩,⟨Z1416,Z5297,Z1416,Z1416⟩,⟨(R u45 Z2335 45),Z6150,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3505,Z6949,Z3505,Z3505⟩⟩,⟨⟨(R u16 Z780 16),Z4959,(R Z7799 u108 108),(R u16 Z780 16)⟩,⟨(R u93 Z1580 93),Z5544,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),Z6403,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3762,Z7224,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31584 ok31584)
