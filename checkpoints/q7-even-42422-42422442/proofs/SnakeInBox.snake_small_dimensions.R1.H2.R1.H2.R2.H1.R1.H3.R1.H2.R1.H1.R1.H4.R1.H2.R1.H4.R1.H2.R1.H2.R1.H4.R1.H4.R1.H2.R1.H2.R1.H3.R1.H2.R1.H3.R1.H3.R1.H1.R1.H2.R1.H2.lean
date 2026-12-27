import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s37035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 8560226106682844512324) (lf 57349)) (node (lf 31338833174565) (lf 1135019264605519939) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 963870381587218472) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986864231) (lf 936856480001851419) (lf 7986864231) (lf 7986864231))) (node (node (lf 1188989886728839172) (lf 3547567) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1071961176664227982) (lf 98967589650476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 9371909854331165917228) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 6125057697579801018376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465157) (lf 3539325) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 1044920334828765192) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975260727) (lf 8781587005880947834894) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1279055281468424204) (lf 1134996726899245086) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362575925) (lf 918821190502776862) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 1130494776001740822) (lf 6376054815) (lf 6376054815)) (node (lf 2072701) (lf 8707691955289546227748) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3277079) (lf 9076843033735778336848) (lf 1335435)) (node (lf 7046897705) (lf 1144052854756982908) (lf 7046897705) (lf 7046897705)) (node (lf 14362935430) (lf 963882476215304232) (lf 14362935430) (lf 14362935430)) (node (lf 8121032777) (lf 1044949473161969744) (lf 8121032777) (lf 8121032777))) (node (node (lf 24740957888517) (lf 3178841) (lf 24740957888517) (lf 24740957888517)) (node (lf 12148170899) (lf 112161863598126) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 9150539923744552026166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 860241) (lf 7674674271766769500168) (lf 860241) (lf 860241))) (node (node (lf 117110136283269) (lf 11678277678) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 136353804124246) (lf 1515577) (lf 1515577)) (node (lf 8120967255) (lf 738675560435449868) (lf 8120967255) (lf 8120967255)) (node (lf 140204310421719) (lf 8560036929110215540756) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15100797085) (lf 810742501865848876) (lf 15100797085) (lf 15100797085)) (node (lf 16980091061) (lf 7527055295275178770462) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 882795697320525860) (lf 15101305041) (lf 15101305041)) (node (lf 2089087) (lf 1153049058962374692) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 9076870070726705397868) (lf 11074084997)) (node (lf 1417261) (lf 138548935098396) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 7379508371979579588652) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 1130537662458789992) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 3539297) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 136351522422836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027423944) (lf 9298113881832055013440) (lf 14027423944) (lf 14027423944)) (node (lf 68727329169461) (lf 9076842994153359736840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224791) (lf 14362001475) (lf 12282224791) (lf 12282224791)) (node (lf 136901614297269) (lf 783712100156768284) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827037) (lf 698140415144149006) (lf 1827037) (lf 1827037)) (node (lf 66528440393785) (lf 1153049057888632852) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1466531) (lf 900815587818102830) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 1144001175227056158) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 828753601303609382) (lf 1925351) (lf 1925351)) (node (lf 141304359002337) (lf 8707800042780114944038) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 139648580960286) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 9298023798844391161900) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 140754334629998) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86871016292486) (lf 3342709) (lf 86871016292486) (lf 86871016292486)) (node (lf 6936804533563976614036) (lf 116561118134336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433477) (lf 1130480481410842632) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205941) (lf 1153022669072302092) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416376969) (lf 85767142006812) (lf 12416376969) (lf 12416376969)) (node (lf 1548467) (lf 9371729701549977747484) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1130504671472320532) (lf 15101305037) (lf 15101305037)) (node (lf 141303956283577) (lf 1153049058022850582) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 30239724216359) (lf 864791188510081078) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559289) (lf 819750793317302312) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 140754334040102) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 8707800052675719594040) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 90119) (lf 3326217) (lf 8707908145663846449220) (lf 90119)) (node (lf 2751782921) (lf 136347495546947) (lf 2751782921) (lf 2751782921)) (node (lf 125907840311429) (lf 105558351282216) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 1044942876092203076) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 385069) (lf 112161729380396) (lf 385069) (lf 385069)) (node (lf 121509793800333) (lf 7822338317239982850094) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017663150) (lf 8560027915313891016712) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12147925139) (lf 3441023) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 14227767374) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672278) (lf 1071941932593037320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113039213253971786519461942) (lf 1153055654555844622) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 121506572181645) (lf 95668450738216) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 1144001175226744862) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1044920335768289302) (lf 15101321431) (lf 15101321431)) (node (lf 1711436586065690684) (lf 8560172045895129923620) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 1153051260938453072) (lf 1409359877)) (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 116553870327848) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1071971070926241872) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887797121270128132100) (lf 3342681) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308920467) (lf 123156980039726) (lf 16308920467) (lf 16308920467)) (node (lf 5436465229) (lf 900825483825446976) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 1153022668803866632) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371475) (lf 12215148598) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558569) (lf 138553498501216) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120868937) (lf 882790748511567884) (lf 8120868937) (lf 8120868937)) (node (lf 140204310323383) (lf 8560117993903508357140) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1581213) (lf 954857684640038947) (lf 1581213) (lf 1581213)) (node (lf 9298023808193998979228) (lf 7527082316872943042590) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843877) (lf 1130517866685792292) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 1153055656032239652) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 1153056760375722092) (lf 13221601413)) (node (lf 7315234853) (lf 95668115193886) (lf 7315234853) (lf 7315234853)) (node (lf 15638012041) (lf 9371756731943835041836) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 109963377180726) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 9372062987713613070400) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 1153051256106614792) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429905047) (lf 16912769148) (lf 14429905047) (lf 14429905047)) (node (lf 12953526453) (lf 1116978477548240924) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 882790748645785614) (lf 1810587) (lf 1810587)) (node (lf 8121131113) (lf 7674584207470803320854) (lf 8121131113) (lf 8121131113))) (node (node (lf 88255274378863047984037892) (lf 1116988373153112110) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 9150548917749667250206) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1130517866820010022) (lf 1925283) (lf 1925283)) (node (lf 141304358772929) (lf 1153049059096592422) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 10134610055) (lf 10134610055)) (node (lf 7449468943) (lf 12214255656) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 9298059827641410191404) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 140753863925876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206178758790) (lf 3309943) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 138551351017536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 698140414741495816) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 1153049057351761932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1515657) (lf 1134992876326379548) (lf 1515657) (lf 1515657)) (node (lf 1564851) (lf 7822320292945868685340) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 1130517865612050452) (lf 14832803997) (lf 14832803997)) (node (lf 9445854497302812360888) (lf 1153055655092715542) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 56628540203047) (lf 1135007169977540662) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 954858784151683112) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1130517868027969592) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 1153035866164822072) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 9003074065242245660740) (lf 1106053)) (node (lf 57727112241161) (lf 1117009263874179139) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878649892996) (lf 918844280247222312) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577847527) (lf 1071964473856475204) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3342667) (lf 9597722763) (lf 9597722763)) (node (lf 4362444841) (lf 123156845821996) (lf 4362444841) (lf 4362444841)) (node (lf 8707800064226900869260) (lf 9150539922645040398388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976913) (lf 6789149491433807593480) (lf 7449976913) (lf 7449976913))) (node (node (lf 12147990677) (lf 10940022812) (lf 12147990677) (lf 12147990677)) (node (lf 105015642742935) (lf 16912449614) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716439) (lf 1107970729612066824) (lf 16577716439) (lf 16577716439)) (node (lf 136905775538391) (lf 8707538824106122330132) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551960982613777399830) (lf 105564055535656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 7527046288075924013086) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1130537656955863062) (lf 14967038111) (lf 14967038111)) (node (lf 141304224653533) (lf 8560226089090658467876) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 8781713156148537688168) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 105563585773596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028805) (lf 1135024762163740712) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542600) (lf 1130538760359821392) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093899) (lf 3490139) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412517) (lf 100067638165556) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 9150485886046581620800) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 9076680864566774104072) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256632915856606773254) (lf 13422362659) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524816023605) (lf 139654889193596) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549304248285167688) (lf 1062934733606715404) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957968363702) (lf 8707745989688981749780) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 123158188507292) (lf 1116987276527599660) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592287) (lf 7527136360068471586846) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 1130533259848810532) (lf 942183) (lf 942183)) (node (lf 141304358887615) (lf 8707691956389057855526) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 109961766567966) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 7822239236948668891180) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389500973) (lf 1130537662727225452) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 3260777) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447589) (lf 117659958689846) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 1117009263874179150) (lf 14295916691) (lf 14295916691)) (node (lf 136905641320629) (lf 8707529812508821061644) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118209782210711) (lf 711654507528044572) (lf 118209782210711) (lf 118209782210711)) (node (lf 1116998273120780468) (lf 774704903049543708) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826971) (lf 1071941932995690510) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164280) (lf 1153012774138593302) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229502117) (lf 900818892459933748) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 783720896249823272) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1130533259983028262) (lf 7315726437) (lf 7315726437)) (node (lf 141303956119745) (lf 1153055656166457382) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1237127) (lf 3506491) (lf 1237127) (lf 1237127)) (node (lf 96218744414351) (lf 639016) (lf 96218744414351) (lf 96218744414351)) (node (lf 12248998395249496195084) (lf 9298077842039919706156) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 7674476113383164837896) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 116561655005256) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 747682759421771784) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 7231862345302922264590) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1286299) (lf 783713201077731358) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 1116978477548552220) (lf 1466539) (lf 1466539)) (node (lf 9298167940976408625308) (lf 1071941933398343700) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153058410180968632) (lf 7674593222366639472676) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88859811120685952352403462) (lf 105558351306816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 864790088797028392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1130533261190987832) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 9076843020541638803512) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 1153056757691367492) (lf 1138823)) (node (lf 31338833158153) (lf 1135024762163740739) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430052487) (lf 1117002666804314152) (lf 14430052487) (lf 14430052487)) (node (lf 16577781927) (lf 1107993270875504708) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474180087848) (lf 98967723868206) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 61028331806735) (lf 9150449851752004452406) (lf 61028331806735) (lf 61028331806735)) (node (lf 909393) (lf 8707610875103090622472) (lf 909393) (lf 909393))) (node (node (lf 14295670933) (lf 548904) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651925142) (lf 136353669906516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272597) (lf 140754333794312) (lf 6510272597) (lf 6510272597)) (node (lf 140204444672183) (lf 8560027921910960783380) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12819095695) (lf 138549404860456) (lf 12819095695) (lf 12819095695)) (node (lf 12953559197) (lf 9150359766565317345310) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 747687708499165220) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445872513900345131196) (lf 9076734923155465437220) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 1153052362060709992) (lf 4630814725)) (node (lf 11745452171) (lf 116558702215196) (lf 11745452171) (lf 11745452171)) (node (lf 5436416009) (lf 1144052852273938472) (lf 5436416009) (lf 5436416009)) (node (lf 7449976939) (lf 1130533264412213352) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 3408225) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 12080234548) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396644407632502292552) (lf 963875879145553984) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68727597867093) (lf 8781587002582412951560) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546515) (lf 639043) (lf 10671546515) (lf 10671546515)) (node (lf 11511308769138242404392) (lf 7084261378811794538524) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1007711) (lf 1098963530625744908) (lf 1007711) (lf 1007711)) (node (lf 9372058511608756486326) (lf 1153035863748902932) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 417827) (lf 864786796906020910) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 9298023791147809767454) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1107975678689460260) (lf 1892581) (lf 1892581)) (node (lf 9445881521099733975230) (lf 8707745999584586399782) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 117658348077086) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302214667) (lf 864785691690139692) (lf 5302214667) (lf 5302214667)) (node (lf 139104127639725) (lf 1130537662861443182) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593105864873598982) (lf 3375473) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702591025301) (lf 139650191573046) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771796639890) (lf 9372062999808240975958) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104933028069) (lf 8707601870102859120652) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659209) (lf 783712101566103580) (lf 10134659209) (lf 10134659209)) (node (lf 516147) (lf 9371720694350722990108) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 140747891392526) (lf 2056395) (lf 2056395)) (node (lf 141303956300009) (lf 8707745990788493377558) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1026915284114751620) (lf 963869282075697204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 954857684640038952) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 1130537658029604902) (lf 7852630117) (lf 7852630117)) (node (lf 1157564759124213952) (lf 8781532985775163473976) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1188989884648439812) (lf 3408193) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 855780147877691534) (lf 16643981352) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 9150539918246993887276) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 7231799291609604079624) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 139651399532616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990909030104334484) (lf 882790748243132424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 7231952417295469838350) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 86866653634590) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 9372080982320913285148) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 140747421474836) (lf 8523620447) (lf 8523620447)) (node (lf 2072827) (lf 1153012775078117412) (lf 2072827) (lf 2072827))) (node (node (lf 1035923583015338118) (lf 1144019866924638272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 1116991671687872552) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1130537659237564472) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 1153051259327840312) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 8707800059272789360708) (lf 90117)) (node (lf 22542605918217) (lf 1144026463994478659) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 1116992771199516712) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 936856485035114564) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004103) (lf 3178821) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 100067101294636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 9298276000423524368428) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663206) (lf 6789140484234552836104) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 136353133035596) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 69826975162423) (lf 1153035863346249742) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10537312397) (lf 1134993975838007326) (lf 10537312397) (lf 10537312397)) (node (lf 4362575917) (lf 954849988058611742) (lf 4362575917) (lf 4362575917)) (node (lf 8523604047) (lf 1130504671606538262) (lf 8523604047) (lf 8523604047)) (node (lf 1711436586065756268) (lf 9002839860469435924516) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 729663413244969092) (lf 3293463) (lf 1153049061915164752) (lf 729663413244969092)) (node (lf 7046766601) (lf 1144052852273938499) (lf 7046766601) (lf 7046766601)) (node (lf 15436677254) (lf 1008918473160097832) (lf 15436677254) (lf 15436677254)) (node (lf 8121032745) (lf 1130531063778312272) (lf 8121032745) (lf 8121032745))) (node (node (lf 42333143932933) (lf 3211609) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308936883) (lf 11677581358) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407095822) (lf 9298113876334496874550) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1657385143260479568) (lf 8560117987306438590472) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7822230220957683957892) (lf 11677491246) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 138552827412566) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120885321) (lf 1130493675819008012) (lf 8120885321) (lf 8120885321)) (node (lf 140204310421687) (lf 8707610881700160389140) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1581215) (lf 819749701120606252) (lf 1581215) (lf 1581215)) (node (lf 12684992669) (lf 9297942726354516951070) (lf 12684992669) (lf 12684992669)) (node (lf 17248821469) (lf 1130511269615927332) (lf 17248821469) (lf 17248821469)) (node (lf 14093884496544902529118) (lf 9076861023945032040484) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 1153052362329145452) (lf 13221568645)) (node (lf 3020251173) (lf 139648446742556) (lf 3020251173) (lf 3020251173)) (node (lf 13490495625) (lf 7527082324569524437036) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 1108013062084804712) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453707914) (lf 3162467) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025196665124454420) (lf 138550545711156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15034097868) (lf 9371900858127027437632) (lf 15034097868) (lf 15034097868)) (node (lf 112434676557187077582389332) (lf 1153049057083326472) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429708439) (lf 15033172003) (lf 14429708439) (lf 14429708439)) (node (lf 12953526455) (lf 864776894657396764) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 738675560569667598) (lf 1810643) (lf 1810643)) (node (lf 8121147497) (lf 9003074038853966594068) (lf 8121147497) (lf 8121147497))) (node (node (lf 1351717) (lf 918829992434565166) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 7896161313535881281566) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 1130504672680280102) (lf 1990887) (lf 1990887)) (node (lf 141304359002305) (lf 1153035864956862502) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 11543085096) (lf 1433647) (lf 1433647)) (node (lf 128656552321162) (lf 9371810775139363586092) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104127393965) (lf 1108019659154571380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95667109314694) (lf 3162487) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759972) (lf 117660629778496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704818709) (lf 698136016694919176) (lf 5704818709) (lf 5704818709)) (node (lf 136905641074869) (lf 8560172032700990390284) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1220745) (lf 954848888547205148) (lf 1220745) (lf 1220745)) (node (lf 1548459) (lf 9150404801462079504412) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 882790749048438804) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 9076861016248450646038) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 56628003282983) (lf 900819991971561526) (lf 56628003282983) (lf 56628003282983)) (node (lf 1153027620231151800) (lf 900815587817930792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 882806692436803640) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 8781587028970692018232) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 9003056050843736145988) (lf 548871)) (node (lf 7046766631) (lf 138546787237955) (lf 7046766631) (lf 7046766631)) (node (lf 125908377182341) (lf 954868679756480552) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 1130531062973005892) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 4362461225) (lf 11543363628) (lf 4362461225) (lf 4362461225)) (node (lf 130305886822541) (lf 7379562419573154644020) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017630382) (lf 8707601867903835865096) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14295408787) (lf 3473791) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 14362001486) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650899) (lf 1130534357481406472) (lf 16577650899) (lf 16577650899)) (node (lf 113038991888536552793096246) (lf 7231799298206673846292) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8117414155484147122316) (lf 98959536488483) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 6420241643651337650206) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 1130531059885998102) (lf 17114603743) (lf 17114603743)) (node (lf 141304224719085) (lf 8707745998485074772004) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 1153052360450097232) (lf 2483101701)) (node (lf 7181017131) (lf 95667980976156) (lf 7181017131) (lf 7181017131)) (node (lf 5436416069) (lf 1117009263874179112) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 1130534362313244752) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797121271134789642) (lf 3359067) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8929043885775664726162) (lf 136351119769646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 7822320312737077985344) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 7674728314962298044424) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327047) (lf 12885426211) (lf 30238650327047) (lf 30238650327047)) (node (lf 66524816023607) (lf 139653010145376) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967241) (lf 936833944040112140) (lf 8120967241) (lf 8120967241)) (node (lf 140204310192311) (lf 1153022669609173012) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1843357) (lf 954857689941966892) (lf 1843357) (lf 1843357)) (node (lf 1564735) (lf 7896017198347805163550) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1044925283906158628) (lf 942181) (lf 942181)) (node (lf 141304358953199) (lf 7231952430489609371686) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 1153055660998295662) (lf 11074183301)) (node (lf 7315234829) (lf 98966650126366) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035269) (lf 7084369473998944649260) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389501035) (lf 1071986464089030764) (lf 8389501035) (lf 8389501035))) (node (node (lf 25840603750411) (lf 3424615) (lf 25840603750411) (lf 25840603750411)) (node (lf 99517816152213) (lf 112162400469046) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1117002666804363336) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187076642734132) (lf 1153052355618258952) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 118208171532435) (lf 16912449603) (lf 118208171532435) (lf 118208171532435)) (node (lf 136902151184565) (lf 1134992876326158364) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827027) (lf 936833944174329870) (lf 1827027) (lf 1827027)) (node (lf 66528306077753) (lf 8560027923010472411158) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274414891845003001860) (lf 1135002771931029550) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 9371909846634584522782) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1044926383417786406) (lf 1990819) (lf 1990819)) (node (lf 141304224751841) (lf 9076861025044543668262) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208351879) (lf 3309881) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 12885426216) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 9371846803936382615596) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930401964) (lf 140754334679156) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1204243) (lf 3342711) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 139650862661696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1130485978969063432) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 9076861010750892507148) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101165137297544) (lf 1144003926019784732) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564843) (lf 9150485866255372320796) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 1044920335634071572) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410315284664) (lf 1153056754604359702) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88858040197222780681601030) (lf 900825483422728227) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 963865983540641832) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1044936279022436408) (lf 15638241445) (lf 15638241445)) (node (lf 3285391) (lf 8707908139066776682552) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 9076861041537218084932) (lf 1138821)) (node (lf 3825541157) (lf 1135023662652096579) (lf 3825541157) (lf 3825541157)) (node (lf 1026937276696404100) (lf 954873077803057192) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1958119) (lf 1130534361507938372) (lf 1958119) (lf 1958119))) (node (node (lf 11476770955) (lf 3391821) (lf 11476770955) (lf 11476770955)) (node (lf 368681) (lf 136350985551916) (lf 368681) (lf 368681)) (node (lf 8707854109071898132620) (lf 9298113875234985246772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909421) (lf 7231871349203642138632) (lf 909421) (lf 909421))) (node (node (lf 14295474325) (lf 10603749406) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 17046683726) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038103) (lf 1130538755527983112) (lf 14967038103) (lf 14967038103)) (node (lf 136905775538359) (lf 1153003977911222292) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10551960982613777399822) (lf 109955994943523) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 774706002561171486) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 1130538756467507222) (lf 17114587295) (lf 17114587295)) (node (lf 141304224653501) (lf 8707800041680603316260) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 9003074085033454960744) (lf 4630618117)) (node (lf 11745468587) (lf 109961632350236) (lf 11745468587) (lf 11745468587)) (node (lf 4899512329) (lf 1135030259721961512) (lf 4899512329) (lf 4899512329)) (node (lf 1117020816129425608) (lf 140751448268880) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552835723) (lf 3539291) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412501) (lf 105565196386356) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 9298059838636526469184) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1153029265873731592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777031044682629126) (lf 13690830883) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524279119913) (lf 6346391615862070296604) (lf 66524279119913) (lf 66524279119913)) (node (lf 1549304248956272712) (lf 1130533258238197772) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9372063017957968232630) (lf 8560226080294565445652) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 303139) (lf 1116987273641484332) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 864777995108745246) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 1071946881670430756) (lf 843843) (lf 843843)) (node (lf 140204310388927) (lf 9002839861568947552294) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 112160789856286) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249731208) (lf 9371765739143089799212) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315497005) (lf 1108015261108060268) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961448981879698046982) (lf 3309929) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702859493557) (lf 123157516910646) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 1144031961552699470) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 1153003977374351372) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145159) (lf 774708756574732316) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 7822194192156302082076) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130534357884059662) (lf 1728715) (lf 1728715)) (node (lf 141303956300021) (lf 7231952421693516349462) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125906229436549) (lf 918833285130903604) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 810742494416699432) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1071947981182058534) (lf 7852597349) (lf 7852597349)) (node (lf 1157564759124410592) (lf 7674728341350577111096) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1368199) (lf 3522875) (lf 1368199) (lf 1368199)) (node (lf 131403384971407) (lf 14227767336) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124497688531386380) (lf 9371864818334892130348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735147) (lf 1152998479547695112) (lf 8523735147) (lf 8523735147))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 117661166649416) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206549) (lf 1130494775062216712) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150688575524852891828) (lf 7674584203072756809742) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302683) (lf 819741998096760862) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 1134992876326469660) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 8560036937906308562980) (lf 2056315) (lf 2056315))) (node (node (lf 100617059360903) (lf 963875879145463872) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 900818886352863272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1071957876786708536) (lf 16443547845) (lf 16443547845)) (node (lf 3375365) (lf 1153049060304551992) (lf 3375365) (lf 3375365))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 8707908152260916215888) (lf 1204359)) (node (lf 57728185999397) (lf 1144031961552699459) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794311) (lf 1135017065582231592) (lf 15503794311) (lf 15503794311)) (node (lf 1892519) (lf 140750642962500) (lf 1892519) (lf 1892519))) (node (node (lf 13624500363) (lf 3457359) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 100067235512366) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407095882) (lf 9298023804341949300790) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 7315726417) (lf 9002758780282980319240) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516339626117) (lf 11543085091) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 138552693194836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167561) (lf 698136016963354636) (lf 5839167561) (lf 5839167561)) (node (lf 136905775440087) (lf 8707601874500905631764) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8191210140077751713934) (lf 139648916504616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 9297933719155262193694) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490641) (lf 1130494776941264932) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345000124) (lf 1153035864822644772) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 78582687194285503361908741) (lf 3490079) (lf 9076897090125446414440) (lf 78582687194285503361908741)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 783720898397323308) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 1071984265065775208) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 3473761) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 116560312827956) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 1135012667535769664) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867061) (lf 1153035862943596552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159251) (lf 14227767331) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242388008) (lf 9150296715071022415900) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 778267) (lf 1107970729880502284) (lf 778267) (lf 778267)) (node (lf 2039929) (lf 8707908119275567382548) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 864786790463569966) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 9371810767442782191646) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 1130538757407031332) (lf 1925349) (lf 1925349)) (node (lf 9445881521099197104318) (lf 9002893904764476096550) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 1543626759) (lf 1543626759)) (node (lf 1062944631225090188) (lf 123155906297886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99740291179273090748661770) (lf 7822284272944942678060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900154029) (lf 1108016360619688046) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911371) (lf 3457393) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 109964048269376) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 137999715434523) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 1153011673955860492) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416376981) (lf 810733699330375708) (lf 12416376981) (lf 12416376981)) (node (lf 1007679) (lf 6715398554930970476572) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 738675560972320788) (lf 1663131) (lf 1663131)) (node (lf 141303956299961) (lf 1153029266813255702) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1026919682161262724) (lf 1116991674574110772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17248559295) (lf 963864884028997672) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 1107976778201088038) (lf 7315693637) (lf 7315693637)) (node (lf 1157564758855778496) (lf 9076680890955053170744) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 9740205152082650513412) (lf 3440961) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260774) (lf 16912449576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 9298113870836938735660) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 8559964864919107715080) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 13690847308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 1130511267736879112) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511255) (lf 1153022669206519822) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478020865789331144716) (lf 954849988058832926) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 783713199668396062) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 140754333892628) (lf 6510338079) (lf 6510338079)) (node (lf 2089211) (lf 7231952429390097743908) (lf 2089211) (lf 2089211))) (node (node (lf 1035927981061849222) (lf 1135017065582231619) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 1135006070465789992) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 1130538758749208632) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 1153052358839484472) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 9002947964452679057476) (lf 155653)) (node (lf 57727112241189) (lf 116553870327875) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 1144014369366392872) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 936856482887630916) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004101) (lf 3195205) (lf 13490004101) (lf 13490004101)) (node (lf 3154485289) (lf 105564659515436) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323533) (lf 7084369475098456277038) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 7231862342004387381256) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981059645083369476) (lf 3383707) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091751) (lf 138552156323916) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839151127) (lf 1062934733338279944) (lf 5839151127) (lf 5839151127)) (node (lf 69826975031351) (lf 9076861011850404134926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14832345229) (lf 1144001175226966046) (lf 14832345229) (lf 14832345229)) (node (lf 4362575901) (lf 1116979577059868702) (lf 4362575901) (lf 4362575901)) (node (lf 6375989279) (lf 882790749182656534) (lf 6375989279) (lf 6375989279)) (node (lf 14020088513050675347516) (lf 1153022670682914852) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3326231) (lf 8781713142954398154832) (lf 1089541)) (node (lf 57728185999369) (lf 86871887822876) (lf 57728185999369) (lf 57728185999369)) (node (lf 126458200129670) (lf 1135019264605519912) (lf 126458200129670) (lf 126458200129670)) (node (lf 66527500509225) (lf 1062963871671484496) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217805837) (lf 3277145) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 116559910174766) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 9150548930943806783542) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 8707691939896383438856) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 139652339056726) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510256201) (lf 747682759690207244) (lf 6510256201) (lf 6510256201)) (node (lf 135805995245751) (lf 7231952420594004721684) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1843359) (lf 864785697394393132) (lf 1843359) (lf 1843359)) (node (lf 16980091053) (lf 9371729702649489375262) (lf 16980091053) (lf 16980091053)) (node (lf 17248821457) (lf 936838892849070116) (lf 17248821457) (lf 17248821457)) (node (lf 14093884496544902398014) (lf 1153051257985663012) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 9076897092324469669996) (lf 10000375941)) (node (lf 59926403964941) (lf 10603528222) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638077641) (lf 7822230229749414133804) (lf 15638077641) (lf 15638077641)) (node (lf 15772246187) (lf 1130538761970434152) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046286980775231620) (lf 3195235) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 139650057355316) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15034097864) (lf 9150548936441364922432) (lf 15034097864) (lf 15034097864)) (node (lf 112434676557187077582389300) (lf 9003074032256896827400) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159239) (lf 15033172035) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 900805692213231644) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810635) (lf 747682759824424974) (lf 1810635) (lf 1810635)) (node (lf 66528440295481) (lf 9076861015148939018260) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 29140078370853) (lf 95662746656814) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 9150539910550412492830) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 882796796832153638) (lf 1892515) (lf 1892515)) (node (lf 141304358969569) (lf 8707908129171172032550) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11208302727) (lf 3178809) (lf 11208302727) (lf 11208302727)) (node (lf 3154436111) (lf 11677319208) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 7527172396562072010796) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 1130538762775740532) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 95668115988618) (lf 3252619) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424759956) (lf 123158187999296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433429) (lf 698139315229851656) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461525) (lf 8560226075896518934540) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515669) (lf 963856087936163868) (lf 1515669) (lf 1515669)) (node (lf 1548443) (lf 7379562406379015110684) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 1130511268542185492) (lf 14832804045) (lf 14832804045)) (node (lf 141303956185273) (lf 1153051257046138902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 56628540153895) (lf 918834384642531382) (lf 56628540153895) (lf 56628540153895)) (node (lf 565315) (lf 918829986595848232) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1130511270958104632) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 9002947957855609290808) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 3195149) (lf 9076843027138708570180) (lf 548883)) (node (lf 31338833174537) (lf 139646433083459) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026937276964864197) (lf 1116998268757737512) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1908967) (lf 1062957274601717828) (lf 1908967) (lf 1908967))) (node (node (lf 2885787659) (lf 3342661) (lf 2885787659) (lf 2885787659)) (node (lf 385065) (lf 116559775957036) (lf 385065) (lf 385065)) (node (lf 8707854109071898132676) (lf 9298023803242437673012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 9002749773083725561864) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 3506559) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 15033172046) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134423) (lf 1098963530357309448) (lf 14430134423) (lf 14430134423)) (node (lf 113039213253971785714155574) (lf 7674521155976508391444) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1302559) (lf 98966985670696) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 6715389548831227346974) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 1062934734277804054) (lf 15101321375) (lf 15101321375)) (node (lf 141304224719069) (lf 8781532974780047196196) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 1153055658985029712) (lf 4630585349)) (node (lf 3154468875) (lf 98966515908636) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874309) (lf 1135023662652096552) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425608) (lf 1098992668690514000) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887797121271134789636) (lf 3391835) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1482805) (lf 138550143057966) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 7896107289032050409536) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 8560172030501967134728) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371463) (lf 12886237248) (lf 47830836371463) (lf 47830836371463)) (node (lf 66524279136297) (lf 138555109113976) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549291054145634376) (lf 1044920335097200652) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 135805189939383) (lf 7674728321559367811092) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15101075613) (lf 963864884029186092) (lf 15101075613) (lf 15101075613)) (node (lf 4362592311) (lf 9150404802561591132190) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 1130531060825522212) (lf 827459) (lf 827459)) (node (lf 141304358953151) (lf 7674674288259443916838) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 1153056760509939822) (lf 13221666949)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 7379517379178834346028) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501029) (lf 1130534364192292972) (lf 8389501029) (lf 8389501029))) (node (node (lf 43432789794827) (lf 3178857) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702322573477) (lf 12214452278) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 9298276015816687157320) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028083) (lf 1153055654153191432) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782145171) (lf 17046683715) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622837) (lf 7084324429206577840156) (lf 16711622837) (lf 16711622837)) (node (lf 1827019) (lf 1044920335231418382) (lf 1827019) (lf 1827019)) (node (lf 8121131065) (lf 1153011674626949142) (lf 8121131065) (lf 8121131065))) (node (node (lf 88255274414894044026257412) (lf 819754092724666420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 9298275992726942973982) (lf 17114325175) (lf 17114325175)) (node (lf 1089999768121016482) (lf 1130531060959739942) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 141304224751809) (lf 1153051258119880742) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1171591) (lf 3359035) (lf 1171591) (lf 1171591)) (node (lf 61026049810447) (lf 13422362664) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 918828887218683948) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 140753998405750) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 112163608428616) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 738675560167014408) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513108) (lf 8707529813608332689422) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 237595) (lf 1144000075715338268) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 9298059818845317169180) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 1130531059751780372) (lf 14832738461) (lf 14832738461)) (node (lf 1121531563521933496) (lf 6789149506826970382372) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811084653856798556166) (lf 900825483422752832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 1144009971319816232) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130531062167699512) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 8781695115361749106744) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1153051260133146692) (lf 1204357)) (node (lf 2751766537) (lf 1144030862041055299) (lf 2751766537) (lf 2751766537)) (node (lf 1026937276964839556) (lf 963880277192015912) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911015) (lf 1098986071620747332) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 532525) (lf 138550008840236) (lf 532525) (lf 532525)) (node (lf 8707854107422429315212) (lf 7379562420672666271798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 7674593206973476683784) (lf 7449944145) (lf 7449944145))) (node (node (lf 12147925125) (lf 327715) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 117661971955796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650839) (lf 140747891343368) (lf 16577650839) (lf 16577650839)) (node (lf 140204444672231) (lf 7231862348601457147924) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 86441664369572064459407374) (lf 109955995164712) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 7822194193255813709854) (lf 12953559221) (lf 12953559221)) (node (lf 1144037465621446814) (lf 140747891458070) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104664527037) (lf 8781587017975575740452) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 9076861061328427384936) (lf 2483200005)) (node (lf 11611234443) (lf 112160655638556) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 1135043453861691432) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093896) (lf 140754334384208) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293049477) (lf 3318163) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 9371846814931498893376) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 8560226073697495678984) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238822162438) (lf 13690830915) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524816023593) (lf 6420178592157042720796) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549304248956256328) (lf 1071941932861472780) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9150697582724241866934) (lf 8707800032884510294036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 319523) (lf 1135001675037114412) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 7822284265248361283614) (lf 4228309039) (lf 4228309039)) (node (lf 942147) (lf 1098968479434702884) (lf 942147) (lf 942147)) (node (lf 9445881521099734106334) (lf 1153022670817132582) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 10603839518) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 7379562415175108132908) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 140754334613612) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105863866925062) (lf 3342697) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973625493) (lf 136351656640566) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 9371909876321398472788) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 7231862344203410636812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551422750854) (lf 774704902311346204) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499763) (lf 7895981168451274506268) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1098963530759962638) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 1153022669743390742) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 810742502000967812) (lf 98961281540148) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581121) (lf 900814488306286632) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1130534359494672422) (lf 7047258181) (lf 7047258181)) (node (lf 1157564759124410560) (lf 8560172056890246201400) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 14362001448) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 963864884029276204) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 8707529810309797806088) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 136352864600136) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 828747552714588168) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 1153011674090078222) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269907) (lf 864777994370547742) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 9298113862040845713436) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1130537656821645332) (lf 6510338135) (lf 6510338135)) (node (lf 1024123) (lf 8707610890496253411364) (lf 1024123) (lf 1024123))) (node (node (lf 127005875364007) (lf 1116998268757762112) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 918833285130780712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1130534360702631992) (lf 16443547813) (lf 16443547813)) (node (lf 3449251) (lf 8781713129760258621496) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 3162391) (lf 8781695128555888640080) (lf 1335431)) (node (lf 57727112224777) (lf 1135043453861691459) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503908999) (lf 1144024264971190312) (lf 15503908999) (lf 15503908999)) (node (lf 1908841) (lf 140750642700356) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3244369) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 105564793733166) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423588720623630) (lf 7896107283534492270646) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 893033) (lf 1153012773199069192) (lf 893033) (lf 893033))) (node (node (lf 117108525670533) (lf 11544059948) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 139652204838996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885333) (lf 698139315498287116) (lf 8120885333) (lf 8120885333)) (node (lf 136905775440055) (lf 7231871355800711905300) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302685) (lf 139646432993320) (lf 1302685) (lf 1302685)) (node (lf 12685058221) (lf 9371720695450234617886) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 828752501791981604) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513899808129212) (lf 8707908128071660404772) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 1153055660595642472) (lf 9463472261)) (node (lf 15771984011) (lf 123155772080156) (lf 15771984011) (lf 15771984011)) (node (lf 7047028745) (lf 9371729710346070769708) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 1130534363923857512) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907278172292) (lf 3490145) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 117659824472116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 7896161332227578953792) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528305913909) (lf 8707908112678497615880) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642899) (lf 14227767363) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719541) (lf 9297870667660967264284) (lf 106115288719541) (lf 106115288719541)) (node (lf 614427) (lf 140747891376140) (lf 614427) (lf 614427)) (node (lf 66528440393833) (lf 9003056024455457079316) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368227) (lf 900815587817930787) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 900806792127774750) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 140748495478820) (lf 1990885) (lf 1990885)) (node (lf 9408965512754617893054) (lf 1153029267886997542) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674252) (lf 136350046027806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 7896071249239915102252) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1130538762373087342) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911367) (lf 3482023) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 112163071557696) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704933397) (lf 17181925403) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028021) (lf 7674593209172499939340) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237129) (lf 819740898585133084) (lf 1237129) (lf 1237129)) (node (lf 94905178124558540946620442) (lf 783712102304301084) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 1130493676355878932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456441) (lf 1153035863883120662) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8412526040113556504708) (lf 1135006070465912884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 1116987273641295912) (lf 12953559225) (lf 12953559225)) (node (lf 7315693605) (lf 1130538757541249062) (lf 7315693605) (lf 7315693605)) (node (lf 1157563659344150720) (lf 1153029269094957112) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 9740205152082650513412) (lf 3506497) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071952929991475342) (lf 17046683688) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 9371900847131911159852) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438094895) (lf 8707538817509052563464) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 116561923440716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 936833943771676680) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511223) (lf 8560172033800502018062) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1279038238836817932) (lf 963857187447791646) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227824150015983770) (lf 864777994169024542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 738675561106538518) (lf 6376054863) (lf 6376054863)) (node (lf 2056435) (lf 7674674287159932289060) (lf 2056435) (lf 2056435))) (node (node (lf 8486322024707295297670) (lf 1144024264971190339) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 900819985864507432) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 140749837656120) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 9076897063737167347768) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3293449) (lf 1153035866970128452) (lf 548869)) (node (lf 3825541159) (lf 117653516173379) (lf 3825541159) (lf 3825541159)) (node (lf 117111747289221) (lf 900825483422728232) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012188368934) (lf 1130517868833275972) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 109960357789828) (lf 3227973) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362461229) (lf 109962706092076) (lf 4362461229) (lf 4362461229)) (node (lf 130306960629957) (lf 7379517380278345973806) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 7674584199774221926408) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537312403) (lf 3408255) (lf 10537312403) (lf 10537312403)) (node (lf 135802505339063) (lf 139651667968076) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986667543) (lf 1130533257969762312) (lf 7986667543) (lf 7986667543)) (node (lf 113039213253971786519593046) (lf 1153052356020912142) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 103914386137229) (lf 94568939094056) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 1134993975837786142) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 936833944711200790) (lf 8523603999) (lf 8523603999)) (node (lf 1711436586065756220) (lf 7674728330355460833316) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 872488965) (lf 3375389) (lf 9076861048134287851600) (lf 872488965)) (node (lf 1400875) (lf 10469310492) (lf 1400875) (lf 1400875)) (node (lf 15436791942) (lf 1144026463994478632) (lf 15436791942) (lf 15436791942)) (node (lf 108807751456828358694338600) (lf 1130533262801600592) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887652997285959254020) (lf 3293529) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308953267) (lf 117659421818926) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 7527172407557188288576) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 9002839845076273135624) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524279136309) (lf 136354475212896) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967253) (lf 828747552983023628) (lf 8120967253) (lf 8120967253)) (node (lf 140204310323415) (lf 7674674278363839266836) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15101075615) (lf 94568939372588) (lf 15101075615) (lf 15101075615)) (node (lf 16980091037) (lf 7379508364282998194206) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942032) (lf 936838890701586468) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14093884496544365527102) (lf 1153052357497307172) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 1153055660864077932) (lf 11074117765)) (node (lf 3020201997) (lf 94568603549726) (lf 3020201997) (lf 3020201997)) (node (lf 14027399305) (lf 9297969755648862617644) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234301610) (lf 140753058881640) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707908) (lf 3228003) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 9298122889031309770816) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434676557187077582258228) (lf 9076861008551869251592) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429642887) (lf 16643981379) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 85767141785628) (lf 16711622839) (lf 16711622839)) (node (lf 2056413) (lf 828747553117241358) (lf 2056413) (lf 2056413)) (node (lf 8121147449) (lf 7231862349700968775702) (lf 8121147449) (lf 8121147449))) (node (node (lf 88253503491431971867082756) (lf 954858784151855150) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 9371900839435329765406) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 936839992360697894) (lf 1990891) (lf 1990891)) (node (lf 141304358969537) (lf 9076843010646034153510) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1122439) (lf 3211577) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 12080021544) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162629) (lf 7822320301741961707564) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598572) (lf 140753864188020) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95668115988614) (lf 3277175) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002839869819446395028) (lf 136352327729216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1130484879457419272) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1153035863212032012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416360585) (lf 1116978477548462108) (lf 12416360585) (lf 12416360585)) (node (lf 2056381) (lf 9298023790048298139676) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 936833944576983060) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315284712) (lf 1153052356557783062) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 30239724199943) (lf 1116992771199623222) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 95662746484776) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 936849887965347896) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 9076734934150581715000) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 1153049061109858372) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 963886874261880899) (lf 57728185999399) (lf 57728185999399)) (node (lf 954875284611965060) (lf 1135012667535654952) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638257831) (lf 1130533261996294212) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3244363) (lf 2885804043) (lf 2885804043)) (node (lf 532527) (lf 117659287601196) (lf 532527) (lf 532527)) (node (lf 8117504253868195217548) (lf 9150485879449511854132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976937) (lf 1153011673687425032) (lf 7449976937) (lf 7449976937))) (node (node (lf 10537312389) (lf 3539327) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418967) (lf 16643981390) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 1130537656016338952) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672243) (lf 8559964871516177481748) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10551960965571011592206) (lf 100066497314856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 7084324430306089467934) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1071941933532561430) (lf 17114587351) (lf 17114587351)) (node (lf 141304224719037) (lf 1153029267752779812) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1153056758496673872) (lf 1409392645)) (node (lf 7181033515) (lf 100066027552796) (lf 7181033515) (lf 7181033515)) (node (lf 44535120437257) (lf 1117010363385823272) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093924) (lf 1130537660848177232) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293049483) (lf 3473755) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864371) (lf 139649654702126) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223439) (lf 8265042170506912530496) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 8707745983091911983112) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 12885450816) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542185) (lf 139654620758136) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248956272724) (lf 1130531059214909452) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9372063017957968363734) (lf 8560172037099036901396) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1843393) (lf 1008900885470511148) (lf 1843393) (lf 1843393)) (node (lf 4362592303) (lf 7379562407478526738462) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 1062939682415673380) (lf 827427) (lf 827427)) (node (lf 141304358887647) (lf 8560118003799113007142) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 1153056760912593012) (lf 13221798021)) (node (lf 95119232770189) (lf 105563719991326) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 819749695416352812) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501005) (lf 1099008061853302892) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789794823) (lf 3211625) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702322573461) (lf 116560447045686) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 9372062992111659581512) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320661) (lf 1153056753664835592) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 118208171532423) (lf 734173611149213724) (lf 118208171532423) (lf 118208171532423)) (node (lf 16711688377) (lf 7527046286976412385308) (lf 16711688377) (lf 16711688377)) (node (lf 2056415) (lf 1062934733740933134) (lf 2056415) (lf 2056415)) (node (lf 8121032761) (lf 8560036930209727168534) (lf 8121032761) (lf 8121032761))) (node (node (lf 99517413499013) (lf 864790088998453300) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 9372062969021915398174) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1062940781927301158) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 1153052357631524902) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 13690830888) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531386436) (lf 7822338316140471222316) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1135037413527748780) (lf 140754334695542) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 13422411848) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 1130493675550572552) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 1153003977508569102) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 253979) (lf 86865915215902) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 954848888547295260) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 1062934734143586324) (lf 16980353181) (lf 16980353181)) (node (lf 1153058410315186360) (lf 7231871364596804927524) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88859811120682653817520134) (lf 918839882200670272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904130) (lf 819754091852234792) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 1062950677531951160) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 9003056044246666379320) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1153055658179723332) (lf 1335429)) (node (lf 7046766629) (lf 1117010363385823299) (lf 7046766629) (lf 7046766629)) (node (lf 15503909065) (lf 1008916274136809512) (lf 15503909065) (lf 15503909065)) (node (lf 2023655) (lf 1130537660042870852) (lf 2023655) (lf 2023655))) (node (node (lf 11476787339) (lf 3490125) (lf 11476787339) (lf 11476787339)) (node (lf 532521) (lf 139649520484396) (lf 532521) (lf 532521)) (node (lf 8707854109071898083468) (lf 7822284278442500816950) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909417) (lf 8560036922513145774088) (lf 909417) (lf 909417))) (node (node (lf 14295408773) (lf 1335336) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 123159530176596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 140746616168456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672215) (lf 7674584206371291693076) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10671546511) (lf 123156241842216) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 7895981169550786134046) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 140754333909014) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 9002947946860493013028) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 1153051262549065832) (lf 4630683653)) (node (lf 15772000427) (lf 10469621788) (lf 15772000427) (lf 15772000427)) (node (lf 7047094345) (lf 1144050653250650152) (lf 7047094345) (lf 7047094345)) (node (lf 136355080077512) (lf 1062977065811017832) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112710479093893) (lf 3375457) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 112162266251316) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 954868679756595264) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415221) (lf 8707800026287440527368) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10256777044239291965446) (lf 639011) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11511308765289750364200) (lf 6715326497336932417564) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778315) (lf 1130534357749841932) (lf 778315) (lf 778315)) (node (lf 9372063017957162926262) (lf 9002947938064399990804) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 352291) (lf 1144008871808360492) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 7896071241543333707806) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 1130537657895387172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106302) (lf 8560172046994641551398) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543577607) (lf 3244331) (lf 1543577607) (lf 1543577607)) (node (lf 846771849111306380) (lf 116558836432926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302231115) (lf 7527136367765052981292) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 1099009161364930670) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961593105864873598986) (lf 3285391) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134702591025317) (lf 138550679928886) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 9372062998708729348180) (lf 16309182611) (lf 16309182611)) (node (lf 134706483601589) (lf 7674584201973245181964) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237141) (lf 783715955829489692) (lf 1237141) (lf 1237141)) (node (lf 499739) (lf 9297933718055750565916) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 1107970730014720014) (lf 1728667) (lf 1728667)) (node (lf 136905775554745) (lf 8560172038198548529174) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1026919682631049378) (lf 954862087988478004) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592313) (lf 918828887084204072) (lf 4362592313) (lf 4362592313)) (node (lf 7047258149) (lf 1098969578946330662) (lf 7047258149) (lf 7047258149)) (node (lf 9482770506747171569856) (lf 8707746009480191049784) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1188972292462395396) (lf 3375425) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131403384938639) (lf 15033172008) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 1144008871808450604) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735119) (lf 1153002877594271752) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161436819) (lf 3391869) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 138551887888456) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 1130504670667014152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040562678857908) (lf 1153012773601722382) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269899) (lf 900806791725080606) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 9298275991627431346204) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 1107970730417373204) (lf 6510338127) (lf 6510338127)) (node (lf 1040507) (lf 9002758795676143108132) (lf 1040507) (lf 1040507))) (node (node (lf 1035927981531652258) (lf 1135012667535679552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 954862082686615592) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1098979474550980664) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 9076861034940148318264) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3211543) (lf 9003056057440805912656) (lf 1204363)) (node (lf 3825541129) (lf 1144050653250650179) (lf 3825541129) (lf 3825541129)) (node (lf 15436792008) (lf 954875276826345512) (lf 15436792008) (lf 15436792008)) (node (lf 7047258153) (lf 140754334285892) (lf 7047258153) (lf 7047258153))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 109962840309806) (lf 12282405043) (lf 12282405043)) (node (lf 12322920481182758551566) (lf 9150485880549023481910) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 893009) (lf 7231952413996934955016) (lf 893009) (lf 893009))) (node (node (lf 117110136348821) (lf 11543273516) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 123159664394326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272585) (lf 698140415009931276) (lf 6510272585) (lf 6510272585)) (node (lf 136905775308983) (lf 7674593213570546450452) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12953313437) (lf 783720904101576748) (lf 12953313437) (lf 12953313437)) (node (lf 12685058205) (lf 7084333437505344225310) (lf 12685058205) (lf 12685058205)) (node (lf 17248821471) (lf 1130504672546062372) (lf 17248821471) (lf 17248821471)) (node (lf 9335178535360133824700) (lf 9076843009546522525732) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 1153056760107286632) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 136349911810076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 7084360466799689891884) (lf 14027399365) (lf 14027399365)) (node (lf 15906726059) (lf 1099005862830047336) (lf 15906726059) (lf 15906726059))) (node (node (lf 918820095354028164) (lf 3514795) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 123157382692916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 9150539929242110165056) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329300533) (lf 8781695088973470040072) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671546503) (lf 14362001443) (lf 10671546503) (lf 10671546503)) (node (lf 12416639157) (lf 774704900767809564) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844098957338) (lf 698139315632504846) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 8121147509) (lf 9076843000750429503508) (lf 8121147509) (lf 8121147509))) (node (node (lf 1400995) (lf 900815593925050414) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 1116979577060179998) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 140754334023716) (lf 1876131) (lf 1876131)) (node (lf 141304359002361) (lf 8560226090190170095654) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 138549069316126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 8265006130714777223212) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 140753461534830) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206178758790) (lf 3277173) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 12885540928) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 698134917183275016) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 7231952416195958210572) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1515671) (lf 864776894858919964) (lf 1515671) (lf 1515671)) (node (lf 1564861) (lf 7822203199355556839452) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 747682760227078164) (lf 15101305045) (lf 15101305045)) (node (lf 141303956283625) (lf 8707908120375079010326) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1368103) (lf 1144013269854871604) (lf 1368103) (lf 1368103)) (node (lf 17248559293) (lf 1135001672419213352) (lf 17248559293) (lf 17248559293)) (node (lf 7852564549) (lf 140748629696550) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 8560226100085774745656) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188989886728839174) (lf 3522881) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1071961176664260750) (lf 95669054717996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 9150548925446248644652) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485231) (lf 1153003977105915912) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190509587) (lf 3506557) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 117661435084876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 1130517864806744072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440148023) (lf 1153029266276384782) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1279055281468424212) (lf 1116979577060089886) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1548349) (lf 900806791724859422) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 747682760361295894) (lf 8523604055) (lf 8523604055)) (node (lf 2056427) (lf 8560118002699601379364) (lf 2056427) (lf 2056427))) (node (node (lf 2751782949) (lf 963882476215304259) (lf 2751782949) (lf 2751782949)) (node (lf 125908377215173) (lf 954863182198259752) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 140754334187576) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 1153055657374416952) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p37035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x473603990e4a397133428b51c98d4e17cc2e651c782c63c5a8e2c4e307e9470e02b8135000a01f28e0c045030646228dcc2f7237146fe45a8806863b185c033842486370c6c1b4831ca37b179c3b18632a29f06cc8a751bb8dda0a8c33751b9836a46d230fc8e910a206d42d5861f0e0e07b43d0826301cd20564728814a36f45d403e51b58bfe017c0f751b38d4e1d5c39a51b1836a03b417781ef026a46be42791ad91ae2082175c06d08450b9e175836105cd42f603990bca357050c2c88516991b044c2b484fa987f17a431646f78dee32341c88c3e8def0e1c1c08383188d1bc638c91148cdf1bdc2de86f08cd719bc2dd866aa35312ec2b08496a34f13ac2ae51a5812202f28d1c6a70ddd468635385f30ddd0c0e183830306f9467e1e48314a03f172c0114fe39fca3f8c7f28fde9fc71d3480f4fe19fbe3f8c3478fe0a33b21d446a4fe58e9e1d247f2519b823e0b928ccc0910181465e3bd87790fad1cde35386f28e671ccc2e1873683fb18640fe5195878643628c9c0e3046a024412f5191921e21ce1ae888110e5463e17e890910c723bc431518d8c221eac398518b84b2098411a80bea313024405f518782ee05c405f5185899e1aca8c1c09101c146060df8235004545fe17881eea2fb00742e64ffd8e921d3c7fe517b908a237e46b88dea2f30a7c1be5177837a18542e651758d121ffa8b9c3650ab945c68b88ac30d722aea8b8c6bb0d7a2c6a8b7c07b108321048b6c8f31001216e472885aa2d71a24466510d803644328b4c23304f1459e2578a709aeb37e415a8d74a2cb010c20951638b9a1df4356855ca2c31824317515f801e20fc47887dea2bb06cc85a81cc91db0e141ec47f58fea23b28adc3e507e545662a4855b091d455e1788bfc839306cc0e45155859a1bba3c2c7750f09454e304862c8d531df4354442d87ca175421683f2a2a31a1c119837c8d531aa42ae514f856a175c01a81caa29b1754218862690cb0cdc42588f110c9452e119809701bd4526374879aa28f115c2385145828616440cd40c78b260f4c3dd40c38186004c06351438aca0fe424751418ef6163c39587b8a27f05bc1dd80d1032544f637286d30b9944ee1c886550f1144e645e88bf10f91e763bd83c70b161f243dc86110736158c3ce91378c7644b2899c58b226544d63bc85670db61e7a899c77b0f9244c61e387ba82ff05b4272817ea25f15ac3ce512d8ef21e6c3ce86a70bda17323f2c04d081d1f8e00787e50fc544ae3208462a24701c489151298ef61c3c3dc854b0d65449e2cc87a7224b418445b51238a2a185c213512187a21ef288fc5e9081944762f58630a23706f418481faa233175c0e45117868e1dba88ac3cd0f6d444e27484ef0ab921a62cb81b08fd7183c0fd47e190ca21a43f087eb11c62344888c70b0b56189a887c5e70c5d443600f80e0a2170a9c1be51098aca124a883c60d0849408614f83169fcf40847ef87431fcd40863a787472041219e87b8866a1df05c487747bd8ef61ef2882c8d710d1440e0dd804f00454406266855ca1ff1104424481991e620626a9c395036135466a98d510ab943f62fb804f0821222e45a888aa1f7184c21350f9914643de4798840a1eb1114424c60d08451fc63f88848813b05dc04e50f391a2229646b88a4a1e302640704c9185723242877c55d06ce062a876c61321bf186c13d4833a1be20ca875c67104fd41be24e88398fee20e23fec7fd10651e0e3ba8782913741bc44d50e98c761a0a873c77b03fa185430c87bca1cb186c21150e38c3207ea870c1bd03f9226644c90df920a22da86ec10b022e008a86dc5c70ddd4366119827ea1af159427c50d58aee12743fe8898a1a742dc2cc50d18c36109a867c1bd0c3607f2866c5610976123a865c887101f239440750c9920a226240dc8d71035431e35386eca18b158424750c38ac60e84860c7790f3942fe4798884a17b186c0fd50bb905222e23fbc7f711351ff63fe90b9916e166285bc8f71171227e3fa889ea16b222c45a8846a1670e5c84850b1910a23cc45150af90be23bc41547b78ef61eda856c88511e6233a855c17302ee03823c3c6bb071a1e1a854c63b0ccd429e42f88ef11f54296119827a8c6f16e439846358c6a16e431b50a38b86171c34150a18b7216ec341509f8ff223fa84ec09f0c924242481c903120a236284dc121080e140246dc7f711b541e61c79078a133418447a50878716421a84bc31f212b0dc41415093837e07041be509184660972847c84b11e2220a846c45f0ab9422e3bc83a50cc61e7a844c7750f0d421e3ba86bb0f0d421683883d8a10721e4414c8f9105121563f088550461217647c885ca10302e40e7825ea0ff101c011507d81f61ad427d507b80e2108a83cc6510f1141de14f907584660e741be507382da05fa838c8f710f121fe2f984128d1720fc344c8f11095039e34485c10d150396072801901cd1fee3fd887e91871f8446185b6a0df2374485506d87a20f0c3ea506b899a13ea47bc8f911ed41963bb9064a0d321dc833c905106541962c2816f0cee0efc3d3819320c7243441dc8bf107541864828902a0bf027c12e505d873a0962417c903120a21da3fcc7f9105d416e54980a51605416625785770b31415e0b6838502fd41560b7857b07620642829c45d0919414632383770ab9) (ReplayFast.packedGroup 6 0xbc4432917e902723c4409486da362471a410c90510da0d72300c82111ae2012049cf910126014c039807100ce3dc47a48e872472180439d875d0ec63e647cb82f70c0a141c352870b11ce23ac46b8875100a20948fe4601a47201b477980671d0e01c47a480731ee2014c104923700fe0bdc40088071f3223cc45a888510a247a42d4860101d63e1a91cc07300da3bcc0338e8700e2014c91c523b8c1a107a91ccf711efa08347a482ef246f06d4132807f22ea07aa91ac0ed09c600dc08251e9836a08248f452338d4e1cba918c20900f948be2f28080a45b171c343522b9e2e3df47cb82e70572139c5fb4c919f0e3c5c2718f7d1f2e0b9c27e8c908127024c7438f9124531834913c449084548960de90bca44745fc35288c58e16231442947eb8e3e0c6a280c1bd0fd513f627e85430a0123a627180370a62228c45388f3116a221447483f50b561c2a910c82510ea22a290fc5bb0d0d4876305862ea4370dc413c52198b7a1cba90bc03709c603b41fa813511064856478881ca4270bbc0f752038092480a8bfc1b522fd47fe17882ef23fe3e62908c88509c623cc4518534a41f03b409a520d8b8a008a905c05900f9482644288f3100201f2902c5e500921104901c48b0821480602b807c8913122423e855ca3ef142c2ae51d382ca01f40148f168b5f060c02280be81273e4404985af240616bc8e99200a3c3056c78b51d38b9e3b5e307862e8b5f16bc2d48ed723c23e649028f7123ee016417891d2a40f212c47887ff00fd481676b860f0b9e18c42208f9b1f0e1d7c2ef8f96a3c3478476b51f98e1e173276bc5cf0c1a18ba077c6ab06f9024e7c8809301dd30fe22086308127480c04948c590ea23aa049c0930f1a183c90043f391e623142db41fb837a07ea049c3f301264812471c8f111c5024e1f98c3f1f3218347c981bd03f607e417683c9043e3df488d83011e92141c04991f8987f18343ae8f7d041a3dc40de81fb0e3e109a1f9d20107e63e640758f870c1a3e4c0de81fb03f2087c17683c91efa446c1808f490a0e024a1f9c0eb1f0e00b41f98f7100b208347be92090c010fce30681bd240e07ea075c60d088230fa049c0571b5236941f2802d00f220043ff88f311e2221440e91d507e60fd409a8f9708da136c27180eb1dae3c5c02282d90046048c049818706f9481e1859206a41345b403c5207843e3df2902cf71041a47da901c21f23ed48061048f70a3fb01e48fdc005026947d600f80c481df3e448fa80eea3ef47ec7be51f5a3e601fc40088f3110a18342f2863108823e1c0168f9b07ca0fd4270875f1f2d47ce306878ca3e306d402c917f8c0a45fa040c63b0cd101fe03f80010101475e18581fa993f18ec34349e78c121a1a3c6c5e50c5d1cde8eb8664861b1a9c3c586ec81df3e447c980ef1ee201641868f7d00fe47ec40088f3110a1cdc42484411f0e0f9401683f509c6180478b8f9905ee056c7a4460187ca180239bc059036a200440388f3116a221442881ef0b6618147cc884908823e1c300c02d07ea475427187371f2e0b6478b430d80b2183403f8801100e23cc45a888510a20c3430082ef05e23d247cc851523e518060da81ef0c0a47847cc430d8c02016403f880111e6221440388b510a247f4435878d1e92279c1788f990a2a0c324f3c059036a07bc4f38337193e181415684411f321cdc7c3478d80b201fc40088f3110a201c45a885123fa1ffc478881d10d60bbc19b82ad0f19180602c807f100223cc4428807116a21448fe886b036a1834176860103de0cdc7a485b30c0a0ab47cc91f523ee1cdc8f851fd80b21cec3a38f9b1f3247f417682ef061a47fe28a8f48a3fb06d40f781eb0c06098c7ca87ab01cd03be30681bd01de3df488d8f4903f6015c176830b00fe3e643ff850711e2207409a80ed02ca3c5a8fdc7651f3503be0778f9289e720a441a40ef837a03bc85e431184760df2186c60d084a1cd422086a71f0e47947cb40ef837a183417684f30c023d24186831101de47e67c38441084503be01680ef010245b68b68884a3ef052421240ef9b5236941f2802d07ea0fcc271808109b611b478b88071dae03bc45a804510d6008c19b8093055a0df4386c18702451806176805700fe200440488070ffe23cc43a88b511e2221445488eb10d6207419c8337055a1e348fa8f990a0e14cc09b857b076218047cd47098e1a16c438446019b4e1d7c7cb86a50e161c243009126a3eb183438f91f38eaa10947cb84411f0e479601691d48f1b015c3c68f8707ca00b41fa83f30e6e136c271846d1f323c5c76b8507008a04d4075818302451e362208af48e6f00b41fa91d509b63e5c2f3873689e70bb40de860d0e761d1c3a68f991f2e0c4c2f386a71e92173402b807f0ffe23c440e8f991f2e1a9c2f38f9b0c1a36a46d284270a06142c288813501da3c5c279855d0c824792279c4f30f1a1bb28f8c4411f0d47be0da860505ee07ba8f6c60f223547ae0da82ef23a707bc8e9884aa3d309940f64c2f868e30ba8f3c2771f2947963498f94a3c701340b551e18eb23e6a399c7330e6a184489951dd8a9a12328c6c6110f5647748c651df8ba2189a8eec5c70d19476e13381eca3b3199c8ebc5c70dd947561f285df09c20fd28e9c8f10ffe01fa8e8c7310cfe17328e7cb0f0cee2cba8b2c44322c9)) (q (ReplayFast.packedGroup 6 0x10c48d3430d8ea60c3241ec881107920c6440883090df22fc4374897917e22f243ac8bf112d1fbe43a87ee902321d4408480990ea20223f6c8b50fd9229e45a88a6904722d44114817916a205a44ac8dd1129181e477860690bf23bc42f485991f221623f9c8f90fe5224e47c889290e324144384861920a2182455c8d711cd215e47288568fd323943f4489d91ca2272406c8f310191f7e47887de8c0f232c30345b7919216da448c8c70b6d14fe459853e911f22bc29f4871915614fa437c8b10a7d2166456853e88b7224422d4857911e116a1aec87106b91fce437835c8463216411847e990ae08c201dc7f30075003e3f4800e8fcf1f9c00747df8fbe003a3f6c7ed001d1fbe3f7800ea1171e2c2f691d89f37184c20f4f998efa46127cac17322893e1e3bc912e9efb161489f4f718436453a7a4c77b22613c5e307911c81f305d407c46b38efa1aca11fc1bf047d1ed63bd87b48f731dec3dc47bb8ef61eea0fcc1bd03f107de0de81f6831705c40c541dd837607720edc1bb03b5075e0dd81d683b306ec0ec46478efe191a3cdc7790f351e663bc87988f2f1de43cb42ab83820aaa0eac1bb03a9066e0b9819a8f3f1de43cf4ef387264222189c06f06253a1e30b923e992301bc8f64c37879a4502063c77b018d30be03990ce91d315ac84548d589061042049c13702ba024a19cc431186d09863ed86db0fb107be2ff81b5185e07ba049c1370126019430d84231e92098409b84431f0e10a4049805b1de6186c7438f7d00ca06f464891e703f1098674381370126019419c861b248d096e12d836304c122a6221842281273a1c049486d80be06d490791af2369214e2188824863b185c2114093826e3d247b8805f012617fc7be8339041e10a4436831d026d0ce67a4813701263df43a783391ee206d42ff820f05de46d44298875115223548a686271f0e173c221916509b614c418ec5030a0e0c747cc43398672449c09b433981263df40de8f490e9e04dc22190bd1f0e0bb41f28f9b19223e5419c88e91f0e024c7be8221026e1d4c0b184fd24550ce60de81371f0e0f9485e82ed01263df47a4874f067223a67cc85fd0a0e23a48e34c91812608843a781370bf630dc8e3433981263df43a78f49037a42f41768f870baa3e6c1f2813702c63c5c64892170d4e140c19c51a7806e20928b5c6130845449e03390e4a22318ec33250e38bde480a83bc3c920ed187e107861e9f27117c24943398c220ce2743c169026d1c1e2d587069b4f163c8904c37806e45348568824985f45ac3134313837a0c4c87148eba44204d2435c1bd061618640fb484b837a475a412c3e50baa471240ec02d00f9201e0c681b089e313c48d347e189ce0fd61f283f48e1306d40f7461f836a17fc90943398f561cba0fec06f037a0c4c0fe430d8bda0c3209bce870126088c21e884b0a0604dc92583391ee21c247a485151f321d0c8f080930bfe088c404880710ea22d446a86270d2e187c7ca47098126088c28183391ee2492c21e91d3012617fc1118807116a214492791b91f263e6219cc093087a06f485e830905da0ce47a48875101220948e143d790ea202403f433991d6235404982ed06163e642fe8743222104de743884b0a06024c21e82231b4e3df409b8f490a2a3e641eb92251ee201648ff917f10a621d419c43d79efa04dc0a48f4886731d3c2fe87e1115223ac29986970e1104de049843d0446015c9288093087a088c0de90bd00fe0bb402b80930e9e140c21e82231b4e202440387ff10ea22d447888a911d621ac40e85330d2e0ce409b83d70af61c248938f990e3e1cac61b484b81263a1c21e822323d6492c6178f4906123dc4926884b11e21ffc8f0d25323c10c260de8308985f492c049843d044630bc7b89207249b024c2ff8223249a493c2134c2f812606f485e830b1f321d0c2838c2ea4a700a403e51eb9d0e3df48f592531e9147ae8f58f971ee147ae02b8093087a088c8f5525380e2024c34b90fb1f2949467b891eb8bfe47aa927c61b0c263dc47ca91db836a476a926c09300e601b47b892431de5492e02c924b037a3dc2925c05900ae3dc47a48309861242f2921c5ff23d148e60368426a3af18648eb4f9381261a7434b8f931f363e548cec63b0f561a0a83dc63d0ab93e5e03990d09f2318ec3c586648e8346744044093812610a47c8860d20f648e402f87411f22490c3ae8f990c0a06d417b87631f2e1a9439d85070e16239c46b884f03de183404984290412492a921cf910c1a024c2149243249736947435245a2ea01da8fbc51123ed49063069246a0f741ec7a4523f80e2145421252399f221834049842924723dc28d8c05f236136a62b284fa8e833e44306809308521d046d2c06708451d0691f8f711efa024c2148f911d0e01641069241002201c47a482ef1b4a3e64302850708661d048d88f871f2e3c5c2f484f508253696920801d002249147438f910c1a024c2148da91b4a10cc7c385e9082610442b2924b0a161444388855d08ba1732925cf91012610a491d5249991a06c2923c42908454916743924381263e4492185e908663e1a921cf910c1a024c911c4290c651d0610680590c0a1d049115241812610a44248f90a47f3e443068093247b10a491cc07308451c263848339076647f62bc9126910b487c3184865841a) (q (ReplayFast.packedGroup 6 0x1ea95bc04f08254ad603e880121ee00c2959c46522b54ac621f88d4a55f234c8afd1bf00fd0c16182915ea55b178c89352ab8bd2112c46a52a7809a450246ac04911a94a8687f9012a53b017421c8ec6a3b717a494250418c06476a182d041060a4a2c95051a583064692182d04100ba3b1c782805504d24a747fb92ab0d12204c9538fcb0c1e4ab406a808901163bac039922503f20c1413f8233255e060c02280bca55f3c1494e8ff700ba3b1c82092ab0d124a9c7e58055244a0bb4307807319223d8c90a8f4501da04d42818426a55b1264813807321e94aae94e8ff725560174763805524f61ffc03b52ab80ba3b1c012802b00523e8c7a292a38bd60b5616a81daa53b0174763927b20824a7477592a3004a00ac0168fa3202617ac95587ff00fe10a421c88d5204d4aae02e8ec70d124a9c7e592a980e643fa951c05d1d8e410402a927b253e20043ff90f70d124a9c7e5860f25463c5c8248fa3254a4a5482252a78c0622fa94ac2b725294a962f3875f0c594a8e820844525431a64813529d80ba3b1c820826900aa49ec013808b253e1ffc40980d509324a742229026a53f017403b8ec6a53b0174763805524f64104424807300ee3f2c3ff86030d1222fa94dc07110914a6623292978bc6456a945c60d25154a06301802725014a562f081caa527178c873529182320b92947c45d0c8d4a3614f831890cf219c19b52898ebe4122940c26f24fb01ec8ba81eca4f70174763927b25124a04775804724f94a2602e8ec7042a3e8c027843320254a069409035004a004402e8ec70412087c10a8fcb1fee3e8c648804f00963d8c8098f4500ae01e440090bf25114a2e22282eaa51343d4813928788d20fc23f0c7e120894a162208410a5071d94824528180ba088c763527f8c3607e293dc05d1d8e49ec93ec2151f4549ee02e8ec724fa3fdc93d82091f9549f602e821f1d8d49ee02e8ec7044640d42f5860f03b60d3431752798fbe202c05440318062091c0e45277806e0ad40e5527580be0bbc38452738bea076a938c29f07920c62937c5410a2d49ae2dc8422a4bb0e74848525b823241aa92cc13d01f1495e2f581d8a4ab00e42f19127056a22343f881caa363091c936512789c60fd202ec15d00b92456433833a82b31a5c92e405d922a3bac01e806700ba496c81a405d80ce01742fc9257084501760338159224e140c02e90d11f950176281805d227d449e7b191271f96082c0b18f452362495202ec42900b9449e7b181591e0a016c89384290886404c1f285d5244a0bb490b925882b32454775803d00c20564043515fa2be40d248ac9151e0a0564935526d8bc6072485a83f4a4d7018404f8087008601048098fa304b6091c9358bd504264952935c42b0862409c87a903482b3112422381592069457e34b9040922b457c7b181631e8a03b401781631e8a4954045805b122a112481a49158442246493589150fbd49ae441885320261a842269026a4d307ec0fc81db20ee0762933c5f703b5457e8af9258a4cb0dac12e515f82d2457a3f3c80f0fcd457e7b180ed0116016c7fb915f1f46498e020926180ce021a8afc02f013e070c0d98213048e0ad412d891f22be071a92fc5f703b148a6033922880bb110c02e525da2d6410292dc449010d49660b18f4498030c8418d82ef1801495e22381598d42409a02ed01324ae3c1402e85ff02d23fdc3a791d906720bbc7a281591ec5495e107925582d23fda24bc5ff042207b2248c4910a8a125a1f8c03707e149465908b270a322c62870c2770c2a4382478c27711e104c60768130a49f1b342e6524d87820f8a925c29f05c1490e1538f9881b308ec2e640d781b2002406b523f81f2008a385c5070e1548de27a8414a45717043325221865e2b02482c6111209432e2ed808b0066092c05490cb22b5484e8509160a42318243c6442d88ce10b21f8c4e307e1481e3af908aa407428c39c51ff8ac61e5a8f6c82920ad187e02f861ea3d721c441351e9a42222028f3c55f09f147862b0848ca3b317543a781eea3af043407c51d38ba61d2c313509b8066426a8e8c5df07e9471e13281eca38b0d7c18f4815902a03528e1c043236b17a420851af9032207a8d3c065010d461655c8b0f06622b7a8a7c2a501f123ce4798f7f04163db28a4c5a922b5205640a87e6a28f13e42a9848ea28b022c3f1514189ea21fa89fc067084144ee0339106a2631824318512f8c1618c288ec7350e5e0f2c88cc593033543a622f809ca12f0f2484b50e788d2456a867c09508fa44aa85ec05d04ca17fc0f6509b88d210b283cc5ef0821414630486350c621f148504905a1461cba47cc60921d123ce11082071ee523c630a81f891df206c00744258c361092473c0cb0fc5239630891d091bb018421148d7841248da432c05910c9232e0de90e691931dfc82848c780aa490a45fc05923d122f60d99118916b1dd489d48b38ef245223cec79d226522c62539146915f159484d419382de064a0e6c1b30399071e0d981c6839706cc0e5418182da06020bdc16d02f505f60b6817c87df0f941f743f187ca0fc21fbc3e507ed06560b78194832305bc0c8418f82de063a0f8c1b503e107ae0da81ea83db06d40f647a98eee1ea23d2c7770f491e8e3bb87a2915b1dd483c47878eea1e1a3c4c7750f111e9e3bb87a69103) (ReplayFast.packedGroup 6 0xefc3d292efa0c6064a976c617083d226e44d849aa5c7160c22b92e2a5d7070c12b52e9813e192412e52e78cfa1e9a853d0a705814b9648388f70f0d4b8e3d3889b09414b861b88258a5bf133427b52dd86d6096296dc6b9211148b635c8ef28e671ccc308922ca5b34264844487590ea243296bc7050f494b561dc92d38dfa1e92968c10302f54b3e8509130a59b1fd447d482d912a20b2963c6171b494b1643a88fea56f17d40eb52a388c61572950c4f720f3013483c529f8bda1bbc94ec5c70cc94a0e09286f9063149ee2f581d6a2bf01c4210513b8bc600c2775c2131dd541162f5903580820762809c449227530fe2f48c3e90cf4a5415b88669f97179c9044fa38bce17a48084f4580aa01da775c039252a42d48ea4189808a048c0b881890ab93b1e07882aa860b01ac8704159805645bc96140a7a2be211a02ed04500ba3b1c18280a702623f2c02c927b02b23e8c015807b100243dc4788f451dd600c496185e3206a11048094f459e8a029c036809101c53d16822805d1d8e0c1405381311f96016493d81591f4600ac03d87ff0d12200487b90bf11e2098c24b81ed206a16a4018844103923bac8098241012248f48ad8f4508ca011406052098c1247463af862ea2a7162c3dc5045814e0c1421488f180da45aa0acc30511e205647fbc42922d505660ac8f452596411402e8ec7060a029c0988fcb00b223c48b58ff7206a174c2ff927b0e924abc3134ff7a4f601747638441202600b490491d482b323c41828613014e109c281805d1d8e04c47e5805924f600a40ac90131fee40d403e84e3100a2294298873b0bd618ba7fbc05d1d8e0c1405381311f96016493d8f638052494c8b6885282b323c4182916b0882056481a4f0589ce4742478c06d014d223e25087f7111d04c603588f0814f04c40b280a6908317fc3a7914c814f3fdc420805d1d8e3c1402a80a71f96454c7b182ef11ad454e0ab8130a283022c0f5902781a6262e09387e2908321044c59012908304c40269027108142f63ff8689118d409e09880a71f9601747638203041a08447d18ff7254640d2420c8411dd6450481a92ab204e4a7485e514180ba3b1c21e90bda58a029c7e5805d1d8e3c143ff8689217a231c81a50bd900a22944208eeb0262013418286090bd24aac813929d0882104c26d841f0a0614c439d9152908304c402680a71f963c1402e8ec7108240d410885ff217a450482285d3087a1d2495c87410c4d42f60538fcb00ba3b1c42090350bfe3c14108842925721ffc34480550e124a0c85e8ff6a513170c9165283814e3f2c09882ef02ae3d8a85ec165026121062f4844122620c12098c0a71f9601747638f0500aa3d1401488411fee083403b8801026242fc7b190bd0b5217fc81a8071254248f60148433224d42f6782805d1d8e01540538fcb1e8a00a44208ff7041a42f2473c04703b104c63ff92150d1220040da927505de03b42d981eb11ce04c285ec0770ffe1a248e341c7856a071a420cf45108242f481a52238bee4ada85ec0a71f960174763821100523c1402a9245217921060538fcb00ba3b1c4208fa3040600a4782805500ee029c7e5805d1d8e21047d18203060a18240148f0500aa20043ff90bf0d12471c3f085a9208a179c3b1922300ba3b1c0148305224e404c220915290833c140538fcb00ba3b1c10485eb0052015403b88010ffe42fc34491c70b5216cc42080ed1ec601c442484290882449c8094841903201747638029014e3f2c0da8f0500aa1f8c0458eeb008e076c15682d7020a139482247e1842a178415d80771082072a386c04b2545029e05390351e0a0c1430a870d202648f47fb87e11f46110478b47e18bd21f8415a82b71e8a411427a804d0882104a91ec5e9060a4a0c8b0470d814e40d402e8ec71e0a0154182802d0e1a411491e8ff725123e8c10a8077100242fc21991d4a51318542f59161068e0d340fd801103b548f602e8ec7005a087c94f8801217e43dc94a8fa31e2e10a48ea470d814e40d43868304a093179c3b19160931701742198ec6904b1aac15547e180ba3b1c10f802b00aa01dc40090f7252a41140e585e32026110495290488e1b179c9449160814f029c782417d808a1c3206bc5f7009e49a2053d23d014e05f406b427583f241dc0fd417d80ba3b1c014923d044601fc40090bf10a609d206bc09f00ba3b1c111807f0ffe204c40090f70c3a3d140b281831fee1d3c3509049204e16945138a7714f21db40be92cb10523e8c45c802b117a166482c82890af6035a053d23d00ba3b1c111807f100243dc85f80551dd6009c04592c31f46029c7a292cb208a475413ad2c72025029e02e8ec7044648f403f880121ee3bac9618fa3004e42fc18286150fc2029c412835f06d609d412e81f900220762412d23d00ba3b1c77580270fc20c1430a88252026013c0ec839d24ba09740fc81f706e201bc19f8318904b48f441240a7a17e017476380270fc220340eb81db0482013c053901307ca17541fa810301fe262c3f147e18b9e17dc2fa87e12025446e037911aa47b0c1430a923ca597012c2fa82df03b54b26024840ea58f01cc0acc1590d4210fc81352c580ba01fc76352c38bae00c2960c5f7009e105295fc09522554af61238a62847f190c11f40f381e6136295dc5c70b761bca95cc02700aa)))) (q (q (ReplayFast.packedGroup 6 0x5a41704bd78086092c2608853a7662a222e8d3c50ba245aa421c08b015117469d193c500120d941bb825d006217442ad854910a60fac23684951085214e67c844b0d3a3402421d3a3278a00241b2837704ba00c41258a888ba31a7c67e40318ab6152466f8043008200fc24a93a10d3a34b401885d12766347469485490aae13e42718c6e8ba3182422892a51a7900c668e8d211a520d942a483730aae34e417484ff27a100269e293a3004a002430988431a5a174411188530062211c21191bf085201fa429c02502ea05dc881804b1a52347421a822310a60f5e1eb888c9087002487a93ba901f0d043174031a74207246904009a78a00240188613084610a421f880f21561a746a6480f9afa4e9214cc0590bfe4ee2053c0a7258500c6004869f0d3a3882004d3c527460a6487a82150bba00c442391bf1086203c125802518fe10a403b800900aa02a42358bd698ff08542ee8031108e46fc421880f04964ad495c8009015211ac9d98d4b088223c25ebc8f11a95216e0b88b4f0a92155c9e442998532092c03a836506ee097442d93b114c5216e12593c527460d941bb825d0ab605d42a4855702ee440c02585eb24f6125442d8c7f273e1e7c27f8bd7041237146af8dd708da139c6374bd797ae193c5ef4c7f849637046f182092795216e125836506e60c8410f885a8533092c9e293a306ca0ddc12e855b02ea15241b9817718fe0c8410f82992206012c2f5927b092a216e1728bd7241211b470d42998c1207e413181fb0262087c190824b06ca0dcc6a193cf1b7a022c4018fcb1e2e216c1718bdd05320cc45e9504982ee05cc13b80e89e2f1cec10f824b004a0bb49e78801100a203488280a908da36840268d5b066e0ae46de875f1b6931fe9e2860904960d941bb825d02ea05dc09881fb18fe440c2f5927b0c5e3c5c1a084291a8e378c6bec46d219531fe30481fb06ca0ddc12e85510aae3674648884b1afa36e482485171b6a141c39f834718fd4f4e1b9855710964e7c35953d189ce0aec62253c7a78e013c0218ceca78f33e40208da0a78b0ddc1b693c504fe1a74349869f1c764a2c71453c5a7460d941bb825d278e1a4c9e253cf80fe0094214807700ae35f40a48424a79b015c90753c5a742156c2a48d351b664f346848043092a38442368bd7042e07fc9e253cd842a298a9e5c46d17ad4f1e9d1836506ee09742ad81750a9205dc8818041092a1a4c7088d351a1211b412593c6a793040c27c8c6ea78f2f5c1048223278b374c71d93bd8c1e07e29d1d3b727454ea634b8e36a7434f149d08d30a7474ea41b2837704ba05d41b68177004606f413d93c127864e8c9e293bd1a614f16123824b1b5d4f0e9e1826904ca374a9e1c55b0aa215242ab8d4504ce35429e0c17702e603a29dfcdc504ca35229decd251a363484132824927454ede0ba8177276d4eee34f8d2aa77305dc0b980e904c649f29dbc1bb00454ed61d883d8a7674ecc23584671a514ece695846d1c054ec69d881ff042a33c29d8cd99041233b29d7d3af042e082c6cc53af9b5607fc6e553a9a75205dc0ba80230b9217149d6c37706da1a1c9d5d0ab04f14ea60ba8177274f06f401153a58d3a38229d1c17502ee267c01153a184923482459c567074222ca06bc61b00e6035a9cfc2d703ad4e760528180a73714942938af4a733129c0528181105a11ca9cbc5ef0bda13da9cad0850f114e4e2c8871f02a2145a9c8c77f271f19042ae538d837e06f413c414f8296053c011538b8af21ddc0b68858a713133427c41dd85be07729c3c6d50dce17329c2c5c30b721bca9c1c4530c1a109a969c3b925a542ee85d8598a70317cc953841326ff02dc0c5537d8aa6153428b4bbb8af215ec5dd43c5878a0f4c3ed536d8eea4db29bdc63d08c54de61d3879aa68b15bc9a2537782220b9a9bace8b1f3a08447ba41dd8bea07729b9c3d126e31c5c140c58f0f7109f6140836b04f94dbe2658870a6db4c843c4536b8046172423153598e564d629b4c11309f14d9e2c587c526cb0f443dd53538ac64d4a9b1c61903ed4d8626a80f8a6bf0e6c860535d8a86145a9adc67926ad4d660a48318a6af0efc2c387a68713163c7a442c58712071419982c4a6ab17c40ec52f781f64bda9a9c7cf21814d4616c86eea69f1ddc37e829d23221e929a6c6ad09b14d2e3578ec6a1d7032487553498be2075a9a3c7190f714b4e2bc92d2a68b0e9c8605343a0c24c0a853c6c1214d11ce22b8472a6831f2c99fc6dd0f354cf62c587bc8fdb07cc8cf45b78fda16da99dc3b3260315fc980533987661e92981c58326054cde480922ca66b0bb40f0832d1f5e4c2c7f65333871a1b0484453318ac60e942c587c1079a43043dc87bb0cb24c1a997c23307a209fa996c585077e4c0a995c13106354ca633c87a6a64f1c7c28b53258db64c62991c5ef08254c8643788fea63f161c96a531d89f64c6e2a98492a6330e943e593178ac61e6a962d2c508dd4c5622b846ea627046427d490392061a8a988c1df05f5429e1c690a721114c3e4318836a61b17cc208530b8c2a07da984c06b04fd4c1e308912ca60b134407c53038cee1e9a980c6fb0f4906562c280d103294bfe12b92fd8be2076a97dc3930c921e2297cc11105c94bde35a82e48943115c25052f580d6008a979c8390941480e3089202a5e3) (q (ReplayFast.packedGroup 6 0x35341348be91aae440c12b8dab048e2f426abc0a721ea34041bb81dd06da14c4074827f17d234b46a68e3b1c12355c8728dca9aaf0154219928097d3082493f8dca8a6335ac2a885490aae10fc27c85310412087c6ab8dcb1bd6186c72545319a5a10a421f8e0909c6398c6d5802700fe200440290bf114a3c1471f817702ea06ec01184291c7614c49e08d4d04d22fa2298c00906ee0db413d861b084e140c72385310e762f5a731c027042a46c272dc5e5088a18c272bc027005a34a26ebcdd7051e390e1448a849baf375c53f4df7a1b6199a6edc7650c5d375e14a8a9c9aab085410f8d9c8e0f0d0417241dd801218ec38381dd0bca199c6aa86090aa20db431781fb1b131a0c3df93469aab18249d6430d842a44ea0eec0090e0e0c340538d2d1a0238240138d5503ba36ac89d85e3108e46fc7fb92b5257201646a690491b9507766808ff70c2618ec9d681dd00aa41246a641dd8be202042328d55061a382403d8801217e456c2ef8e3f03ba0fc46b541dd809607726aac63b0412085410f8dcb1b5637ac0de86150be24f4c2e64707814e0ddc0ba836502ee095c8818ff71aaa1c1c6968e09004e375c104821f1aae372c6f58e430c2a04c40fd911b1a9a0bb46c480550a0e01e440087ff217e48548ea920f1c7e4b2c6b54dd782ee05d48818e09037615242ab8023009613e46b58db989c629ca6abc209043e372c4258dea8e0f1824004863b06ca0ddc12b855106da355c6dc87070aae18241b2837704ae00242f881bb0c760dcc3af86b30b9936e630485f10c5d355e304800906ca0ddc12b85f10c5e1824004863b06ca0ddc12b85f102ee05d4881855b02e20db42a481730eb21d743aa83e30f36199431890cd0361355605390f51a01029e0538ff7014e10f44634d3b8d2e3842074c37706da05dc0b980e921be0baa186c5ef0619344613193c091c71a5c714466d8b8e19b2463c6971a111c1e3dc86828bf7085c96141598d4233f2053c5fb014e33e434b8d090d42231c67e40a78012088c0ac80a71a52344434b8e111c3618ec69d87ff11c6184c213919d0d06140c70c87a10bfa1c1c6be4d3ba57242ac6a44d1184464aba053c00906ee05d41b281772206095c05386970d4234d469588c7887e45aa053c0a702ee05d488185ef0d2e1a846d98093061b120404040a78446029a0acc22300120ddc0ba836502ee1cec3a787490e86231c88182571a220c3469c8df71b6a056434b805900aa395c6eb8d5506164382688c2231a7636e40ac869700b2015472d8ddb2092355a186c17702ea440c1118d11061a34f46de81590d2e016480f4d1182ee05d488182231a2234f40538dbc9a231e2c2f7817502ee199c33585c920fd231e2a485571bc6385470d8e631c3117ee00483eb0bf61cec3a787490e86344411188c69a2315242ab8cf51a1a34546888e638bda0c34353878b26a213e2463c0090bf601fc3a18749100242fc34b88c70bf217fc2ea8e62918f1a5c01685d5100242fc1fa84db118e396c72f830d1cad231e309863b0d2e1ffc3448801217e175473188c700b207b413193c10d0a35643d58d568bf717ec1118f91100246fc85f88d31cda45327c8c5fb044601fa2fdc5fb19be33d47c8820b19e2212c2a885570d2e342430a8e4ba236392a7c8cf910bfa17fc688884b19e13e4601985d502ea05c43138339119e339485f90f707ea475489d84db1a1a33b416c804b024517ee2ea817502e208842fd86270672233c46990bf21ee46fc03f8cdf19ca00cc89d83f523aa33b426d8d0d0096399e16f81228bf708842fc85fb0bfa432c4008f9100fe399a865d0bf1cd93e4603f8d089cdb17fc2fe85fb0bf217547318d091ccf34448ce8d149cc700b48f2915b07ea119426d8e6d1cae398c8ce8e669cdb17b480f8e5b1f2239b280fc5ed0d4e0c3472f8ddf1f9718ec8bb4f178bde2372725c517084d35f62fe87430c4d2f5e3c5837706ca422c33781cf04ad2da60ba8177203d2376240841090b7083403e485382ea05dc90645d189c6307a14cc2f117dd075e1f5842910b645748ad403188d22a22004c00906ca0ddc12e93a3006238340eb8d0500824e842a4855b092a34c414c916b088e2a242348e248533002472593a900124e8c0eb8d05008236bc0188e0d0ba200949d0803f1ade490414c45d186ee0db40ff82171b9e38dc30781f90892237413f429989c649b20ebc00906ca0ddc12e93a300623834698802510a636bc02581d71c6e088c21a85d10532203e34b8e4a85334f0413b82991b9d1746004836506ee09749d180311c1a009469888531b5e012c0eb8e37086a088c6b78d4f00aa3d8a0ebce0d10a636bc0eb92410ba1075e2f58209043e075c6e78def0c1e203c0fd45d18ba2200485f8d6f1c1a05c42a4855709f20fc427184691c4a111463380a516d1214e5eb88531c6d2f5e10a913b108e46fc21a92b900f61a5c6a780591c964f0413b8dce90a7085489d8847111646fc92092b92526353c9458e24806300940278043009a4e846d78d051ade085401885d180fe3d1421c843d1a9e38949458e36806334c410a880121ee072496181c70bc238dc6f78e4f0ec603aa004d3a306ca0ddc12e855b0a924f14004803104961744021849517ae35f44298451274935f6125846d15112f5e2a480430ab612545eb803098ff) (ReplayFast.packedGroup 6 0x1043f389570862138c0428c128fcf0d940b8837317b22cfc0818c7f17a5114601f804100ea15242ab93c71ab613e46dc430d814e0c2402081dd0442085c0b48d9c861305d40bb802283bb029c1848e3f03b90c260eb8d2d06ee0d940dd8017037a095c6d593af048e0c220eec1d71c120774053837702ea0d942a4855702ee058c27c8d6b09c60a4c0118a8d0082095a0eec1d71a5a029c1bb817506ca05dc01180410619075e01880a700120ddc1b2855106da179422886310c12183c305885304f61ef402093c104ae4f0c0eb8bed17ce2f4433b8d35048e36ca0ebc37706da09ec1498c3d187619dc6d981ff1ba500c605380090ab615240ee81bd1c7e123c018861503ae1f9c71089e703f51f9e05381dd037a05d40bb87e703ae34ac0ee80a7037a38fc2ad8549091e0ddc1b2817104ae024c10b8df283af1a8400481dd0ab6152405381bd1c7e123c018861503f6279c61f837702ea0d940bb8e0908d200cc0118041007e095c6d58d6b048e178c0eb842b18c9279e30a863b0aa20db44f34c3f83ba00c430a80090c76156c2a480a7037a38fc247855106da07ec3508d2d13cf17949088d890cc900c669080311c521a5c7104031814e07741bb836d02ee05cc018804110a630fa018c0a703ba34844f3855b0a9206f471f848f06ee0d9412b8d390062392c70849e7923e34a44f34d398d4234b2694cd291a5a1a5469a4d29848e1a646d94d2183ba0ddc1b6817702e6183c61fc1f901c209fa4f3cd2b048e024a4abcd391a5117ee1a381490e3e0c620eed0ab06ca0ddc61f825703ba029c004836d04f234844ab93c3133e4ebc4e1824713ce17ec423888b1a86426c9df4d4380860c224f3cd4d04ca372a4e1cd9904ca350a4cfc63b13cd255e690836d06ee09e41b28c3f04ae029c0b88e3b0b8a267c4ab80a5138622a48ac4e3b814e38ec71fc17502ee010c0114e3b9a420ddc1b28c3f04ae029c2ad81710a92123c6f993af089221249d74d2186da0ddc13c8c3f1a4a346c69081ff1c6709945324e2d8f7e1e6a6f9ca2714de02945314d39848e368261fc0a7123f05d40bb81bb0fcf0104011430982ea05dc4c3802283bb42ac6e38d2b014e0ddc0ba836506da05dc13c8d4b04ca2484011804104ae024c1238a7e81d30adc5e940a781d2029c1848e2103ba1a6471d41dd81d2029c1848d011c4234b42ad854903ba123c704842f08d2114c57641dd801218ec05383091a5a05dc0ba81dd037a008c1bb83650bde440c12b8dab0366091c334804d1ad63404696802502e211941fe840711e235345468a29123e0154045884301fe1f9a184c1dd01d2002461f83089a231b343594c3f8bca18ec8bb861b0ab615241b98557244a30fc9088713091e1acc366866497af06f43b1430983ba03a42a8855721fe2f5c184884b0a2e4e0c8834bd7a4822f5a644c4330872380a5ebc0e917ae38cc34c8e5e97af34442ad80e90a9243fc247817702ea07740de8023004a00242ab8c891a4e34a410f807f100242fc8ea8d390ebe1e2c5eb929f024213e2644cd1121fe00242f2817702ea07740de8023004a186c0748c891c06379c10f807f100242fc8ea91d11c5932260748d110ab6152487f848f02ee05d40ee81bd004600940048c891bc6087c03f880121ee37cc02592250ba243426f9c37706ca095c6d0866b252a1e2c70a4c8988d2009434c8df3043e01fc40090bf25260fc46d9804b1ae12fa612b866a8ba305240b541dd991203a45f48cfd19be156c0ba85490aae05dc0ee81bb2206008c2478cf9009611a467284f90ba1077600481dd1c7e18ec07485e50ab60ddc1b2854904ae14c424786689c7f2fa4688c0e919fa1a646844c8997d233c40748cfd19be077430680090ab60ddc0ba836d0a92155c0bb8207276233d40dd91030e1a123c67c8ce509f211a4271876304f634241338c888ec717941b985570c7648442e687630eba1aca5f4c1dd01d205d40bb8be90412087c9d88d251b8e370488180270e1a38fc6e28d5f08d20fc4446815f101235fc02b807897d303a40ee860d001217942ad837706ca15246888d2500b2398c5f4848f1cae34a403d88010ffe42fc34490411a6a18ec334866504ae06ec8ea85cd1a721b349084e639a2203a4695842f17d234a2688c1dd24823442725c6991c0538fe6e3842f1b89355e02c92452081344607481dd0c1a00242f2855b06ee0d942a483730aae2fa42478d110c7619a433282570376173490886cd0d661d643cd4d11804e05d40bb8d110376008c0258d5700b201ec40087ff217e1a248208e291c224a1c6b84d579a2205dc0ba81bb0046012c6e38dc51abe11a403f8801217e0fc2688c0271a22371c6e28d99227642d49494d11804e016403d88010ffe43dc34490411b6644ec7084be9a1fe0772298c60d187d077607480a706ee05d41b281771a5a34047108dcb041207747049103061b095c95e8daa83bb0164104802708d210bc03d88010ffe42fc344915b0b5222fc0f68d111a9903a605381dd21ea34b471d8d01004e14c46ab8dcb04120164820884d10a243dc8df807b085203a46a68be910a601340258e09061a36aa6abc17502ee06f430d8023009a012c7048dab042a44ec42391bf17d242ac6a64be9a48e4ae2298c0a721ea340469681dd1c760ddc0ba836506da05dc29880e904fe))) (q (ReplayFast.packedGroup 6 0x34848248049008a011c6a48d631b42015403d88010fc243dc0408e1490d716cc66f886b1a42012469d486b8b661a8466f8d3f03ee00244358d5511c521ae6e28deb00b221ac03d4d558bde4ac2435d3c310d534fe00481f70022014c039806d1aaa30fc03d8dc5217a352266fc6a10b6607dc004837702e20db40bb8cdf1a7e0044029806d04f23554242830d018a090412a807b17d6270c4354d559aaa371a69fccdf001234fc6bbc37706da4eac1864d559aaa352a69fccdf03ee37ac9e18ddb00aa01ec435c7ff0d12125c4354cdf8b66348402380450c3601cc2ea86a103ee00249578def1ab6359c34b84851ae218ec8248d3f00aa35f45f58d770482467466f4def83ee01fc40090bf1101020645e85ed048202026f5c0c91bb71a5c2ad85510a92155c8558d509b9f05cc8c14dc19a9e36826dcc5ed0cd136be242848b1c05363612a80c49aab42f403d4d1d9aaa34748964d558aa20db41b985570d661e2c3dc4d1d8c761eac3424c3f887e3c5a435cdcb0d2e374a069c43f10d500a66a58d871a56371c01480270116034a014c07b257200a22d9c03106da01b41bb807304f207dc2d993c314c92376869878890d7120487e45b386da00c4036837700e609e4186800888a3184c34341f7801207dc22889e710d6353c2d9486b844608546d5445183ee34740eb8d011a9e085c67641f79a3a35546a781d703ee00c403988dc83ef07dc2f280a683ef07dc68e8d551a9e075c018806f02be23720fbc60d1aaa353c01880110bca076c68e81d71b1a21ac228862f068230fc1bb836d00d609fc0fb4d8d8bca35546a780310022076c68e81d703760ddc1b683730aae0c643c688dd00d607dc13f863b0b9a1b4435948dd841223726a7c0471a9d355668e93b10c1e3554676821319ea21ac68a4d559a3a4ec410a8d550c1e36f4435c5e51bb5212e1bb836d10d64c244254cd199ae19dc6684d899b1a36246804d8d9b1a372c1018daa9b1b084410e8d989b1333c41028cec9a9f17c412a81d89a3b34746a18d4e9adf0a345534d4f8892498268ecd1d1a87004401e80309a5b016c9074d1d9a5a05a46f58d1d040e372a696c1691a3a08841058dc09a3b05d40bb81bd00ca008a682c485230d337e1b285490cd619a42f6879a901f05d40bb85c9004510ee3088686801310ec712880f1a0a34b47068cdf1b5e00e44078429087638942228e37043a002403e8d431ade337c6d7843b1c4a203c2228e37043a34b470685e3007210a41bd855b02ea05c42a88557100242fc87b83f50396136c156812303123472004cd431ade014c02c8dcf1a4201140044d4399be36bc21d8e25101e111471b821d1a5a38342f1803908520f5e1eb912699bf337c00880470011337e21d8e25101e337c2228e3699bf203c21d8e2519be34162238d0499bf34b470685d50c3a06ec407842902ea05c40bb802d1a42008c66f80531ec635bc03e8801217e0fd48f284db1cce393a696c43b1c4a10fc407c80f1a5a01b46a74d2d9a8634b46824d438192350c6e7837706da09e41048e329a8701cc40741eb841209941778f4522ea07aa696c067101f34b471b916b101d1a2e34581c89a630ddc1b2817102ee02fc061804704b134b621d90f51c4934a601e80869a4305d40bb81bd00e6008a5f5c5e30072235e8b781c88877235c21d8d31094a0ddc1b28be384b2156c0b8854902ee030c05e80490919235e21d8d31094a156c0ba854902ee011c69080711b1a01b46a780671a0a014c6948d2d1b9e0ddc1b6817304f209941048b7b17c610645f5812f11ad34a669484391a0934a60338d289a73011c9db4d2d80e634a621d8d3102ee011c25285490ab605d4690d103091a461a21dc43b1a9e027c03680088877027c21d8d0500ce002221dc09f087616ce03980308877373c104809f0b6612942ad8549092610ec2178e371c1a17a49428d1d802200222d9c08b00aa373c2d98d8d004e4ae4069c7ff04ca034a2d9cdcf004e015468e8439257220043ff90bf1a421a2438482ed0b6534862d485ff0c0a38dc7298e870882439c70645b380aa05d40b9807102aa145402e917f0b6534766e7820d0b67057c6f740d3836a204c34481ed03d6034c2d981270fbd34361328aa099d3161c0c94cdf9b9e084471b4c7f9c5241046e34c6587261e2261fc2091bbd30f683483d8987701cc93f4be1a0b628fa5e8c17102e606c24f3c2090446372a4e3c37706da09fc53280732785255e1a483e291bb087c6e0470d85de29a2228c01d0c121d8a0ebc03103ae01b467141d780620ddc1b680c900e609e40eb8d010d3a114468241d7806201cc038836d01920ddc13c8cf104ca271c0da8ce919be022c029801106ca255c0eb85e511ba095c38681da938f33a4678836d06e633d418a820705de2f82386c2ad0a92155c38682d719ca13ec68684e501da00bc4e388ef91de041246ed25711b9255e018807319e209941b680c906ee09e466f801106ca09746829257049623769d88bd08fcf126455144518d2e3424186c613193d05660ac8d0083af09040eb43098c2a327a0ebc24726aa33b2014c02902ca3472053c75d243900c600480a70062075c0eec5ef0086113446e41d783ae07740dd81bd275e245a0eec30d06ca0ddc05383090082095c0ee8451007e1f9c95e8d1c8fcf155c2a4803f09f2) (q (ReplayFast.packedGroup 6 0x346e1df906720c2346a68ed32d224a416268dc58719ea064437c81250a2d343625a85989a1343f48718256823b04740c54707853e047c3834d058b0e23d48339061032633e6134935699eb0efc3d24cf1872620a447b907325ee3bca676c57f25ad33962c583cd0f71338e206856d2701337e2c3906720c2064417987a49923164c1e987bd068e050499587e091df022c01788ee991315ec3bb859923fa22dc3389067232a03240c94c87a24a1e9263fc59307a61ee25f3c4570a7d2f5e2a0854b138f1b8c98949c382820f2c18a49c18dba1e624dfc27b04fe024497a49bd873a4b84171498b870e4b6a471c7170ed5231e02684f1264522fe3318f8690d716143dc87b5075619c4979819290971c548fc4813a32e38d23f0c3d32231121e23d84870ab9061e0cc83d101c905f6022818723ea05f2078c0f11049125e02c84968ec7111c6944737809a48da2d9c20f23b1112e31d83f18c261a0a186c5ed0e6d0c262fe873d0c4d07b6008842282b30bbc0f741378db61e6a062c4810cc900a6004837706da00a4062813719c607b467e81590c1a0c2413c830d0932327c684430d805203141b6813706ee0c2413c8ce319e209940fb8be6861300a406281ed19fa05640eb8009240a33e421581f71a42353c0228ced19ca49544258cf482b30314014815903db04dc01480c503ae07dc004837702e20db424281ed061209e413f8d211aaa0094022804719f23fdc6728ced0186138c120926c861307b418693bd0052031468088c7061a0c24004430d83da00a406280091aee342434b85b31a0107b6062802903ae00240088d04826f01b401480c51b9e075a062cd4302ea05dc18693a7061a00c40b99183061a00c46a18009026e05dc1bb817506da09e406289c31242008a062c1f703da10a40048d43061a00c4682918708ca122c0bb8171017a09040408449018a3822186c08303db350c93040818bc602020e3c15d0a2d04de0b8817704aa02f2062c6a11c05020601c81ec80f700e42f181c8805304dc04081f700120ddc1b68d21005200c40368279133e271a014c029085200248718c89001204dc6824029826e002404085e503ee0ddc0ba836d02ee00a40e3860d1a42111494582790c5a0c349e189bf0046014c0388d0506da0ddc13c93c3137a27041b9807b10021ffc3448813018a41046928d451afe377c2258765062a321a062c55b0aa215242ab8d351ba635448a08d8e805300a41f88dcf026e3484062805900aa3512062c36d026e34841bb827902ee05d41f880230376203c01480810012481430681f70d0e03121f8c0290102002490281371a4207dc1bb836d00a601b413c899f1a9e031606286991c0631fc01691b6818b05c40bb8db31c2200ac5f5807b0482200406290bf253100a60fb8137006200a41f88053001202042f2837706da1834690807100da4a1413c8e5700f620043b187e11a4a347c68d81eb1a4d1f861b9836d062a05cc3f08dc51afe35141f28469011624cc529898b15951f8645f87e11b0a21ac6a04763806200740fb80090ec6271a45fcde31a8e21ae2348d0c8fc30db41b9832105de07ac18a8d4908d22b2a014c0531a563484038806d004e371c6c380291a9607ac6f343f1a2b200c400e8137001202042f2837706da1f843068d2100da09e454f93c30c761a142e683f101d51f868ac84410101071e015802d02e205dc0e38e571b4212146c645a980d6460a225c08b204d0fc62a8836d06e6155c38787b9254a1aca0f6d15b216a07220e3c44b1e2d04de00880310102002409b85b300b2183402380450092009400b8011001217940fb8c89038e07b46ad807b17d620043ff8241217e1a2494b904108ca48bc6b841ed8092322402c81f724a620043ff90bf0d12410491e804703ee00242d485e303da36cc13180170bca0d942a4863b0b9a1a1468e83d78cca02e433341c7991201640fb80091ac636849298d570fc21ffc7088e150d1218ec2e686a71c32181445f93b91a9104de040801121ea02040088031008e04dc1eb8049004a07dc435884b00fe200485f90f7038e378c9568d9c838f00440188049008a011c1b2837305c2155c2a484f9004a00240e38da11e0a0fc46da84651b7a1d7c3c5929e838f07dc00488e3038e4a541208e15240e386a471c5e324ed212e2ab80110c1a00242a8884a90d704dc435484b99222f5c425851721a121ae0088031008e01146ad80491ac6178c6b38025010207dc004807f100242fc87b929703921194120922f002200c402286991ae10f5e09b80110062011c0228049004a07dc6e28d5f1b32178c1eb45b38c1a396a09bc01124820206040843d010216cc004842921c610cc70440818102238c6e580590b6604dc704802d03ee00240b8817719be0044036886b1a9a01ec6d588010ffe095485f8689018a471c232914899bf02042d9817502ee337c6d581bb008e008a66fc5b311c602046e581f700b204dc704802d00f6200485f85e310d601148938d6a91c702042d981371c1207dc6908045008e35ac6d585e300fe200485f923c90d704dc70485e3005a07dc0b8817700f62fac4008241217e4acc0624137801201242459186810316cc03a800902e205dc3508081004a00b40158daf1b8203146aa8255026d020635085b30012337c69f886b1aee34fc0048daf03ee) (ReplayFast.packedGroup 6 0x6f413d53c98b1e1ef29e3c39f1c2a047c47353c5a61e0be2977d357077e161c97745a984fe16a413d53c385c24ebc0ec47a98e0a1ea29e0c29f0dc21b446cc43118efe0c429dfc4cd0aca0fe427b5351a0c24d443bb83b702de419c8308ce905ea0324410822704fd4ef6880806f04f10bd61dc858719ea0bd40c84e5b8efa396a9ddc045008e0b9a880c27f04f218540fd4e2d87421b74716423f8aca440204bc097047d4ee62b79345260e18ec06353b78dba1efc69551038ada0e7c88146378d4e18dc37653b389aa157292ac3cb24a94eb637185692759239e9d788e705c14ec647a8788a3b3161c1df906720c247629a3c3cd268d4ebe17085f505c9371e14f8dc6a75b047c83553ab8c9e1e121aec83b06b9407e17185f1203d16de48687a883d3418467a41e783d2079c2db53a98b22066a9d3d0711de54e962c8815103354e8e30b8730a61320c498453a18aaa151c27c52f18c124bc29cfd08307b14e761c28180a73313943a8539580c2019413c5381828a1fb29bfc371059a0962983cc7f260e031a96ed2dd07c54be61ce82c725f14de620a92c10092095a92fc39d039e497a957c39d039e4aba9acc7c307c54d561ce86e70cbe1e629a9c21f044608247d753518ce24d5a9a1c39320e54cde26987110da2409a995c75f0fa546761ce919ca3cb0efc2c391e526ad4ca676182171d1d4c761dc9342a4ff0efc93f53139d3a082c7614e3f853e0c52031c0631c7d4ace04f92b2a36f0e4c8db530992021e1297cc25106f94bde67b82211a054bd637682e2a5e7458431792f18c161ef2923d2471d3936ce2b48db2a5d318bc8b0860b0f6d4b9e3058730a5c30e4c8398831266d4b5e03080870026037a26cc4d90ab94b0e2c083bf19da04bc8f252bd85960df295cc0fb02d54ad67da8e9d04323de2959c7f91a9146c61c991b0a55f00f412b527f846609e485280c90ce249fc67452ad8c1e09ea94cc1d113794a5e98593630f6d4a4e0fa827aa50f09fc13c8615250b01940fd528382c60b8217fd30f05fd4a062148626a4ff418c9ab49c387a2270a93dc71918fd49de2708fdca4db0f3c83a525f816a095a92ac71f02a20c6270ac5691c29494e2358788a48f3a3c1028ec2a43f0a7c8c390770efa487a922c565263949068bd86c883fb164c1e981fca47b0e1c84452378e561ef290fc29f20ee0f243bf8d98a43b1b8c906c11905cd4826340912093871a0433f8fa284e30f240b9814113860df413887e0a40f0f44340827b060b186470c41fd83fa0c1470c52058dd236728fec78b05cd47e61b5825ea3eb160c97351e99bd6243a8f2d0630321476667a9283032147462a185530929450608c82a12281471e0ae87e10361470e0e08ffca2eb0ecc8ba50eba6ae43ac67451b78f12427c6a451b191ee20a41ce8cf11a921e241b892e8a33b04447b1519b8efe08dc1be5187873a074437082e2a2eb23d4480917399be37aa7b1c0bb1ec545be0e891498dc20b9a8a0c139260944ee09291ca991b13346465127813e4422892c175054241d287fc39321fe41ca88dc62b0dc21db2820c0dd208144660e7811505cd441e7e18f5d05de3fa2881c11b26fd43fe84f8ef2a1cf019c0b550e5839e4622870c3f92711437e0e8825ea1b701bc0fc50d38dda0b9271bc5651c6d43461738d3b09f9432e1cf919aa17b04940b5507f8c760962465c39d06e20b2c12b41fd83fa232c03587e0a0d316e490f4305860a232c037819aa0b70dc41b1837701b141261b8836305c5410606d8022a04f0a8c359501f85c60b9402581d89b4f1c5c6d34ffd8542008a7fbc593027e066a7d1c39d20ea424c15185cc9f2315941fc8db509ed3d8e2b6818a9e2f353c1744e098e523822782c27b1cce09fa736c3d10ef61ca439180d9a12603641be4e6780d607ea731c22704bd397e0af87e09cb70a8c1be4e578b7a16e439a4d8f9b1e0ba2729c37d212608dc2e64e29873a38a2727c0490829392e35685cc9c7f01843f04e3b88a6019c2134e3787f21232719cc7f0876031a714c2591c4b0b1c1be4e198b260f4c3de4e15823e062a708c6810b9938363718d9c9c131c8c2e64e03899e13da6f9c237251d37be1d690849bd71fec1ec4de38762064a6e7c56d1b9d376e1d180bb04b9374e33f928e9b9f0e8c05d81650315372e1d180bb2121371e1e5837c9b8b08dc3234dc1825e36f62c081909b6b154c2464db3873a047c05d818a9b5f193c3c44dab823213f26d0c29f02820c626cec3f909f936662e68d8d03ea0c5a6c7c37104bd3636389871d0b99361e3bb91fc9a3f15ac68f4d578412355a0f5c05903d536161c393949aff0e3c9cc485b80b2216a6bbc4311ec535c621891e88b6710c42d947078dc61c1a671c5f319c535ae1de93288613174c1844d67879a4d626b1c4cd26d1357e25384729ab7161c9784d55873e4be2420c20f1081354601b9126846306dc1184855836e21523f4c1b70fd1215e1f3885688b70f9c22d4d4d871e4e7267ac58719e933b61dc8cec93830e844e04d49872606023b1c0670ec5351e01c92969a8b17947d14d43886647926a0c5eb03b534fe3a18ffc81e30b3c07847378be61cda69dc04f24bd34d61cd93529a5715bc9bc4d27889e470a212c073084934963bc8171074e1e7c32e86570aba134c2e64d1f8ef2120423a91732181))))) (q (q (q (ReplayFast.packedGroup 6 0x4eec8c454f586e20a7c7824c6187263182a79c015054204349e14e15873e3852a78c1cf00a1475e26891d6a9bf0a8ca6f4dc782e6371aa77c25526ed4bde97b821f044637b2a76c1bf04b15386a708a44a9d74eec8cc52598c9200a2300c4d524b104ce3008132a9d30e843bc81710ade0df4164879ea6ff052471f4d8f8bce17ac1714cd98bd2104a5e2c04f1b1d2f0e5e285210a4e2f0a5e2cbc50a322f2266bc39d26fd335666b85210a4e335266bccd90a32335a9a9c3a1270e1e7a751d3531d46082c1108e909d474d4c74b82071d45539e15094e68cdb16f433654e786ea0a8c26c47fd8ada12320c7c57b0ffa063a662ccad0a5633128ebc2a123ad53962f89034a4b30a8492c54e3862609f2a70ca470522293aa6fc6d71f31394e1ce8e52a9bb134c3908516a9b720a40c04c9b9936370466354d990523532a6bc5ef0819393e2f78e4ea9ab0da41af82e8a9a704540284b57870a0e0c1c38b56a47f059c0b0923e906720cc0c84e2585a238920cbc19702d5363e1ce8049009a363aa68c39d03a2179c12c89bd06e2059417454cf82d20b9aa65c2a1299553362f882e6a997042407c406980d201ac71f54c99b822b1a7fed0931ffa0df2a63c8970b314e6e9cd8b190a562bc2a62c59724a214842938b149c87390c54e54c38b8616e437652f58376070497a54c180d201840b554bf9492293c1458a44a5eb172c2df92f49317262c1c39084a97b15ec1d894bb8b3220cc0c954b994ea148453c50d3a75e434aa5bc383070e2a529fcc3ad159d048e00d801102451b3e36793f8a863159ca1840f582e603d40cd54b58ace44f43cd54b3a56e3ffaa3dc6bd28f552c66b590991b5d52be84c8788a95b05140f9831a86030df41808278a957044c0c554a98bca42a29dcc5f50ddd358e2b48d6281eb03d41be464387a605c43bd83a721264ee2187c64304bd03d618780f4a85f004ca1754a78026004407054a5a33610ea725ce4b0ab9528e155837ca943197c36c8798a93f410421d4ff787a607ec7338ff6a93b163c9b2549b878e0e6c97485e70bca1e62a4cc34307c503d607a86af8d5e0aaaa2cc29d05fb0edc17e52d187164b420c4c189008a5162a4bc6e325213d8e1d18f62823b15a41d180b5023952561c58226a92719246ed5491840a3ad23d4c3b90f5147661e491d8a6934adc9a48798a8970f04a25544d87360f04a26548f853a51eaa46c39b026d522e1c38788a913135407c83750ab9458e30b9162a90f0e343c25449a15218eca2448bf874a22faa42c3a50d9a1e6aa41c3a506f952066d4855328e15036a069072a8e3159424a9471092551fe12b863b28fb17c4332547b871651ea731c1c31cc551ee8579408a8f323a433187ab0e4e37cc89e54778132118a983c3d30ef605cc8499307218151d600f801b01c551ce38b91caa8e30fe426253078cb24c1aa37d1a109f551b635586eea8d71cac8e554698172095aa33c6b109aa0aaaa32c34f07c5518e1d2866327ee23a2a0fc3c3072e507aa30c3c921494f3e1d993ce89af135c359545fa8a21e9aa2ec5c50b921a0aa2dc01f002a02faa2cc01f017d43ae833906121d5515e1c094408f5315fc3d454558db623a2a16d0731de603eca165453a812427c99954518726241c4878deba61e37aaa27c71f0edd51363e6944b868a0f8a09bc567026d42be08190aea89316e43425447854a0c62a22c5ff0e11510e47a8827071641cc1598ef2a8830ecca1fc33107b150f643b90612601089e37e8226a87716448e54245848a2082a1ac84b269f15aca1a53118db61daa113c3b9064e0a740b7858719ea356c9a789090192089c431931104f150e63538730a86f0e6c3cd54358cba1b643cb5237879a48da927c56b1f0e1e6c32b865d249d0b0608186bd058150ce30685cca8631b6c3cb527b8f7e49eaa17c01101c54e961e593a4a85b1ad4835530f87264c3a04bc273012d37de2f68df699231c6464854218be25082a15c1f304f150a685081daa84f08cc8488259284b011c6a0542382c6114aa10c04103b54766833906123b20dc4875541f84664274483883521d550760a48c3b0fd5506e02381daa83317ac12d54178d221e22a0ad3d30aa6450a36fc6df0d9e3842a09c04102d550462f386f4a81f41cc7c2940d85763bcaa05c6df0ee150261c5810320e5429e08190a6a80f0eb41ec509d872620a447b909ca1d70efc8754dc1876e370284ecd49213a1e22972d2e5263d50161dc9302a807182c39c5401905241ca9ffc21d1fe5499e0279266857b20ac42f82bca61f20a447b907305723bca17ec12f0b020bf49878190a7fb179c37753fb87860f8a857d0af05814fe636f85cca6130e4c9848d48a7ef097412c804724e5407e479901f27eb085c10a8ea2a03f084c47946cb8dba15ac80f46c7808e011417041e983d221da2d5c6cb0b561b1a9f9c3b32605384633f8e10a03f0e8480f879ea7e30b9402582e2a7df060c47353ed8032004406053eb8b0e0efc0c853e987421ba42b3879e99bf0efc66f53e782c64f92674c3bf19d10486203812121ad4f969e1804105c14f8e2148d46a7c3170c317420f841e3a729efc239016243a29eed2e927b717ac2f382e6a7b319c4064827ca7af171c2e08734a7ab13349e9c3f921ad4f462f686668237046c0e982e6a79f47a43d353cb837e) (ReplayFast.packedGroup 6 0x3d52263c059246107963058067244d05f63ae87591fba182c2148c1e80f7182c03d862b1b4901ee0f2817d0bd217942f5862b0b9e1d743aa87590e7601ec26385b11d9a3a3c754803909c20adc2d592948b631d643aa875d0b9e18ac2f585e902fa07942f2807b1d66131e2198f8f202e3f7439d802b056e072c433883f108a0bb434488df0d8a16c474392251f7a49d47ad43f7a2f6072a03dc07b1d9210cc80a407b8e7601ec2198fdd202e3e3c743802b1eb6219c17682ef244a3ef203dc6510c9e3a3c7668eb309c201ec01c8bf483cb05f42f485eb0c561d743058759098e079461084331f023a3c38f8201256a01cc0fd41e5898e17a42f5875903ca084c7c741e583ca27ac328864f098e05f42f485eb0c56173c3ae87550c161d642158c2320261c7c9428c391ef23a1c0338763251645ac3cc8edb1dea3d3402f8fa700660bbc137860307ee423c0f849eb8bca17ac3ae860b0eb22f6c03281fb0e3e404a263cc6902f9079614b81e5098e2ba2461c03903991e667c784e11f5107960be84c70bca1d543ac943123ea1e5c2b182970526316c2928c5e82fb131c2f285eb0c561d543ac81e5118632cc6039345138250c48fa8799269e2d946458cab18aa329c08181c5014a194c78d817d1db1230e0f285e90bca18ac3aa8759052e306ca1891f5269e304c5ea88c3182126f67c184e11ef5230e3298c3083cb18ac3ac860b0eaa1d742f585e50bd2131c4de81e50ceb0a5c53641e58b7a173c64581e50e3216ec2e78675196a32a485086771f4e0adc8254675996a27b44f58fdd1ffe3fe47c286b70c9e192c6a38883118619d43418ffa83cb27b46038c8b13d61be464a8325053a3f747ff8ff91f0a40b435b864f0c9632ac6538d470aca220c27b88c3099a079439c8cad1f6a3fdc17e8bae937b42d490e8cab186219444de8c54a16b0a5414b89bd17a9411e7ad82ef1f7940b693b8ffe98d31d743ac862b0bd231a2753d1e926713a7e2bc94c7267131a63058fdd183f10cc6d28ea8922b3a7c2708ea6898f40b43ac87550eba18ac2f585e5122a131c60f9533035e2ca425b8c68a05b1d643aa875d0c5617ac2f28915098e307ca99902d035e2ca2816c5250a3e2c6c591921d0e3e2b0c1928ad69fa3080474a4fb181f613f2634c4c51fd1307ea998c1f052631a2610cc211d653e067c08e8f04023aa27c0c42525693dd62a9854509ed3a962a585a6986330c48234d29aa2634a25c3cb871d163a941008e98970f2e1c10c820d1ee92e1e7c082031f61131e3ac875d0bd6179448a84c7170d30e601c8201205a3f4442384e111160fda263c7590eba131c3aa862b0bd617942f48c1f187140b60e68201056e3f4261cc651035e2a1c3288a910a3e149461c4fcd87723e962bc94fe98732a34a9a8a8e9867159427b4c219f1e08647ee44c78bd217ac31585cf0eba1d543ac8c210ca2193c0d784c716023094611c093200e40b4611803909c2309e8ae83f6984b12dc5764c23812640b415b8fe898431d643ae85eb0bca2e1c48a4bdb9ff23e941008fcc970f3fe41098fa49703109438f9224922b06bc3ac87550eba18ac2f585e50bd22e1c5c08a77122a149453649158e760f5448a865114ee2f6c60fc39725b92f6e5ea8bd90a3e159496f8bda97eb42d41fb4b81835e2e0432783d50e7624568238ff91f4a405415b8039122a4a525c0cbf51822308c60f84b70a3e30840d18717099a2e245c09511184d2fd661286c1186654e45fa4c338c9e30c62709014984b30943279046984b30442928c22970f1d542f287590bd218aca9b81af2a66306c61284b31866147c2928c31185a068c38b84cd170e30e45c4951189ee1504a8845aba2f616aaa9bc62b0eaa17943ac9533183617a40d79537186554e61ca94fb07c547762b091dd0b4d54de28f8525186230b4a9ac56525bd54ce1cd8798aa63157c835507ba72e19943bf907a89e74d0c2798190aa5f15e41c383b30b3222dc45c88c120c223dc3fd933921120f6437c86b506421db2948c29f067e4a42a96c6dd2a0150d63df943118fe195ca1a548d8f9a5232a95c3d10f6d54a614a8a28aa4f0a5c513528f8cae4a3aa92c65d0dca1e7aa91c3bf260146461c0943e84531ddc11491911ad552861c59072a40b046490253698ad24da2630c38518c147d61d294a09ba708ec6e94707877a47d226bc39f0e0d0aa615484d6aa430ddc014864906ca0972644c3bf191134962b78d24937f4f2c4df536d870e4db299ac263266930060928c00a42f0f9490b551f8802475c0114c85877232129cfc385273d4a6610b81ff1f7d34162f39298875f0ebc682551d87224222a8dc38f03012e262bc857b1711546639c876c98c30e3c63054d3839e534a90ec34d24394e7e9cf81808c0304243004bcb8af215ec2ba8bcaaa2f15e42bd8a60916b427c45a505f99e235241b8905e91db0ec4476551591721662a89c019002202f2a88cd1b217120ce4198598aa1f186c2e6550d976e14645da550b89f613e4375950980921042727c48b1c9d541e10e82031f7d08f611e8646978b2f1420755058aa6151427d5503871e41caa80c3a10f3d531ea63890ca9ff321c2cc54fd8af24ce2a7dc36906be0b8a060c01f002a0302a76c1bb29d943961ce825921ca0972a7cc56f0f3d0a1648e8285124153de1d98d86a777)) (q (ReplayFast.packedGroup 6 0xf8a72cc8f7266538f63ec876a9b571b8c6d54e2b84fe375a6eac5630b161f042d34d69878645a26abc753018d34de2c7855c8f3300e43cc48338af60edc4194c3198624d0a45ac8b51a99348619f937e9a1706dc0dc87f299a34b146324cb5917220a447b934309ca3bca655c599216e319264ac3b307b130c684f8c648ec71ad407d90fe8e97027c8db45f98bba1d8a2cdc63b0c7e09fa29ac5b90b8219a21fbc5e100720fdc2ef44ef8dd24a42274c3910ca21e2225ec7530bda1e2c8d1448d89f24c3427d40d78bba035a234c74b10cd0cee24085ed081a13bc274878b20f6166c25e40d78492084c0e440d38c2e4722062c04f0066348406b403383761df43bf80330bee499c156848d08d232546558de9018a136c76c8e2301a645dc61c40d38efe15641bd854f0a8e37248b2916319fe219471840c588d212340628ed91c450316234848d006630c406286131c5503162468469195637a464a8033186217e493382ad0bee034c3bc877b0ce2088406288d1220a229419d853507aa165c3ec8e34995712342348033186232ac7118613187132ae24684690066499c16b8e2f0bee0b546b484e50a8e155427d9223192a30c43bd86090c5233447154c95891a11a40198c3124ce32ac6f482d71c5e1d2439f8c9499571d1c3a78c959c62182c7114c8b91724162234c0331a7611a421f90fc911337fc3a78e4888d3120c240846890370e4c8428c648c4f110c89f44c7841608846e1448d80661a84655446986f20d9c12e4033891a3b6423480750066129422991cc891b123476c84690066034c34d8e0b1b9a00b42ed8467098e456a246c48d1db238e4350803288d33b643138469103612343bf8c8b1c99123601984a5091a3e0240dc695006511a63138033094a12343bf83790efa0dbc0dd8e391c16353c2f88d2f1bea17342348dcd0c2638f413d82671541189e01980d30efe1df40dd8627192a32d47058e3d0c2617342fa8e411846222440d815d02c605a46c58d6d1bda0ae491a4cb58d3600ca64ac0330d36340a313c69100673b643138c951c7a3e0c34980328c4f189c7c147458e921d3c6fc46278d3a00ca263d16d098d00ce069877f0efa06ec76c86271c1638e46a785f11a5e37d42e680331b9a17e43098e3d04ce32d43a28d02996b082402c927c8c4f1dfc3bd83f10c4d1a368e6868c984f47548568d568c4f06ec3138c271bea17c48e684471e99309e105822319e61d1622392628c4f1d14069877f0ab20dec2a785470376342c61386971a9e17c469b8df522c600cc6ea86271cba32d41848e589a17233c85f80d30d2e39346a78d37006622048ea8d0a9f071dfc3bc848d1f4e3b647c14fe98d3e38e27d4c77f06f20dbc3bd868301ce185413c4fa7a8fa389a7c7c6a11c71304e2708c129f071a747114f818efe1de4a3e4f4d8446341a30cc1631ad90c2e3be877b0c320c2c3984efb9836304c3608bf29deb1de43bd83e10b4a1f6216ac04b05a935ce10691f09a1739649658d72891b15642a3848f1a9e1232069c4291a16498c0694ee183b617c412e4d0b9dc23b6421e8e0b19573b646558d3a98070bc460140d39dc233ec61886131a1610a476c8d030d2a33fc69d85f706f20d9c06988d504b93b862188ed90866340c21492629db306ec2f58ca69bfb1a747134df58efe1df4a8740c58efe1de48ef86a10d2e38ac0628e4c9bbb1df43bd8dd18c321cba6c9c77d0ef64e8a6c1c43719fd355e3a4914c996b17543be877905ae17d437a93b909b61cec1fa90ad16c932b634c8e3c8d1b1dfc1bc836f0ef6184c47882790d1932ae61886131c7a32ac69782550d2638e2655cc310c2638f41bc8367013e097406986991c45329e3bf877d286532563bf8c8b8ef60fc240ec435103931a617882f71b05317e3828dfb1bba0bbc6c94c3f886210dc7034c398d2e38aa618c77f0efa06ec2fb85cc98471764270846707dd189e3bf877b0c4e1a5c1f88df48c4f1dfc2ac877d06f6153c2a381bb1846458c2e685f90c26189c3a2c6971c25189e2ea86970c4e1d1472e4c278d2e3932611c5f10bea308c2ff869d1ba1308e34e91d31ca130863bd80e6983f488c25d92c097eb17cca984bdb896a193c46e46c98ca6194458245df89c2177c3644b658bfe189a4f6c755234516de2c383bd1efa19f441d85b693d719e46c349c38722194446e48df8ef6270a46bc57b297521161cb909c907f0e842b19340901b20a447b817f1de5200619594068f33178c61341cd806a17840e647638492085446b475d873a41d48cd86868d8b0dcc1b6831483d7009c0f545b18a224bb22d5c42900f644ba275d2b5041a0804747444f88ba124a0bec07b0c1605f4214863083cb009c6ab417d8eb21d740be81e51d5201ec227912e83cb1d643ae817d00ea07947aa91e323b6119402b807b09d63fa49588c3f25163b847fc8efb004e022c03c8801101a092c05444eb8eb2182c3aa875d00f605f40f2844100ea478c8ed84a50b56104c6fe8dff09d611f436284f089d705f403d84410eb21d543ae807503ca478c209860b23b616ac27585651bfa37fc2d884870d8b144420f45b180f6182c24992ed10921174388917c8b5701d48f184130aca41ac20f41e582fa1104743417d8eb21d747ee87551ffe07947548d43111a2024016817d098e3ed403c80570626) (q (ReplayFast.packedGroup 6 0xcc0308dad1c46382c040824102ce340c217821517d601648e68dcc82cf0de41b3803304ae09046d685e300720fdc6e681ff0392211c44581671ada10ac6a8408182b601847058e230856056c0308081006636b410a8d0302ce35b470585470aaa13e4271829318cd02060ad80611c16388c19c8cad0efe151c3bc855521524f449cb8c131c81018619c815900661a8404982171872381c01980930efe1de43bd806119fe10d404082410cd651249e8846504c638bc6a38883217e1a244678497061238c43ad830a810310d4019809300721dfc3bc8081117a11944238665111617b46a18e2e80c310941b78c2100c223c49c6442580660de42ac83670a8e1de4212406180c23ea401e83750aaa024491f406180c23ea2212c48f17d10fde01e91a68673056c19c869d0d3e388a185ce310616372219ccf8f1c4d0bc61258d2282c307fc10a8cf282b705643bc877b0eca0f843ea4159806636fc0ad81591c920814600415982b650ac6bd82f11cde05640198dbf06ce151c3bc83750aaa18348de8e6b05d20aec0b08e1f09fe139c64989d7194e179472a86a50bc21cfc2ef88e10fe2194446141619af600cc6df8e6b05760dd41b382e90efe1df42a385550bd2173427d84e513ad056e1788e6f0a9e0dbc1ba855502c2387c0ad8d970a2e141c2128de1063e0bdc64e8431086639248098d1882b705841788e6f02b64a6c724415b9c3e05642fe87430672056c6bd416185e20fdc30d860d1c9211a40b0843d02ba34620b0c2f107ee186c30684691bc216cc0b08d1888d339bc72487431bc2153c1b783750aaa365c28b831f0a0e0bdc652886d10ca1d9a1fbc2f11cde00cc6df854f0aaa0fdc72485d708d235f446686890bf2365c28b91b9084a37822fcc2f11cde0fdc72480331b7e175c2348d7d119e43dc0b08d19005622f42d98de1037a37d42f7927c8b6700cc6df8e6f1c92175c6be802b11a646fc905416182c20562234c3f71c9210f421b8d191c6a019c8b581dd1cc21a3c72a43f78efe1df42f4917d08450bc60ac83210efa1dec30b8e871b2e0bc4724817d06164b9c3978de10a06017c1fb80eb05da05640198dbf1c3e178c90b81651af50fde1788e490c2e0c743bf877d00ce45f468c85e90866387a178c61705e2369468c42f19d0e365c0ac80331b7e00ac10e8057087a01f43ff868905e21cec1858d931bc20bb4a2242f19d0e365c0198dbf005610f410e805700fa46fc46985d716ca30020acc0331b7e37fc2d98d19043211a42fc82f11c92175c1fb8d931d0e365c21e805702b22e046f043f7a39a0bc473783f70ed239246ff80331b7e16cc68c82191bc235cc8ab884d086a43dc70f8f7110cb4a9c6bd43f788d216cc91285f91bfe00cc6df8d190432300c6f042f188d217e46ff80331b7e16cc68c821906ce0dd44448e6f05e239ac171876b056e1a944ed886507ee378470f85e91be90bc62f38ca7111239bc2d98d191bfe11a42fc80331b7e06f46f082f110ca278c15a84331af64a9c70f488988d237fc0198dbf0efe1df41b383750c164b9c03d87550b56173473582e3056e27422fccdff0e76222497387471cdd11a62d98d19252a3924a9c81bd1bea00cc6df8dff0056086417684691cd617cc70f84350bda395421281491b2e015c2fc5295aa7206f46fa8dff006636fc2d98d19043200ac2f385e91cd6387c94a88471116350aa9cc36f06ea0c5c7438314a5cf1df43bd92e68b6716cc600d1cd1bc116ce0ae8d9700be37fc177836f06ea077c18a877f0efa30046c986170b6616ac03d89e30b9916ce0198dbf1bfe084c3bf8e490ee216cc4c791c91c3d30066cb81df006636fc6ff82130a9e155473785170a0e30028abc36f06ea1be418b9156a85700cc6df942b042637faa15c0331b7e08540b38d1880d30f24119829f20ee44940bb95210d8e008c034942aaa6f0f1c9e4553586e20d8c17055118be23f2a831cd3900610d561aa83d88e0f1c1c8318f7caa1f0cfc93854ff8dba4ddaa6dc385100153661e58141067e4a32a63c7db116552ee3ed88bea3db47b445c54af8b161ed264ac385192951061e687baa87b1f3445f52dd87824b72a19c33d20414e8e2bc8d6a93d70ef44f551d5878e47529bfc3c321494d6607d9072a6831f0c7a4533f8f9a270296ec33d25194b2e9238203043a3f227d7c22504363a3a479c8f30426085c0ff8fae84530ef411450b9a1d642e2962c3c70f6d4096812869720353f0e75d82031f854ad60198da309c236da93ec2491ca9489e1bc92269d2f08540ff82171d2d3db67b682091d0542161ca90849db7092476d52779f42082c7bc52758772361a934d4af26ad49363e188bea463536c45c5227806609628f8c3a1267d47a685d8d4ca3c70e3c1258180a3bf00cc1bc836704b147561cd93589aff194c6bf51d3870e36ba8a6c3952299309625a8c24a2f71efc45f516d912a22ea8b4d4d91171458e2538598a2bb0f4c9b8514d86960f8a897c03324d142d636e87cd1a5536861e58da088e712a423950ad82263d8a838d071276940561d99014a11f0e9c0c55085867a49327c0c3951f01420e2b58e2ca05b1b741d082e4a02b0e04a1e94409fff0a7419386ff05f93fde7bb82091d193e9e2b384f89f07420c8394f81853e0cf41724f4d853e0cf476cc3c1062939761ca834b078e) (ReplayFast.packedGroup 6 0x233c91382570bda04343768e4f0ebe19942429422821b0e541ba803305c20f0c1bc88cf04ae060c36382e3244e17b407d86b507c61dfc3be87790ef61b8c08689bf22ee1f4c0d385d311aa43fc4c0927f144123564a7927f12d5233e0d7839506ea00cc17082e30efe0de43be87790ef60f0c1f188cf01d209fc13c91770dc21f4a467c375072a00cc17186b505c21dfc3bc877b07860f8c99593d105e206a407d8779119e058c97b48cf97be43fc59f48cd84fe4f2c82048c391e6261a05fc019002202fa45ecc3d03211fb614f87ec91530a7c19f82e49117198c6ed423b84764a3a444c56f020e062a441c5df0f71052e26a814b0a2d219e39387210b9921964178c9490b7198c6e5484d846609e4848951104ad211e2c587c9078e1ee240ec3851f0632523fec82911ee50b23d1c59922da11ba3c1c58f0f691da62b793451a5617e46dc4709905223dc9a1907d21111a2e3e083a10f35094e2c585630f72177c3dd402b8056080c02c868b0e110946128825306f91d16042808300451cbe3cd85410a921ee4849884a8d1b175402c8211103a1d045b246198b820d0414f85c30b7236622fcc3a5290a47d486086590b99177e30891372181175e38c8ce48ba718ec30985cc898f1c6488b4469920e2434414883b03260fce9a188ef1a910cee35387530e690c2e3b28634861301247278415056f17cc3cf42af8c7a0254231422b88461704231408180ae03b4099808083df163c38b87b483bb019c454415b98d2056c6e14159806637ec6dd82b71cc903a602291a480c3473403040818056480203bc5a51c5d018603b806102b200cc1bc837b06ce0dd426381dd01020c240f7822b01d210f46778d0f086233ec2f992a7067623541708ce71a0e338412f82b5049a2f4a115c43d19ed07be21e8cf281d300cc1ba83670d6a0b8c263836f087a33bc15b80e91d0e0c5467582ef17dd020603b861d00c200cc0ee84c706ce151c3bc877b06ea15544c98995183630742348c190ba60b8c185876d17e61be42d9838d0bae3bec35b86c109ee02045ea822b056e07bc6cd857f0af22d94879852c845700cc6cf82490d4237c46f4848120f107be0198773056e0abc66d8cef1b3617fc02c8b650d2e07bc46787a307720fcc487822b10e5175e18584c7006637e46878db71bb200ac5b2874110b5174e03b80610ef6131c60e837506de05642348c190ea60c5c5fe83b90d6a1de42e987d9180e175c040829517a9175e3bc8c1b070e1dec60e81590ab216942eb9175034a2dfa2ebcef327561e145a28c110c921ff22e9c77b183a1de460d807702b20d9c3e88c170ba613a43c18bd50c92489a2e9c57911ea23fc83088970f4e1a542cc446980ee01843bd84c7183a1de460d81590e761d0c3a286b50faa1f4c0d681a7168a2dfc779909919e910963fd82998646501a0eec1dd008649820eec06106de0dd40ac807702ba0c54263829908d2077421244698ea6364a212c77b183a0dbc1ba831517fa153c2aa851718be305214cc06106de0dd403b815d062a00cc26383670a8e1de42aa82e309ee0a645fe8efb1bf237641778d90853301dc0eecc3f0d1a0772123c7530cde468427c415b85e63602074cd13006633bc67b836f06ea33cc18b8201053101de03b82470ef21df40ac8061084a10bc019837906ce175c2f485e504b215542a384f700661de42e980e908d2056c6db8da308663bea234c5550a8e13dc3bc8df908d23bea0adc15b0492383c72884331dd5056e5ea8bd3056e10cc70b40e98ba600cc67b8cef02b603a468745d38066174c67b821319dd175e65385c50c61174e0198215043e367a273c1af0fa511a66f2843319ed1096019836706ea0b8c3af8634848f01dc03081590a9e0dbc1ba855502ba058c212803d234e0c541238517202510be3af93fc884b00cc1ba806106ce0b840ac877f06f215642a387790ef6155412b846905e210942178d2709f2139c2f385b3188231141f68e1709ca35922d9c0330b65139e3bc877f08d2139a2d9c5b31b3e36dc15c8d5c89cf1de43be803306ea0d9c17085550a8e13e437a84e7256a16cc6208c4707da193c70745b39aea0adc15d8d6089cf26ac65344698bca199a217c5470aaa153c2ac90ef06f20d9c019825706ea018417081590ef21dec17884251a4e31c46218b4f09f2514c6374425892a124c2f480430826169499584fa87ef084c0ff8dc2848f1d64973407780c2056403b80331b5a37b41fb8247056a18621fbc03306ce0dd49414247806636b46f682130efa0dbc3bd8375048e47341fb8e870c2e0c5439887531c16151c2aa8e4109ee13845fb43f79b9a37b41b783751c8a0c5c14c4247806636b40408bd30492091c1fb40779a060dbc1ba8077239a109418b40779a0648942128dcd1c8a340c02c80331b5a37b4109917f10a246fc0158076884b37340198dad005637b410c877d06de1dec1ba8e870c2e362c18a82ef0e621cec3a988671c810fde69790e31c71077634b869d1c9a10c40ee8e12867300cc10b820b1b3501860ac8ef500c10c2e01985d70ba636da184c43d1b05059e10b81ff1b99056e0198cef0492341a030c15b00c2059c1848fe91c450c260b386a11bf90bc6019830905e236c2184c249048e34ca0b3c0810efe1de42f78666810300cc1bc836704ae438c913406182b6)))) (q (q (ReplayFast.packedGroup 6 0x52a4f6c39727f5278e1e0943293b7157c96f44ef874213ba4ebc56b2a49175e2f389ec839b0aec0e6437986d60de223fc7c50bad0abe23f82ae93a3196c6f949b98066366a4dac03319dd079e0da81e686030f2418049b1a8f222fa4d7c38b2819269e1cf93ee934b0f249e042718ef609c24d1d4d7178926861b994e693370da4a7a49998bca53424cbc03325f126561a0921e931f1794682498d806638924c4c34d292d253e1a3944e92930e94983437986f2416a496c7ab239524862c791210476219a48ec58f10ce1ee2488c58f11070e6c1e386858f86220c9a045c98db632322e2c113048509963df813684a7476443b41c1981a0a545ee41bf8db60e9c08991351b3a13f48718242837b0f1c3e393708377487469d8daa80431f04129401d923a17242e281bd037e0704010892d072e53b43248029122206ec4a9868507b6248400e807780ee3c1c1328fce837706a40dd4911837e07043bd83c706f906ee4a481bf03760e5c12b809f29da19248db8910925b00844a7892c92a71de4a41494f851e0a5c4c4492d804226e41468990804326c4496891d037a4dfc010877b28b924a61e8837c923b005c4d28297130d0d9e1b393b4922f33e4674421783fe085c7e440df9eda07fc10a8e9080430f0c4ed401d803a00840cc80de9187059427c484582060cc440e477381a219ec2548f008b970d1ca0e45bf86520f622d9c347129d10be34c859884971ad412543f7a6ba169a1eec7c526e10e6607d940086cf21dc833906104d10d161918339870e37bc844431790f22002178c387066241c43c34285a74e0f62134cce927b24d5a133c5890b4d092e07d953084931f0469542438ade423a0b3c1e91929056e1c88bda802f005c1e18285122d05661c88651096e237203bc26904ce3bda00bc24b00ee06a42df87790b92005c01080bd0cce0bc203bc3390b7e172c125877902b21bbc2e488451cd6056c3338e510d3e01da0adc3390b7e172c125877902b21bbc422877b0fa639aa0acc24b02b60564121898682b3092c0ad833902b20d140b38243837a06ec6f081ff1b7d059e3b987790ef606ec4c689991336263c1c6829d077233746df8243049220849d8415b87c2056619c89d104960d9c3bc877b0b9216fc1f1866702b2059c46189991336265c2bc86511f1e270a0acc779037a172c0e0842f0eb20c5c1cc8293131a263c2d9815902ae056a1ccc1bd037626844c389a3064a0fdc6cf433984960d9c0e081bb06720e641a583e30ebe0b8a1ccc24b06ce1de40e081bb06920b8408c92f48673092c48b8167837a06ec19c81671b59092e0df81c104960e6c494424b849606fc00e81c107ba2472125c995049626d41cc8953072a26840dd83df13a226bc4d588b920b2269a461c1bd0376230a125c24b132924761be817113ae00c2125c3df073224744eb81bb04963b6a4ebc017004202f24cac1bf038224a64f1837c923b00a448e9092924b275c7fb491d872a245c1ee83df124a28840dd891d02ba07144ca8929166f0c947c24a21922e0f740dd81bd0b9216fc3338b8693c7005c00e802102e202f401849db837e07041cb94ed24b20df24ebc21503fe3a6a3abc5890abe133483587570a2d27460d7892d13630a5c48b49ab91ee20a41c6930f281d26560de81c11db1264e14e90a69303157c2d3496b8976169a4a7c1490fd523be36d906a91ab163ca3948cf8fb64302422c9b113421aec4da431586be0c52364c32328b11b1e704911489431c9c3c144858646523a1ebc4a909410b3e374925a84ab183491c4221896e12bc577410d964e2cac37e8ad280d71b24544864f152901160359521078608cc1ca8373008a0b3c170406b821a0f0c892823320ea41dc242809f044201ac82e8cd703a2011c4df867111be095405d88e907ae068c3638a430d8e49d46448b368d8f1b1c2bc8d870b320d4c91846c78d8e545c2cc46c79172211459843d7834612bc52a8a371622507c58942558466043483b8485078601ac82e80470352233a035c3c3072a0f8c022848504aa0b9c1198e5b0bda043427383d700d6068c8c143d78122095417385ed0f1608cc31d83d729823ff2273c27f1f9609e2110c485008a0f0c1ca83e30442139c12a91fc89cf0f0c1ca8221090a043483b90750466417466b879f008e23a42b788ce844308cc273905d03a2121408683c3224a011c4df88df20ee08840d486c684431214119905d008e0f0c0869077072a06b446780b30441233e8c488cb817e4402363cb2915a62cac5868a3d280a211448344e7890a0f0c1198395021a139c05980b9044308847fe44e7808a121412a82e70bda1ad4324809f0786043411991250cca18ec4df80b5035e2ca49848a3c890b0f0c1ca823304ae043483b90931cb649742f885d3244a4dfa1bac4af031d0b2e52a84a714a501ae8ca806b26fd0116119810d072a0f0c02288cb2a420df2022c10d078608cc1ca804520ba0b2c1be82cf9a720886036807304f101160868649005241dc1e18183046601142dc8661238209e405f81fa834f069c1678221043e3a22167c1a71efe088c74141a784264fd2022c3c3021a19240149075059e08cc1ca8e5b008a44944df83e30c76060c7d188df22ee18443048d692312198c3b684e6821b0f0c1ca83e306ea1de43be83790efe00cc03082e305c2) (q (ReplayFast.packedGroup 6 0x15bc488845d08be22240c18479017602dc09e937d01f21cac3d6886706e22f2c22992851a1d22261d382431112043c0114309874e0c246f083fd087e311c9a287bf1422163c20c8e0708be11f444480229c0f15bc3bc8171092637fe2ae84d5016d311e6f0830908f637fc3df878b1422163c20b8c469bff393c12183090cae11ec6f083fb0ade05c469580d31bfe163c20b86a90b9937fe6f08441142205943b74de1874e38446718e07048536460a380b71acb055c1214a178bda1bca05bc0b1016e008a2efc7ab0bbd25ee50b897a9797179c2f28bea9397288c50985270a32287450c819d1306249e50584af113235cc3388da7139517165c385c5124e252c1d391350c92099436d81bf033a32345018bcb0f45249e2e28b87124e252a3d1c3e507ce12d43d14927a91a15e40df8d649163458c8b688b08b8b2e1c4a58947170e378408f85c503520674489816f0af21ddc1f483e710e224bc6c889269bf3243444b91628b8b17146f0c947124714844a045c58b8a06746b184010ad2044c8708913124604940a3813d0292008c4a684cd022615a40b8877b0b1e157404a8243140227a46f088328b8b358c64685f3022637e42958a1d0b8a287a6fccd63191a17cc08989fb13fa171612185c52a11248e4a68d63080215a408990e1191a17cc26681710ef6163c88991cb10ce106432084610c8a4dac87880f906d2350c13f89391ae6248a44cd059113237e25c3c1a91bfe24bc2bd877502de0f9c1f4887111ea2e1a50bc52712fd28465088a170a4e283a508c5210a32284270bc9410a3224f2709c97d0a3225ea708c04d254e4c8c5f54e09835224ba703ce4f17d517163bc8bef0b89047e2b784cd0dd2047c27d4dff833a244a6fec7dd18fd37ee2bb8a069bf30f9c2bb849a9beb23a46f9c295136d26b614a89ac9be31f343df89f892ab43644aa4def870e20026f6c3d31f2937a61f38de58aee12726f0c4a71415358649c84af1ac1220e2b388829bb312bc4f84309874e15bc1848243009a1cdc20a85ef17d535ce1dd8d729b9b4d5c24c8ce890db0bdc4364dc9a3d64d0a125c8f710524d0c1258ef29b8716248e54dbf9886008c20384f89b771ba44744db98a0e33d26dbc7cb117d35862c183e71ac136c620f84210b7200442084dad8822276a6d1c61705d5367e207840d002249aa6cdd1af0269366650d89d91c5a285a6c9c4a9093535ce0688d729b2321dca2b4d8d86da0d940104d8b87a200826c1c401271136060a8872b287533ee14f833f1acd1d2e1fc8cfb0d6a3e447ba86490e96450a6bec32b131535ee35a87890c923e426bac3a7004135ce1f3858520de064a6b2c3e7127224bc6a18d61a7e619dc44d4d5d9a9a26b26a8c16f07d20f9c29f883d0321351e833883b10ee24349da8747267125ae2b0896a9a8724e425489349a671d3491e49199a660a5c48c4d39920e4cb2699c1af125d34be3278c6499a3193c6684d278b161f142d34d25872a45e20eec61703b900ae17b802a9a474e9488e4d1998ce066a127ce15023e0e7c9e3824f05c1344e58284a71621343e13c8dd69a0b4fa43748f169a073fcc761820d1f91245e8339061122d33fe1f383e910b133ee2b290ff1de603ec47f92b3228d33e632b85cc99ef158c3cf4cf3a9f638fa677c48129ad33ae1d9838707b21d1c3a692d929f92f1e2cc85790af62f3c2938bc699cf19f46c34685878e0e6c2b5868499cb23a43ec404b80963502670c3692129240e3e294ae857712a49f986771205072e15d81ca8e171a9439f870a839749040e54cdd8c161d643164c078bda18f42e64017802e301a342c0170d09220e00b88829223005c488491d802e2472490c01712411b1e00b86c68e8b005c3a24867802e219a2e9c0170ba5177e00b85de8bf3005c2fc4769802e1da2010c0170041186600b861880d3005c03440d3802e034a66dc0172869329e00b8ca699af005ca8f4cad802e4d4a652c017293d327600b8e4a9927005ca5a46cf802e1b3a4d8c017136131c600b924e934b005c4d24c69802e384236fc0170dbd319e00b9040932b005c4ca4c5f802e3822425c0171095311e00b8d24988b005c6c6414f802e053a621c01721b9310600b9386987f005c99848e5802e239261ec017239130e600b913c8f3b005c3ce4c23802e44b22e6c0170b99008e00b80229843017c8f740ef81de1e6a5f4c04f17d1264610a8e9c84270824747401d840e084c7404017802e0a4c00e49878b12109a10ec7171c31005e00b8991043a0a544c34017802e0876120801c840b4dd41028fc504063af2102c21d040a3a6260ec3a10de5306e1b685510f7513ae2758fb51f0a080c7544c199ce609347644c17a596491c7bc82111f4130560f08ef698270f3c4a94c119a76012c27e4c078f9a0e6c9274c038ad61e7a3dad30b26c61ed2032c065008217d4897481580b6022c40a4c018f160c325fec2a526c10b562fb82d48e271c4c153831897e701eca054bef82e2163c26684891ac52fae1d394f897d30b5c9394bdf876615e4a2f4bdd8b1e1c5c3df83d10f7128862c78a2097ab04948f24bd3a2ea48f25e2c83520ce23dc5c3c8b729161a7c2cc4b8191ee1a7ca454b7f852a298a4d2c34113490946019825096cb05cc9364b4f8856308a510c14928d5099e2af826691df159c477414b8b22) (ReplayFast.packedGroup 6 0x25fc49789850e320d6c005417f800e05e44ba892f130a066c184853f07ca25fc0bf897a87cb24bc00389850b1e1c5c4bc892f000e26140cd85c50ce219ec890897086b70c24003817912ea0e14497898507ca1dd41ad898307b21efc1908e1d08821dba29fc007033621f444b905912f105fea6d8a2112e505e60038912801725e4184819b02da15dc6239058800f066c2bd830902da0fa41f38179000e1dd41c9853f10de20c447f8ef302fe24f2003c1790016001c0cd8a130a4e146450e8927143105e600381790eea252a0bcc007033615ec184816d07d20f9c4378cff11fe22e42cc85b502f21ad477984af141516d6184816d033615ec1f383e90a7e20c400380fb12ca528408c89dc82f30c240cd857b07ce0fa40b6853f107a002c00384fd02f20d4c1c2838b072635444fb89dd024a3e044f48dc114320d242c791cb09eb07740b5417989fa0c240b683e707d2066c2bd886f11fe001c0bc864918ca13d450083f91b5227ec266851f143113d6184816d07ce0fa40cd857b10de23fc3248c6519fe22e400384f482f30c240cd857b07ce0fa40b6853f1062060404f950519fe22e42cc84a510de23fc003910902f2319450084f5a2c6282a0bcc309033615ec1f383e902da14fc418818119fe22e42cc846b1269002e003819b0af624bc184816d07d20f9c51187750726259429f886f19fe03ec41888ff1172060477987890b32027c92986b502fe19242528a03248a2852003c5b502f213342b380070016163c006939705061e6c36985d30f0612844ad42838b1e0d7c1b287bb27222472006c58f099a159c3bc879721821b941af8365123a4e3c3dd400b82f2001c45985670b6a066c2bd892f0612277c0058a1f0a5627f400680fb21c2280c141935f218227e41d2833112be26da141c19b0c921e8a006c309125e22cc4ef838b0ace05b41f283e907ce41cc413882910e221e41ad8e1d1af250fc27a943713f1002e4978179291a04dc4fc83a51be5001e0bc85b5033615ec49783091436001c0058a1f11de03ec8398a072175002e003828307aa246439d87da800f0a0c1d885b502f2286c430800720ce21dca1f88011442002a003c19b0af60c2443080070b3216d42c783b102f213342b39055024a472c3d5872b001a50fc43c882920e603ec27d84f90f16034c464845d1a85003626685670612066c00594db10f220a483980fb09f61ba482c89d48017159c16789cc800f0ec40bc84db0b6a140c184819b001a002c00388b71172230483388290ff64154839943f1002366c08248618b6a163c3df8179033615ec5048599051e52f445b89c9052a032483383d11366415486c812512590a0e4978df1050627d43e18a1e850716d40bc8a1b0ace066c4a68911139e28844f0829d064e37642da81790ace244451089e1076e163c266819b0af60c242cc8833116e22e4092906710c220a48e5819320e61be43d687ab0e421c9c06480fb05f627c427d81df1ae61b944dd83790505281e4978a070335286e2b3892f06120e141c589cf0f860b3c4ef49cf8ace0b3c4e74a099412066a506c5f3081928262578a08940f12bc50641798b6a06341848179123206c44a681bd170d2536497894c935b066c2578a0691c31b746b045b58336385c2da8d5d128d16d60cd857b125e0c240b683e907ce16d429f8831129a1b0e36d856706121efc132943106be0dfc83980fb09fa13ec2f7854b0f721eec31d884a8b6b35740cd89ad0a3e1b6ca46819b0af624bc2d689f90b6a37d450145b5925e066c3d186530c9226dc1d291348b5b1b6c26d87810b6a0f9400580070b5a1efc13294311c3a39a41b0835f0bde1b0c89488e10ba620243db807903ba345a4d6d48d125e286c4f98265074a26b26b0c3a111513576491819a925f0fa41f3819b06124e2c483892f106a4d5c2bc88b90b3233a424c8938925f24bc489c1a3122524be4978d610335343e34c87a6970f066c49e8527128d28461cd8c9293ff159c61c879693970c246ae89fe92db109c891896980da1f824b3c71b0e2217324b2c30902da0fa41f38dc892c7159c3cd879706c2197432b8c5f0d8e3e646344961870a04bc2c088bc8e470f3439187bc92bf02941d8939e92bb134c813495b8ef61eec60d835f184615744acc63d2181255614e832728f5254632f879e928b050c46a48998e7e4222364c09500450c26184819b923225120a7c591029e066a184c30912c212bc18485c520b219c433b867b116e22e4460896d12b2432447b87fb07a237a4064889912d21b244b385270a42258c4b2856714422444167895d12be256c1c088008d930c246d389650a32258c2b3948d0f7e38b44af80c72a561bc44ad89510df21b244ae4899861213a44aa45c5895e2262184ce091ac225345c385c50612272a3b4c7bf03de4d14309876886130c2470b4a07940e14645024309861228446f084170ed206744bd816f0af6163c687865d0cae17346ff886709a61e2c28b82a91b211da61d387bf03de31c431d87689bc3378448c84bf06120f946128e011a1e15ec2bb819d12f13786508865d0cae37846ffc867123a1e0c1e884509bc31efc9cd4a1186124d143df819d12f605bc2bd8d0f2736163c2b7877902e2105c20c8a111bfe1252687c91907ca130c6a18e050b32311e67f88b8942306748788553268a))) (q (ReplayFast.packedGroup 6 0x19f425392e286ff161433d80d11efa20e41eb419b878e5192077c0ef14b206940cd42bf8a7614e44108e63057d0d4e1a6916e8337066c58f85771615066e1bf80ef14b206740cd4231917e0984474419b83360fa411883e9033628ec5928b0b20b219dc3ce84af117222ec6c38ae31052236c1a983bd0f9a06045538b21013e29d431186a30c920a4c8598a8e87d328ec59183e9151e2c2c82c84af117232ac41486491a92027c53a8861052e2b8a430d0b31add16d61a5804487d316d4591419b947603bc52c817307d2066c59188bf15fe218459283d3018e252463f8567162a343445c882928122af49aa88df0c221de464f843b0eba270414f93d690c30fa40cd8b23117e2bfc1d287791616343445b90611ad62a9c11990c901de29640b986770f3a50141eb8ae315a2032418089ec83370fa451d80ef14b205cc4308b25018e066c55382331616416425788b9195620a43248d49013e222c55e839d21be237a445ca3b1616416445c88f71de61ad44148d49013e4d0c07d84af195619241c98bdb15fe165ca2994811629066e0cd888a90c3066c571879d16151f3e65587a38d2653da3cec4af058719dca7b41ad895e270a0cdc0ef03462962077c2c3163e15ec1618b1f033606b407782318f8608c2161c1ab0f3903be0d683e90f3a4d1432c865f0c9222fc57f8d2b033615bc0b883a50ef6343445c889305862a9c1e8823312a603bc5858c691abe1b1c04f80f104851e763ce8ae307d206b41d2819b0f46362c1478aa68f47201c3cec3e9035a0e940cd83c7249a1e743e18b1f14ea1e8c55389ed28ca2c2c2618b21069212bc311902325d21794a1347a387d2066c0d687c30f450b0e46488b6835b06b4161837f963e06bc11842c396460fa40cd877b10c22a9c1e8823306fe28ec0b883a306fa0a6c0d48ae3070e2f6c57f80bb1ec6467407d8113157a2c5499986c111f6217c97582c286ff0fa45918241127e0dfc57183b1178a41540c98b0b00b6416406685ad11710dfe1c98861154e1f3c1f4819b072e1f1c84e8b2111722f6c2cc852706fe2bfa489c05b019616b2464d0671efa2c2a2d6c82911ee16b23e7c3e90f9e23245538233161606a45718387095e2f6c46e949315fd23263e781a911172b8c1458a748f9f0fa4120893f14761f3c5538b0b095e416465588b711721924833882911ee352404f90b315c652f482a80cf011616b2430cb0b107b0eec257881781a2235a3e7c59707d2066c0c681b10f47098c0c68397078e0f8c53a8b0b01ca0d0c0688ad1252e3052397c87711ea34cc1ec45c5a16e458a2dac651072223742578b0a86ff129425b837e83372c940cd8aa70e0e2c2a2d6c00707264d0c0c08daf01da00bc93c42f5877e1ddc0b7906720c20bd4410435b872a0a7c678817883372c942d683e906b608c42da819a8b5b2c942d685c5151d07560ea92b7182117161ad829503522b8a2d6cb23164a0d6c2e28abd071a08c411983c321d623d46d785ad15fd1716184823087cf0e1c96a882f10010d6e1ad823184622b8a1adca3b06b62c8c2e2872f0f9e0f9c58f472f94762af41c583c30d862c841138ad107365262361c39b0ce71f34a3245c586120fa229fc82711ea478c632435b8a7e507c5478263127e0d6a2dac3c30b0e08cc44590eb15fe22dc68645ad878608cc6ed90eb0c924ec229fc1af163d0fa6547829314e90f9e68e8b0a87cb45a4686435b800e34741c784e90ca223d447f91b720ce1fe405093eb19d20d6c839437f95e61d2c58a435b81da2052184c349008908c614b8a7481ab161c3bb83b102de0e0414e93cf276a22f4339867710ee04ac833882119d2023c06a8817046106b62c28b0a833706b458f417f800e1aec02d908721fe23fc07681010ff204d46a49145103d05e641a890719ea4fac37c812525b9002e1fe9382800f001c0cd89230015001e4a6800703360f4c1f3893902f243540648f9482f3066c25789388297185c4b6400b928e24bc005817913f20a5c4ce400b800e066c005835b0e2e3864338814b0b8a28120a5c00707a60d6c7ca87171c3246ac269814b06fe0c248ae87bf02fe514c338819b051e17144e289d518ce31a41a6811503a645221bfc00706b61c5c70c867102f2066c2e289f086b7002c70b819a82ff19c40cd85c51415002e003894506b6002c4a5817f000e05e43df826524f6336c459837f13ca27bc14c89d28017066c00583e5117220a4361894a87cb34340cd435b8612066c0b683e907ce1dd41c9835b07ca24d44a0857510e2209c45b88f51a92494c2cc43e58336002c18483930eea066c0b683e907ce21c44b28827116e23d407d8d490b323bcc3c4809f094a1ad4324924486b72514003417f90fa225c43c8829000e066c0bf835b07ca1efc8ae853f0aea26b42cc453f800e1efc8ae80c707a61dec39d8179125e0c2450789f32812415c4ec8d9901f60d3436e89c1074215ac173863b0e5e07444e543e583364164505435b90ee0c240cd816d07d20f9c3ba88710aee24e20bfc879105221dc0038309033605b41f483e7128a1b0c4a5877510e2002e2ba8dfa800f001c4978309033605b41f483e7130a05fc4be8e130aea148428f897f001621dc43887750b5a260a005c007061205e44ba8385001625cca03832912dd002e003819b02fe25f428f89770a42) (q (ReplayFast.packedGroup 6 0x1334509856915d22acc1c690890d6a13ec3c4864907464e4c0c1909113e108960478a13275a089458e852515f108960b88a13011e4eb41f48225132a172a1f4cb1b0a4a2bda112ca1309d6023c9d689a30b2e12fc112819d069a0bcc1d783e90b7f2b3c2928ac887d30e1c088857922ea48f435a8d5506d20fa429284b11612166438388b726a22a921f4caf115de138427284a71e590ebe57e852515d90bce528852514ad08960478a13275a2b842928ada811f284c27583a3011e15a408e93ad1ac606740898c8d03160faca8b86b5013e02bc4ce822507d248f41d788ff05e62c1a1f4cb0511622c421d7c3b3070e48f448087fb07b20c84221816a844b2ba45598add15be0e342e29088811f13ac0478b31160e2c740ce9517044a2b1499988ff05e7225c8b18b12844b023c5758b31070e13ac509819d2a2e29840b88a03162608940688ad9132a2aba112caeb07622c1c589916311821fec2df8a7c811f284c2758241033a0fa452c83b3011e2c145618381044a0f641978a7a84db1c1c58842258af221f444b8a6c811f296456883b30af2165c0478347044a38f435a923d11ea23fc1d7906720c2225c8ec8ce90f4e1f9c2cc422594a629542e28a8e811f29645688aa706720e1c1d9857914ea2b8c8ba82f30e021c0c91e948b07b24f3c2ec88770c72419c17a8ce9036e09b4047822495c72b2c5678ab1159a1714999433994ae293419c8a4a95a31be438f94fd121e1fec5538ac3157b0a6456b4aa78af253f448688970b322e044834a8f94ae4ccc5254a598af22b7450e88ff112e458c56f43e98af2284c27583e914b210644e285430a82283c0928a75160a297c5888d1b116e458a53ac579070e287c5ed8a5294b304441a9834d0af21be44b394fd046e241c48688f7112e29645828a6da2c62c4252cc60102220e8c91e948b0d6a192488c825d015e2674511c74502d50fa650984eb02e2293c511899507d1288e2758a230df210644e28a0f024a28ee5278add158e2b7c253883293e32b7456f89f1153a129c6734a238af22b745638adf0772321c8b14a1f876615e41c3859727d622f441a832111ee48f435a8e3c943b2b8457493331565284e2758a13140228723f4c7e91ac528769cd8a138746284c2b4811d1ac6044c64685f3031602bc4ce8a1d28da10649b080b4943b15a450dc4191389284e275819d2a2e19f450a8a13143328645968b03161e17145054a198a4e2b8458d82f11575285659785271639284e275819d0cfa10644e285430a82346c43b88b7178e28144c8852719d62b824e2c3a3022218044e24a0f8a8649ba505cac126662c62504cb2d0d822b02503cae10a4e2b9a502cb1b0a4e2cb2501caeb160e2c4c25394bc9403358c08e87e9a61a323233eca570a4e2972275c59701763d8c3f484eb11d252ec36686d910b6039c087810713a2274c20e85cc8a2304f49be44eb8b2e1f6405d85971b9e42b47b1816302ae1fa4087810713a601cc20c939b083a15b41d181710a221c4427589fd212114469be876b254e123e262848e89d71444285871113b2173403d87710bea13ac33e49fd8cc2196c2e649d393a6008a3f4c06d1ec6467405d856d074606748a5810f020e008c22f825725fa1fa24fdc72d0e4a45f233eca7d14ca29ac5388a6d0cfa12aca7b49f9905e53f2107c20f1a0527de36e88e893eb1314463c48f118e124a4d1c3a319c6268a16cc76705b21dba4f9c033257927c61de8c8493df1db442489e98c5218ac2e649cb8e221d4c4e549e5879e34624f0c4d30a2d277e155919a939f50ec4e7913493bb08ac2ae49d9a72227424eac4051865274e8c090e8939f197c32c8966939b473447890a49393164406d89c918cd272e4b28bea8d67134c359401f803e272626a92a284d3419c830922504d1271e0a4950e85330e0414c499d828e26724e2c18b016b02bc05a49bb874605c411983c9124e1f6c69593450cbe1bca444c09d1111254e1528952936f1f6c695433986461b0419c49b3a6164d8ca9b49ad899a15944e3499d827a008a4c8c4b516050fa654e83bb15be03441f44985864629a21f4ca9d15d62b741f48ade930726447bc497f87825262060c56f018125f6a1893110cae31124bdc35928f525e60fa80d892ef47d44254975909654aa18cc3c9068e52b418c40b5816a008a18cc889063202d4152802292e315bc08886dd069a54b4a77824281e3027c84840c192e60f441d381710ef24edc3df89711a564d1436686d90a6a31a406c86f101e20aac060824292e30e9c3df8d2b269e31c4366897092e71efc8fa85f9290a25c663487152a5525be3df85f892db1c3c63449658cbe19642e6495f8cf60f5a0f4c1e929b5109646083810849256e5f9884a929b0e2c0c0494b8f8e51924a3c0bf2305250632491d0927f428ca51493d880e13f249cc09f01f6520249ac82920bd1fa69338494844b1fa4448420f844a083a497c4bb1f2124b62c193ce924f1df48854815873a0972003c007102911a6003846887e7001c1f941e7800e079a007c007001d1fbe00387ee8fbf001c3ef4891800e22423f1c0070fc5248e3609486923b158425d8d269233185c71d48fb813e51c207ad19b01ea51d415548c9894a1d2a45dc38d17b5222e6bd908890c30a7c678435b867a0d6a29dd0992a3914e60e28b3687d3) (ReplayFast.packedGroup 6 0x225c4a285990af22c4a2d5ca4b157215dc2cc88b720c216ac50c93f3158916ae55a8ac30b22149455d89450286472c56285ab2a5d2a7e5168a370aee166446087fb053216fc5174a8f977e14ac5de4a75899a159c1d286db11de44d447492a094db460c52cc0b9011d28ee28b814722d528766d191aa943708cc6094a198f7e4572509d19129b628b2505cae70a562b6a504c047231127c68b889f094072acc5708a3128a62ba23f4c7e9163927c65048b188b6720a447b8a1d0b66290458d94091585277ea298b2c93a72b844e5cabb1632268c52b49c594662bc4a048ab492a32b8451c8b1929b62b3a444c597003e06c23f4ca43158a514c59847b3870e0e145204783963a27ac5524769953e27ac57c475f890a2b62381c35f24c918e60ba93b288e31c5c3a98ce487d30e9436c895083bb1c5c4db4185874a18a43af89650f3d04765128a4b14ae514c52f408f93a602cc011401f82e20e8c047877b0b1e067400f84cd0ad204748568d63022615743f483eb0316115404f80af133a472c0ee8419219e05ac4e283af23060c849b0836921b20d4c19c94bf0b32061445b9067020d0d4e25784b515f506162cc88b91182224c3fd8471276a0e0455b401f811e007c67d83cd186e163c91b8185074605c42cb87dd0c72184c3438233124e25949fb8bea867315ec2bb8a54820f2a747be8ade803f007c047810706a61c0c19c41078b2e023c00f919d098606143ee8353020e286c1f487270c0206742c783a302e2151420c80b50ed208cc9b288df03a2097c18685ef0bca4ddc0b484528ed302d41d180e509aa1eec1b5809d24be008a26ac43b193e26ea1f4c419141e2712083c601022206741d18147138a02d42a2815d0a2a163c3dc836b07a21da200fc185011e163c3bd859706a6041c31c83390e421c9c433896517962fac61e85f5003e130c05d825a803f15bc0b889cb08a6007c04180b504b50ce63c1856f033a163c1d184190a2e4df426984d5016a0fa43d98888820f0614047819d0b2e1f7419c81070af62862494c77b046624a24e5c0bb0cc612424d1c3b1232116ce505917124790ebe1d18023016a0eba1f4c3a3016a46041d7c10f03150d4e0c2939a8673293c19c8a5e830b023c0c281490b66277c0f98c3a830b023c2cb8185075e131426184191ec6055c4ef41858e2e06742c783a302e24cdc0888601233a0d4c1f4814702ba271405a8545030a105c2e682370ed2237c890476981ca1da404e94f1133906161f489a303090fa61a6811121ce277a0c2c601028e05744e280b529a606121d7c08f0e2e0ebc20c89df027a02d43c18125033a163c3bd83a302e2055c0ae815f1ec628ec20b83e904660f44890867f13e2199412f81db0466004c0709100930b272c4c28a6687d330bc1f487bd06d60eac501825d0c92272c6c28d13118d272e19783291561231e75082091f591da6960825687d3272c64f9264875f023c38b858f0ef605c41d7856d01763d8c0ab937d118d0ebe047819d0ed20ebc1f441858e2e06742a28185141e051c09e899d22d646046d380e501390ebe61282f3075e15ec2cc88b911ee474c50e4a03948a29c4532837f14dd280625a8adc93e316e44f849f58aee2b7a4f8c5bd0b760aac8a849df833a1c5c2c7877b074605c4507851726fa271426984d5016a062c0878023230202740c380e50f7a0df413b85b31d8d272e94489df0d0d26ee11b825c936f386447887e08f67061c07287bd0d0225948484783828e04f405a8d648e0715bc4e281470032180408887210e4e25946569345046e1eb4a74816b0e8a4b1a31cc65925762faa2e4c64128ed128621d87ba820f06742c783a302e215b405d8f63233a043c083815709420f449b2867f1b961ee43308866894330dc2c7877b01ca274c2e4836b09421ecc20c937d13e912863c184a10e4227f412e45c98f721eec9a594a489d7100c028418382a60534011408f811e047e57580d5852e29f2047c4eb011e060c06a85970b9226dc0ce86d3023e04741d9857902261fa412180af133a18e438194fd0f4e1be4338937d082e30e44b28dc48e0715e44878df90ff61c0231cc57916062adc57d8a5328ae0e04198887d1a8e4f3c44b8ce90932166218cd4571495035627581830af21c0c6868183011e18e40ce89bb12e20ecc2bc83a3048222dc83087a70fce098c11980d502920d1c2d983c90632186c38980af12ca09724ddc56f0e36272c2fc40d58f3a295455c8acd064603523f3c79d0cf22a8a381c79d15f518e604784eb0306165c9cd8703033a19f43f38639137617664f885270bb22c3a4f8cb090e0e2a9231cc63911632b542938ace8c7315e44588b0f158218e48b148b18af2149c9698df916111f9e581852715f91c0e2b78a1a8e032ae4a2b8b0e8c730e042e245d98e0e2aaa258cad528ae2ac20c1c18307af293c112cd1d15bd060e2758add0af2343445b90612192060c56393a501922b7c33b83d68307501456f408f89d6023c0c18af91402149458e4183844a023c50984eb0306067450083e9096216fe8e685b289630ce41d785bf070e15e48ba85c50b3212c45789333156917161d988b722e623020c1c579044a023c275859715d22b6c5598add071a12c42cc88b911ee287484484cd0d6a4924112857909d62b740478adb0962166445c88f7143a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40aa3c1c3530b2e007c0d8814317a205441ce8ded07a633ec06381fd0b5650bc45882370c764624883898d04bd0f160d8860117a2465c3ee87db078a37b416687210e4e2594a179189285e10648c08814859b050c1ce8e19141e10643098c9f0eba0b34a804769830a4e6a38dd16b017e09720c2c597003e05441a681b1028618042c8818504660f3c4f28f95022a4abc0cb41858b2e130c2cb801f02a207741a980e70ed2061481587e7068b2abc33d8b12830b165c00f815103ba0d4c1a681b1266e050c30087d90dba44640c28f95277610648c083450e36259440a4345941e0d123b4c7830a4a1da20c2c5970fb21b743c1834d266e0da4a7d902d2582058c292876908a606143ac8a0e83bb0d3499b81b117a21dec50c87171bda15c470c81dd18d219fc4e4811522dd09863d582608fbf1bac4ea470180e2472a2fdc565099a06c40b9859113b2133408c91ab21ae034c6d445ab9bda31fc0639475285e329227ad33727d229d420b8964897f133408c8dab069a050c27a91aa896337b40eed42f28ea1c5c70c814303ba106430980e32302327c0488814859b0b348c9449d91d21b9c36a8af288df2ddc2938b7488d70f3c1198601069a050c7ca8c67022a4abc0b54345830a1db2181c56b19590afe5b7852716e109864e8886682a3007c25f8151156628c456f838b04c22b8482c88b71172419c8648829112623dca50818101f6027c9ea8add08ae129c15f8ae7210e2ba41d2856727120fac237864921820c0c5279091020d0c0e2cb8aff0fb50afe56f8add156603ec5708577071623bc5ed8ae884c350244148c8a82a3007c2cb81b108d60afc25f8151099a165c0b985910b560d143bc83a50ace17ec380855d04c2416445c88c110521fec82b8299096203ec04c84fb2712050c8d584630da6110c30b82370e620c0c0b543458b5611ac15f8151097e1f7c82c88b71172230486488290ff6415c14c84b101f603249ea849d068a2c1224ec57708ae129c24e434587021d8c58183310d760d141428acb0766360458347df8b5611ac15f8151099a4e4c82c88b911821fec14c8ad08b5711ac15f8151003e16ac51f905911821fec14c9457145e360452145ab88d60afc2bb84bf02a2133400f85fb27262904517834505321ad443e93bf112e458c51a446b803e165c0d8801f145a0afc0a884bf08d62b042d58ac3139e1c063bc8151099a05cc2c885670aba115415f8ded019246ac4d8835321a916ae2bb8763156e458c46087fb29b633ac5588d81158911ae00f8a2d070a0afc2bb84bf02a217ec561876317b62ada15fc01f0b2e06c42359185161e007c51b8ab902a213342d58b11057e46ac37c87df162627e438047df899a46ac6c089b1159a2bec1d68a132272343215fc01f02a2133425f8ab9146e11ac58791850b562c443bc81730b22159c2ae83a5070215e45898ded1b02026456691ab075a284c14e861708321c849cf887710f2310c4b2809f10ba0afc27d45ab87021aec1a2828523562b341d9872b162511ae00f8a371572054425f859708d60ce452a85ab0fbe09844778afb01f647b468647df96260ec41c08b1128a21e9437c8a1f024a283c3fe887907b20cbc53845ab87620e0451088d5159a049419188bc88d7007c51b8ab9097e0544266818d0bf64e4c5538b11159a1d8c1d6832315f64e7c2358d8482a3007c3ef81510ec216ac58f88b9118220a43fd940913a516ae00f897b0aee1f7c0a887610b22416445b88b91182432441487fb28120a644a884b116320324a2b85ab16391d8651f85271471054600f8597036212fc3ef801f12f615dc58a8807163e22dc45c88c1219220a43fd939d20ae502414c809f01f62b3c3b08151094e2bf258fc01f20b225ea403c01f12f6201c3ce87e8900f15dc257880720b12c5651c8b150f3a290a58aca1914824ccc85b90588fbf222455d87df1617149c56045ab895e16aa4e7c79d15891f7e00f897b0aee416445b90c9095e1e743ef8ac492f72ae451b8b0928a6502458888271052418443c88b905322b344bd89cf162615e41d98d0f0b3125ee55c9409105221e4587918512f64642130d3bf04c222fa57fcded01923792579cc69124116ae2d59236857f1ad415f4ac98fba30da4acc95918452a7e395831a8ec74efc3b193d4939f163c3df93468bf70e940a189ce82a31c7c1e593a502a24e4c064937d141e134c20b85fb07d2128c4b285cd06e219c43234807916e43243ef4761828623bc331856b117e23a41f487530ec246ac0b5916523a11f7e6f680c90e2e38642d5c671094512fe00f85970b562b6c5598a3115be12ac2bb85991172282c414940915c2528407d88f7071629d457489af21121ff435a856509fa12fc87e80928b671f7c40545ab8442007c2cb88070b5616cc528852b14b916ce54f801f0b56165c2c885b3074a050c9cd84cd0ace472c50e86171bda4e94a1c87db0f3516ce55a85770b3222e446085b30ff6133414c8a1d096337b49d284b115b12ad6587852b15dd2a7e2d58ac10a562ad22d5c01f153e16ac5798a7515fe15dc2cc88b9118220a43fd940905322b2257fcaef0a4a2c22579ca9f0b2e2a9c2bb8599117223043fd81b1053220a4a048ac9099a4e4c568cad7128a4c3c64a8ad8959316fc5674aa794aa2c44a298b09099a4e4c566829910fa) (ReplayFast.packedGroup 6 0x18bc4c785e70bd62494106917116312e0653c852714e52dde5b88b77077e0eec5574b3794ca29ec5c08a7c90d7105c43547b58b1e30dc3da49b3a532024a49ac5970fa6007c1f083971d4618d410389d714b1081e2cb8206918f459c5c345af8b1e18d4978862f0bd627242f283ff0bce096427e93bf046a16ba0cfc39714ca29e45388a7b20b220f445c8a4511ee067c3c38a2714ce4bec49a41f9872e163c4d992370e56185486d81f9166e1a1c96e8011118d081e2618353040d2e1e53289eb14f92e065398a2708e24e8a5bbc8d716e12c561a98b2113d62c525b8ca4913d629825b7c94d15852d9652f935b16612cde21d8686964b292ca048a2496471cac0a4831a9643292458fcaa31a3a2aba58acb1314c20dfc5834a13a1fa342412c402b8c0a00aa128ca1304a12bfe11182091f91085611182151f412b4603694a723062192553c3971ad225fc9124a75a94e251c18488648f3346849c4446d88da1e6252cc4170c5d288e7d78ec2887708dc83f428181ce10ec1404a1f861208cc4ec8d69232a0f0c1cb8a1f068607cc6b382a7054a29644264a1fa44a35a2509d29d055528260fa89b091ab08cc1cb88d48f231e4432c92a293f309dc18d49f58c9234c227ad18d251213d24eac44713a92766a3187d293ab0f8461d84451d45274e3bd8d36939f13347d349c98bca506207cc37101f246024bdcc9f12f526f62c792369377134c24349b18e5a0c6a01fc043007e13e24bdc9bb0d0d25460ab80eb09f924568e692c7063523be0a68bfc91ab42cc5048258918f16ec0ed4207918e087c10348898126222475082031f59222610c8fd090fb21f427084e302c63cda43ed00502c61394796420d90fa083444482011d26138474d48899d1a1384742420d843208347bb84e11edd21f64de887d0406245243ecfb309c23eaa107cd03041e3aa41088fb490d74efc4e886ce90cb08cc1cb92ff216521761e185b5046606f41cb9195017e428c85084e7109a096405c81da817f35a48ca8615078608cc3e681bd072e166c05f90a32142139c6988259008e44ba40ac4710f4d204e2dc922a8aaf155c2aa480d901a20d22cdc3c304660e5c859825d0b361992403d0250fd71a4c34e901c840f081c74a420b9d2a082c75a47e7840e3a723c1c9670edd097612e85f104ad1aa635494108c8f249c4fe415383e6054c3f545fb846603848c180131dc2095a2aac55528ce0df226ac679178112c65738a31158e2b84166c955156507761c6838b16cd061621e84311d5505461bf8ade80f3115c068886a803f06140a881dd116601e400f859715d217ec518839315ba27d45ed41dd83ba01e450341dd83ba0b340a844718726191a0eec597003e05440ee84b101ce27440d8847109a9077603c81dd0e072a745758add08d712d44f541dd82a2007c2cb84b0830b07740a88597030a0f143ee418583ba05442cb8185128a2222166c01f0b2e11ac0d841dd83ba0b3224ec59102862792166c5970fb605443ec86dd0ef20b344448591079e44941a68143223227920eec1dd059a165c3ee801f02a21274119859703622f446f6870321c907760a882cd1b4e4cdc63481d104660e7400f859703ba198412c4647901a241a1e2c567059d0b360a8801f0b2e06c45e886470fb61f746f682cd0b2e0f14323c079153a007c0a8859709622bac3ec89eb13ee2802166c8e90dce098416643c5803e05441e28597003e05443ed81b11bda2f443ee87db059a287439087270a86191c4b2823719591da61ce90808e07163c32c865f11be219c89045d98a8636d2145c28b155d16ae08c93d489eb283c9be85170c72106420b808f13fa02e41fe91d0897f19f42ec8a14833311848fb418589ea1f6203cc01f0b2e06c40c2815104660e740a186010b2227940e7946900f106162cb801f02a201e42fd84bf0b56039c4e8847127361be45e881b10c2e10640cc89fd0e4a06144588329065629e20ccc601073a1c0c0cc942f232646040e88e5b0b991c0e7ca808f01721c0a238c34d08e2259c370807b0ee116ae2cb801f02a217ec0d881510c020e742cb91ab09a6135407389d12736105c20c89fd0b9a07441fd919314b2474226ad1ab09a60d344fb87d90ed61dbc370860d0b9a039c4e844bf8b2e007c0a88079036217ec25883d31bda1dec0a1860117a20e7416687210e4e27f49cd84bf0b5608dc714825d04b202cc4f98a22897f1f743d589d106050b361e9877b028626dc63f82cd0fb912c625881b080f3165c00f81b102860544300859100f204648e58617097e0f3c4f28f9500260044175874519ae05ac27e93a105922d9225fc07909aa165c00f81b1028616448e586f902a212fc3ed84c306a6039c74f83452055135600f859702a206c46f681430b22472c30b84bf073a1da4a1783c523121354063476985d637b20c2c761142a2194a7e4133960e129c5894079830a165c261876906a6165c00f81b102a2204c5b281430c0216444f28115004a063428187831e723d749cd80ed0852021475d8057026601e23c1c151003e165c0d881430c0216444f28115079e3e541ce8bd10466396c3ee87db0c8e02140b582c90f061eac393899a8f0738645078c690cbe5402323c143143a26dc2a185530f561c9c4b2864719591da60c2801f0b2e05443b483c506a61e0c0738a150fce)) (q (ReplayFast.packedGroup 6 0x2dde35a8b76970f0cac40b4b778a0e1d420dcc1b7037220825b8c67724d1223e2be888e96df132c99092da96af073c0114b518afa4dba4fac67924d100861d0802092c3161c0b7877712c2346a432c55f09f50d564fa8dc085f7161c1d886fd0656356c99c80c91212243c13e88630ff6077c1aa82fa8e130e4c384482da32a16a4a53886488e7194c0528d4d105a11ca59bcc5f0f792c8e2d28fde83d31bf40f4479f874a197c2f3879e964340042198eb492a708cc1e48952962b18342294ae3a7d633a4996837485d317ac17443f381da0fca568c6bb06620a12553c7c526e529d638b89028bc304946e141cb8bc2072a50fc579104e20a44189061117224049ab94170b3127e611c802290c30d0443049f5907624343d449f38dc61dc24eccdc118950ce6253833893ab1f1ca254935847224d2494c38307023122493c37106c60b9244cca851a9a28c2397c67715bd0dee0fa937e85c733b45d642db8aea15dc6694153932a0dec493414d870e0ecc675872f10f2418447b889929f9046e38f83c902e20e7c1a085fb053e4cdc4948153062217340a689a5275e046c01182e304720b6a4e9c67723c925ee3e691f082ff421c47a906727d605fc67449778ace4e5c0064961899221c24a8c38307022a024a3c38717b524fe2698d10927b4fcc5454935879245e2494c34124e1249e1a0806891af235c629491f8ce24a4a48bcd1d16a1235e68e8c4e91ab12d46444045867a0112466c639004521d699688751abd232e2bb8c76918f15dc2bc8bc08c8b191423148bd8c2a436a441ca371a9a2a2a435ca43014a2a5a322c64506f921762b38d82909b15dc8b1482582ea522240bc3b712c11ff61d08d048fd71dec5f747e787c2069a389c69f0fd50b6e16d89f28def1efc4bb46af822e24f20d6c5770359093e1b8824e8d1b0f046924655869a53fa0eec38103b9186600f80ee8bf70f2430c45af87261ff2142c3850509166e1d888bc8ae3477c7144555879e2332034c39d00d113d62188c26886b0e84620879a86eb03b400341ef8f7e07ba19cc3bb102d0a9e311933484bb10040284251960e19e4550423d954619e4589420d95f619545454207a66e1b842e6411d88c208f2023cb5703ba1bda01fc4350d19007e00f803f008e068c1848ad1154d02fe2538a34808f007c01f82330b2e0c2408e83430292011c05f8a1f13b2063e2c792370e5627e205fc343029228240d481a30786054c38989fd10ba460c8594047807e007c08e83430292282418481a3078608cc1cb8597031e0b3c49380bf0fa6259485982590b52011ca1440bf83520d0c18481a3072e054c2fd80be831f007c01f811d03520d0c18481a307860e5c0de858f0f86288491b8d6706720d4c153859914ea213445c809f10521d846a48b6e823b00fc00f8597023a063c103830904662762103c20d040e068c106910d294e0c241e1823304a2112c2d4886484a30f0c11983972166477c49f85a8841b06a442e418f823a007c01f8309034608cc1cb859707c206a42618353031e1f4c10680c911aa529c4a385af0f16095c6a08fe2841b0f0c1cb91951ad242848518fcb109a34c427a418f8612068c1e18233072e1f340c788d5221a251ca90825d04a2095a0c7c7cd078608cc465859a823b007c3e181bd007e165c0c78a1f023a081e03690aa823b007c0d1910d019206a42c781bd007e0c241e18233072e155449486af0a2e049441281571b5204741ba898e831f007c01f8397031e0b3c494418f803e00fc18487c30352068c19c81bd06a6166445c88f7041a081c2c78571019244340c786af227515c600f803f06121f0c0d4859707c2068c19c81bd06a6166445c88f7041a081c261858f232a166c3d5945b23962094092895110663f9c56a420786a6007c01f83c304660e5c2cb8571040e0edc46b80c9232a166c95f87b513ea00a23dac55513a516be5978a5d20ca2c3a27ac3c304660e5c85991df28b6528a167c02913ea5482140ca2b0e0e28da106ca5d14961e1c52f420795c62b5a0fccaab01a22c3a0cfcaab1efa2c3a07cca6514e229f43838a44807f007c0d1839701f203940738b21007e01dc4bf8c2e807f30ec00f83e10352165c07c81f9099a0e5c0cf87d30ace231c167893502c600fc27d878b24e6462c47993d50c69067e00f81a301f2039c0fc8b1510d62c84a8b822116e22ddc2cc80d1116e245c58940f9803e0e5c2c783c7041a007c0de81f90b1e220c61d83c70ef613341cb83e10b5e067c4798ea3008205740b1806701f2472c043891f06fa1c8422184fd0bea45520fcc01f034607e414087b5040d0a060fc801f03460a0459080e701ca01da25fc4bf1f6a082475444bf843e1f9a140c1f9003e0e5c1e3858f041b1eec3dc8611050216ec11b820d07c50f6e3008744841b327c1cb834912f6506c12c4207897e172c61741f9803e06a40d181f9097e007c0d18b210f9a0a3459b41f9803e0f6c1f081bd0b1e1f0c0fc8b812736081c224801f0352068c1f081bd03f21f0c5c0939b07b6163c103808311e6247c042815d13aa1dec0728b23041a023c27a86012842201c257898f961e2c245668a3712aa2ae2106c01f037a1f0c5c081f911e61dec2cb83530ae208343d591f7100e18f4a3e420d9fce0a345554207840e3a8c10692f107f618ba106cea325e2) (q (ReplayFast.packedGroup 6 0x20679c8f5d1f86020475d4501a426140413e457784f2428c850861306f10ef60388c528243133409043398b7a16e439c419f81de034635880d1033e0ce42bd83bd15311316232806b105223dc60d8d4d18ca2a521dec1a9003e343445c88291105067e3588c4f003e0a2452340d1877a1ac4068883d15f5034662786b115320ef40d48597033e15dc40a89ad0b561f4c0728221098a3c0c0688ab4902b007c40a48c78ca249a240acc47102a20f45898b5f171d15de54c83bd0d6231c41e285770a4e20522bbc83d161d067e3588c4f033d13562938a3e833f163c34281bd0ef6007c1a4859701ca067c2668565023216ac27d87df09aa435c11084c50b821174889862d1a96379c710874f03f1067e6238577033e205641e8b08833f2034293819e8aef0a245c544e9943e41ca26ac4cd0fbe219c2289536877b2a643588c4f09d2294c0d489ad18e206f452f84d5118e295c5308a25077a205226ac67b09a913a62748a530af2007c33e83c50b562e9452f44e994a629840d4858f0d0a297c5eb801f04422a3c2bb8b610b3222e4266856511ee1c242744bd7803e16ac5b0c28916c12e965238ba38442270a5d0c01f14622ba445a8a84901b0e4c4064b8f96221c1c5984b8b98f6149c6414b7d951a149c5494b619732149c5ca4b55852a2d5259ec39f0dba300c32e865712ce4cdc2e6834d195513a659984e91679056e56e815b15d12d7e238935a92df23d447f90670ff206444b7934293eb19441c889f496b722b42d64a9995320a3c3584a9995321ac459ac83d051a302254cc6b1051e313c358828d16f90cde1478289171d028e2578a54801f0e141d8857b1a1a12d445b88b9118252f483388290ff60a5c82a8dc1273a0f6402d8129066e022c051800e8d632a641a0cc85189e0d046698a49155e2cd435883950c322d6c5af817990c205e25afd2c315352d6e30c83950a3206a45ad8b5f16bb0a7c4c44b358d622f5c66246b18d622cd45ae857b155a29fc63883e515412d760d48b611a3a2d7259acba317162e9485a8c710af22cd41f28ba099a70d046528c84998b2ab4a468aa4994b1f1c72e4b9f8d321a7c9344341990a32946eb834117ae0e743c0801f0b2e1f645908aa4868332146528c4f1bae2e7c1a08a9c97af146430c43418c3214645528bd706822a6c2bd8cb1978a3702421c11502d516ce2d9884281ff03fc0034b5b96c24b0c5ad4cab8c1a1db2652cc4f10d2375c6428971155906fe371834d21960a8c9d684d7073e48746d5804f04ca4fa40df853524ae5462642caab190a148430c4c85990a1ac63588a7e8fd713343f586c92a150fce02d83f320e532165568aab0a4232141e280ee990b149c55246c98b1e1dec26685ab0c0205c42b48e1526d2007c9f6855d08021b22093c57b20ce418466f905503264d5c9cf881d024e12646424c8b896a31da643c33f02921cb430d831a973f2e7c14b8b7a990b00bc0034c77825e20ca627cc4f17e6068c54e4c718ad625ea358c1ad15450aae35882aa81eb1dec0b98e33046e03d262fc1ad1571314e0a590fb1c31313e0d18bf3051a29aa624c51915c125066a48c65013e2502623c28914510d061a08719117930be66285210a3e32c2613d0590a322c22612d05915bd306e52084e91451305625a8e9e982715ac33187b6846b08d487448cb8af2232a5fec28715252fce147829714c92fae1478aac977b12bc58843cb873a0d340b983cb053e36848c3919b18892c861a686e313124a443b8876b0546500a29fc4af162506561dd8194848b1dd429f881b048a4e7a579c5651b7d27fe09d944683c30a740f08dc1025e4f124ebc649224d25f61b091c492eb00540088154830b25d40c28b2092eb10ac21b84391d59258e02684108deb4a2483486f492bb0594a3788c2924315242a88beb18350c561b08314854b0a940859304867b0cf414f8d8f0c5e3b5c30589e2919f1b9ca8047a9877e04bc382918f0f510bfe09782ff1b811ebe1968bbc8d8f1ebc4b186570cba1b4c63486c690972c5461c47b7874254b446747af9ba6258c4ff86e50d021b1a366c7bf269e099436d943106c20d7c8948657109617343db86090ecd177e1a3934f12f90c0e18186570cba2bcc43384ff8daa2572181c56b2a02374c18186e70d0224821b9c9d70ad61de433f86810bbe31a46498c39099e3e643d78c0309fe0dcc243423b87a21efc9a7897518e20d843668c6904761732366c7bf0d9a44a24bac5c10d0225d2162c73f05892fbe32e830297d7177c3dc431fa4360c7a52cc3710546139a129c25307b1003e882800e85f305bc2c3838507661ddc64a93cf10f219dc68582f8937f296431a42f98b0e0e141d98c95273e166c40e8877014603b48338007032509663df82f883a30e94119825921220f443bd912503a226fc340867f11be152465642c187160b025e8c38b25a21af48574bcb89524c525e0ca0f0ba643024afc0d112bd22f61e69021251a22f43de4bbd8c464e624bbc109022a008a4b9c6f10e320d1c36f876a92df049495c46f78ace0e2c1d294a1030203ec04f84fb0f16424235fc7bf13821b741a686590dee1daa17cc3d112e615049b287b90cfe1bda117d3470e321bc41a3854112de18243b741e7899a25da07ec3930eea0a7407e86b705721afc3f982f9045e079a5d6c86712b9) (ReplayFast.packedGroup 6 0x165c020806307a209c409c94f302aa30240a3827303f64f6c751415592ea05549e194c100de486a09cc197041e09c42cb804100c60f4409c8277a44a3a8a138c5970082018c8b38a790a4e205429080ef099a09c4139c3d117b20f8a138c6eb27b61f7c2618fe2841f065c1e880410b2e1f740d8811102d64f740928271041e0c4c03781fb0c2a54aa138d16714d220cca7041978b2e0104031877b053e4e04040897711524ebc47382710daa090c63481b12682065c2a88e6c84e3165c020829f2702018c3bd808112ee4ebc92588a904e21b5c0708c6907a21dec831897904f909c667d829f27021dec04089771152530c213425da206127210bc5a90d0219fc6348c41299a32b20cbc7c307864b143dc86810cfe150421a418d8fa60f8a09cd3db0c5e3b5c2e18b4721a503666c78632810305dc49a4063873e354a020c3cf042e01041a68c9100a2018c06d80dd12ee0b9c4938081208a1db43b887150f564a1413d408180820d3410b819700c70144648834d079e1f8409f8157124e4402028c6d10ea501060ce821700a2018c0b481a30b2e471c06d808112ee0e8413883a101b6018c1e7830527ca470c5a380410dce0b9a040c5970346085c6fe805100c605a406d89770102050c1888a59258d02060d1821700a2018c06d89770b2e37f40b480811cae40d417395350d4e0b4a040c1a3042e01442cb8169053e09da028c19d042e097409c8e5f042e097409c83cf02e6165c06d80dd12ee0b440a183030622030c261835300a238644db91ab0d0219fc13984d30b9a2634275405186220f14181814301ba036c4bb87cf060a1dec0c687210e4e036402880930102287420694d70a86233a040c7270a0610a4201837901010b4606e8c53042d0b1e28c8521185504e63e781970fc204e409f87e107420f3c5af86e70daa31a454c425d842e155472f85550b2e068c10b8dfd01b603744bb82c72282319c168814b0c6e1334061825d14390b4616b8c10858f068c16d81c1902a149c0e041d38a3203ba06cc3cf02e60b4416381d301b1155610b81970fc2055c0d185550b2e37f43e78e57079e0c4c9de89270d4e31a413e419781b603744bb81968f9f0a7c0a0833f27021f840cb80db12ed1b2e2cb87dc84ef05048cf82770fba031a169d2070e6909c614f8270842f06743658217053e068c16987cf03760cfc92a80ef0a3222bc40a47cf853e0cfc0b18141233e07d4a6c87cf05ce010481a831124311f3e0b1829f067e05048cf81f529b21a9c9198d230622296417542d3842e0a7c19f814127021b2c3e79255037603bc0b58109022a25dc4f28c670472153404e809f05a6309a3e7c217067e05042aa816b023253122aac14310860c4210bc2170d9612740d186cb0f9d1276335859706a6130c19cc06b2051085e10b849d19ca0d342aa816305ce010419c45558d96085c0d1849d19ca0d342cb8a1f0672412417381090fb2220c2aa433983b2495c19c876c943f085c24e834d022a2d841e7816b032e4ef224ec2170dc6068c2cb849d01de146453988af95c20a4454647cf8b2e1f6224ec34d079e050c7ca8311022a29640b58a1d1a52010c2a18553091d0c46300849c85a726b445c4217842e0c4416994c4862318dc5c081a305b72df41488a0685a7450408c88af1b5213f42a58d3b13ca057c906421785a6129410b9141023218dc59f83f927a650542a595132706057404289e485a71b2c0d185970fae0f3c0b982170dd61b5c31b80ef05b6287c3e7816905920b5c16983110b9a183410a47cf83461b2c10b8637023245043e74b3f81de2ad6290851f15e91f3e07782db143e165c3eb85210a3e2ad46178ccd199e1f3c5b54ab5879e4f4c2a58ab513ca319c09f89f8956b021491284be943f338c2cc4637a282048424e4217a98a068c36594c30c6e1ad42cb87d7079e16440a18f950c02036c06e8e67093a25dc55a816905ae145c17584d307fa1bb402885e7013e085c50f881518c206042938831186a3034480923c956b4e6c52cc08502d51b2e3bc83a10d960a7c0a0833f2702371c8cf823903ea25dc55a46cb9906068c36e8ce50d960d4c07785750b3222dc45c906110522cfc14b88988d97320c36e834d07420f3c5f786cb18060a8452c80db01ba319c4bb82e70082065a672c34d0b22050c30089e5022a504c1734ce3916e418459f4cdf8b2e336e290925099a70a445be489991322b72662c521190b0a4454942c394e229ac1618a7c9907068c2cb87db11662df414a8c47852629aa614c4b715ed306e93a8677172505e61ca817889d30e4c2744bd998120de4a6f8bd886f30f443d5872106f1302634087272a6d2fbe2dc85bb17dd2f66634953697af2b5c0d68acc974b0a5c1498a84842f085c93b44898912097a5c7c3a104c90b6e2bc82da8ea71b843a949c18f7e27023a9c75318d2031a5c5c54326350de61bc8f04934b0c444d24215842a4ca257fcaff26252d861b8836327e1220e901876a902b205461447538dc21b443a9888296bf44044fc837127e127e64fc910096970a5454545779f2e15dc13e49ad91ee20a44d68c1a968f0dc41518c6904f52cfe5348ced14f92ad61e78173062231041724a99a9c63862547cd8f25e5287e5a58b47035a2cfa4d6cd492a362a52441cc691c310c1613b83051ccd205661681ad17b1)))) (q (q (ReplayFast.packedGroup 6 0x2eec1f28bb085a3018c15082bf87861f348a6425d98e209745da8525175d0a8602082250cf906de1a683a10ef2042447041278af617142cc83b1024e06dc17a4225852a089410c8a4304ef347451b42258432089458e82739a3a2c2212ed3370dba0e845f78c030cae259c4f4876c844b018c10c825d0af60f941124271a66e1b741d08bef1806195c2e6896719550896138822515d509c66388b071a3a2bea12ec2190a4e2cbc68e8b0e8433018c024820787a21efc1a686dd1c5a08ec4e085410f7648bc3b840638082018c1038b9500822e6c0208b33172632d482c420780c628a4031820704322a3454b8471077e4c0c545424f93b2317210cc06300df2a345be85190a4a0d34077806f150d085e5468b7d150a085628c81bd01dd081e0318a94831b0d3499b87171b4e1a0433f8c69040e4f6c3b640ff852a2ce2031c0630082297c0208063035a2952031c0ff00c606345bc8d1d16e506360318139835a28da07fc06301fe0d340c6813916ce2dd428c852516aa01bc5b640ff80c60afc0d6846e817f0fcc9f5406380c602fc07f820f9662070668e8b1081ff098c0e0880d035a194449b8b13236e13a467493eb014203fa05fc18d041e0d3405f85190a4a0a54663806f1965083e0c68139852a0d3409c85190a4a083c03781ad1971083e0d68ca883eb06b456f418d837a03bc28c8155961206b458d4139835a32da05fc295198101be99b87171b4e446c63440498092018c037811927d21ba4a7294ce80df018c02480410b2e01bc33e8b7d0af604e49288a3f07ca2c0c05f8b0e8273018c020804900de19f42bd8b7d0a42149c0778a3907ca2bf458480bf8606347450a406f8ef20e8405f806e800f34749f5800719d101be088824302d2239c1b4837100dd02fe14f833f02a9018e0248063017e04440c6813903522ba45738a0b02d2148486880ef0d6a1b240fa4139817e018c0d48a06817f01041078119042a04e407782170af602fc5968a410a562bdc9ea8b051a2647a205fc20f0232018c09c80ef04320d2486886b50082085410b857b2a3a23fc44b8599094a02fc51f8b0f116a12ac581874b15e902fe2958119047228cc51b93d5017d08e625283530e96088210cca0b17424f5456e421794be289452e88b50a56294c2d58a508273085410780630082147c2908b2d14ba28fc5738af5116a04e45818ad50e9604bc2528832842b083c08c8063152a2a145148a9307260d24290852b21a203bc54386b50b5642245448a8b11fe225c426420f80c60124020867d16fa4e6c5038085010604e43b094c50c02281445883b7078615ec1078b19101a064c06489f8841f149c0e0c1ad1611065e28c852118f104e61a48395027201220c6c111073e0a7c19f93e482ab04249f24139853e4f9a031c0490082018c09c8e1502d2269c127829f06d201be94393952305018e1ea804110d10126031834900de01241e28a0700de01241e2813999a62e02024c0630692165c02081b100de059419f80ef009208e42cb94c6809303bc121859719b60f449f486e90ffa13f41b882a30092122c2f7919909cd01be03183490b2e01040d8833f00de04e43eb8155031a065c0778d631a7607020facac715d62a1429d92d2838303ac10a41978a42331464c92c3199106361a494e08273018c1a48597008206c40b2813902aa38542b487ea82ab018c1a48a0719a601ba09cc0630692010419f832101de148409c8bbf179a06b45cc413995ce15d456a94b701d304bc2cd406f80c60d24020833f00de083c1a48597008206c41e894b90b1e52743dc81c10cfe358c0698c8c80df018c1a486ca80c7165c020806f02721de4031810902ae06340748155244a3a8c31a84170c5e16f437385e50e62283ca8041558b2e010403781390ef2018c084811901d208e4077406f831a04e4074859702d605540d482430ade1f6c4d387b7097e0a7c6a7806f043105562cb804100c606c41e183e30b2e01040d8816b0082165c0318139031a065c0aa814701d209dc9ed850122c2085a0cbc3c30ef20a7c9c088a924960cf49d786d51d46418c4bc418d82721de42cb804100c603a40c68119021207d48b38bc7116e418453e8cf514f21bf42938bfe831b04e4074816b008206340cb83c5024a07d48b38bc7106622dc602906727d507d65c185271709065e2cb8041032d06360b5859700c60a7c9c0814911ce090c0d8842703ea185c4f141398b2e010403180e902720f0c0c6423999aa2f0c29092c315a9085e1e194a701c24f0c0ec823913364ab43f341398272165c020806301d206c43eb811102d605540a38217097e07ec2dc860f042a09740ec421983f6183c10c8a231d51086610c93ff1f09086610c8faf1f41085e07481390082083e5c48a6914d629e453e83e714f5065e031815592ea4f0c1b482a102a904e62cb804100c604e41e4859701d2063209cc29f0b2e010403180e903621f5c0888d55278e05ac9d793c30dda0524881866d00d63b247fc821f2971042614f9381010225da074c0410b2e03a48ea83d103620444121856f134e0dc4151821681d301041078139023209c40ab81150212065c2cb806307a20f8ca62858f18124894751863524ae2a3c97984450a6210644cd91c30bca22244fc87ab01320d4c0748a0f092909c640a852714f104e60b5820f032e) (q (ReplayFast.packedGroup 6 0x38c9df845f012237dca384271812e049c077821d1bad09760a193a907563e9210ec4cd079e3e5450e806d01b6087211ec4cd0b22050c8e5861702e61de411f845d18724efc6198a1d090e4ea41af8c02835b068c0d642218a4228fa093c19d0346049c1a985750b3222e44148899052e0b0a0fac86b160d049e0ce81268377290c5168a31202a28fa093c1a3024e06b4134879d0a422c3a0d6c24315d5049e0d18dd70b2e025c2ba8127034608640a082a5068e08840dd89e50a9606b40fa8a850f3a2a2a0fac38f052a2b7c0fa905915d208f445c41ad801e14fc575892916262a5c2cc81ad11722cc411ec8290db641cc07d8da8844315940098011022e101c579816b0aa600f4042848e84332b64566879d158d049e0d181270aea08642cc853f032e309210cc8b7118241843fd8ced05322baa093c00f04320ee438281271f49087662193d2831f003c5164097833a025a081c6770479025e04b8271049e025e081800f03a6068c6f6818f0a4e025c573418f989e06ec0e981031bda003c10e838502860884a04882b1052217c43c8299031e0f641ac82c1190a29e20c7c3210662063c56a421d83462f741d4825c812f068c1e98a190e2e08741d491ab012e32442ab425d87a632446d38717012e155c8d5410384ba040c138c1a315c10976081824f852a2a32081c1bb0206093ca0488291172068c612424f8346003c55941038376040c121ca9704530a4453e41038af20884a0481031052207445c832f044b459c2cc4221801e0a545404219801e2b12103ca29050e28aa0ddc1a32a5228c20cbcced105e0a62052c0a5053a0c9c5e84179a63a23d2093c4af15710446540829314cd01be81a82e6808312bc545400f808201bc0078c4f022101be1ca819700920e541568041068201bc0078197033e15d46278219024e06a44c48a5f144a0a6c1c88a6102da08a2093c2ad0082067c28c800f189e295a088c337068101be007820680930f1c4a5400f82f2049c156806f0222003c0cb8041033e140c02482ad033e0d041438c4882f3049c1568041033e14640378111001e065c2818a8d00931b8c26b8048824f06a403740b1963a4b0c567406f8082088415680410682065c0cf850300de02c4093839513a902c603782ad00820d040cb819f0a0602c4093c28f03760892058c29f001e0ab40cb8041033e140c1ca89890a32097463d817916a501be138800f055a01041a08197033e140c037851f01620464371828f024e367462a40b18a3215d4281822518f632c4628406f994a065a007c197055a01040cf8c4f0682165c007811103524edc470806f0a3202c4127400f8486003a058c2870162325a007c04104320d04007828f1699003e1568041033e08642818341001e13bc1478224801f0ab4020819f0a3e065c0079083049e481462692c318d5003e1568041033e146410c81970e76140c0938271171e26a40078c6e84e3065c1568041033e06ec127c503057e097210cc2ad032e0d34020819f0a0625ec2a4854118e21f3499f86dd0ef21dac3b8807b245e4d0429a86690b8e18fc3468738832f065c1568041033e313c0db4197855a01040cf8521032e0d045fe8ae6832f08640cb82ad0082067c1a081a90a42056c51f83bb09b615d41c78b2d031a22b210cc24f055a01040cf834104320a1c134c52115cd086615680410431093e1a481970dd204648684197832e090e020822185120d020cbc2ad0082065c0cf421982b6067a103c041189e291a0dfc50319bd01be0df806e836f148452e418d91ea23fc83387f90319062e414818a831b06440c5d0670eea05bc0c981b907e501262bd818b0b3203bc45b90671b82012414a8a82809303bc6e08bd7049d010602081bb0091062e1a98d9d0441056e2908a9282371924014848680df52340d8406386a61662020c06300de010405bc295148d018e0378063008206a452740b1a5861464661406f816e0a540318049016e056c05880ef00de0a5408d8a9682b704441cf8171053e0f244d288a882374b0c54140b1816e0a5403180490222063408d8601069a15ec1cf8a9704d222dc2cc80b106a5049e6258c571916317207fcc4901dd02de03180b701de06a462440b781fe012430085970082018c093834d02220e7c0db815b0163440c2b693c303160da41b880b1016e26749ca816a82b715ec0ad41b78352018a07fc0ff00c5049e1a681110ade4edc12186dd0caa40b4a96892706d20a8c2f882af024e2cf4a7584e6824f16544d040ff83522a12031c127008203fc03182191739018e02080ff024e2e5403182d1069a06dc5c68519172e09c45c884b51835049e03182d1040e03fc150806305a206dc07f812704ba0afc68e8c74857f14649618c5084bb31f428c8c80844b316c28c8c5c824f018c16881b70af603fc15f822504ba0b4c46b838505a24cdc03186dd069a03fc1d08263024e209c82b80fb205a249c1b482d717de300c27386572982259c4f742d78af634746868c6c85a70d341388d0d18e509761d881b70dba0d342bd88b71172419c414819304ba0642168c0ff16f90a8648b8b5884bb415c064812501f640b4493836904fe09e430a928502d508966318d1d18b103fe020822504ba0b4407f425d852a0a841a68041044a018c1698c7104ba5432169c063044a0104150820705a2) (ReplayFast.packedGroup 6 0x2bec99681f512221f0c06d400782b2001c00b83f9016204e40aa857b008206a400781d3177a166445c8829135a540c04f80fb043237dc6ce4159816204e41c78017000e15ec020800f02b2081c10b8d1d0a422ae407793d501f641cc413882b1052418442f88b919ea0b141124217852629f20acc0b1002e15940aa8041161e34741449059165e2aac45b89110f861b1c833815901dd04e610b8041035204e210bc0410352085c11e8a4081b7036c077423d8082005c2b38911008205540d481d5147d085e10b8041016206a413b42178082083e0d48a4282ab02c40aa8017000e15ec0e9820e842b2504384420f802e0104a46820f037a03bc00387c7016205540d48b111afe416458288b711720fe48338829135a3704a81809f15ae03ec26386f129520862107c1550162005c0038041291a083c2bd81d39386063e252874b06a5055602080170352523409c8a40800f005c003818f02aa02c40208af50af60f9457681d315f2081c5d18af6840f159448881d58a4203ba0e9cd1d15dd063e00b80b10082001ca468af70af62e8a0accdc115a9001e0ac80070a560a4c53c4007802e0104a46818f016205542bd8c290b3222dc830809716622d9400341c5945a1e1c51f418f837a147c0774155808206a4519815502b302c42bd815882ab01040d4815505262d120aac041002e06a40078155031e18d40ea81d3144e071431283331f420f847bf41d385262d220c7c041002e06a4a468a4082ab01040d4818e8163025c1498a44802f005c02083d5042e005c0588111847a2a5a058c017012e291a00bc0410352003c04b80410222005c52b8a390af60f9457e8273163a055458c8abb073615ac3e1891101de3ffc4bf8ace802f01040d4811102aa0104088809714ae28e42bd834f07ca2bf400b80ef058606f45788b1d096e0b4200bc57b07ca2bf400b87cd069e147c57886290ede1c7438a80b0822301040d48111001e074c58582450ec1074e0208215001e04440e982710af61fa413b94532812081c588427198be2b0a0e9c00f012e044452f8a2528a6292a088c0410352074c08884d5281220a445c905904e10446007811085871f341cd8017269e3e1c32b86290f05074e161804103520104007809705a60d3c0e9851901de06f42bd82db20b21664171829305122992171c0410f9a0d3c1cd800f26920b8c566853914e10b8e1a781491412005c1a942db916e22e483088292812290c9968a3683a715ec3e6839b145a0f9455b8017269e3e1c32b86290f06074a169cb25105222e482c8a54858701040d482d3001e149429382c3191d0b5e0e283331f090b4e02081a9012e010400785250a32271417980ef104e06f48308af9265a2bba168c59913d6001a161cb6b281220a445c905919950b065e782e317910afe2ba857b176d0abe2838d5a854b476447a4265874e0992148c51914ad0106148804115090a8628f8ada8523311c020c291052a025c523857b00810a4614a8097148e0ec40078a8112a223043fd83d9050f0cbc531404180821662138c527161d03769ef80dc8143129405084af04e104ee09d82a481d3241c41a80e884e31d2c65d425d96362b4458c42458a4e277a103c8271052081ca8a423d9a3a2a2a10ec29d06ba3702103d06720c23732050c4b7095e32a2003c8b720ce4fac45c8829071e540ca8d80a101da419c0b78777077e06e40034145868e05140b541ad82ee06b20a5cba70a3e2eaa093d06720c203a66dc93ea81c70c8c07440dd868e52b41e489ff0045025e0d1809681b7030c06d4097812e375a06dcee70a422f8204bc09701b6038c093859709860d4c33580dd128a1f7419c40dd848a037462981268287097436f8e1881b7038c0938593012e003c2cb856709860d4c06d8143080208f40a5821d18ce031c70c84d109f612f48ed88068287025c0938143040e09c42668a1c84e3049c04b8143167d08762c9877b02e617242ae84d1099e319c2058c68840f049c6f68b3e81b7038c2cb81270986025c2b38271040e036c06e8c43139e13e410e9382840f37b410387e084e3025c09380e30b2e130c1a9824501b6037462184fd0dca1b4c63481271c32031c66e800f012e13f425e8806848b049c0a5cded077a1f820a1c9450f7e052c63f40e38346025c093800f0b2e050c4a280e31bd9050e6eb8143024e025c2cb814b0489097636f8d56848b15942c98e191bfa1b7c357823d09fa13ec20284cf18d108f6085815713c9050e093814b0285087626887448433474486b4207827e05749c14143840e375c0938e190fc2025c06e80db1886050a106d4db144d081e0938e19012e055c0a18dd6835b15942ae845f15e5050e340867f06e630e41b084fd1f32101463441278346087404b812701de0674103800f008e16440a191cb0df206b410c8d1314020ecca7e890720c223dc3c4820d094e2a2455b8a3502da4c3ca2182448433087404b812701de067410385910286472c37c81ad1d3e2e8456e4207812e159c09380ef099a16440a191cb0c2e1be40ce821d035a15e40078219047a4ea49d2825d07560f3ca1c8a010f4a13ec4a882070732241a11ec5910286472c0b984cd0ace1de48fb8617143a01b404c84631886171c42e8731054a008a10cc4cd27260d4c7e68218843b068c13840e3843a08f42668a1d00da))) (q (ReplayFast.packedGroup 6 0x742084c8c10ff60424169829704190716050800f0d7e03fc0608619003e07140c78dbb29890716007877b07a2449404081c483a3198c3b481d0838b003c30c88b720ce04240a1cdc1058d042614b8a6881ff1dec06080a1001e0f4489280810096007c119839d0b2e03fc0b985931cb60424087834d00a2446463393bd13c9043e3ee8dfd018e395c47241098142003c02586bf038a003a07fc04b0b2e03fc0d84081873a0cfc0408109053e492c9c08b5681ff0284007804b0c3215d400f839d01821dec0b8919d20ee03fc5008599116e22e4833889305c61dd4a648bb11766193c5ed84571abe0d5c5a8809f04ee2ed207fc0a1001e03043bd817120ee012c8ce86190d7e063c45b906701eb532452740a181ea028414b8a6681eb012c0508ab281832fcc627804b149e012c08740a181fe02841688bf319220304156801701ea0e0430c85750b2e099428c88bb044a050c11c88dd0b32192445c821710520eb4a50894d12722b2a112cc2727f20892132c2d11922005c30c8575177a166446087fb157907761478aa481830b4464880c1146e28bc21290588143012c00b80ff01820b4415680f5057e0b6c0ee82f5002e18642ba859705fe159405088dd04ca166217fc0170c3215d417942f5802e312430c42db8096030451842bf80960ab4168801715d203d61e987bf24f60e9412c8c7f0e1e03d2132c8b90c9220a4384894d0aa623ea087cb35153903fe16180c1833a005c06080ff003e42b40778575021e03741a9859911821fec1c093b5065e22ec537410f81820b4413282f481bb22ec52940c1857a03bc16d80170a3203047b1810f14ae03fc28c857505a20afc5e2871916123df46f18aa50192037216dc2d101de030416d82f5845e03fa15fc5190aea0e040718ace8183005c2ba80ff018208bc28c82be845f0a5c53d40c18aea03fc1c082d10f7e03041478a4901c608bc54d42bf91762bf207fc19d057a012c15f80ff05a2099400b90ad05e72ba445d8adc81ff0af402580fe85c7326c5dc42dba2f6005a168c1d505a20b4e14b8a7885a3012c57342c7852e29120eac2bd03a90b1685680168587012c43442bd803e005a0f0c5750b32232455a41d3802e071600f826901dd03f61e381d30d020dea025c01700960c2400b8397009203f400b801f01de05562908ac081fb068c0d482ad00960f1c2cb81550f8603f41a984c3002e096430c89ed293605a40cd90231d7619fc340822314220b1a0aac155002e0e5c30c8049031e22e447b8017072e012c02482ad03c242740e241e1802e18641cb80490a422cb20c7c5750a4226442cc415582aa005c30c8397009206da0aac017072e012c0248619078e055400f82ad03361a043d581e10a42531455a8a3f15aa2cb40c78c7683c30d0ca5689ff14da074e119839721665484323419b846620b20aac017072e012430c81b7002e012c4f6816506420e5c4bf83c70092186400f85210a3205543dc8f490df2184439a945923661ab46d48ca082ab005c30c85410a96005c00f94c5156a0fe4461404b80960e6c0aa87c3033505560d181550387186400b415582aa012c3e1859706a6130ca4d902303a6070c0db41d38a422aaa0e1c83d161e188c5384155809603f63e188bf02a903d62c980f48097068c02540a3876a03f2025c1a9002e012c00f80ef0a420e5c0248aaa8097005c15e804b144a20f451b404b803e03bc2ba804b0146166445c81c303a6292a0e1c01f01de15d42cc88b911ee3bcc35a8393105241cc98781b7135e0acc14887c7069e070c7c2404b872615d45ed8397107a2bec28f85210a322bbc5878b0907f21f1c1a7818f1b56166455c88b903c226ac0259425098d0af65568b11107a297a155c60f06350a661a38c450edd09de2b494aa80971c649a386f1098e1dac4cf860900960c3c367404b8a82152c933804b09f1091633f86df12b61daa10ec16f0439070e1c582ad0386499c7d8824483c32a8c56681e114e109ce14e83b705fd09c638b876e83df197432b886682234dc41b4811106be1c5c0f78bc1141e1b643cd4245857a52820cac95f107206520f0c3250776078211ec8f5111508d66868ba8844b22e4460821710521feca0482991945086684e8906842f0e2c45c8deb1181062e0c58878842b1eac51d4207896a3e920fac5792171074e1a491b080d30cfc03441cb870e15ec5cf87a311b906b60d68af282130cfc084419f8b7a2eb20bfc365124105660ba8952827305cc50d41118e2224fa003c241000d03de156819e816303dc15540ad816608d2055c7790f21025e2a28958808300d40e54003815a000c0554017812e001c02081a9002e291c2bd80b11a1a131445c40b1800e02c45444017802e159c0888040816305642bd8155027202c400b8565000e2a54543815b8e960fe42528599117220a447b821482b3025c0038a4682ab010400b85650223025c00381550222244407741118222291a0aac007002e0104a46815a8273001c09c852b152504e600b8041291a02c42b280070a3e03bc0de88cb027216642558a8a827322e42d78a9481b74b940bf40b1800e01040d48a28800f01040d480b10af604e400380db071e0d4c2cc806b117223dc26287891609036e00b8567000e02c409c81550af601040d4859709860d4c2cc88b711724184414951b1a9a) (q (ReplayFast.packedGroup 6 0x85c03140e3802e038c0d18003160a235452f40e395d203463ce8b10819715940e1857502b5030606580c100fe070c28f85750162001c02587e915f215940ad40cb816203da060c0b1038615d409f80f680ff070c28f80170162030403f80cb01d20e3406881a300060f0c11980071466289464490eb094a08f2068c00714621e7451b40cb838614640038a38818302c407481c30aea001c45d8a34817702ec0588003002e032c06081c30a422cb4a0f81c3034606da065c0070442070a05dc1c30a4202ec06580b1038603fc0688b2d01c60782068c18f01c603fa05dc04b000e06ec0e140b181620e6c00183c30ce603440e185210162000c00b801f009603fc08f80bb0cc642cc0d1809f129a209c8308127058102ee05881c30a42005c00180ff04660f0c0d180ba823f070c0038b632586068c59d40d1838614840588003002e08cc1e1944d034603fca3180bb932207d452e40b18176034405881c3032e044e3ce8acc8163074c06880bb021e0e2c2bc8003002e070c17a85670db651540898139016213ec07d907306a642ea089cac72586293a087c007146102ee0688017074a02ec1a38113021e070c28c879d1611044e00b8347074a043c17a40bb8386148400b80d103a606fc05d85670766000c11983a50792012c2cb87db13221e6c8608d870da6247c4b2410f8ace1b6c89a83e90cb23114921876d0c1a259207fc04b165d03de0258b3081d3001c52040e384d20ecc80a8217165901fe003807e815f001c434407f8096290a01dc79d1571001e00381710006005c0e1819d035200ec03f80e3076602bc525919d132a293438282cb1f4902be0e1807f2586000c0b88017033a06a401d80e3015e03a447b80f7233a26540e240f783962b0a071cab3149e26549618ac680ff000c00b81a90076070c0ce817100962b14530919d132a01fa057c017035200ec0ce804b12e22b145258d1d157100ee071819d038600ec0cb810f015e29340ce81c3007603dc071810f058a02bc0cb80e911ee0712057c017074609dc05781130ad2000c11980fe821f070c14881c3032e0ecc1c080030a322b3c1a3825302130cbc539403b81c6005c0ce81c3189200ec52740e381ee070c2ba8003002e067411983a300962cc4530838d0a322c742b481a9022609dc57580af01c62b6407fc3c902760ebc9ca814481ef06a406880f7033a034407f879d14a903fe00b800310b6070c068857506a603fc2cc40f7835206741eb40d18096047a003c0070352070c2ba80cb058a14845738b03128e2cb2065c1bf0385001e00381a90096165c0e181bf298e0552003c1a90386001c06083a7033a0b1413b809f0096165c3ed8521268a29745878b030c9221d2003c0070385030602581d5165d001e156804b0a32001a001cc4f000502ee0258597046102d600b8ae915ce515417a40a18522186201dd2c3074609dc0578113158e04ec05a81450e8a0a82003cabb16322c7480a8ae08007000c0258a612a2e29242358d6b14a6243444b80071496003c07b851914ae36ec6d98a5f144a078428f8dab07f22942003c1c30096545c0018a4914c235ac48388f708d6294c28c8a57000e297c1c689eb094a12dc4458a50800f000c0258a4914c2146452b846b14a6005ca2a81b68007000c1a083bb055a034407b800f073a15ec01d84db0232001c961846b1ad619e448691e51076225c092812d025233a48eb80c9014202ec6d980ad13d6148425b80c101960d240b58745126211a457b40cb801e0e7402585970fb22c841478ae6818328bc5ae8a3e8177003c1ce8acb16ba063a050c4ef1b762b2a003c03b023203dc2bd804b01422cc400385210a3e2cbc7068af8800f012c5838bdb07260e1c00340a1801e012c2778dbb00ff2b640998c768077003c12082ad01a203dc1a0857b00fe4b0c2358d6b0cf2241c48691e5107604940968ce90a32032c57e893b159e00ec58d81cb0b5a2b840d48a3880ff042407b403b801e012c2cb89f711d2304c36a8f4d1ba24b72003c20f0141000e001804b163d000e06087071572070c060800708ca02ec1368519071a1c1c3bb83bb0af605bc6b5867913ea27ac4838909121a41848f29269096e141c28288f71a1604b409482af0c9a192c34d886f2112032c22d88570d6e16b440488110fde221c448800307de181c13581e30fe601fc15982b1007502ee2bd8d6b121a19e48f2890710521c1c3bb816f13d61294282886f08aa005c2b586630926027c05d894d146d0306025883d1625001e2bd80c1000e1ac445d8aa0800f15ec060813f057a03bc0258007021e050c12889331ad6479448382af025a06a406585ad1469050e060857b08d604fe0258b0711762b12087c28f0141030615e80ef0af6012c0608aaf1542343407fc127116d03060ea82bd01de030407f828f01425234087846b0a322bf2087d48d0213012c28c8b1c81ff012c597846b160503060258b3108d62c12050c04b0e0501460c1851680971dec06080a1001e0f4489280810096007c119839d0b2e042407f81730b26396c087834d00a2446463389e5027e2d7a07fc2c30212030405080ff0ef6003c1e89125010218642ba919d06a6166445c88f7116e419c0a181c595ae474c565410981fe1dec06080a1001e0f4489280810c321afc0e2819d03a204240c741d18466) (ReplayFast.packedGroup 6 0x4b0ca4a8cf501de05544838909078a0c2441487f502e205341c7823ba0e61ebc05441df84820554054833329660b5a0d1c1a300c5012603181a3009206540ad823b0362056c0ef8141077e01240ca814b000e0f0c3618193003d077e024819502b6077c11dc37f0289077e02481950296001c031834f0f8e27b40e9c14508e60532024c1d300921f1c0d840498362074c0de80ef078e0d3c0ad814b054a08ec4f6801f029a01248a6865106c6055415e817112e609140ce92c504f61be40ef8272857b502484f8922854b074c0038289029a0e5c02441d382b6052c0db81410362074c0038265003e50f415e41d3836205040ad814b0786074c63885b5003e05341c988ad06b623d49a8819c83a706c41a7814102b6052c0e9944d003e0a94a0f86510299074e0d88141033a052c0aa838b07860d3c0ad81d313da51940a68145073619dc463801e83a705541c583c30f9a4d4400f88f5283e074c0a6426593ea099215ec28902990ade03690fa85670d7c13f409b81360df2157ced726fd02ee05d82af18690ac631183330ea1084e4dc8209136907fe4c181ff04250abe3c080bb18561b045fc42a5854a3192155c3c9063d0a866d6804d93b60134a9842919d921a3c7654283881a535c15b410d89c6043213bc65d19f109b63f2840f008605aa110d1d311fa225432784a9262a115c47f87f902da415c26f936c83270e4c110819284d30a3c17c42658cf24d6c8f292ef1226241a0c9c5870eee193c1c98b710325094e3178b150c6909467f082511fea1a6c7f642519fc2094434a8fea84a31a447f0423d8cc20fec8d442398126541ca488e94846f4e446ff4235879a2cda118c35f23f108962b1879e8443161ca584219867e174210bd323081e21fc601420f849621e20fac33503e908362c5836b046608dc2509152840f107c9768613120504de3e5813683eb0ecc75341f3868e17e41f485c10e3a0aac14c41e78ac61a2a063c7c5018d05e60bc88ac83c744cc3998846832705b4327819283c312ec08941d5834a291a0e9c01f115a074a035c649029a01ac328801f0736300a0e9c1a9029507466078bf11816514c5a1406b80d634d40ca8653029900c6018906306ee0d94014864917c502fe483890d1ab620a447b883b245a02fa0c9c3931a5e30c48db88f5005e419c0dc819106ea064a0e6c713100e1a64350903083973dcc1048e88838b4d0c41889011a5d06fe3a781be8387093423641c189ca073487c818a821b10c444090b1031d003626685630ef216246c6800d03ce157431e828310ce324c30994ae8007000c08641bf800635c20dbc003128506760018ad2832f000c25c419580062c020c7c0030a59062e001852e8307000c299417180062c5a0adc00314b505660018cae82ab000c55f414d80062a420a5c003147905160018b0c8287000c593414180062caa09fc3bf0b0e092c483883519ea064437c85e0827708cca3f909082730c7428b40518e560142099cbd50a2d049e2c28194823f1c9c904411d8bca4442089c5630f96169a087c77d0efe173207bc1a50c56247407b810f051a29c41bf8a4481ef03dc53281af052e2a72087c28d14dd03de3e280f701fd012e2b1804a81ff0f448a940f792da4d9a054c00314ed02361c3877511da4e7c142881b10ee21e4325864f10524d0c08082b310420234054880b051e2152074c3b1070a23b42cd818b10ed038e19a887911d903761fc8e370f1613da068c7ab023a219a065c0cb1a7e3fbc3a3903a81971ad439f8d3f0e9a3fc2060c483259102c607280b0817702ec61686bb17ed02ee35c86bd17f502d60018aa91656296c2db8b0c8163039c261800315522c0452d8773161902861e481f324364e0203ec1ab00f901fe3ba8b6e80fb06a4031c00315ca000c14b8a7680971f2c2fc401f80062ca200bc0030a3a2c9a007c42900f9001e554800380fe028400b81c3001e0e74001800700c6086467640078b2e012c00b800f00060c2403f87810fb202c4050814d003e070c1ce8007147e2c8428c8a3880ff02c405a80a10766070c0318ced0e0a243c7d287fb192a0ca48b34063814202c400b800f000608cc00f8063079e01fc08940b58162028400b800f000608cc00f8063079e01fc0e18309000e012c2cb8a41145e304c3828c15146902c60508017001e000c184804b0b2e02d43c087d90162005c00780030466007c03183cf00fe070c184839d00962b1c676852108e22b9c5908ae0816b028400b800f000608cc00f8063079e01fc0e183090096165c5748ac718260ee4382820715b902c600b800f00060c2408740a18096035405040af865229f2050c017001e000c184804b15d501fe1ce83cb1b8e050419f94d91bba38fa031c017001e000c18480ae80771de40ac8080802f00ec05a80b100c6000c00b81c3003e0e5c2ba807f0346028484e941f029622e40658234816b00ec05881c300c62b0ca468154807701fc031803b156502c60318abb0a32070a050c063000e28b203fc06300962b12031c0bb016201fc06080630386147c00b8003016a068c068941f14a2032c05040d18382297a05ac1c30aea02d406883b317be085c21740d185ea032c56d40b58e76034405a4063816201fc06080e3038615d400b800300c6507c0d180dc80c702c403f80c101c6070c2ba82f30766))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc56f858b15d6163452787cb0cee0d542ef8ac682f7018c2c480ef15ce089c57380630b1203bc2a6819b02f60afc25d914282f7027c031858901de2b9c0bd82278a3a2b820bdcae700c61634527858b15d60efc2c480ef2602241c414819b0a960afc9e980fb023201f45598a31071605ea0cdcadd00c62b7c22b858b15d6163452785730cee12a444d932c820f018c2c68a4f0b162bac56f8d3900c616345278227020e162c575819b024a16240778adf0cee0d54563834700fa28c44149409156617ec3f68426844f018c56f858b15d61634527883b121a4cb20cdc0630b1616340cd41ef80fa28c2052c0a50a3a03ba052c063014a06ac5184127824e2b7a052c0630f8230dc56382490ac6136c39d80a505121a9c0f782270dce0b32144c0630f82029445f8a8501fe0a22052c0630f822b740528c7f01fe293c0a88a9c814b018c3e08c37158e09242b184db0e761a9c17a822721821b9c1d28ab3014a2a1217ac6a70e4e018c3ca89651b16390a144c2891539092603187c10ac6162c3cb81e704921e6c5598a3106be0e943dc8a850a3a03bc61b81ef158e029456e42f3853a1ea20bac17702ea1d12174c04300910b8e9638a0e85b729ac0b38a7c85b3157c24642d7a996453c1a8428d94d60a3454e41978852065a0c7c429031d060e214818285a310a41fa42cb8852456a058c43301610b2621880b0858b12b405842c38a5202c2160c43901610afe29180b08563146c05842af887a02c2153c43701610a9631080b0843b0edc10e414da1da0532028c58f00a109c60888ac8840f0444103400d8f8200320c2c5670309067e2e3819e8477056465641e783ce018a08fc58f023d00860108062846f20fc03140ab8cc602aa005c011001506f60878c9c823b44fc91d817e8223018c0d58063154e06f40888dd7023a36dc2608dd4823b06f4031823702220f741b5835f154e29d43e2823b0b1e1c5c3bd8dd704e2284c08e84c102fd047608e871a84e3085437a9069054908de03183dd06da1f1411d858f0e2e05a40e3827111c6150c2a984cd0d51044603180f700c61f1438b87670ede08dc5538a7504761bd40af8110846f018c1ee836d154e29d43e2858f0abe13348348236854b44c43b34273885602c2129c4a30a6e127a11dc23b00c5091694d91ca84771c5c3e2823b05b203dc53a8609154e221211dc7170f8a0f741b4835f14ea08ec1a6876e847703dc30486310dc20ba2113d0c1183a1e5a10ac4cd0e02472c09e81ac83f70d1c0fd420f8e2227820fcc4bb00c5077e531829514d5074e322855c836f29c433b8a7c835313fc13b41a38a1a144c243419d8c3601cc4c3419b95be2bac4e98a4e8207040c1a2419583f229720c2c6d31c050606129817f830a114c0584171816218d40c2415b896602c20acc56300c5055601990fd244611d411f414d9f2e48e413c414b87da02c2031c00300c505162b28393105223dc384818118ca154c4eb40b1827619d405841438996223a0a0c589099a099c68f89ce816302c40ac413b835e000a07ec4cd20f5036e10788ec817f02fc81e8743209d02fe3a4873f207d02d62c383bf20ce41849f587a52a46049437c8dc301dd02061e48061224a0202058c1af15b502a62a18ea480d716241fb404988222fd42074045958e2b845748a3113262aca00fc3d12679005e43f85f3187a444c22e8410800f0e5ca1392110bca0aba001c1a9036e052c02481430346056c035819d016a0ab40038393002e050400180be802f03f41e380fd016a0e540228956800f02d4035801701fa01140d180490296007c058858f0d0a06540e9814b0092068c02280fd002e01ac05a80b1078e163c3dc87210e4e0e24338801f02fe1de40ce814326aa25949748c691ca602a4a99800705920a9a058c01f116605c40ad819d076e050c0a080030b0e1e94483890910521fd411d838f029a22fc18480b0816b01ac0ce801701fa068c0ad80490286052c0aa838b12aa05c406d80b5003d036e0a580490346011407e801700d6050c0ad819d02aa1aec9728141078e163c3dc80a90df2421c96682b0816b159c4888141000602d41e1822680d7005c28180fd008a068c0ad80490286052c0db8c370282066c0aa80db0276007a00bc0ef01fa01140d1815b0092052c0a281550336067400b8dc102e220d4459882911ee007c77986b518ca19246a4809f00d609148598006833703f40229084828b03bc07e80450346056c024814302960ab47ff819d0336007c35d908711ea419c1a18143028a3df400389ed03be05320cdc0490286068c0ad8fff033a03f4022813b873625fa022c04501fb068c0d84045834601240a58215033a0914003804502aa03f40a58049034608540ce8245000e01140aa813b01de056c0aa81410fa60d0c8ec8827281205c426686f7033501161228007042a0674022819b829a0a4c054413b82b60f040a180fd02821bec6ad80c90a0615da07ec143055a0f043e1801f210e23fc3fc8d490152027c149814d07be03f409d819a842b0854122c28d015102fe05f931e842b001c1e182ed0346056c02481430296091400f87d3015209cc0aa8fff12aa421c14980ef02e223fc0a6858f181213343fc839704663c1410a8d490ec6027c09d42738152001c18482930299091600383c305da050c3e181410006) (q (ReplayFast.packedGroup 6 0x16fc0a48dc3009a276c39691cd0282108c362801901b211d4030828881b3276ca98804d0b12018407c40bb8292018c0fa81490246086409181a50142025c2df8149067e473487a8217183e33bc06c916b0846305c8ff94a70e5a02ec84b80bf032a3c2210cd1cd1362108a091c0a100fa025c2df8149043205940918635042e307c8e68cf28433028404b85bf043218d400880d9042f0c0c15780b1201d036660f8cef19b247fc8e68c1701763b34157903c81430524050813b00c616240d5826700d6169c39692c70ac20364211831f0022048c024817e8363008414981de814305240fa806302924734050831b045205fc1a1897d012e16fc0d28dc303620bac21180110826085c3ea89bd055641a2046c3b102de29ec513808d14cd06c68e685b90c26104c20689bd294e1f5484b88e91bad02868e6872d0a160bac2118229014103e63f28411064e13c2050c72b05c606c40d7807d02fe1be40508321067e0a1493389b31d2e0b041538e8881433a8c05080f8850b291416d8a26845316fc31a41b180fa000c0d840978292025c03080630b1216941148dc30e5a4b1c2118011254a005e0bf801704bf097c71082af19f9097e16082a71a0108a604b80630b4a16242df81490452145c8e684d306360cfc0b486f30be605c2114c09704521e3c03185a50e5a4a94963842302fe004410b41dd83ba2b82114c09700c606bc2df866f19f61f5204bc0630b7e05242c48229012e157c13391cb0e4a1cb46d191cd084600440a0816b02320c5412f86ef27724ff480f8c3721420a148cf835c850b33841ae425fa18209dc2604141899a16240a491cb0abe0cfc4ae816502820b6204bc5bf0292025c19f83430cde158c9c292bb0b12473412f851712fa134c50b90c084bf108c1758563186e0c1c61189fb06c60e948508e2a812f08a42df814902d606ac0d792a7049605fc8e685a106361c94396842302460b7416f8e3f0fda0dac1b6836f23ee025c60390c70b760bfc12f8dd68497179c306862c845305240fac169122907561c98daf11ea432422b84a90cee160c24d419388e62a5a0a9c3bf0325052e5678ab1057a2b5a09fc13f02762b7209fc29714dd03a6537814b14e5038e07180e9158a0cbc53e40e987aa0a5454b8a7d02a60a2a071c38707b20a1407188790d822b14430839d0485038e0318b1d02da0e1c1ec8879049603bc1218241034a29842c0808d01d1037603180dd00c606ac5218b3103aa2b64071813e83ab0ec41c38063100235f443c824b1639038e03181ab14860bc4562839d067e0a7c67880e314f904fe39d8229004103760d28a608043018c549802101de04ec54280dd035628a4191813f151a075454b87c1152a4b6ca29890115021fec67d94db150507560d08a4703d221145418a8103aa0a3c53f41d58342291c2c389c714c61be40fa413f95260084077813b150a018c0d58a2906460a7454b813f078a2a04a2b887720c224f209fca93004203bc09d8a8500c606ac5148323053a2a5c54a813f03a90a76031800d14422a54541824b062d0376031802101de0a745468a9302762a1406e8a95296e06ac0d28a29148e04fc1258a9710f230dc4008a82853b2a4c09d8a8501ba2a5401080ef053a2a5c61b8a83075a35f214ec3b305fa262a06ec13b004203bc549807d14520a745468063150a037454b8c371506255454083a11b16375a06ec063034a291c42281e915022a0c8618c8701ba2a2417e8268853b2a1403188b3150206940068a47152e02d605a94568043008409d8a8480432a4c031829d00422a540d08a470b0206ac514851d01d20bf619a8a6280430a745408a9300422a0c277851d151906860d2806280432a4c14e8a8105fa291c0108a972676243c3fd81a129b628a20d0c2fd0342291a010c3d300410bf65498063170e06ac514429d9526018c19881ab06c22a0c37f829d05fa07521b0ca291526018c0d28a470b020ec45689015152a2a5c2b1858b0f8251042d38671094a268c43b90c9057e07e45448a8b08ae126a1aec07714c9036e51b8111161e35f419580db16110d6e11989cd04f103ce27680f283a7026c0e9428b85162baa1acc297051903fe30486350c624b3c828807b01fd0d5e76680b1202d07be30281ee86ab47dc976435395ce0a3c55540ffa95e03fc83441e78dd2079a1a7c055001d0d264b184f1068b16e41a0c3270032108a19ec5a502fd0ce63e59430866f3d2c73d82031e9d0cce7cd92ed0f79026e04d855c864f16ec202846286470e141c18a28863f0c7c2a1855f0ad20b8c0d8431fa23e0c7618e900705823aca18ec27301623aea171ca1d274909b62a08543264d03668e680630abe150c0a485410a2e16842b0833f04da0b8c0bf871f190e0a7c690835f01b10b8e0a482e286270ca42cd4213877a25a4629416182c2084a188c16902fd0c3e0a288348613157c3cc9530860b39c41578ee486073b0c1648eb285ff025423c846285eb1eac1f842cd91d6060a0d0c1a100c50a262c4823e8493010c20885b91b4907be61082f7118906a60088412816b02d443b419b9a7647846a790c482f71f0445f40dd83521c9413b408387f21de406e81ad09ee1174041884a820f07bc031858d149e066c574858b15d62b7c996890702f6041c57085410a961c220cdc17b00c6041c570819b0b12) (ReplayFast.packedGroup 6 0x8a404b8029027617b43c587d50ef60274845866f23761bb4300839d09a605c40ab814705c2073c047802316d2061c04d409d82760a7402381af0452025c3c587d50ef617b426682150e4e468c30085ab024206b431a8067002d011e04b829d008e06940548266808f04fc324813b012e027402380db0c3a032c56f837f08ae2a7406e811f0f19037614e8aeb0cee258446c86a281b704ec02380cb012e00a47f18ae6819704fc2548ade81531e2c33582cf01f9011e04b80290c9201f414e813f008e02a40ac82290f16032c51f8a43146e12a47f282ba8197025c16980a9012e04ec023813f052a008414e815904521e2c04e802901b647cc7f180cb09521be4589918502cd036e32f8659053a056411487930f16025c01483c5223210540c0816305ca26fc1518fe30b9a105c0ad40a9812e04ec023813f013a01f414e87d5024602a406e8d1b11ea0a5c8e98a7a808f01f4a93809705d602741d8807d008e2c3c58882f101b62ae467d8acc808f04fc04e84a905d6204c33580970052192414e8047165a0b3c07e81a50f1a3f8a07ec29d01f9011e25484570b0a0e141d8816f053a30c4632936d0442334407d896f099206341f581c7055a0114395804684bb0a7496381c68373047c07241a598020c340ac8228813b04ec0d08a4f03420b1a04bc29d0226068409d807d012e08bc57440978222192404b91b71862319447a906720c202dc527892b15d6099404e40b7a0c204441478297016e29840a5d3f314a902de8309067072605b43ba83b1037229f404ec02f15c5025ea938a30808f27c40a58485075a0972022c4cd06ed00a614e8029035e08a4022830b008a0184014816902fe097c23d828926460044211804502d205fc030802904be17bc14e848709a6174c245861b0349011614e8029035e08a40af816502d20c840d0813b00fa4f5420b828302fe09dc23d85ef09160ff420c8825021e008c0bb848723ee134c2e685d313fa18fc04e80e522421f5404b834d03f6011402387e906ce02da141c29d005206bc1148765050509de0bf8779053a105c1fe841904ee2da44dd42838bca26fa0b8c29d29b900a60af81650642068409d807d053a00a40898303068e0d343358241008a02ae14b808d811a2912014c16502d2068409d807d05660a0c14e815904521e4c3c582e302e2105c2f7841525820bac3bc8649005202ac334863b0c7e529c09f80211bae09fc18094d5131e11cc5128a3f148628c417d8a2e8157192401485ef082a004c14e81590452259426980aa850705a4159829d02b208a43c981650f160b8c0b8817f082e1e320b8c159050605c2159c169053a0acc31a825f02fe535c07ec29301f90ace409815f02d20df40bf85ef0832043c332863d05660d4414983050802203c8fb43518cd60e742f786650c7e4de2159c16906fa05fc2f786650c7e4444335816503424a7c1718415294e0d44159937886a304ec001835086fb204c3c6437b853a444a03bccbf181632f4196804d192d018e03b8062867b0cf403140b5816a018a1bcc92f00c5036e06d8062844b089403140ff81fe018a19cc33900c50ba617480628337066c03142d985b2018a1bbd1e700c50a26144806282f705ec031419d833a018a1bad0c500c50dce8f0806286e32194031436fa62e018a1b0c96b00c502a605480628093012403142a18542018a1aec98100c5081e1038062826f04dc0314343a64a018a197cdb700c500360068062818f031c03141e183c2018a11ec23d00c508361068062864f35d403141e383c6018a07bc0f700c5044e08980628097012c03143239646018a18fc91d00c50c6e4818062862f52bc03143159b16018a184ccf700c50c1e6938062860b370c031426784ce018a181c75700c50bfe23f806285fb211c03142f993b6018a175cdd500c50b8ea98806285bf477403142dd983e018a16dd31900c50ade61f8062855746a4031429fa19a018a14ec58900c50a4e2af80628517162c03142858f82018a13dc58d00c509e63e5806284e31f14031426d8fa2018a114c5a700c5087e2d280628433168c03141f58b42018a0f2c59f00c507562ce8062835f158403141ab80c6169410b401f803e018a0d2c1a50d321a841608ebe834b0c140d28fbf203a079475a41a58d2e0abc75c4195a47206267cb827c829f018c2c482670eb209120a0c0630ac218244cf90530d0d048e09f8b0f147e2cb40ea8b2e820701b48c140f980ce43ea06fc27b056e09e206cc1ff0eca007606f821f003902ee3bd88670429029e00891b4814302b40a7409180da43c203bc09901224332035c2950041000e035800300ee06bc2e587d4812f0d0c1a387d480ef000c035804d02921f2423f8cfb0e5626f420b868700ee05a461d897d20d216940c09267087606c203bc14918762a7a001c077000609c203bc06b00061f62035c063035e375c02680630b1225ac0d281ab186e0524050806b01ca039c04b922901760c840538c3b0bd601dc0ff8b7b16822fb45f282f9153902ee0a4804d00c602840548097245201ac39685890b4e09b42a3854504ce25ac0d5816b0c5e26640c489c8814301342228097986e253c0738063034a0d4c08190390e921d0c04b904b209a0cfc0b283090cdd025e0728ffb1e0e1d3c0ca404d80c601342d280a0809b02ec03180a1012e))) (q (ReplayFast.packedGroup 6 0x3f6a012c05f24c63dec0d980ed00ce021c01e8edf004a483c40f88230fc621440458ef925ae23c4131805b1fb100de01a80670002021c01e8025009a4894931816302ba0684281803700723dbc7a38ed5036a017c07682ef026a207c41187e310a2022c77892d711e2098c7c6805b8c0607c201cc13b034201f40b1815d008a00040269263244a00d401b850300b600e416184e514f2086c1008fb704963eea02dc04524c6489401b811100b6086c10092291f6d016e5398a6909ca29ac912805b14f6289c5228a7d07262f4a02dc279208d00de7858f151e3a0804386403580ce0004043803d009a48949318163059200d49148037043e3d04000816324c601349128067010e00f401a9229006e087c02281690276140c2718039258e1dba01cc07700720cd41948ca080732ffc1958c2a806f0b241398045006212440498f3304e6138c15a80371dba070c7e04037840203a201ad22900020b24139816302d2140c191809a800305740b481630a06112404284470062000401a80371e4e1a847944035800205a4224844700623f5c7ea869b1fa50006223803102ea0214224841700ce05740b181a10a0600e404b80011c163d5c076805b1f6e06d4177805f241e0b3440f873b0e9a1d1c807900b201a086428591f721e23bf403287e3005e00d47718f89012a0f6c9394065843200c4042816300fa022404587451dc623bc300945b017650e40bd824680b7140c0b1815d0892111c0188039012e05d40008f5701da105c91282ed11de1d1404480bd1dfa34b402d881f059a1d3480580651f1206cc01a87e2817b111c22481310399000620b85030e9e060c45188a1103243dc34492151ee21a747c58f5901da187c7dc922500ca0bb4808920f0572139400081048153033456f40979e5a3cbc34d8f308073111c0188175010a112420b8163008a057403e81a10a0600dc04b874f0baa060c45188a7217e43dc4698841007202a405e82d1085a21f404980651e3d02f6281874f0306229c46988410002001434d8f0d1e3e0b341769224817702f4061809506e502a62818183114642fc2ea8f351e463c6c788909b244a019476882ed1e86040c2708eed05a2016c00282cc8073175410d93e30072072423282410ca6030c79a909b1da1025e281815d089202142238031006e058c7998f3b08ce025c78c93e3007222343f880d6812f058c281815d089202142238031006e3ccc79d80971e7a119c787817500ce17d493980a907b5025e5a7874d012d02a679d85db1ada105c281912f1e420bbc02f80a903061cec3a687471e823cf479f8219218e47dc230823a8153228c45090bf242a47ec165403789c6043401b818f114642fc40c82d10b9e178c2ed8f5f1f3a48d415681da81373fcc795810d1fb9000e0a4950f0005025e8588182808f0a4c16c825f0026277200bc293053a011c04b816302ae045c8e586170136018431a825f002e47dc0bf83410541026e04b8157053a472c30b81170232058c0b2804704ce0a4c018807d0832310c0bb809b02fe1cdc1ff810f01a247dc3ea846106121a0c1d2813f004209448c284a908e63f8c51f409b82ee185c14991db05f2175c3bc81991871025e02384cd06ee025c20091db099a0ddc04b840105c617cc149829d082e110c20c810f0136034c28a880f02d6444c2308cd70046257447782eb2871026e17184cd06ee17cc04b8417021e1004023829304ce0a74018807d060a26740bb911308c2025461c85cd0dae1aac04d92890399026e14e906d03a60ea4933825a812f13341bb82e3008e0a74030863505d20b6412f8013002208ac8894047899a0a7402393d505c60ddc0308635080e085430b8da5002d011e13384cd05260a740b181570232042c8e58047277e0fe404185d702fd011e0ab829d2396185c0b1803100c218d412f817f0512101422e85cd0176428c0e64031853a025c023809b006213349df8c3305c6018431a848702c6097a018c0470052198c04b813b036100a609d80470052198404b81b08053011c09d829d035e08a404b87d5005200c405480470022005400980970c26108c3a283fd030102a6023829d035e08a4130877b0136174c26982a9015100c6023813b053a06bc11480970faa00a4130877b0136068400f93c901ca0da435989fd01b618e4018841d011d036e023829d0aa611ec0e3860d02fd00c60148047017204ec14e81af0452025c3ea826127920dac1af8375009e095a014c029008e199c854845d0c7e036c023829d035e08a4008813b012e1f544de807d075203743d680310f69037600f8dd681b704ec14e8047035e08a404b87d50ef6117431c89bd0c7e01f41d480dd0aae01be1e88dd6805304ec14e8047035e08a404b87d50ef6026c01481a10c9201f4300819f01b6037407e81152152047c07291210a1e04840b1806e824305ac07d8021052a28c46188ae8823f199c31f90a90276375c14e8047035e08a404b906d04fd045600c89fd0372023a07ec029008e026c06d813b053a06bc11480970faa067c300802301fa10744fe40fd8052011c04d80db0c02008c09d829d035e08a404b87d50ef603742a9807d017a0dd420c932281bb011c14e80a9813a02a206dc11522320b9c333845d033502a604b80230832097431a932302fd02760d781772119026e14e8047035e) (q (ReplayFast.packedGroup 6 0x365c6ca803f1ed647dc2818e7f087e3d6c01681f9008202641118eef00aa35dc1a78f13100a22940b281830e9e3d5200cc03f1ed6185c73f843f1eb600b40fc861d1b2a365c7cb84271ea2006402985ff042213d46bb8f691e261a9c079805100821cec081855c80bf1a6c7b2403f888e11147b08e7f044611147b08743088e10fc7ad85fd0baa4a0446888a5007e3d447cb8503030500fe73f8743007d01467b08f5b0baa00b40398f5104220432020d12b26f63d9c3478f6480670a741b0401d82762e92003c05f0066186c0288035003a001c02081f90229017e00e805107f600d40038041006607e40d785cd08ba045402f849280a3007400380410066014430d88f303f20c42028c01d000e01040fc817f000238ea020c60d08820a7c155845d13d21e32003c01d03f2010401980070276018c0d3811500e6186c0fd81b0808304ec00e84410c1a001c01981f9035e01042e690530c5e014402fc0311f2d014691480d8808318ac0d84007806600740fc81af017202cc020805f0c1a27f41b985d920a60b7c2ad855913d21734112807b1f2e01cc9128c3b04ea014400387d480f7179c1bc82250bce48a44cc80e480bf00cc02f806382d200047cb88f280bf010400e81f902fd010601a8033003a11040d780b901660fec23e80411f2e36241fc805f083604147cb81e5182d017e245801d088206bc0fc80b901660fec23e804121f60732020c29d082e106408788cc806700740d7803300f60ff469d808708fa02cc020829d08322332020c07b1a76021c245801d00c6017c5f488e924ce0b541fe83fb006a031404b85cd008248e4056834d01c2374c1ac40ad9f020d2c6b481e301cd025e0fc86130399021e03d8d3b003a0fec0fc8097082e106c0434097835e17344fe844e810f01ec69d801d00c6017c5f488e905aa499c1fe8035018a07e421390fb10a604ec1a681a102be021c4cb8097015a061c070c7d515fd025e09d80e104fa0d62043c13b035e2e2c7c982d7004501ee00e81f900c60c4402f406383f206bc30684410bd6173422e90531a9e0dd202fc13b003a017c0338443000206847cb80f906b209f403180e080bf00740fc817f018a3a8a020c5cd13a2076200ec01d24c6010200ec013003a017c000804180260074020405fa39a44fc976915f01de01ec07e850705920abc758401da39a48a430686310bd6007418581fe802714c4009404f8346457a009c035239a05840098649090211ec2f781f700be013c0ec922313fa0a2430b811722be03bc043811880bf473401a81148027004c0e6821f00bd004e8e6803502c2004c2dd84050bee362408a8f9b0c26030404b868304b60bf408881b0802745ac008801b1f360a748e6803502c2104c009823f13ce097c95881d682333efc104820a822f0a9c111820a822b08e474b86a1039504362ff805925021d040074105835e043c21385cd0036117426c40938a0e024a081c28b246502ae0d08279130a0a5405540fd866e141c7608fc704063e7a076cac7025e293a075c0ef148a29a453e8a67036e0bca074c5bd27c103964f88924807300e40bf40dd843e48ec10b40db85261c2206bc1a1149d034e19a922080f701ec1578336810f0b0404382a70a0e39ea068c1af0925030e14e8138802f04ec00b40bd930a2b1c5358325156502ee05d833506522b5205dcae7065a2b1a053c13b019604fc2548095852e29c2045cb4b15bd01ee73c82c91cf501060d5817e8027117422f85cd083a008a004c009002609cc0588eb68027087c00480b11d9100260098041014e02548e6807b01163f1410491cd1f8a06bc00482c1203611d404b805d0176457c07785071ebd02ee30280090a060a742ae850d1ebe0bdc610884f235a22ac9e6870b1e764a9c819408b80f6004c02080a70012183491d88492536004466c8289009203aa03dc0412012183494d8f592476140c04a91cd1f72004c0d780a7001218d439d804923ee017431885eb1a8a3e2c352820303dd012614e820f08ba4df403d85cc8027010405380950012004c26082c12005004e6d8829d011601240098011084608ac2dc840d22260a82053ce391c1e17a4653409580823abc75e85e90c1a02540f68410812b17a46838009247621240088413051211d40a780ea8083002430e82af1d5e341c1538eb700823b149538e75014e06bc23a8097239a017474c80950a060a740aa855d040a14344368e7c814f17cc5068411002600446d8822b06f501061538eb71a0e0024020805d013716c404b861725da022c21180110091025e0d7847506a901061538eb71a0e187400486a5008206bc23a91cd1d320254281829d02aa1574102850d012639f204ac0ef22be141c73e40418e92341c30e800921fa3a2c6cf84db239a08140208e751b620a7404540938e7a0192045c3490fc90226210841f0b7206a2043c2a705823b02042c385279d01de1c2859a80cb1a940f7405f80ee017c032407780be40da032c6972085017e34e86932071016e8e6835a808f05648604043851e299201ec001227d00e601c80a7109100e66cf8db100c2133414e829304be15741a2841112c600440234037857e0d4a000c001006b010c0338443010d009614e854526fa190417a8228800305740b481630342140c000804d244a00d401b8f251ea63eac01282f7258e) (ReplayFast.packedGroup 6 0xf540d0803d08ca01d41c28d0b005e0ac452b402f870a4fcc4838829019e0a544e9939d20e604a401785b280eb03bc03e82b1147101860018061034203bc52a8b0900c601d4a918ced159a01dc03e8a3680ef2c3c00183d5011601a41978ab928a62c4203aca5501de241c4868829107601f451b9409052a370455c8a8b01022b32031c28f1545017e9f9867712161fdc12940038276017c077807515ce089c03a813b000601ec03b87d507f20614031407b827601d402f80ef057e2b9a03bc0090276017c077807515ce0d8415f4075801204ec0018aeb00ee0d8403a8ade80ef068409d827915d2000c5758a4f0e5e017c077813b00062bac49591e525de4d5c096890711ee01f451880a916b5017e02f813b00062bac0d08a4f15be19dc03b80628007017c03d804d00be04ec03d8c37050a2ba4395807d146201640018a0280f7017c09d8a6b000e0bfc07485c315ce03bc15f81f91c760fe411340778012134c392813280bf04ec06b8ac700be2bac03b81f900f607e400081110c6a087c007407b95be1614077807d14620ac4570807b15d21b340f38ae71ffe2aca03dc3b7025e36f441b889f106a23dc06d8ef309921ad428482bf0df22b9c13880190ed501de56383b700be2bac0d782eb060e01f45748ae7146201dc077851d025e36f41878ae080ef01f4518805f15d60bac5748775035e0c1c573816f0062005c570922d25c223d447f87f91a92027c0688adf08aa161426e887080bf002409d8ac7077224ac56f85830cee017c03b81e1034201f45748a4f14621e9c4e992ef02f2241c09580a90b5901de02f813b158e2b7c33b8583077224ac0d08a4f00ea09e43d389d325de2ba4483812b015201f451881790b5901d60d08a4f00cb001409289d280bf068409d8adf0b062b1c1dc86770f421e9c486883b149e03d49f580ef024a01f401987d500be12c41d0821f00620c2436a8063800e29aa02fc21f002d00ce019800480bb0bfc52180e3166101060b6804080b307e43a5400b83f2002a02bc279262101560ac85f880a705644a44051850a190a025c27923e9012613c934e80870a4c27b40418202028a01ec03d077e0ec4575403d949e0ecc53040098276002413d82c7020d002601380090762041a004c107007a0a74145800901de01040248b2f00860a7414580ef0a82038c598827907d20d0c0258b1d0b820a6431482b080930104004828b007a0a7407785730a9e152c5c38ad900d22b1428e89a306622c7443c887b00ee20a43fa905714fa03ec3118b7706e1010e56c80af102d0106004828b048500f603e828b1486002603e81072a4e0a7401e8d5b01920624083803d1ab603242b983bf19ea243441d819100120a74077812d024a1ddc1c2816f120e342c14b829505161504482920314e22dfc0f280cd03e616b453d4009853a03bc14581e503aa40bc0ce86a10d3e09f400488f900b900f60838297077e00f441d890d260629c201ec29d01de0efc2b98507032100e60888039062a0f441b1814c807304ec6eb4035874a007600e81de805b00643b8402b85022892013c35900860a3200cc02b00320c840168347069a081c20f80270b86001c0d080ea805b44fc015c02b043e0a74016802b00c21d6c136827900fa0d1c1a6821502be083c00380ab03a100b600c8001007100ae0008019004e003e14e81af0452018400282170a1a11d4007855c804f130401c40198eca057c002401388ae364a004c507207d001601e8005063a0104004902305823b0a004c2af054e3aea002c0050012003c10b80610135003e68a82af1c8d00260028217001e009c28380ef053a145c8e584d305ba33bc0608009002621fc00891cd22d600641488ec280330abc7d08ee91f921774126802a8027009c2838217017e004c00c40279d9e0abc81f401980320abc7668e8f1cee30640e04019a07a3e847748f41049a0702009c7e50026473400c82af1f92019481e40199d863b340498e9c800b001400890f4800b0064002860d004e179c3184027816248ec14e8635041e140c68a873b0c1a0184007835709c2062c4508689098247340d78049000e3a748fb8c211d9d006631a800f236a336423a92ab00c24a2c954923b053a0914144817d1a2a35646ef81eb1a790016260863525163bfc0078eb300ae183470d8061035e473491d8fbd0a060a7402491f7041e40640038c2105ee213c42891ad237e04d40028f44801f365c6ca800f1eba00640fc80271ec2183487a8635245248ec0088e7f053a012411f80b119b23d6a013c00f1eba00640fc82c9055e3d6c01a8e7e8033014478980191cfe009c7b0800f1eba00b42268f5b037e05a47aa40518032058c73f4019804e3d840078f5d00ea0062016c0271ec20b241578f5b049239fa013c00f1eba130400784451eb9003e0538027001e00b47ad84a50083212491d801104ce3362013c00f054e3d82007c02d1eb600cc00786271cfd003e2328033005a3d6c1fc836100823d84145854d035e12947cb82231ea201640288ed30926009c00787ff10061a2444e8497032e19ec2258f6680a300b47ad8e4f00bd010601684411eb500b61398041014e00cc01683eb094a0d8416f8b150516067412a88f91ea23bbc7b3826f093206545514041889200b201fc0f902fd00b63508f60803339fc15781f50032)))) (q (q (ReplayFast.packedGroup 6 0x2b1200dc001027e115c9f986770b06226a00cc001027e064c5214017800a0e9400ac29716fd001e00283d5006a001c0024011800a000c005800f074a0c52007c001027e29741bf8aaa8017000409f8a3f08e60082002c1a100fa549c163829714f60a5c0008003027e193c8e991b7038a23d483380051b8203bc05b8a78800b000409f8153052e0ec40018a7900ba29a2001c1a100fa549c00583d5000a00f41c2800f0022000c1ec4011801e0cd4522400f80162fcc39d8001027e07a41348153052a0cd4198802114ce29a401d8a7a80170354002c73b052a008400283a5000f0c545f94005845e1cec000813f052a00843bd91d312021fec14b8def051e001452282f114cd0016534806914c9000e43b90610295000600180010056001418f806a800b000c000802b000a0444035400580120004015800307aa01bc1994001801200ac3bd80070016081c31a8005002e003c891915f0a1a1ef41af836b06da000419e9223009e1222007c011002a0004008802b000e081c0078004802b001c89f80dd0239004600580070112002400580072446005c01580050032005400880b90812030c02687bd0462120401840198016001c00b802b040e18d499181cd000e00ac10f8004802f00ac003800500161ec48b58011002e104c02d9068802f00ac003916b040e0014033800f8c6a0cf2002c005224601c48b583168017001c0078635001e001c005802b01fe0c6a007c00b000e00ac007827100321dba007c0090056001c005800f01de0ccc1e8802c801f00243bd82148017001c005801b0046009400b821f258e003a012c00725d9008e00382070055006e3aa86348017001c01592ed22460be4019840504c1001e004802b03f20c7c1b0800707f2002c00d80230f5a2464978833b0e6a133c0214023801200ac0119121000e05ec03e8003051e2fac02c8a2a804700240fc800707f2002c01583610f6200fc00f8140803700241fc8361063e07e40bd801b0f56008c01280270b72179c71d402780121bbc634833f117900962e1910f1c75008e1bc92430cc2174a00dc009079a0fe40fc89d10f7a1c8c11a8729123227f42f383788017001c015831f03f2005a003c009004600ac00183d50016006c3bd81af0c7226f403e85110e42001c0bd82410342180405e808c8047002c00d802b01de0684886932f0091006e005801b005607e43bd81af21f6002431c813d0049002e001802b02f60c7c0fc8037001606840118491047a456432485d32512237c03e8029005e03ba011c00900560d8400587b1017202cc011841900c2007e7cb823301bd002e004802b0ef6015c04e8037063e000c1ea874500be002c011801f083201cc72b9461004d002e0fc800b017200c4248405f801200ac00183d52242009a02bc03703f21764330801e806f00dc1fd801e806f002401580370ef6046c00483fb0056015c634823306c21ec4269814c80af00dc32d8450809b09849a6403787f600dc00fc02b009a007c030404d801200ac4e8823506c21eb4130861701de01241198f04809300ac18f8049000500de01580371ba60182024c3d503ba14741a94037801200ac1b087b107fa07e43098687006e0124048806d23060342024c00900560ff41b087b10c261a1c119808f0832053201bc21318ce0282017c02f16361474596402f93e21ecc3c289010ff600dc01789ca806f289451f89a3145900be15e851d158100b600183d5006d00ae0d08003012a01f4001802d03f200aca93402d80fa01d40018297058e019410f8a270057000c03e8075005600b49f98297120e051453d402d8012000c016802f06c20a540248663004100be001802d27e6243c3fd890b11b619dc162802f14ba0a94351864927d20c62017c02d00ae000c016804d15820a546dd802e809b0afc07783c5009a28b40f48ab080af000c05a82d2809300240d781f907f21764041810b06ed00160048361000900b600481af026e0ce436d81e1009209e408983650cae00b400c847700ae182c0de402b805601d40d0805f00fa01dc0018001169625449f98677052a24b44838a8d14520c84414806280ef01f4000800300ee2c2455c8a3728a62114588832f161d01de00193f3120e243c47b87fb00ee28e4516933328ae29041978a3e80ef4fcc48388290b0619dc1c28085052e0c845398063a81241cc52580fb217a274a02fc07d0342000c1638003005601d42c38063070a01dc02f81f9043e01340198a71159a0494189405f80ea00ac0d08003051e2a8c02f839d006201ec67a93570df2271c56681e9239e4cdc0038a7080f7241c41480f1273901de001838500024fcc33b89d3125a241c092832110524d640b54063aa4e000a02fc003052a00be5238a8b0042246c83289d300fa4fcc11b80cf019a28a448385ad152900ae03e81a100060b1c03a805f0342000c015829714e500ae00183d5007a03bc232807700f6018c017802a80f74b0c001846500f600bc04a407b800628bc5138295000e28a43be806880ef002400183d500ee28dc0dd8a2d27e607844838e59148101de004800308ca00bc55c851d28a62c3c0f08b10805f0e140b7877727e6419448380cd1a1600ba03ac0d50005017e02f8b1d056203ba030cbf30005017e03080ef0afe19dc162800327e6242c3fb849b08b214f402f89070eee) (q (ReplayFast.packedGroup 4 0x3f02007c0090276000c0058a9d15d228c4003811101de09c417f800106ba003c559801102e60f4c0638c7f0c2208342608c9f01ee15c44f940118276000c000813f02a2293a007c003158e0ed41c98775000204fc0d08a4f01da03d42c0821d09e620d441b822d11ee218c02093aa8017001c08883d1003d001e09d801c800b000c000813f08e62b7a001c003000a001c1ea800b001e2c74127825903b9003e002807d000e002c51c8003046e2aec0d08a57000204fc08482688017001403e80030342000409f83430016003c0088295148e0a1c13440118006001403e83432a51003e002807d00060d0c01c80191625002e0028003068608dc000813f145a2a042398ab8800706840058003165e000409f8a5d00fa28fc134800f01a629e2007c003051e2aac14a8021000a1de403483d50006297403e8001027e002c51f8b2f04d202ec53c400b80fa000c0d08011161d001e0048005000600040038b0f04f2044c11b84c115722d2c02a804b05b601f42e086290d6a28dc14c84851599001e03e8001027e115c0d08007000a000c00a8a5d147e2cbc005800f02de16143bb93f3074a241c03d882911262164324905709be2f2a00ac009000e0004053800504f2044c11b84c1002e011c1b785ed0d6a005402a86590c520a6400d8a430ebe) (ReplayFast.packedGroup 3 0x2b840f38ab3000204fc2398fff150a0adc563400b8006029457081e7156601441938a4f079a3ffc563400981f60712003c00302762bac003807d0015001e004800704e204ec0018001027e044c12c805500a6129456f8a9d0e2a01e4527400b8276000c5188001027e2ba4327800f15c2002c15e8ab2801704ec001800b153a044407782ff000204fc0088a4f01da049a008c00f000604ec17f8ac700162a741da8a3115d20e4c000813f0c9e1dd4003811104e2031c0fe800918fe184433883d302e603bc0018ae109962a74000813f02da1dec0658adf1c66327c3ae84570afa2f9c0a18641053621cc13589a103ea))) (q (ReplayFast.packedGroup 2 0x34bc668807f11ea0fac5708871099200241bb400b800204fc0018ae7000a2ba43ba8adf08ae032c03e8a311a5e334447a81c507d605b4000813f08ae000c07d804515c2137c43881a10b0a293a002c003014a2b84002800d01dd00160058003050a2b7c518800f00a60014542400f800628c45278003014a) (q (ReplayFast.packedGroup 1 0x2b7c0028587000204fc33b932d12161fdc00940058276001c0018aeb00062b7c00580ef0afa000409f8ae7000a2ba43ba8457019601f4518816d0726) (ReplayFast.packedGroup 0 0xc09d81a1149e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37035 : (runProg 6 (evenMask 217) (s37035,get4 s37035 0) p37035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h56 h64 h72 h76 h80 h84 h99 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z7742,(R u1 Z3 1)⟩,⟨Z991,Z4615,Z991,Z991⟩,⟨Z1753,(R Z5357 u84 84),Z1753,Z1753⟩,⟨(R u49 Z2586 49),Z6537,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3620,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1199 u88 88),(R (R Z4800 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,Z5498,Z1962,Z1962⟩,⟨Z2831,Z6793,Z2831,Z2831⟩⟩,⟨⟨Z476,Z3879,Z476,Z476⟩,⟨Z1388,(R (R Z4871 u8 8) u72 72),Z1388,Z1388⟩,⟨(R Z2188 u108 108),Z6006,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3012,Z7148,Z3012,Z3012⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4246,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1501 29),(R Z5199 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6244,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3158,Z7517,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,Z7806,(R u65 Z29 65)⟩,⟨(R u24 Z1007 24),Z4730,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z5384 u84 84),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u56 Z2645 56),Z6606,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z264,Z3725,Z264,Z264⟩,⟨(R u93 Z1286 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2001,Z5690,Z2001,Z2001⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6831,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z505,(R (R Z3994 u8 8) u72 72),Z505,Z505⟩,⟨Z1413,(R (R Z4891 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u44 Z2248 44),Z6046,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3037,Z7221,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z807 80),Z4318,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1533 93),Z5226,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2476 80),Z6362,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3211,(R Z7556 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7844,(R u65 Z64 65)⟩,⟨Z1095,(R (R Z4766 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u99 Z1847 99),Z5433,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2719 113),Z6664,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3764,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1330,(R (R Z4835 u8 8) u72 72),Z1330,Z1330⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5736,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2965,Z6872,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4027 u8 8) u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1443,(R Z5074 u84 84),Z1443,Z1443⟩,⟨(R u109 Z2313 109),Z6106,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3056,(R Z7282 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4383,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5291 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3293,Z7607,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R (R Z4783 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),Z5462,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R Z6700 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3849,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1354,(R (R Z4852 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u44 Z2150 44),Z5956,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2987,(R Z6991 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z599 76),(R Z4159 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1485 93),Z5114,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6192,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3091,(R Z7387 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z941,Z4471,Z941,Z941⟩,⟨(R u80 Z1651 80),(R Z5328 u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2531 49),(R Z6448 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3318,Z7707,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z7754,(R u1 Z8 1)⟩,⟨(R u24 Z995 24),(R Z4639 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1757,(R (R Z5365 u84 84) u103 103),Z1757,Z1757⟩,⟨(R u113 Z2602 113),Z6546,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3637,Z194,Z194⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4804 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1968,Z5552,Z1968,Z1968⟩,⟨(R (R Z2837 u103 103) u120 120),Z6800,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z488 76),Z3883,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1394,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1394,Z1394⟩,⟨(R Z2215 u35 35),Z6014,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3022,(R Z7171 u64 64),Z3022,Z3022⟩⟩,⟨⟨Z715,(R Z4258 u84 84),Z715,Z715⟩,⟨(R u29 Z1505 29),(R Z5207 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6270,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7525,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R Z7811 u64 64),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z4753 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,(R (R Z5390 u84 84) u103 103),Z1818,Z1818⟩,⟨Z2662,Z6614,Z2662,Z2662⟩⟩,⟨⟨(R Z270 u8 8),Z3732,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1299 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2033 56),(R Z5709 u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2927 113),(R Z6838 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z525,(R (R Z4002 u8 8) u72 72),Z525,Z525⟩,⟨Z1418,(R (R Z4896 u8 8) u72 72),Z1418,Z1418⟩,⟨(R u44 Z2256 44),Z6062,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3043,Z7242,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4341,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1552,Z5238,Z1552,Z1552⟩,⟨(R u49 Z2490 49),Z6372,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,(R Z7565 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R Z7848 u64 64),(R u65 Z68 65)⟩,⟨(R u24 Z1108 24),(R (R Z4770 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u99 Z1854 99),Z5442,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2734,(R Z6672 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨Z1337,(R (R Z4839 u8 8) u72 72),Z1337,Z1337⟩,⟨Z2083,Z5751,Z2083,Z2083⟩,⟨Z2970,(R Z6877 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4042 u8 8) u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u76 Z1451 76),(R Z5085 u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2317 109),Z6130,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3066 44),Z7312,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z906,Z4411,Z906,Z906⟩,⟨(R u93 Z1590 93),Z5300,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6420,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3300,(R Z7622 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1158 24),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,Z5471,Z1937,Z1937⟩,⟨(R Z2783 u120 120),(R Z6707 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3856,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,(R (R Z4857 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2170,Z5966,Z2170,Z2170⟩,⟨Z2991,(R Z7026 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4183,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1489 93),Z5150,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z6204,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3100,(R Z7396 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z954,Z4507,Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5333 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z6504,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3323,(R Z7711 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7760,(R u65 Z19 65)⟩,⟨Z999,Z4663,Z999,Z999⟩,⟨(R Z1761 u97 97),(R Z5373 u84 84),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1212 24),(R (R Z4808 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1973,Z5635,Z1973,Z1973⟩,⟨(R u56 Z2843 56),Z6807,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z3978 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1403,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1403,Z1403⟩,⟨(R u99 Z2232 99),Z6022,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3028,Z7183,Z3028,Z3028⟩⟩,⟨⟨(R Z747 u16 16),(R Z4270 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),Z5213,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6284,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3198,Z7540,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,Z7833,(R u1 Z41 1)⟩,⟨Z1065,(R (R Z4757 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u44 Z1832 44),(R Z5406 u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6624,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z282,Z3739,Z282,Z282⟩,⟨Z1316,(R (R Z4826 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2041,Z5714,Z2041,Z2041⟩,⟨(R u113 Z2939 113),Z6846,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4009 u8 8) u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1426,(R (R Z4903 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6082,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3047,Z7252,Z3047,Z3047⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4358,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1556 29),Z5259,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),Z6384,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3246,Z7583,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,⟨Z1128,(R (R Z4774 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1863,Z5447,Z1863,Z1863⟩,⟨(R u56 Z2749 56),Z6680,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z320,Z3797,Z320,Z320⟩,⟨Z1344,(R (R Z4843 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u109 Z2116 109),(R Z5820 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2976,Z6912,Z2976,Z2976⟩⟩,⟨⟨Z557,Z4123,Z557,Z557⟩,⟨(R Z1461 u84 84),(R Z5094 u103 103),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2321 109),Z6154,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3074 u64 64),(R Z7331 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z927,Z4430,Z927,Z927⟩,⟨(R u93 Z1594 93),(R Z5313 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6432,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3309,(R Z7631 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3595,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1186,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1186,Z1186⟩,⟨(R Z1946 u46 46),Z5479,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2787,Z6723,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z4861 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2180,Z5978,Z2180,Z2180⟩,⟨Z2995,Z7085,Z2995,Z2995⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4199,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5169 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2381,Z6218,Z2381,Z2381⟩,⟨(R Z3104 u108 108),Z7493,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z962,(R Z4523 u103 103),Z962,Z962⟩,⟨Z1734,(R Z5341 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6516,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3328,Z7721,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,(R Z7768 u64 64),(R u65 Z24 65)⟩,⟨Z1003,Z4687,Z1003,Z1003⟩,⟨(R u99 Z1800 99),(R Z5379 u84 84),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2616 113),Z6562,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4813 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1987,Z5660,Z1987,Z1987⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6813,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z3987 u8 8) u72 72) u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1409,(R (R Z4886 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u44 Z2243 44),(R Z6028 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3032,Z7209,Z3032,Z3032⟩⟩,⟨⟨(R u80 Z758 80),(R Z4306 u84 84),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1529 93),Z5219,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6350,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3206,Z7544,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R Z7839 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R (R Z4761 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1836 44),(R Z5417 u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2682 49),Z6656,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z3759,Z292,Z292⟩,⟨Z1323,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1323,Z1323⟩,⟨(R Z2052 u8 8),(R Z5726 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2958,Z6859,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1438 u12 12),Z5062,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2304 45),Z6090,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3051,(R Z7271 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4378,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),Z5266,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z6394,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3260,Z7592,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),(R (R Z4778 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1886 45),(R Z5456 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2769,Z6692,Z2769,Z2769⟩⟩,⟨⟨(R Z325 u8 8),Z3826,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1349,(R (R Z4848 u8 8) u72 72),Z1349,Z1349⟩,⟨(R Z2133 u97 97),Z5861,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2983,Z6954,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z593 76),Z4135,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1473 29),Z5101,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R Z6166 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3083,Z7357,Z3083,Z3083⟩⟩,⟨⟨(R Z932 u84 84),Z4447,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5320 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6440,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3314 u120 120),Z7693,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3615,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1195 u88 88),(R (R (R Z4796 u8 8) u72 72) u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1954,Z5491,Z1954,Z1954⟩,⟨(R u56 Z2796 56),Z6769,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨Z1381,(R (R Z4867 u8 8) u72 72),Z1381,Z1381⟩,⟨(R Z2184 u108 108),Z5990,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,Z7118,Z2999,Z2999⟩⟩,⟨⟨Z671,(R Z4223 u103 103),Z671,Z671⟩,⟨(R u93 Z1497 93),Z5192,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),(R Z6231 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7500 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z985 u84 84),Z4551,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1749,(R Z5349 u84 84),Z1749,Z1749⟩,⟨Z2575,Z6524,Z2575,Z2575⟩,⟨Z3337,(R Z7726 u64 64),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z7743,(R u1 Z4 1)⟩,⟨Z992,Z4619,Z992,Z992⟩,⟨Z1754,(R Z5360 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6538,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3632,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1200,(R (R Z4801 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1963,Z5506,Z1963,Z1963⟩,⟨(R (R Z2834 u103 103) u120 120),Z6795,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨Z1390,(R (R Z4873 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨Z3017,(R Z7151 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u80 Z708 80),Z4247,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1502 29),(R Z5201 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2396 45),Z6252,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7519,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3428,(R Z7807 u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1008 24),Z4731,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z5385 u84 84),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u56 Z2646 56),Z6608,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z265,Z3726,Z265,Z265⟩,⟨(R u93 Z1287 93),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2002 u35 35),Z5691,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6833,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z510,(R (R Z3995 u8 8) u72 72),Z510,Z510⟩,⟨Z1414,(R (R Z4892 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u44 Z2250 44),Z6048,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3038,Z7222,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4322,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1534 93),Z5233,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2477 80),Z6364,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3232 u64 64),Z7559,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R Z7845 u64 64),(R u65 Z65 65)⟩,⟨(R u24 Z1096 24),(R (R Z4767 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u99 Z1848 99),Z5434,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2720 113),Z6666,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3765,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1332,(R (R Z4836 u8 8) u72 72),Z1332,Z1332⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5737,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2967,(R Z6873 u64 64),Z2967,Z2967⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4029 u8 8) u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1445 76),(R Z5077 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2314 109),Z6114,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u44 Z3060 44),Z7284,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z883,Z4386,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5292,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z6408,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3294,(R Z7611 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1148,Z1148⟩,⟨(R (R Z1920 u97 97) u103 103),Z5463,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2780,Z6702,Z2780,Z2780⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3850,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1355,(R (R Z4853 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u44 Z2151 44),Z5958,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2988,Z6995,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4163,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1486 93),Z5135,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6194,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3093,Z7390,Z3093,Z3093⟩⟩,⟨⟨Z943,Z4474,Z943,Z943⟩,⟨(R Z1654 u88 88),(R Z5330 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2532 49),Z6494,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3319,Z7708,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,Z7756,(R u1 Z11 1)⟩,⟨(R u24 Z996 24),(R Z4643 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1758,(R Z5366 u84 84),Z1758,Z1758⟩,⟨(R u113 Z2603 113),Z6548,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1206 24),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1969,Z5598,Z1969,Z1969⟩,⟨(R (R Z2838 u103 103) u120 120),Z6801,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z489 76),Z3884,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1395,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1395,Z1395⟩,⟨(R u99 Z2229 99),Z6016,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3023,Z7178,Z3023,Z3023⟩⟩,⟨⟨Z722,(R Z4261 u84 84),Z722,Z722⟩,⟨(R u29 Z1506 29),Z5208,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6272,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3195,Z7526,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R Z7814 u64 64),(R u1 Z38 1)⟩,⟨(R u29 Z1051 29),(R (R Z4754 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1829 44),(R Z5400 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2668,Z6616,Z2668,Z2668⟩⟩,⟨⟨(R Z271 u8 8),Z3733,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1304,(R (R Z4823 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2035,Z5710,Z2035,Z2035⟩,⟨(R u113 Z2928 113),Z6840,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z529,(R (R Z4005 u8 8) u72 72),Z529,Z529⟩,⟨Z1420,(R (R Z4897 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u44 Z2259 44),Z6070,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3044,(R Z7247 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4342,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1553,Z5241,Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z6378,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3242,Z7578,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R Z7850 u64 64),(R u65 Z69 65)⟩,⟨(R u24 Z1111 24),(R (R Z4771 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1856,Z5443,Z1856,Z1856⟩,⟨(R u56 Z2736 56),Z6674,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z314,Z3787,Z314,Z314⟩,⟨Z1341,(R (R Z4840 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u45 Z2084 45),(R Z5765 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2972,(R Z6880 u64 64),Z2972,Z2972⟩⟩,⟨⟨Z551,(R (R Z4043 u8 8) u72 72),Z551,Z551⟩,⟨Z1452,(R Z5086 u84 84),Z1452,Z1452⟩,⟨(R u109 Z2318 109),Z6138,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3067,Z7314,Z3067,Z3067⟩⟩,⟨⟨Z907,Z4415,Z907,Z907⟩,⟨(R u93 Z1591 93),Z5302,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6426,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3302,Z7625,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3586,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1160,Z1160⟩,⟨Z1940,Z5472,Z1940,Z1940⟩,⟨(R Z2784 u120 120),(R Z6708 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z406,Z3857,Z406,Z406⟩,⟨Z1359,(R (R Z4858 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2171,Z5968,Z2171,Z2171⟩,⟨Z2992,Z7029,Z2992,Z2992⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4186,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1490 93),Z5154,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),Z6210,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3101 u108 108),(R Z7397 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z957,Z4513,Z957,Z957⟩,⟨Z1712,(R Z5334 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6510,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3324,Z7718,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z7761,(R u65 Z20 65)⟩,⟨(R u24 Z1000 24),Z4667,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1762 u97 97),(R Z5375 u84 84),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6556,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3672,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4810 u8 8) u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1974,Z5636,Z1974,Z1974⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6808,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z3983 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1406,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1406,Z1406⟩,⟨(R u99 Z2233 99),Z6024,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3029,(R Z7187 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R Z748 u16 16),(R Z4273 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5214 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2424 109),Z6288,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3199,Z7541,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z7834,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1833 44),(R Z5410 u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2678 u84 84),(R Z6626 u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z283,Z3741,Z283,Z283⟩,⟨Z1317,(R (R Z4827 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u56 Z2042 56),Z5715,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,(R Z6847 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4013 u8 8) u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1428,Z5058,Z1428,Z1428⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6084,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3048,Z7266,Z3048,Z3048⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4359,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5260 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),Z6386,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3255,Z7585,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z88,Z88⟩,⟨Z1139,(R (R Z4775 u8 8) u72 72),Z1139,Z1139⟩,⟨(R Z1870 u108 108),Z5453,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2750 56),Z6682,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3799,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1346,(R (R Z4844 u8 8) u72 72),Z1346,Z1346⟩,⟨(R u109 Z2121 109),(R Z5827 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,(R Z6931 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z558,Z4130,Z558,Z558⟩,⟨(R u29 Z1468 29),Z5095,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3079,Z7343,Z3079,Z3079⟩⟩,⟨⟨Z929,Z4435,Z929,Z929⟩,⟨(R u93 Z1595 93),(R Z5314 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3311 u120 120),Z7689,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3596,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1190,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1190,Z1190⟩,⟨(R Z1948 u46 46),Z5480,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2789 56),(R Z6730 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R Z4862 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2181,Z5980,Z2181,Z2181⟩,⟨Z2996,Z7087,Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4207,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5170 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z6220,Z2382,Z2382⟩,⟨Z3105,Z7495,Z3105,Z3105⟩⟩,⟨⟨Z979,Z4531,Z979,Z979⟩,⟨Z1735,(R Z5342 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6518,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3329,(R Z7722 u64 64),Z3329,Z3329⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z7803,(R u65 Z25 65)⟩,⟨Z1004,Z4691,Z1004,Z1004⟩,⟨(R u99 Z1801 99),(R Z5380 u84 84),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6566 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R (R Z4814 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z1998 u35 35),Z5661,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u56 Z2852 56),Z6815,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z502,(R (R Z3989 u8 8) u72 72),Z502,Z502⟩,⟨Z1410,(R (R Z4887 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u44 Z2244 44),Z6030,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3033,Z7210,Z3033,Z3033⟩⟩,⟨⟨Z776,(R Z4310 u84 84),Z776,Z776⟩,⟨(R u93 Z1530 93),Z5220,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2469,Z6352,Z2469,Z2469⟩,⟨Z3207,(R Z7545 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z61,Z3465,Z7840,Z61⟩,⟨(R u93 Z1083 93),(R (R Z4762 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R Z5423 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6658,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,Z3761,Z293,Z293⟩,⟨Z1327,(R (R Z4831 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2067,(R Z5730 u103 103),Z2067,Z2067⟩,⟨Z2959,(R Z6862 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4021 u8 8) u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1439 u12 12),Z5070,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2305 45),Z6094,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3052,Z7278,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4379,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5267,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6396,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3261,Z7594,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),(R (R Z4779 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1894,Z5457,Z1894,Z1894⟩,⟨Z2770,Z6694,Z2770,Z2770⟩⟩,⟨⟨Z340,Z3829,Z340,Z340⟩,⟨Z1350,(R (R Z4849 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2136,Z5898,Z2136,Z2136⟩,⟨Z2984,(R Z6958 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z594 76),Z4139,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1476 29),Z5103,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z6178,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3085,(R Z7361 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R Z933 u84 84),Z4458,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1642 80),(R Z5321 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2528 49),Z6442,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3315 u120 120),Z7695,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3616,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1196 u88 88),(R (R (R Z4797 u8 8) u72 72) u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1956,Z5492,Z1956,Z1956⟩,⟨(R u56 Z2797 56),Z6773,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,⟨Z1382,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1382,Z1382⟩,⟨(R Z2185 u108 108),Z5992,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3005,(R Z7127 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R Z692 u16 16),Z4227,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5194 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R Z6232 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7512,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z986 u84 84),Z4583,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1750,(R Z5350 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2576 49),Z6528,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3339,(R Z7729 u64 64),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,Z7745,(R u1 Z5 1)⟩,⟨Z993,(R Z4623 u103 103),Z993,Z993⟩,⟨Z1755,(R Z5362 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2590 49),Z6539,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3633,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 Z1202 24),(R (R Z4802 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1966,Z5521,Z1966,Z1966⟩,⟨(R Z2835 u120 120),Z6796,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z3881,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1391,(R (R Z4874 u8 8) u72 72),Z1391,Z1391⟩,⟨(R u44 Z2193 44),Z6010,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3018,Z7165,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z712 80),Z4251,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1503 29),(R Z5205 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2397 45),Z6254,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3180 u64 64),(R Z7521 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3430,Z7808,Z35⟩,⟨Z1009,(R (R Z4751 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5388 u84 84),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2648,Z6610,Z2648,Z2648⟩⟩,⟨⟨Z267,Z3729,Z267,Z267⟩,⟨(R u93 Z1292 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z5695,Z2030,Z2030⟩,⟨(R u49 Z2895 49),Z6834,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,(R (R Z3998 u8 8) u72 72),Z512,Z512⟩,⟨Z1415,(R (R Z4893 u8 8) u72 72),Z1415,Z1415⟩,⟨(R u44 Z2253 44),Z6050,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3041,Z7238,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4326,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1535 93),Z5234,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2481 80),Z6370,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3234 u64 64),(R Z7560 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,Z7846,(R u65 Z66 65)⟩,⟨Z1105,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1105,Z1105⟩,⟨(R u99 Z1850 99),Z5436,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2726 113),Z6668,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z298,Z3767,Z298,Z298⟩,⟨Z1333,(R (R Z4837 u8 8) u72 72),Z1333,Z1333⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5740,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2968,Z6875,Z2968,Z2968⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4031 u8 8) u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1446,(R Z5078 u84 84),Z1446,Z1446⟩,⟨(R u109 Z2315 109),Z6118,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3061,Z7285,Z3061,Z3061⟩⟩,⟨⟨Z894,(R Z4391 u103 103),Z894,Z894⟩,⟨(R u93 Z1582 93),Z5295,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z6410,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3296,Z7618,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1924,Z5464,Z1924,Z1924⟩,⟨(R Z2781 u120 120),Z6704,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3854,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1356,(R (R Z4854 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u44 Z2152 44),Z5962,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2989,Z7010,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4167,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1487 93),Z5138,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z6196,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3096,(R Z7391 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z945,Z4479,Z945,Z945⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5331 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6496,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,Z7709,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,Z7757,(R u1 Z16 1)⟩,⟨Z997,(R Z4647 u103 103),Z997,Z997⟩,⟨(R Z1759 u97 97),(R Z5370 u84 84),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6550,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4806 u8 8) u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1971,Z5606,Z1971,Z1971⟩,⟨(R Z2839 u103 103),Z6803,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z495,Z3885,Z495,Z495⟩,⟨Z1400,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1400,Z1400⟩,⟨(R u99 Z2230 99),Z6018,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3024,Z7180,Z3024,Z3024⟩⟩,⟨⟨Z724,(R Z4262 u84 84),Z724,Z724⟩,⟨(R u29 Z1507 29),Z5210,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z6274,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3196,Z7527,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R Z7816 u64 64),(R u1 Z39 1)⟩,⟨(R u29 Z1056 29),(R (R Z4755 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1830,(R Z5401 u84 84),Z1830,Z1830⟩,⟨(R Z2675 u120 120),Z6618,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z273 u8 8),Z3735,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1307,(R (R Z4824 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u56 Z2036 56),Z5711,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2933 113),Z6842,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z530,(R (R Z4006 u8 8) u72 72),Z530,Z530⟩,⟨Z1422,(R (R Z4901 u8 8) u72 72),Z1422,Z1422⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6078,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3045,Z7249,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z819 80),Z4347,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1554 29),Z5255,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),Z6380,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3244,Z7580,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R Z7851 u64 64),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z4772 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1857,Z5444,Z1857,Z1857⟩,⟨(R u56 Z2745 56),Z6676,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z315,Z3793,Z315,Z315⟩,⟨Z1342,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z5786,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2973,(R Z6882 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z554,(R (R Z4047 u8 8) u72 72),Z554,Z554⟩,⟨(R u76 Z1455 76),Z5091,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2319 109),Z6146,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3068 44),(R Z7319 u64 64),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z908,Z4423,Z908,Z908⟩,⟨(R u93 Z1592 93),Z5310,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6428,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3303,(R Z7626 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3589,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1164,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1164,Z1164⟩,⟨Z1943,(R Z5473 u103 103),Z1943,Z1943⟩,⟨Z2785,(R Z6710 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,(R (R Z4859 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2172,Z5974,Z2172,Z2172⟩,⟨Z2993,Z7048,Z2993,Z2993⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4187,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),Z5155,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z6212,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3102 u108 108),Z7490,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z959,Z4515,Z959,Z959⟩,⟨Z1723,(R Z5339 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6512,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,Z7719,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R Z7762 u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1001 24),Z4671,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1763 u97 97),(R Z5376 u84 84),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2614 113),Z6558,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4811 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1975,Z5653,Z1975,Z1975⟩,⟨(R u56 Z2846 56),Z6810,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z3985 u8 8) u72 72) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1407,(R (R Z4883 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u99 Z2235 99),(R Z6026 u64 64),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3030,Z7205,Z3030,Z3030⟩⟩,⟨⟨Z750,(R Z4275 u84 84),Z750,Z750⟩,⟨(R u93 Z1527 93),Z5215,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2433 u103 103),(R Z6290 u64 64),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3202,Z7542,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z7835,(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R Z5415 u84 84),Z1834,Z1834⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z6628 u64 64),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z290,Z3756,Z290,Z290⟩,⟨Z1321,(R (R Z4828 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u56 Z2044 56),Z5716,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4015 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1431,Z5059,Z1431,Z1431⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6086,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3049,Z7267,Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4362,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5261,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2502 49),Z6390,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3258,(R Z7587 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1140,Z1140⟩,⟨Z1871,Z5454,Z1871,Z1871⟩,⟨Z2754,(R Z6688 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z323 u8 8),Z3800,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1347,(R (R Z4846 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z5842,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,Z6949,Z2979,Z2979⟩⟩,⟨⟨Z564,Z4131,Z564,Z564⟩,⟨(R u29 Z1469 29),Z5096,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6158,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R Z7352 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R Z930 u84 84),(R Z4439 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1606,(R Z5317 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6436,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3312 u120 120),Z7691,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z1192,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1192,Z1192⟩,⟨Z1951,(R Z5482 u103 103),Z1951,Z1951⟩,⟨(R u56 Z2792 56),Z6759,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R (R Z4865 u8 8) u72 72),Z1376,Z1376⟩,⟨Z2182,Z5986,Z2182,Z2182⟩,⟨Z2997,(R Z7094 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4211,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5176,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6224,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7496,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z980,Z4543,Z980,Z980⟩,⟨Z1736,(R Z5343 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6520,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3333,Z7723,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3422,Z7804,(R u65 Z26 65)⟩,⟨Z1005,Z4723,Z1005,Z1005⟩,⟨(R u99 Z1811 99),(R Z5381 u84 84),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2628,(R Z6567 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z244,Z3691,Z244,Z244⟩,⟨(R u29 Z1255 29),(R (R Z4815 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1999 u35 35),Z5666,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6817 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z503,(R (R Z3990 u8 8) u72 72),Z503,Z503⟩,⟨Z1411,(R (R Z4888 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u44 Z2245 44),Z6034,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3034,Z7217,Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4311 u84 84),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1531 93),Z5221,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2470 80),Z6358,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3208,Z7552,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R Z7841 u64 64),(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),(R (R Z4763 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1838 44),Z5430,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2713 113),Z6660,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3762,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1328,(R (R Z4832 u8 8) u72 72),Z1328,Z1328⟩,⟨(R (R Z2077 u103 103) u120 120),Z5732,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2962,Z6869,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4023 u8 8) u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1440,Z5071,Z1440,Z1440⟩,⟨(R u45 Z2310 45),(R Z6098 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3054,Z7280,Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4381,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5269 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R Z6398 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3263,(R Z7596 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1145 u88 88),(R (R Z4781 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z5458,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z6696,Z2777,Z2777⟩⟩,⟨⟨Z343,Z3830,Z343,Z343⟩,⟨Z1352,(R (R Z4850 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u44 Z2140 44),(R Z5950 u64 64),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2985,Z6963,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4143,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1483 29),(R Z5107 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),Z6180,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3087,(R Z7376 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z934,Z4463,Z934,Z934⟩,⟨(R u80 Z1644 80),(R Z5324 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2529 49),Z6444,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3316 u120 120),(R Z7696 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3618,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1197 u88 88),(R (R (R Z4798 u8 8) u72 72) u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,Z5493,Z1957,Z1957⟩,⟨Z2807,Z6774,Z2807,Z2807⟩⟩,⟨⟨Z465,Z3877,Z465,Z465⟩,⟨Z1383,(R (R Z4869 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2186 u108 108),Z5998,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3006,Z7131,Z3006,Z3006⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4231,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1499 93),(R Z5197 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),Z6238,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7514,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z988,Z4587,Z988,Z988⟩,⟨Z1751,(R Z5353 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2577 49),(R Z6530 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3341,Z7730,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R Z7747 u64 64),(R u1 Z7 1)⟩,⟨(R u24 Z994 24),(R Z4627 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1756,(R Z5363 u84 84),Z1756,Z1756⟩,⟨(R Z2600 u35 35),Z6540,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3635,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u24 Z1203 24),(R (R Z4803 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1967,Z5522,Z1967,Z1967⟩,⟨(R (R Z2836 u103 103) u120 120),Z6798,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z486 76),Z3882,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1393,(R (R Z4875 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u44 Z2199 44),Z6012,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3020,(R Z7169 u64 64),Z3020,Z3020⟩⟩,⟨⟨Z714,(R Z4254 u84 84),Z714,Z714⟩,⟨(R u29 Z1504 29),(R Z5206 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z6262,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7523,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,Z7810,(R u1 Z36 1)⟩,⟨Z1042,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1042,Z1042⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z5389 u84 84),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2652,Z6612,Z2652,Z2652⟩⟩,⟨⟨(R Z268 u8 8),Z3730,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2032,Z5708,Z2032,Z2032⟩,⟨(R u113 Z2921 113),Z6836,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,(R (R Z3999 u8 8) u72 72),Z524,Z524⟩,⟨Z1417,(R (R Z4895 u8 8) u72 72),Z1417,Z1417⟩,⟨(R u44 Z2254 44),Z6058,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3042,Z7240,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z813 80),(R Z4338 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1536 93),Z5237,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2482 u108 108),Z6371,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3235 u64 64),(R Z7563 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R Z7847 u64 64),(R u65 Z67 65)⟩,⟨(R u24 Z1107 24),(R (R Z4769 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u99 Z1851 99),Z5441,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2731,(R Z6670 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z299 u72 72),Z3769,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1335,(R (R Z4838 u8 8) u72 72),Z1335,Z1335⟩,⟨(R (R Z2082 u72 72) u120 120),Z5741,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2969,Z6876,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4039 u8 8) u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1449 76),(R (R Z5080 u84 84) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2316 109),Z6126,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3062 44),Z7310,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z904,Z4395,Z904,Z904⟩,⟨(R u93 Z1583 93),Z5297,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6418,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3297,Z7621,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3582,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1155 24),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1936,Z5466,Z1936,Z1936⟩,⟨(R Z2782 u120 120),(R Z6706 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3855,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1357,(R (R Z4856 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2156,Z5964,Z2156,Z2156⟩,⟨Z2990,(R Z7015 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z605 76),Z4179,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1488 93),Z5146,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),Z6202,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3099 u108 108),(R Z7394 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z953,Z4503,Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5332 u84 84) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6502,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3321,Z7710,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z7758 u64 64),(R u1 Z18 1)⟩,⟨Z998,Z4651,Z998,Z998⟩,⟨(R Z1760 u97 97),(R Z5371 u84 84),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2605 113),Z6552,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3665,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4807 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1972,Z5614,Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R Z6805 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z496 76),Z3886,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1402,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1402,Z1402⟩,⟨Z2231,Z6020,Z2231,Z2231⟩,⟨Z3026,Z7182,Z3026,Z3026⟩⟩,⟨⟨(R Z746 u16 16),(R Z4266 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),Z5211,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z6278,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3197,(R Z7530 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R Z7817 u64 64),(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),(R (R Z4756 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1831,(R Z5405 u84 84),Z1831,Z1831⟩,⟨(R (R Z2676 u84 84) u120 120),Z6620,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z281,Z3738,Z281,Z281⟩,⟨Z1311,(R (R Z4825 u8 8) u72 72),Z1311,Z1311⟩,⟨(R u56 Z2038 56),Z5712,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2934 113),Z6843,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,(R (R Z4007 u8 8) u72 72),Z531,Z531⟩,⟨Z1424,(R (R Z4902 u8 8) u72 72),Z1424,Z1424⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6080,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3046,Z7251,Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4350,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1555 29),Z5258,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),Z6382,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3245,Z7582,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R Z7852 u64 64),(R u65 Z71 65)⟩,⟨Z1127,(R (R Z4773 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1860,(R Z5446 u103 103),Z1860,Z1860⟩,⟨(R u56 Z2748 56),Z6678,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z318,Z3794,Z318,Z318⟩,⟨Z1343,(R (R Z4842 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z5787,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2975,(R Z6883 u64 64),Z2975,Z2975⟩⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,⟨(R u76 Z1458 76),Z5093,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2320 109),Z6150,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3072 44),Z7326,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z926,Z4427,Z926,Z926⟩,⟨(R u93 Z1593 93),Z5311,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6430,Z2522,Z2522⟩,⟨Z3306,(R Z7629 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1167,Z1167⟩,⟨(R Z1945 u46 46),Z5474,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2786 u120 120),(R Z6712 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1368,Z1368⟩,⟨Z2179,Z5976,Z2179,Z2179⟩,⟨Z2994,(R Z7067 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4191 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5165 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),Z6214,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3103 u108 108),Z7491,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z960,Z4519,Z960,Z960⟩,⟨Z1733,(R Z5340 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z6514,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3327,Z7720,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R Z7767 u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z1002 24),Z4683,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u99 Z1799 99),(R Z5377 u84 84),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6560,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4812 u8 8) u72 72),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1976,Z5656,Z1976,Z1976⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6812,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1408,(R (R Z4884 u8 8) u72 72),Z1408,Z1408⟩,⟨(R Z2238 u108 108),(R Z6027 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3031,Z7207,Z3031,Z3031⟩⟩,⟨⟨(R u80 Z755 80),(R Z4294 u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),Z5216,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R Z6292 u64 64),Z2435,Z2435⟩,⟨Z3205,Z7543,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R Z7836 u64 64),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1835 44),(R Z5416 u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6654,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z291,Z3758,Z291,Z291⟩,⟨Z1322,(R (R Z4829 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u56 Z2047 56),(R Z5725 u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2953,Z6858,Z2953,Z2953⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4017 u8 8) u72 72) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1437 u12 12),Z5061,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2303 45),Z6088,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3050,Z7269,Z3050,Z3050⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4367,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),Z5262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z6392,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3259,Z7591,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),(R (R Z4777 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1873 45),Z5455,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2768,Z6690,Z2768,Z2768⟩⟩,⟨⟨(R Z324 u8 8),Z3823,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1348,(R (R Z4847 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u109 Z2128 109),Z5851,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2982,Z6951,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4134,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1471 29),Z5100,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),Z6162,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3082,Z7356,Z3082,Z3082⟩⟩,⟨⟨(R Z931 u84 84),Z4442,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u24 Z1611 24),(R Z5318 u84 84),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2526 49),Z6438,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3313,Z7692,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3614,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1193,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1193,Z1193⟩,⟨Z1953,(R Z5487 u103 103),Z1953,Z1953⟩,⟨(R u56 Z2795 56),(R Z6763 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,(R (R Z4866 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2183 u108 108),Z5988,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2998,(R Z7106 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4215,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5190,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),Z6226,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7498,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z984 u84 84),Z4547,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1737,(R Z5345 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6522,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3335,Z7725,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3424,Z7805,(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),Z4727,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z5383 u84 84),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u56 Z2641 56),(R Z6568 u64 64),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u93 Z1281 93),(R (R Z4816 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2000 u35 35),Z5669,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6829,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z504,(R (R Z3991 u8 8) u72 72),Z504,Z504⟩,⟨Z1412,(R (R Z4889 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u44 Z2247 44),Z6038,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3035,Z7219,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z806 80),Z4314,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1532 93),Z5224,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2471 80),Z6360,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3209,Z7555,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R Z7842 u64 64),(R u65 Z63 65)⟩,⟨Z1091,(R (R Z4765 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u99 Z1845 99),Z5432,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2714 113),Z6662,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3763,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1329,(R (R Z4833 u8 8) u72 72),Z1329,Z1329⟩,⟨(R (R Z2078 u72 72) u103 103),Z5735,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2964,Z6870,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4025 u8 8) u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1442 76),(R Z5073 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6102,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u44 Z3055 44),Z7281,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4382,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5289 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),(R Z6400 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3291,Z7606,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,(R (R Z4782 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5459,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R Z6698 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z347 u72 72),Z3847,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1353,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1353,Z1353⟩,⟨Z2145,Z5954,Z2145,Z2145⟩,⟨Z2986,Z6982,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4147,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1484 93),Z5108,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3089,Z7383,Z3089,Z3089⟩⟩,⟨⟨Z936,Z4467,Z936,Z936⟩,⟨(R u80 Z1648 80),(R Z5325 u84 84),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2530 49),(R Z6446 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3317,Z7706,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3619,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1198 u88 88),(R (R Z4799 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,Z5496,Z1960,Z1960⟩,⟨Z2828,(R Z6778 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z466,Z3878,Z466,Z466⟩,⟨Z1386,(R (R Z4870 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2187,Z6000,Z2187,Z2187⟩,⟨Z3009,(R Z7136 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4243,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1500,(R Z5198 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2394 45),Z6242,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7516,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z990 24),Z4599,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1752,(R Z5356 u84 84),Z1752,Z1752⟩,⟨(R u49 Z2579 49),(R Z6532 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3351,(R Z7731 u64 64),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37035 ok37035)
