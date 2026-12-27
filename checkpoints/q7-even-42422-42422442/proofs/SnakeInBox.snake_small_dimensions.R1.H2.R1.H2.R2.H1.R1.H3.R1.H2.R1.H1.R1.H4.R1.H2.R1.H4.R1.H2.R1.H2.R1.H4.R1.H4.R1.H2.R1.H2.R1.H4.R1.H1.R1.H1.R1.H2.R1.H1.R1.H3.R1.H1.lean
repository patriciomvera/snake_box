import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s39832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 1062924286098538504) (lf 57349)) (node (lf 31338833174565) (lf 878296496611885096) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 112161729380396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 8855355988668131672116) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740061023700435124228) (lf 3227975) (lf 7969822192339821985828) (lf 9740061023700435124228)) (node (lf 130854635823274) (lf 900827140072210486) (lf 130854635823274) (lf 130854635823274)) (node (lf 1062962225558880396) (lf 117661971955796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726059) (lf 1144030862041382996) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671497359) (lf 3277175) (lf 972885277557784644) (lf 10671497359)) (node (lf 9002857885867424645268) (lf 139651063988348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 9371909846634584522782) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 1130504671606538262) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963857191810515078) (lf 13087637548) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107757) (lf 819734305072136208) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 1080956277868068904) (lf 15101305045) (lf 15101305045)) (node (lf 1144050110474928310) (lf 138004682096720) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1204359) (lf 3162391) (lf 972854491232206860) (lf 1204359)) (node (lf 7046766601) (lf 1144021519011135528) (lf 7046766601) (lf 7046766601)) (node (lf 48933166964745) (lf 131953073193006) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 918834387595395126) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 3391829) (lf 8707908128071660404772) (lf 900812293645844612)) (node (lf 7583670313) (lf 107215269593152) (lf 7583670313) (lf 7583670313)) (node (lf 53331750395921) (lf 16107143280) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016382146554406048989228) (lf 137997836664840) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140957193) (lf 3359103) (lf 127550328799302) (lf 1140957193)) (node (lf 855785096552530070) (lf 139647641436176) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9076798002144061571222) (lf 6641611585233067819048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 1130531060825522212) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579351) (lf 13691543628) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 8855355968876922372112) (lf 8523341871) (lf 8523341871)) (node (lf 1827031) (lf 9371864818334892130348) (lf 1827031) (lf 1827031)) (node (lf 1024123) (lf 1130537662727225452) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 140747018469390) (lf 4630618117)) (node (lf 15772000427) (lf 94568939716652) (lf 15772000427) (lf 15772000427)) (node (lf 127557845983428) (lf 109963377180726) (lf 127557845983428) (lf 127557845983428)) (node (lf 16577798375) (lf 963875881695756352) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797121270329483274) (lf 3440993) (lf 134148203872294) (lf 9887797121270329483274)) (node (lf 12148170899) (lf 1080976073842098252) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 756691607138664478) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574823) (lf 137998105100300) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 1108004263508508752) (lf 12013723795)) (node (lf 11511056563710617616424) (lf 7084306408210998558736) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 12691900403601495457864) (lf 7896026211044618059816) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 134705544077493) (lf 17181925414) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 352291) (lf 1335416) (lf 352291) (lf 352291)) (node (lf 17248559295) (lf 95668115193886) (lf 17248559295) (lf 17248559295)) (node (lf 141302345474265) (lf 7822239238048180518958) (lf 141302345474265) (lf 141302345474265)) (node (lf 14093884496544365527102) (lf 1152999579059339272) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3522875) (lf 972859988790345750) (lf 1105927)) (node (lf 1062944631225090188) (lf 95668451377198) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 139650862661696) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 1144024264971616328) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13758734477) (lf 3342697) (lf 1107986671322398776) (lf 13758734477)) (node (lf 101716973740197) (lf 1080981571400237142) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237829) (lf 7822230222052832739358) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114718439) (lf 1130538755930636302) (lf 17114718439) (lf 17114718439))) (node (node (lf 30238650327059) (lf 1080971122617221136) (lf 9003074076237361938520) (lf 30238650327059)) (node (lf 1564861) (lf 6715398548333900709904) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 7896125290236420390952) (lf 1810635) (lf 1810635)) (node (lf 69826975162455) (lf 1130533261996294212) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 125906229502117) (lf 864777994370547742) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 100066832859176) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 963865986091106350) (lf 1876163) (lf 1876163)) (node (lf 141304291786944) (lf 1098953083654029320) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 548869) (lf 3326217) (lf 1153040260990173192) (lf 548869)) (node (lf 2751782921) (lf 900812289282998307) (lf 2751782921) (lf 2751782921)) (node (lf 12027736542807803314182) (lf 131952938975276) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1008905280631341108) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152083120300038) (lf 3244363) (lf 882795691616272420) (lf 9740205152083120300038)) (node (lf 3154485289) (lf 1008906383028650038) (lf 3154485289) (lf 3154485289)) (node (lf 16040681615) (lf 14228095060) (lf 16040681615) (lf 16040681615)) (node (lf 1941613) (lf 1080987063925211232) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3449251) (lf 1098986069003206724) (lf 11745222795)) (node (lf 65424767508519) (lf 95667175669776) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 6420241649148895789096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419347177) (lf 1130522263792844822) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 253979) (lf 13087653934) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 7527136352371890192400) (lf 12685058221) (lf 12685058221)) (node (lf 1810645) (lf 1144006672785571880) (lf 1810645) (lf 1810645)) (node (lf 66528440393785) (lf 1130531064315183192) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1335435) (lf 3326231) (lf 140746884251660) (lf 1335435)) (node (lf 128105521160329) (lf 819749701120606252) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 100067638165556) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 963870384137617462) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3424599) (lf 101160438923302) (lf 1006739467)) (node (lf 4362412049) (lf 918844288233209928) (lf 4362412049) (lf 4362412049)) (node (lf 62127843385361) (lf 17046683772) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823949) (lf 1130533257969762312) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389073414974177288) (lf 3506559) (lf 17180524614) (lf 10035389073414974177288)) (node (lf 1107989974287310998) (lf 6641539514444890226704) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1777753) (lf 7527055300772736909352) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 1130538757407031332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1581215) (lf 14227767363) (lf 1581215) (lf 1581215)) (node (lf 12953575583) (lf 7896161305839299887120) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 963864886579478572) (lf 1826975) (lf 1826975)) (node (lf 2056435) (lf 1130538762373087342) (lf 2056435) (lf 2056435)))) (node (node (node (lf 78582687194285503361908741) (lf 3195179) (lf 1153055654555844622) (lf 78582687194285503361908741)) (node (lf 1417261) (lf 1144008874291871788) (lf 1417261) (lf 1417261)) (node (lf 127557845983368) (lf 131953610063926) (lf 127557845983368) (lf 127557845983368)) (node (lf 66528037642313) (lf 1144019866925072448) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112709673787531) (lf 3539297) (lf 1108015258624950310) (lf 112709673787531)) (node (lf 16308920467) (lf 112163273277516) (lf 16308920467) (lf 16308920467)) (node (lf 51133264076821) (lf 7084324430306089467934) (lf 51133264076821) (lf 51133264076821)) (node (lf 13503521126143666995246) (lf 1130534357749841932) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1243022085866012676) (lf 864770297789153296) (lf 1108013059601662032) (lf 1243022085866012676)) (node (lf 101717107974313) (lf 8855193839290336739344) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622493385) (lf 9371765736944066543656) (lf 123709622493385) (lf 123709622493385)) (node (lf 1103514964915290292) (lf 972878680487821339) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1466531) (lf 1015875) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 9371765740242601426990) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358887647) (lf 1153003977105915912) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 9076861016248450646038) (lf 4764803079)) (node (lf 1433647) (lf 819754092724666420) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 123158724870216) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 8855446073854818779212) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 25840603766799) (lf 3309933) (lf 9002983986652628320312) (lf 25840603766799)) (node (lf 103916265447589) (lf 1144031961552699459) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 819742001653530654) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372026984762366017710) (lf 137998641709076) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10256632915856606773254) (lf 89619862355984) (lf 9076861061328427384936) (lf 10256632915856606773254)) (node (lf 1564851) (lf 783705508053106704) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 918826691282436136) (lf 2056415) (lf 2056415)) (node (lf 113039213249465437307715638) (lf 140754334285892) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 8412490009117514285188) (lf 918841536971112478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 116559507521576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1080959576402952238) (lf 1892547) (lf 1892547)) (node (lf 141303352131776) (lf 8560117987306438590472) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 548883) (lf 3326221) (lf 639588118269378572) (lf 548883)) (node (lf 57727112241161) (lf 918826693899681832) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 98967723868206) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 7822284278442500816950) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111943) (lf 3391821) (lf 972867685371658276) (lf 110512261111943)) (node (lf 4362461225) (lf 1144014371850010678) (lf 4362461225) (lf 4362461225)) (node (lf 15973564558) (lf 14362280022) (lf 15973564558) (lf 15973564558)) (node (lf 68726792478765) (lf 1130480481410842632) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745353871) (lf 3219847) (lf 8781623064364780814404) (lf 11745353871)) (node (lf 93696104730989123407855654) (lf 109960827043856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 7379472340983537303592) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663541484) (lf 1130538756467507222) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1810573) (lf 12215148598) (lf 1810573) (lf 1810573)) (node (lf 4362592311) (lf 9371810759746200797200) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 783720901484331052) (lf 8523620447) (lf 8523620447)) (node (lf 66528306077785) (lf 1130538760896692312) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 828740400520151054) (lf 7158066364012550996100)) (node (lf 1044936279962452104) (lf 900827139401121836) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333810761) (lf 116560312827956) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 7527172407557188288576) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3359067) (lf 1107986671322202150) (lf 11476787339)) (node (lf 11216124835161132335144) (lf 109964249989192) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12396716465226405969936) (lf 6715371534432717832222) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1080994218402152652) (lf 140754333794312) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731940489) (lf 13087408144) (lf 1099008059235991622) (lf 9731940489)) (node (lf 66524279136309) (lf 7822131135164449013776) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 783718702192640040) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415221) (lf 16844898342) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15101075615) (lf 15033720928) (lf 15101075615) (lf 15101075615)) (node (lf 17114325175) (lf 9371900831738748370960) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 1008900882853265452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675216444) (lf 140754334695542) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221568645) (lf 3195187) (lf 140747421122580) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 878307492130979886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996939) (lf 109964048269376) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487820872) (lf 918844283200045128) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9731940485) (lf 3309923) (lf 101160439038008) (lf 9731940485)) (node (lf 64324987412517) (lf 1080980466318344259) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045637) (lf 774706005379743774) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194343) (lf 137998239055886) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925139) (lf 918841536031588368) (lf 1108015258624950352) (lf 12147925139)) (node (lf 101717040857256) (lf 6420241635954756255760) (lf 101717040857256) (lf 101717040857256)) (node (lf 123159866671304) (lf 7822320299542938452008) (lf 123159866671304) (lf 123159866671304)) (node (lf 69827109511283) (lf 1130534360702631992) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88255274414891845003001860) (lf 17047249022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 123155906297886) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 864786794288775214) (lf 876647) (lf 876647)) (node (lf 9445881521099733975230) (lf 8560027915313891016712) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 1153056754604359702) (lf 2617434119)) (node (lf 3154436111) (lf 918841538447507508) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114947084) (lf 139651399532616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110232232) (lf 9372026965513663807564) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 9076861034940148318264) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 123158389555296) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 7527172388865490616350) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211053) (lf 137998642053140) (lf 7584211053) (lf 7584211053))) (node (node (lf 100615985488019) (lf 10940039198) (lf 9076897092324469669996) (lf 100615985488019)) (node (lf 2056371) (lf 7379508356586416799760) (lf 2056371) (lf 2056371)) (node (lf 1126021967398977738) (lf 954855488301465640) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204310323415) (lf 138004547862598) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628003282983) (lf 1008895937332641822) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377215173) (lf 11275272232) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 819754096281436212) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 7969876220142187741192) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 76971182964748) (lf 1204357)) (node (lf 31338833158153) (lf 92369916461096) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 112161863598126) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 900819989085880374) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261177481) (lf 3211601) (lf 1071946878650286116) (lf 110512261177481)) (node (lf 7583834159) (lf 954870336271843392) (lf 7583834159) (lf 7583834159)) (node (lf 53331750395977) (lf 15033368672) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722466349) (lf 1130493675550572552) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140973581) (lf 3441021) (lf 1153049061109858372) (lf 1140973581)) (node (lf 135802505339063) (lf 123154966773776) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 8264916056523206393896) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 1130511269615927332) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399830) (lf 13087801408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 900799098364952592) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 7527172396562072010796) (lf 8523603999) (lf 8523603999)) (node (lf 13872496543863466164312) (lf 1130537662458789992) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 972855590743752718) (lf 2483101701)) (node (lf 3154485291) (lf 963864884029186092) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 12080578612) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 954868682172563520) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 3539291) (lf 118753161953318) (lf 42334217707533)) (node (lf 1466419) (lf 954875284275494988) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 7895963155152276619294) (lf 14430150867) (lf 14430150867)) (node (lf 1067481769849749676) (lf 1130493675819008012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3422740499) (lf 878294295977984016) (lf 1044953867785797712) (lf 3422740499)) (node (lf 35737953542185) (lf 9371657637358869921808) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769429) (lf 7527082322370501181480) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329300533) (lf 138004547862566) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15101075601) (lf 16107462768) (lf 15101075601) (lf 15101075601)) (node (lf 1581121) (lf 1143993478646005776) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 810743598491795502) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 69826975227967) (lf 9076428662987640897544) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11074183301) (lf 3178809) (lf 828744798566662166) (lf 11074183301)) (node (lf 130304812884133) (lf 954870335063883822) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 123158187999296) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487591464) (lf 954873080487510088) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552868493) (lf 3178857) (lf 1044936275599687736) (lf 112711552868493)) (node (lf 64325255864341) (lf 116561319788628) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 7527055295275178770462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194287) (lf 137998239399950) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408773) (lf 963877532305375248) (lf 1108019656671526992) (lf 14295408773)) (node (lf 516147) (lf 7527046280379342618640) (lf 516147) (lf 516147)) (node (lf 680011) (lf 900812292504485928) (lf 680011) (lf 680011)) (node (lf 69827109511223) (lf 138001863196740) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125905692598437) (lf 819744752982736926) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 139648580960286) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 918829989817319470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358904001) (lf 74771488620552) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 1044925280483065892) (lf 10134560903)) (node (lf 25841409253391) (lf 1008905283517022260) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 131955086458956) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960523) (lf 1008922872817385556) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956875) (lf 3482023) (lf 107757508804676) (lf 9731956875)) (node (lf 9002857885867424759972) (lf 1144046259834699888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 954849990474891294) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129722695761) (lf 1130537656821645332) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532423) (lf 11274838056) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 9371756716550672252944) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 8855446054063609479208) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280365782) (lf 17181925446) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88859811120682653817520134) (lf 107212987891742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 98967589650476) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 864790092823658548) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 1044909887320539144) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 1071931485487497224) (lf 90117)) (node (lf 22542605918217) (lf 783718705078321192) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 116559775957036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 918833288352202804) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205138888510980100) (lf 3260743) (lf 8560118002699601379364) (lf 9740205138888510980100)) (node (lf 130853629149326) (lf 918834390481076278) (lf 130853629149326) (lf 130853629149326)) (node (lf 1062970472097464460) (lf 123159530176596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943819) (lf 1008923972329013334) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745239183) (lf 3309943) (lf 1044942872669454404) (lf 11745239183)) (node (lf 1499191) (lf 86871082516496) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1080950780309930014) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 1130511268676403222) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386419851410) (lf 11677319203) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559221) (lf 819734305340571664) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 9372026945722454507560) (lf 15101305037) (lf 15101305037)) (node (lf 9372058511608756486326) (lf 138005084799056) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335431) (lf 3211543) (lf 1044912086343876620) (lf 1335431)) (node (lf 101716168319113) (lf 878297596391964716) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 11677925422) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 8265105215404137693238) (lf 15369543845) (lf 15369543845))) (node (node (lf 900812294115631238) (lf 3424597) (lf 1153049058962374692) (lf 900812294115631238)) (node (lf 4362444817) (lf 107215269625920) (lf 4362444817) (lf 4362444817)) (node (lf 62127843418129) (lf 139654083887216) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873101) (lf 137997836746760) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361882121) (lf 3383707) (lf 129749620490310) (lf 44531361882121)) (node (lf 1107989974287311026) (lf 6198817656675055681552) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1108004270019068054) (lf 6715398561528040243240) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577880275) (lf 1130533259848810532) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095695) (lf 13690830915) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 918813496874467344) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 8265096202707324796972) (lf 17114587351) (lf 17114587351)) (node (lf 1040507) (lf 1130538762238869612) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 1153040261392826382) (lf 2483200005)) (node (lf 11745452171) (lf 107213927415852) (lf 11745452171) (lf 11745452171)) (node (lf 118760746287240) (lf 112162400469046) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577847527) (lf 9371909865326282195008) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270329483268) (lf 3473761) (lf 17180524582) (lf 9887797121270329483268)) (node (lf 16308936883) (lf 112161125761100) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 9371702681051725103134) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574767) (lf 137998105182220) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 810727102260609040) (lf 140751984590928) (lf 14161207443)) (node (lf 11511308765289750364200) (lf 7379454313390888255504) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 123709622509781) (lf 8855256902879259574312) (lf 123709622509781) (lf 123709622509781)) (node (lf 134706416615636) (lf 1130511270958104632) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 417827) (lf 983107) (lf 417827) (lf 417827)) (node (lf 17248559289) (lf 98966650126366) (lf 17248559289) (lf 17248559289)) (node (lf 15101305049) (lf 7896026214343152943150) (lf 15101305049) (lf 15101305049)) (node (lf 115457101795695841518534718) (lf 675614713446580232) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 140747555340310) (lf 1006706695)) (node (lf 1062952877763674252) (lf 107214061666350) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710789) (lf 112163608428616) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 8855392030659290234956) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7527046280383705464964) (lf 3391851) (lf 140749837041720) (lf 7527046280383705464964)) (node (lf 134702591025331) (lf 117655797940291) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510599237781) (lf 810734802398773278) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773452463) (lf 140754333843470) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836371475) (lf 89619862323216) (lf 9076861052532334362712) (lf 47830836371475)) (node (lf 1548467) (lf 7084333429808762830864) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 8265060171711282511912) (lf 2056413) (lf 2056413)) (node (lf 69826975031351) (lf 1130534361507938372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905692565637) (lf 878307491057238046) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 105564391079976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 8855446057362144362542) (lf 1876131) (lf 1876131)) (node (lf 141304291655872) (lf 140746615472136) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 90119) (lf 3195149) (lf 1153049057083326472) (lf 90119)) (node (lf 7046766631) (lf 900812295390167080) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 11543707692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1008905280899776564) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152083120300036) (lf 3293515) (lf 882795692287361060) (lf 9740205152083120300036)) (node (lf 4362461229) (lf 1080963973643788342) (lf 4362461229) (lf 4362461229)) (node (lf 16040845455) (lf 139652204838996) (lf 16040845455) (lf 16040845455)) (node (lf 68727060930667) (lf 1080987064193646688) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 96217938911367) (lf 3506553) (lf 140750642348100) (lf 96217938911367)) (node (lf 65424767508503) (lf 98965710602256) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 6641602578033813061672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153054011731837160) (lf 1130531059885998102) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220749) (lf 12080930868) (lf 1220749) (lf 1220749)) (node (lf 1548469) (lf 8855301925681393827856) (lf 1548469) (lf 1548469)) (node (lf 1810637) (lf 7084333445201925619756) (lf 1810637) (lf 1810637)) (node (lf 66528440295513) (lf 1130533263338471512) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1597579) (lf 3359007) (lf 1153040261258608652) (lf 1597579)) (node (lf 101166412497032) (lf 878301994438541356) (lf 101166412497032) (lf 101166412497032)) (node (lf 57730333745221) (lf 105565196386356) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 9371909859828724056118) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033287691) (lf 3490135) (lf 972878680487821350) (lf 5033287691)) (node (lf 7583834153) (lf 963880284506996808) (lf 7583834153) (lf 7583834153)) (node (lf 62128917192721) (lf 6346436652957855711262) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823917) (lf 1130534357481406472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 79724190736521) (lf 3539327) (lf 1044953867785797702) (lf 79724190736521)) (node (lf 1107989974220161174) (lf 6715326490739862650896) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 7822203205952626606120) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 140754334023716) (lf 2007157) (lf 2007157))) (node (node (lf 1843359) (lf 14228676692) (lf 1843359) (lf 1843359)) (node (lf 17114341567) (lf 8855391997673941401616) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 9371909854331165917228) (lf 17114587295) (lf 17114587295)) (node (lf 2056427) (lf 140754334629998) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 738671708118220820) (lf 9463472261)) (node (lf 3020201997) (lf 1144021519279570988) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296242312) (lf 12214796342) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66528037642281) (lf 1144019866925105216) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11610988683) (lf 3162467) (lf 1108019656671526950) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 1144026466477916236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 7527046288075924013086) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503584177088541540398) (lf 1130537656284774412) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1243039678052057092) (lf 900827137522073616) (lf 140753058463824) (lf 1243039678052057092)) (node (lf 106115288719529) (lf 756683910288834576) (lf 106115288719529) (lf 106115288719529)) (node (lf 123159866687700) (lf 7379562412976084877352) (lf 123159866687700) (lf 123159866687700)) (node (lf 1103514964915290292) (lf 1130522266074546232) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351717) (lf 1597564) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 112160789856286) (lf 581699) (lf 581699)) (node (lf 843877) (lf 7527136368864564609070) (lf 843877) (lf 843877)) (node (lf 141304358887615) (lf 6789140484234552836104) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543626759) (lf 3506497) (lf 1153051257046138902) (lf 1543626759)) (node (lf 3154468903) (lf 900827139937992756) (lf 3154468903) (lf 3154468903)) (node (lf 59928551661581) (lf 131954818023496) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 1008918475039309900) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25840603750411) (lf 3162479) (lf 1153040264211398712) (lf 25840603750411)) (node (lf 134702859493557) (lf 1144031966183538774) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330671253) (lf 7822284265248361283614) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 1130504671472320532) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044682629126) (lf 79173159247888) (lf 1153055660595642472) (lf 10256777031044682629126)) (node (lf 1564843) (lf 783705508321542160) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 9371864816135868874792) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 16844980294) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526037914533249156) (lf 954849988058832926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 117659019165736) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 7084369478396991160372) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 1153022668803866632) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 1152999579327774732) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 918841537642201128) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964805) (lf 100067235512366) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 864791192335286326) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 3457357) (lf 972867685371740196) (lf 92918464454789)) (node (lf 3154452497) (lf 1144021519950659638) (lf 3154452497) (lf 3154452497)) (node (lf 130856783528078) (lf 14362312790) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727060930661) (lf 1130481580922486792) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 6420178585566483398790) (lf 3375485) (lf 9002983993249698086980) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 112159850332176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 7527046293573482151976) (lf 135804653084887) (lf 135804653084887)) (node (lf 140753663541480) (lf 140754333909014) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 120958896734348) (lf 12214362166) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362592303) (lf 7527172381168909221904) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 9371729710346070769708) (lf 6510338079) (lf 6510338079)) (node (lf 66528306077753) (lf 140754334449752) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1089541) (lf 3522847) (lf 78070694592526) (lf 1089541)) (node (lf 127555698237576) (lf 918828892922937388) (lf 127555698237576) (lf 127555698237576)) (node (lf 48933703852041) (lf 117659824472116) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 9371846814931498893376) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 3391835) (lf 140749836845094) (lf 13624270987)) (node (lf 11216124825265393434640) (lf 109964250021960) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12396716473473078722576) (lf 7084306415907579953182) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1080994218402152620) (lf 1130481581190922252) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 79724123619464) (lf 711647910458277904) (lf 1108015258624950342) (lf 79724123619464)) (node (lf 35737953558569) (lf 8855148803294062952464) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769431) (lf 783718702461075496) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867093) (lf 16844980262) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1581201) (lf 15033172035) (lf 1581201) (lf 1581201)) (node (lf 12819226783) (lf 963849493416689680) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348696) (lf 6715425586424339398702) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050138345532) (lf 5239505895649074839560) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 9076861015148939018260) (lf 10000375941)) (node (lf 95119232770189) (lf 900827139535339566) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175328511995280900106) (lf 112163071557696) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 108807751488355205487820840) (lf 918844283468480584) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112709673787525) (lf 3342691) (lf 972878680487936056) (lf 112709673787525)) (node (lf 64324987412501) (lf 1080980471888609364) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 774706005648179230) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 1130504671069667342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295408787) (lf 954842291477438480) (lf 140753326932048) (lf 14295408787)) (node (lf 105565532897448) (lf 6715389541134645952528) (lf 105565532897448) (lf 105565532897448)) (node (lf 778333) (lf 7896107275837910876200) (lf 778333) (lf 778333)) (node (lf 66528440377431) (lf 1130537659237564472) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 88255274414894044026257412) (lf 878296495940796446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 131951999451166) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 9371810776238875213870) (lf 843843) (lf 843843)) (node (lf 9445881521099197104318) (lf 9002749773083725561864) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 828752495148056612) (lf 4764917767)) (node (lf 7449468967) (lf 954862082686738484) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871749) (lf 116561923440716) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992018976014504) (lf 1144026463994839116) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9961448981879765196806) (lf 3309935) (lf 9003083065844430651448) (lf 9961448981879765196806)) (node (lf 103915996881045) (lf 131949449314371) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 8855355976573503766558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 1130531059751780372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 10603749406) (lf 1153055660864077932) (lf 118208171532435)) (node (lf 2056363) (lf 7822230214356251344912) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 8855401018067335692328) (lf 1810525) (lf 1810525)) (node (lf 140204310323383) (lf 138004682096710) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88858040197222780681601030) (lf 1080950779504255006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111478853765) (lf 11275305000) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 7527136372163099492404) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 8560172030501967134728) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 7969822179145682452492) (lf 1335429)) (node (lf 57727112224777) (lf 107213658980392) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 116559910174766) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 900819989354315830) (lf 15906676933) (lf 15906676933))) (node (node (lf 756683911430455428) (lf 3244369) (lf 1098968476817162276) (lf 756683911430455428)) (node (lf 7583686673) (lf 963875879145463872) (lf 7583686673) (lf 7583686673)) (node (lf 62127843418185) (lf 15033401440) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792429613) (lf 137997836402696) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1140973577) (lf 3473789) (lf 9076861041537218084932) (lf 1140973577)) (node (lf 135802102669463) (lf 131951059927056) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 8855211866882985787432) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852679219) (lf 137999715713060) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613777399822) (lf 13423108168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 9371846788543219826704) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 8855337969871575646252) (lf 15101321431) (lf 15101321431)) (node (lf 13872496543863466033208) (lf 1130538761970434152) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 1098956382189174798) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1008900885470511148) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 12080611380) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 954868682440998976) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 134148203790374) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 1008918477656555596) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 8264898036627138740254) (lf 16309199059) (lf 16309199059)) (node (lf 1080994217999302828) (lf 137998104838156) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10134659219) (lf 774708755769425936) (lf 1062968266563715152) (lf 10134659219)) (node (lf 66524816023605) (lf 6346436645261274316816) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426865737) (lf 810740299956912168) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727329169461) (lf 138004682096678) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 123158188507280) (lf 16107044931) (lf 123158188507280) (lf 123158188507280)) (node (lf 4362575929) (lf 1143993478646038544) (lf 4362575929) (lf 4362575929)) (node (lf 141302345490649) (lf 810743598760230958) (lf 141302345490649) (lf 141302345490649)) (node (lf 14093884496544902529118) (lf 1152998479547695112) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 82468070014998) (lf 13221666949)) (node (lf 130303739076749) (lf 963865983540813870) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 131954281152576) (lf 1925323) (lf 1925323)) (node (lf 108807751488355205353373736) (lf 963880279473832008) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11610988677) (lf 3211625) (lf 1062950674377605176) (lf 11610988677)) (node (lf 64324987297813) (lf 1144030866671910996) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 7822203200455068467230) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718443) (lf 1130531059349127182) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295670933) (lf 1008895936393117712) (lf 140753863868496) (lf 14295670933)) (node (lf 516123) (lf 8855211853688846254096) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 900812292772921384) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440148023) (lf 138001863278660) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517145063557) (lf 819741998096760862) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042086981) (lf 94569274638376) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 9371864819434403758126) (lf 1892581) (lf 1892581)) (node (lf 141304358772929) (lf 74772159709192) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 1098968476816818212) (lf 10134610055)) (node (lf 61026049777679) (lf 107214464286772) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 13691191372) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133265261412394) (lf 1008922873085821012) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96216999387271) (lf 3342709) (lf 972885277557702724) (lf 96216999387271)) (node (lf 9002857885867424759956) (lf 13087244408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 954849990743326750) (lf 1761367) (lf 1761367)) (node (lf 7584194665) (lf 1130538756333289492) (lf 7584194665) (lf 7584194665))) (node (node (lf 118209782210711) (lf 13087604776) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389140541) (lf 7084369458605781860368) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1008898683561574440) (lf 6241820749) (lf 6241820749)) (node (lf 1144050111280365750) (lf 138003205521488) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88859811120685952352403462) (lf 107212987924510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 100067101294636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 9371810779537410097204) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 140746615734280) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 140746615816200) (lf 155653)) (node (lf 57727112241189) (lf 810740302842593320) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504451858498) (lf 117659287601196) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 8265096207105371308084) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605864921497911300) (lf 3293511) (lf 9076626836764408348708) (lf 79791760605864921497911300)) (node (lf 1071961176664260750) (lf 918841538581725238) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 131955623329876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 9371954913417183887446) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 3342711) (lf 1062957271447371844) (lf 96217938911371)) (node (lf 31339772796951) (lf 92368640737296) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003799) (lf 1144001175227400222) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419363565) (lf 137998776188950) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870385950048390) (lf 11678277678) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 9371765723749927010320) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 92367299215400) (lf 1843421) (lf 1843421)) (node (lf 66528440393833) (lf 138005219033168) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1597575) (lf 3277079) (lf 1062926485121794060) (lf 1597575)) (node (lf 128105521160357) (lf 810742501865848876) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852101) (lf 11677958190) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 8855401025763917086774) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900812294115631236) (lf 3359063) (lf 9076861023945032040484) (lf 900812294115631236)) (node (lf 7583834157) (lf 1144021520621748288) (lf 7583834157) (lf 7583834157)) (node (lf 62128917192777) (lf 1015928) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 1130522262853320712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435957261) (lf 3408255) (lf 130849266335814) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 6346391609265000529936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568621101206) (lf 7084333443002902364200) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16577880243) (lf 1130534359360454692) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552427150) (lf 13691805772) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575607) (lf 918813497142902800) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 954857687324721196) (lf 14967038111) (lf 14967038111)) (node (lf 1007723) (lf 140754334613612) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 9076861011850404134926) (lf 4630683653)) (node (lf 15772016811) (lf 94568939749420) (lf 15772016811) (lf 15772016811)) (node (lf 127556839309448) (lf 117659958689846) (lf 127556839309448) (lf 127556839309448)) (node (lf 135255904026855) (lf 8855446067257749012544) (lf 135255904026855) (lf 135255904026855))) (node (node (lf 9731940491) (lf 3490145) (lf 140751984590886) (lf 9731940491)) (node (lf 12282388627) (lf 112163273244748) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 6420241643651337650206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13503584177088541573222) (lf 1130531059214909452) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 945853788350218387) (lf 819744752043212816) (lf 1062977062656868432) (lf 945853788350218387)) (node (lf 11511308769138242404392) (lf 7527028265980833103888) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 119311441764553) (lf 819747499211669544) (lf 119311441764553) (lf 119311441764553)) (node (lf 134706416615604) (lf 138001057890360) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1351843) (lf 1597560) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 100066161770526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821469) (lf 819750797746552878) (lf 17248821469) (lf 17248821469)) (node (lf 141304358953199) (lf 675614715594063880) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1153040261929697302) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 1144009973803499566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 116561655005256) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 954875279510765644) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 3195245) (lf 8560262128882793775160) (lf 1171471)) (node (lf 99517816152213) (lf 117660831383638) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 9371756724247253647390) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040911023) (lf 1130485979774369812) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371463) (lf 79172890812432) (lf 1153055659521900632) (lf 47830836371463)) (node (lf 1548459) (lf 7527055287578597376016) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 8855355982071061905448) (lf 1827027) (lf 1827027)) (node (lf 113039213253971786519593014) (lf 1130537660042870852) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 6641602578041397330052) (lf 900827138461597726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 109962437656616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1008901982096457774) (lf 1925351) (lf 1925351)) (node (lf 1157564758318907584) (lf 828737103596027912) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 548871) (lf 3244301) (lf 9076861008551869251592) (lf 548871)) (node (lf 31338833174537) (lf 900827139132686376) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504384708614) (lf 11543740460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1144013269855338548) (lf 6778560549) (lf 6778560549))) (node (node (lf 92918464454791) (lf 3342667) (lf 7969876235535350530084) (lf 92918464454791)) (node (lf 3154485265) (lf 107214598504502) (lf 3154485265) (lf 3154485265)) (node (lf 15973728458) (lf 123159664394326) (lf 15973728458) (lf 15973728458)) (node (lf 62129722712141) (lf 123153624793184) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10671480967) (lf 3539321) (lf 8560262135479863541828) (lf 10671480967)) (node (lf 65424633258007) (lf 100065222246416) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 6715389554328785485864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153054011731837160) (lf 1130534358420930582) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1548437) (lf 12080144436) (lf 1548437) (lf 1548437)) (node (lf 1548461) (lf 864770301345923088) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 7379481350381815316524) (lf 1826911) (lf 1826911)) (node (lf 66528440295481) (lf 1130534362850115672) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1335443) (lf 3408159) (lf 9076861010750892507148) (lf 1335443)) (node (lf 127555698237604) (lf 864785697394393132) (lf 127555698237604) (lf 127555698237604)) (node (lf 48933166948361) (lf 109963242962996) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 1008906380142968886) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3178841) (lf 1044936275599491110) (lf 9597722763)) (node (lf 7583637521) (lf 1080973874818842696) (lf 7583637521) (lf 7583637521)) (node (lf 12396716473473078755400) (lf 6420223629252828135454) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057627309) (lf 1130537656016338952) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956877) (lf 10939924496) (lf 140751984590918) (lf 9731956877)) (node (lf 1515577) (lf 7084261372214724771856) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 8264925063722461151272) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306159701) (lf 138001057775654) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12953313425) (lf 14362001475) (lf 12953313425) (lf 12953313425)) (node (lf 12819292335) (lf 954842293893496848) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 8855446056262632734764) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 1130538762775740532) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 828743700665794580) (lf 10000343173)) (node (lf 7315234853) (lf 810743601377476654) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 12214829110) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 7822338331533634011208) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13758472331) (lf 3195235) (lf 140753863868454) (lf 13758472331)) (node (lf 1482805) (lf 1144026468625399884) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 7822194193255813709854) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194347) (lf 1130538755796418572) (lf 16175194347) (lf 16175194347))) (node (node (lf 1243039680132456466) (lf 918823943845543952) (lf 1071986461069115472) (lf 1243039680132456466)) (node (lf 106115288703145) (lf 756683910557270032) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311374647496) (lf 8265006128515753967656) (lf 119311374647496) (lf 119311374647496)) (node (lf 134705476960436) (lf 1130531062167699512) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 55528894275589) (lf 17046986878) (lf 55528894275589) (lf 55528894275589)) (node (lf 614467) (lf 116558836432926) (lf 614467) (lf 614467)) (node (lf 876645) (lf 7822284274044454305838) (lf 876645) (lf 876645)) (node (lf 9445881521099734106334) (lf 738665111048454152) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 1153052356557783062) (lf 2617368583)) (node (lf 3154468879) (lf 918833290969448500) (lf 3154468879) (lf 3154468879)) (node (lf 100344827939109294114947140) (lf 13422755912) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461608) (lf 1080976068808933452) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 25840603750407) (lf 3211631) (lf 1153049060304551992) (lf 25840603750407)) (node (lf 101716973625493) (lf 123156242038880) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 7896071241543333707806) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 1130511268542185492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777044238822162438) (lf 107212048400400) (lf 1153056760107286632) (lf 10256777044238822162438)) (node (lf 2056383) (lf 9371729694952907980816) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 8855392010868080934952) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 138003205521478) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113556504708) (lf 963857187447791646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 123156577386536) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 7896026217641687826484) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 882780298453483528) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3211535) (lf 1153003977374351372) (lf 1106053)) (node (lf 2751766537) (lf 954870334661230632) (lf 2751766537) (lf 2751766537)) (node (lf 57729259987013) (lf 105564793733166) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 9371810780636921724982) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 3490125) (lf 1044925280483409956) (lf 110510650499205)) (node (lf 7583686697) (lf 900827140743299136) (lf 7583686697) (lf 7583686697)) (node (lf 15973728398) (lf 139652339056726) (lf 15973728398) (lf 15973728398)) (node (lf 68727060930637) (lf 1130484879457419272) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 3391869) (lf 9076770969544670511172) (lf 1187857)) (node (lf 135802102669491) (lf 116557896908816) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881943) (lf 7822194198753371848744) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753663525096) (lf 137999715450916) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1302559) (lf 12886237248) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 7822320286348798918672) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 7896071249239915102252) (lf 8523604055) (lf 8523604055)) (node (lf 66528305946681) (lf 1130533264412213352) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 872488965) (lf 3178789) (lf 140747018125326) (lf 872488965)) (node (lf 1044936279962452104) (lf 918841537910636588) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 123157382692916) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 918839885421969472) (lf 7449927719) (lf 7449927719))) (node (node (lf 909820592747806859) (lf 3440987) (lf 972885277557686310) (lf 909820592747806859)) (node (lf 11216124835161132302352) (lf 1144024267454660680) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1728595) (lf 7527028273677414498334) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 1130484879725854732) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 878288798419763216) (lf 140753863868486) (lf 1204243)) (node (lf 66524816023607) (lf 711647914015047696) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882121) (lf 9371729708147047514152) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867061) (lf 138003205521446) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1843345) (lf 15033983072) (lf 1843345) (lf 1843345)) (node (lf 17114325167) (lf 1080943083460100112) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348688) (lf 7084360467899201519662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 114852565098911132447113276) (lf 630578719991365640) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 1153051256911921172) (lf 11074117765)) (node (lf 130303739125925) (lf 918829992434565166) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 116561118134336) (lf 1679563) (lf 1679563)) (node (lf 108807456308923179341512744) (lf 9371864833728054919240) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11611021453) (lf 3457381) (lf 1098979471933358136) (lf 11611021453)) (node (lf 31339638464533) (lf 116561319755860) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 6715398556030482104350) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 1130511268139532302) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136283283) (lf 954870333050617872) (lf 1099009158747635792) (lf 117110136283283)) (node (lf 516157) (lf 7084324422609508073488) (lf 516157) (lf 516157)) (node (lf 761939) (lf 8265042157312772997160) (lf 761939) (lf 761939)) (node (lf 66528440377399) (lf 1130538758749208632) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 99517413531813) (lf 878297595452440606) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 10604183582) (lf 1728707) (lf 1728707)) (node (lf 876611) (lf 7527172397661583638574) (lf 876611) (lf 876611)) (node (lf 9408965512754617893054) (lf 1153011673687425032) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 90165322498084) (lf 4765048839)) (node (lf 4228243471) (lf 963869282075697204) (lf 4228243471) (lf 4228243471)) (node (lf 112713566560397) (lf 117661435084876) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 8855401042256591503444) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365067) (lf 3342703) (lf 1153055657374416952) (lf 87420906365067)) (node (lf 134702322458773) (lf 131949717749827) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 918821193724297246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584211049) (lf 1130533258775068692) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782145171) (lf 13087522846) (lf 1153056760912593012) (lf 118209782145171)) (node (lf 1126004373065187498) (lf 810727105817378832) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321749) (lf 963862687287787560) (lf 6510321749) (lf 6510321749)) (node (lf 140204310192311) (lf 138005084799046) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120685952419553314) (lf 1080971123556745246) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907571875973) (lf 139649252048936) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 7822284277342989189172) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 74772159971336) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 76971183226892) (lf 1597573)) (node (lf 3825541129) (lf 107213659013160) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453641) (lf 117659421818926) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 9371846809433940754486) (lf 15906676901) (lf 15906676901))) (node (node (lf 900799099506311300) (lf 3293521) (lf 1107975676206120996) (lf 900799099506311300)) (node (lf 4362444841) (lf 1080969474624847936) (lf 4362444841) (lf 4362444841)) (node (lf 44535388905489) (lf 139653010145376) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792233005) (lf 1130504670667014152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 3506557) (lf 1153051260133146692) (lf 44531361898505)) (node (lf 135801968418967) (lf 9664659472) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568621101266) (lf 774711502937882664) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577896691) (lf 137999715794980) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 13423370312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 7822338300747308433424) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 8265060173910305767468) (lf 1843423) (lf 1843423)) (node (lf 13872496543862660726840) (lf 140754334580840) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 972855590743834638) (lf 1409392645)) (node (lf 11745468587) (lf 1080958479508570156) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 139650057355316) (lf 128106595131529) (lf 128106595131529)) (node (lf 108203214782563847118569510) (lf 8855401031261475225664) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9887797105876965343236) (lf 3375457) (lf 118753162035238) (lf 9887797105876965343236)) (node (lf 92487031301390908245950482) (lf 1008918479804039244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916691) (lf 8855193846986918133790) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 1130504670935449612) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 878296495001272336) (lf 1071975465952673872) (lf 12013707411)) (node (lf 66524279119913) (lf 6641584550441164013584) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769417) (lf 810740300225347624) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434528969722038816768052) (lf 138005084799014) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 303139) (lf 16107724912) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 92369580261406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321433) (lf 7084369475098456277038) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544902529086) (lf 639585919246123016) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 1153029266813255702) (lf 13221798021)) (node (lf 846771849111306380) (lf 1008901984982138926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663115) (lf 12885884992) (lf 1663115) (lf 1663115)) (node (lf 132506789404873) (lf 109959485259848) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758472325) (lf 3260777) (lf 1071957873766563896) (lf 13758472325)) (node (lf 93091568025198314593337380) (lf 1008923970718318659) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 7895990176750040891422) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485231) (lf 1130534357884059662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087049461892) (lf 1080953530431176720) (lf 140753998102608) (lf 954862087049461892)) (node (lf 1007679) (lf 9371720687753653223440) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 9371846801737359360040) (lf 1827037) (lf 1827037)) (node (lf 69826975260759) (lf 1130522266879852612) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229469349) (lf 878301993499017246) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412128261) (lf 95668786282536) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 8855392014166615818286) (lf 1925349) (lf 1925349)) (node (lf 141303419248833) (lf 972852292208607240) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 82472902656135) (lf 3162439) (lf 140748494520356) (lf 82472902656135)) (node (lf 131403384971407) (lf 1144013272338382900) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464516) (lf 13691224140) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 1080980467123880020) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 3228023) (lf 1044942872669372484) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 139651063988344) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 8855401012569777553438) (lf 48934106587159) (lf 48934106587159)) (node (lf 7584194641) (lf 140754333892628) (lf 7584194641) (lf 7584194641))) (node (node (lf 118209782145159) (lf 11544059948) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 7379517363785671557136) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1008898683830009896) (lf 8389369941) (lf 8389369941)) (node (lf 1144050111280234678) (lf 138004279394384) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1384489) (lf 1144021518340046878) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 105564659515436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 900818889574252596) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 972852292208951304) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 8560262102494514708488) (lf 286725)) (node (lf 3825541159) (lf 819747502097350696) (lf 3825541159) (lf 3825541159)) (node (lf 12027664485213765386246) (lf 123156845821996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 954862085102796852) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152082650513412) (lf 3342663) (lf 1153022670682914852) (lf 9740205152082650513412)) (node (lf 130854635823246) (lf 963877534855512118) (lf 130854635823246) (lf 130854635823246)) (node (lf 1062970472097415308) (lf 14228062292) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234301610) (lf 1080981566635507798) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 3424633) (lf 1071964470836330564) (lf 10671480971)) (node (lf 31339772698647) (lf 94567664025616) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1144001175227432990) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363561) (lf 137998776270870) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870386419851398) (lf 11677491246) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581245) (lf 7379562399781945344016) (lf 1581245) (lf 1581245)) (node (lf 14832804045) (lf 1144006672785539112) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393817) (lf 17181925456) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1204363) (lf 3293463) (lf 1071933684510752780) (lf 1204363)) (node (lf 128104447385737) (lf 878300894926897196) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 139649654702126) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 963870383869182006) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3408215) (lf 1153056755543883812) (lf 1138699)) (node (lf 7583670289) (lf 918844286085726280) (lf 7583670289) (lf 7583670289)) (node (lf 53331750363153) (lf 17046683768) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307900154029) (lf 1130531058946473992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435957257) (lf 3441023) (lf 134148203872326) (lf 5435957257)) (node (lf 1107986675685277846) (lf 6420178585559972954128) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1108007568553951382) (lf 7379481348182792060968) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16309182643) (lf 1130537657895387172) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302673) (lf 14228414548) (lf 1302673) (lf 1302673)) (node (lf 12953575599) (lf 9371864802941729341456) (lf 12953575599) (lf 12953575599)) (node (lf 2089183) (lf 963864886311043116) (lf 2089183) (lf 2089183)) (node (lf 2089211) (lf 1130537662861443182) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 9076897040647423164430) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 107213927448620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 123157516910646) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1908841) (lf 105561438748736) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3514795) (lf 140753058463782) (lf 95117487743115)) (node (lf 16308953267) (lf 112161125793868) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 6715389548831227346974) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567834670) (lf 1130533258238197772) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1220629) (lf 864780748316999696) (lf 1099005860212703312) (lf 1220629)) (node (lf 106115288719541) (lf 7895963147455695224848) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 819747499480105000) (lf 123709622509769) (lf 123709622509769)) (node (lf 134706416484532) (lf 138001057972280) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1400995) (lf 1335420) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 105563719991326) (lf 1597507) (lf 1597507)) (node (lf 17248821465) (lf 819750798014988334) (lf 17248821465) (lf 17248821465)) (node (lf 141304358953183) (lf 7969669054559328321544) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 1153049058022850582) (lf 2617319431)) (node (lf 1062952877763625100) (lf 1144021519413788718) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 117661166649416) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474212521) (lf 963882478765523020) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 17043571204107) (lf 3244397) (lf 8781623057767711047736) (lf 17043571204107)) (node (lf 134702322573477) (lf 117660831416406) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 7084369466302363254814) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718383) (lf 1130493676355878932) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 107212048367632) (lf 1153056759033544792) (lf 47832447049751)) (node (lf 2056381) (lf 8855220860888101011472) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 918826691014000680) (lf 1827019) (lf 1827019)) (node (lf 113038991888536552793096246) (lf 1130538759554515012) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8412526040113757855906) (lf 918821190502998046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 112161460944936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1080959576134516782) (lf 1990887) (lf 1990887)) (node (lf 1157564758318907584) (lf 7969822176946659196936) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 1153056753664835592) (lf 155659)) (node (lf 57728185999399) (lf 918826688060915747) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 139649520484396) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304034852) (lf 7527136373262611120182) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 110510650499207) (lf 3375437) (lf 90165322760228) (lf 110510650499207)) (node (lf 7583686701) (lf 107214598537270) (lf 7583686701) (lf 7583686701)) (node (lf 14899822734) (lf 131955757547606) (lf 14899822734) (lf 14899822734)) (node (lf 68726792478797) (lf 1144037459111116896) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222791) (lf 3187075) (lf 8707836088069808390212) (lf 11745222791)) (node (lf 65424633159703) (lf 105562780467216) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 7084324435803647606824) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 1130537656955863062) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1810581) (lf 12214255651) (lf 1810581) (lf 1810581)) (node (lf 1564735) (lf 864770301614358544) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 8264925065921484406828) (lf 6510338135) (lf 6510338135)) (node (lf 66528440164409) (lf 1130537661385048152) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1597587) (lf 3440927) (lf 738668409583337486) (lf 1597587)) (node (lf 127554691563656) (lf 878307491996762156) (lf 127554691563656) (lf 127554691563656)) (node (lf 57729259970569) (lf 112162266251316) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 9371954895824997842998) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3342681) (lf 1098979471933243430) (lf 11476770955)) (node (lf 7583834129) (lf 109962102505544) (lf 7583834129) (lf 7583834129)) (node (lf 12396644407632368042000) (lf 6641584558137745408030) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130307497500845) (lf 1130538755527983112) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731956873) (lf 9664225296) (lf 140753058463814) (lf 9731956873)) (node (lf 35737953558581) (lf 7526983229984559317008) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 8855220874082240544808) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329415253) (lf 138001863180326) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15100797073) (lf 14362894422) (lf 15100797073) (lf 15100797073)) (node (lf 12819292319) (lf 954842294161932304) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 1008900882584829996) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347516) (lf 140754334679156) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 972858889278717972) (lf 11074084997)) (node (lf 7315234829) (lf 819750800632234030) (lf 7315234829) (lf 7315234829)) (node (lf 7181279307) (lf 139650191573046) (lf 7181279307) (lf 7181279307)) (node (lf 66527500509225) (lf 8855355999663247949896) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552835723) (lf 3228003) (lf 7969876246530466807864) (lf 112711552835723)) (node (lf 64325255864371) (lf 963886881576763476) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610133) (lf 7895981169550786134046) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192090799) (lf 140754333827084) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981059645083369476) (lf 918813493921603600) (lf 1099008059235991632) (lf 10182981059645083369476)) (node (lf 105565532897460) (lf 9371702673355143708688) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687688) (lf 7527172394363048755240) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 1130533261190987832) (lf 2023543) (lf 2023543))) (node (node (lf 88255274378863047984037892) (lf 17046683715) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 117658348077086) (lf 680003) (lf 680003)) (node (lf 827459) (lf 8265006131814288850990) (lf 827459) (lf 827459)) (node (lf 9445881521099734106302) (lf 7969732104954111623176) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 1153055655092715542) (lf 4764852231)) (node (lf 4228243495) (lf 918833285130903604) (lf 4228243495) (lf 4228243495)) (node (lf 100344237589254090412032012) (lf 13422788680) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 1080976069077368908) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81604190059559036492267526) (lf 3244399) (lf 9003074058645175894072) (lf 81604190059559036492267526)) (node (lf 134702591025317) (lf 123156242071648) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 864777997927317534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946257) (lf 137998641971220) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10256777044239291965446) (lf 1144021517400522768) (lf 9076870070726705397868) (lf 10256777044239291965446)) (node (lf 1466539) (lf 7084360451406527102992) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 954855488033030184) (lf 2056395) (lf 2056395)) (node (lf 135805995245751) (lf 138004279394374) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239724216359) (lf 963877533244899358) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 131952670539816) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 8855256909476329340980) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 882780299124572168) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 738667310071709708) (lf 1138821)) (node (lf 7046766629) (lf 1080971124227833896) (lf 7046766629) (lf 7046766629)) (node (lf 40136939708425) (lf 109962840309806) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 7896107283534492270646) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111941) (lf 3178833) (lf 1062939679261327396) (lf 110512261111941)) (node (lf 4362461201) (lf 918841539252813888) (lf 4362461201) (lf 4362461201)) (node (lf 130856783528078) (lf 131956428636256) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727060930605) (lf 1130485978969063432) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9346855575561) (lf 3416479) (lf 1153040265016705092) (lf 9346855575561)) (node (lf 105015777091735) (lf 117657408552976) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 7895981175048344272936) (lf 135804250415255) (lf 135804250415255)) (node (lf 1990771) (lf 1130504672546062372) (lf 1990771) (lf 1990771))) (node (node (lf 10551960965571011592206) (lf 12885450816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 8855337954478412857360) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 8265006130714777223212) (lf 6376054815) (lf 6376054815)) (node (lf 66527500640313) (lf 1130534363923857512) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 9002839848374808018958) (lf 1409359877)) (node (lf 1400875) (lf 954870334929666092) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 131953475846196) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 7896161332227578953792) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3490139) (lf 5369282598) (lf 1155085)) (node (lf 11216124835160998084624) (lf 1144024269602144328) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 5839167571) (lf 7822176178857304195102) (lf 5839167571) (lf 5839167571)) (node (lf 1080994218401956012) (lf 1130485979237498892) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1543675923) (lf 756694357259911184) (lf 140753998102598) (lf 1543675923)) (node (lf 66524279136297) (lf 711647914283483152) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287332425) (lf 7379508369780556333096) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528305913909) (lf 138004279394342) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1843393) (lf 16107044899) (lf 1843393) (lf 1843393)) (node (lf 17114325151) (lf 1080943083728535568) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 7527082325669036064814) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 7969624018563054534664) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 738672807629848598) (lf 13221601413)) (node (lf 130303739125901) (lf 918841538044854318) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 117660629778496) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 954873080219074632) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13758505101) (lf 3424615) (lf 972878680488017976) (lf 13758505101)) (node (lf 64325255864357) (lf 116556554731587) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 7379481342685233922078) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 137998239318030) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147925125) (lf 963849490866397200) (lf 140753461166160) (lf 12147925125)) (node (lf 499739) (lf 7379472327789397770256) (lf 499739) (lf 499739)) (node (lf 778315) (lf 8855337967672552390696) (lf 778315) (lf 778315)) (node (lf 69827109511255) (lf 140754334187576) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 95119098552453) (lf 810734798842003486) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 10604216350) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 8855355985369596788782) (lf 942147) (lf 942147)) (node (lf 141304358904033) (lf 828737101985267720) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 972867685371396132) (lf 9597689991)) (node (lf 7449468943) (lf 963877534721294388) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 123158993305676) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 963886876812034132) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 3457393) (lf 1153056756886061112) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 131954482577520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 9371864810638310735902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211025) (lf 1130534358286712852) (lf 7584211025) (lf 7584211025))) (node (node (lf 100615985488007) (lf 11275624488) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 810727106085814288) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 9371909852132142661672) (lf 6510321741) (lf 6510321741)) (node (lf 135805189939383) (lf 138005219033158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811084653856798556166) (lf 86869472206878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 95669054717996) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 864790092555223092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375365) (lf 972852292208869384) (lf 3375365) (lf 3375365))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 972854491232124940) (lf 1138823)) (node (lf 7046897705) (lf 1144006675268616232) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745223) (lf 123156980039726) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 8855355989767643299894) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 3375445) (lf 140748494864420) (lf 7379454313395251101828)) (node (lf 3020234769) (lf 1080971125838446656) (lf 3020234769) (lf 3020234769)) (node (lf 62128917192781) (lf 16107110512) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630630956) (lf 1130511267736879112) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435957263) (lf 3539325) (lf 118753162035270) (lf 5435957263)) (node (lf 135802505322647) (lf 9664692240) (lf 135802505322647) (lf 135802505322647)) (node (lf 999917878962176150) (lf 9371720700947792756776) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16443662547) (lf 1130522264732368932) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546511) (lf 13690830883) (lf 10671546511) (lf 10671546511)) (node (lf 4228243487) (lf 7896125277042280857616) (lf 4228243487) (lf 4228243487)) (node (lf 17114603743) (lf 918828890037256236) (lf 17114603743) (lf 17114603743)) (node (lf 13872496542763149099064) (lf 1130534364192292972) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 1098956382189256718) (lf 2483134469)) (node (lf 11611234443) (lf 1080971124496269356) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 105565330604086) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 963875881427320896) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 129749620490278) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 1080976068271767619) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 756691606870229022) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574827) (lf 1130511268005314572) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161191059) (lf 783715955024183312) (lf 1098997064119550032) (lf 14161191059)) (node (lf 66524816023593) (lf 6715371526736136437776) (lf 66524816023593) (lf 66524816023593)) (node (lf 12691900407449987498068) (lf 7379517376979811090472) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 134706483601589) (lf 138005219033126) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 319523) (lf 983075) (lf 319523) (lf 319523)) (node (lf 12953575609) (lf 94568603549726) (lf 12953575609) (lf 12953575609)) (node (lf 17248821471) (lf 7527091332868290822190) (lf 17248821471) (lf 17248821471)) (node (lf 14093884496544902398014) (lf 7969633025762309292040) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 140747555258390) (lf 7231862348606289805445)) (node (lf 1062952877763674276) (lf 95668451344430) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 12885917760) (lf 15772246155) (lf 15772246155)) (node (lf 132506789404841) (lf 1144024264971583560) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552835717) (lf 3309929) (lf 1098979471933440056) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 1080981565829988419) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 7527082316872943042590) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040943791) (lf 1130537656418992142) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 1080943082922860560) (lf 1153049062452035672) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 6641611572038928285712) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 7822338313941447966760) (lf 1810643) (lf 1810643)) (node (lf 69826975260727) (lf 1130531062973005892) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413499013) (lf 864780749256523806) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505150469) (lf 98967321215016) (lf 55530505150469) (lf 55530505150469)) (node (lf 1990885) (lf 954858786836348974) (lf 1990885) (lf 1990885)) (node (lf 141304291786976) (lf 1044909887320277000) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1122313) (lf 3211591) (lf 828752496758816804) (lf 1122313)) (node (lf 104465350082702) (lf 1144021519816441908) (lf 104465350082702) (lf 104465350082702)) (node (lf 990904631520952460) (lf 139651667968076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726091) (lf 9372026969911710318676) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 3252619) (lf 140750642266180) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 139648916504700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 963857189998084126) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161873) (lf 137998775926806) (lf 7584161873) (lf 7584161873))) (node (node (lf 819742003734659206) (lf 11543273516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107765) (lf 7527091316375616405520) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1080956277599633448) (lf 8389369933) (lf 8389369933)) (node (lf 1112522164304265398) (lf 138004547862608) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 2751782949) (lf 774711505823563816) (lf 2751782949) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 109962706092076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 8265060178308352278580) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 1044909887320621064) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p39832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102c27d84ff03064c3618d909ca61709cc0fb53098bda1d0a983c3c90c12132c1f3530590fa243c4019303810e4bbe01b92ef2603062c82552ff90124bf6431888724fd4bee16c814e8a4b1f1484f44078796101a291c5230aca149297cc71d0c3e17da97bc4cd07cd4bd630f84e524ad46461e89190a5e700ec04352f1861e4b32977c039006a405a441d2c711054bb631b850708154bae95e806911be021c974c8bb100d0ca603c80a0864f0c9c1b48328a5cf012c0959298a5cb12e427a52e38c2619ba970c06b0152004a96fc74305861aea966c1bf25994b760c281830032040404e52db837e0c2410781f924da196296cc1bf04e207dc07792d790824b5647f8816a5a7006400a817ea5a306fc10681f7259f49e404352cd8c5e01c40fc52cb837e04dc18381f9259305b442192c791e22092962c229060310fc05242fd86020d8c17e52c383121e8c2c883a30f7e460c0cc51cd8b4214723a6c5a70daa1f320c3c3b52399060e0c3802103050ce619c8c39067e30aa3a3c455091d1aee3a685df0e8d1ade35d85dd0d6d4b062c184869097246c47c884a9c771cd439b8e3aa57f125424680b302254af6316865689bf137c2b852bb8e3a1d1295cc71d256f187c3a252b582e2050417f834e86330c6418a8374a55b02e481252a3875a0c828a3d2a3255a451c89c52b382760602958c5db255f177437452ada54643628a3c795228d4aae43188e0a553186c8d752a790fa49fa952c62d0c5e42da951d2a3227e1e4c86b52a38f2e1e4486f52a18e3a4a3a94fc13b02b94a760ad82faa53702b40895299815a038a94bc7a70fc51df63be85e70f0147561d391d4a52b24ac430c35f10de2182949c92710af242442b52918eb61d5c627528f8c861f143bd528d87a2177c26184030b12054c279528b838e08fc01852898f8a1ba2943c63700d249fc9328088a4d301a49345285861207e2941c0230bed4a0631d927f8796102293ec3cb00ea102a93dc2bf06e949e64368802a4ab107492a52778b3a123a7dcc07724752dde09281271f712dce93b8b770e662dca93bc7350e6e2eba93ac4dd24ad20de042883724e7244440252718caa49be0fb926d90da236244ec8bb1139498e487884ca4ab49549318084a4d7492c44b526987961024933c08524cb21f4931c90f1005498621a841b1d41497e11e827ea4bb3d4c16a8ef8a4b7135448c88a39212228a92cc6e70226123a92bc3d1087601442005255879606fc41e887d03f21d6c2055253887219aa48ac63f0cd91fe648a87f9117e16ca483c9190f361fee3fd8906a4a315e43d6524f87920f92202c3cb0809493641a924b921e21f2924c3091a7d073e0de81ce8f5f1e843d7524780f20272922c21d16091eb63d087aca4872c5c5868167160548fe3d4923ea4830f242ff842707c948fe38f8570a47b17fc215865686870d0c41e890f10b148ee11e80b1022548e62d583b70fa548de2c383eb08fd48d63d385a30eea1f42919c3810d3a1eca918c8c5118e21aa917c59f0f4e1f6c916c3ab0fa5143628691bf105d48ae0e2804f0c420bbc11181ea814b029400a80a2a453016c1fe47ef80261fbc3f652278a3215c2912c5b50f82488e49088bca4430ed43ea521f8c2a0fea90ec6f50c52196290dc601039d48662c281baa3df003400091eea42f0b1c1ba52158b0e120a909c2bf064548460cf92110225452602d815ca1c3452486b90d90f1643828a4d21322721e3c8a452138f2e1e348a05211804e0602907c90f11b1483643983e6a41704ec0c247d58f4e1f5242dc8f110b548261e881c500ba00c2903c4b90ae1481630d84770805480e2c38570a40308f412e51ff92222072475c90f11d547f676e8570a3f7188c02e83fea3f322ec43c51f7833e05fc0138112a3eb244441b51f38e3a1dfa8f8c13d06e920ee09d805905ea05723fac7f51075472e8e583e6a3df17fc32b91b507cd47b616c8e06a38315c41b381929057470441551eb8b0647428eed1dd105547a635e8284900320ac40091e7917a16d28f2c14102fd478e09d817ea3c306ac5e351df82220a128eec9231179476e0ac8153006147662f68744a3af04448eac23d0509474e2c384f0a3a3115423f51cfa38616d28e6c7a70b4e1b9c3e9480d91fe203240fc81f029d472e0a7887711e2207a473c8ff11cd472638e8742a38f160c23f51c5922221ca452c8bd124622928e1d189117d470649189129157231c45551bf8ff622a28decbd9237706a463051b990f222ec41c51b7870a468a3e7c7a70f9d46d6439891111b546ce3cf83090f3146c639a837f0f6146be33e86b2a35b214c4848918a35708f414051a98c8219aa339c5db0ef519c633885db0ce523de321877a8ffb1ff447b51a79242244a8d2c1c703920dd28d1c23d04c5465e8cb8b970546366a8d0d1950779467e0ea838904b946761e983d50ae1466e15f9199847a0e241ba5197854a0abc5ab5195a312219a8c9c6130cd5464630f8400919720d4436c90f10791ffe3ff886c8fd71fac46585d8a31f0ed41d387e0a31b04ec018518b897213ca8c4c9171229461e4329185924620aa8c1c9291063231c4184921924624828c0c38904bd45fe2ec88d9121e232a8bec921124621928bdd0250de2409a8bcc1890b260e540cc45b988ae11f22dbc5b90aa616da8bbc45b0919) (ReplayFast.packedGroup 6 0x13d42af84f8a67301d49ce52e580ea4ce40454b71860e2dc218bc137099a05b42a0882910c622ba0b0d04b20fe426c17e82d91859027e84a93011f9a027c114908f062e10fc21e909321160584992809b00320134025904b202e133458a930d162e4b9425c861309e215742c3851d1626190423593770cd94c3627d84ff261a0612992d093212a4c047e68229211e0f2c82b80730a0241d431d840b10fe244440e809b006601348258137099a052a0b0d09526023f34847809f062e10f4845843f212608a409890170082058483a863b00ea06fc1e5812f205e02a4138938506a606b40bf8183026a13ec009840b264a1fca0b0d09526023f34847809f062e10f48458131202e010421f90930796415c039850120ea18ec2058885110222ec47f8845102e18ec0df8073025e40bc3f880a904e203bc0b081faa70b18ec0df8303063607ec84e8847264a4cda18bc229014608a483a8671270a415c050804b202e04bc8178271182e4d8c18b827f050e08f43818bff2747093c84b5363a6c64b4a9c2c22920ea04c480b80a1006601348258137025e40bc3f8c63b00ea06fc1e580a904e24b843f987f10fda218c45d8911110e211440a840b03f6059c077534f87a2100298ed38f08152e1e9aa808b06064e1484e497b8c7601d41e5883f108e24444318873110e102c27d854d269e139c020908a813f41fc847809f0bf225ec5c3843f087a424c8458605212e41d48c7820717e14b5607892d51101463e3c7909f213a1c249db4b87a77641fa4bdc5f920fe41d44bd86610cd210fc21e80992126422c498892d163a1814304878f212e426c84f909d0e3a17dc33e8681213209cc584918f050125ee98e905720ea4ea45c3409fa0fe423c1e593a3013e415c9dc93bb087e10f4849908b20ea25ec80b531fa63e07ea9dbc6410cd925ee1038bf112f625dc3ca878f213e426c84e86130e3a19049db866d0bee21e437587090cea22ec84b88e9049e11ac35053bd8ad6159c28e53bba0ea081c5f253b9a02e41fc1e581fd20ea01d45c38661087e10f433380992126422c58e87950f1e426c84e871d276e21e443888bb121e211443e9340a76f01049dac3e7098e47225c3d017162207f45c393b3825e40ba5c3c63b00ea06fc1e58271015207dc96c883f108e065448888630fda221c20584fb256606048258135007a004a04fd07f211e0f2c0af8073263a41d431d8307013e10fc849850116e3102c44288bb108a081c9aa409fa0fe4ecc04f8b4317322df4026833d067e2dc45c382bf07060bda9d9d07520fe04bc817820704e234fc69393b1a5460eb49d7c36f04fd4eb6925840aa63b01cc83f83cb03fa41d40df863b060e07e44238863110e102c27d8501212610fc98e536990e6244403a9368a747423c9d181fd2757012c098809aa7474eac9d142b583ee0ad4931d26310794eae83a863b00ea06fc83f93a9087e02648498b1d0f1e1e5484e909f21361c749d5935503ee0c0c139928f21314eae31d807525f94ea60988b10a74f012c9d2c13101394d169a29098a6db10f49b653a382622c1299ec045099a04dc1f3816d10e220864878820a6034c0499e53a186161d9a9cfc30703f14e261e8805727114dd627384e926ea422a9ced337271e022a9cdc4550925022e0df808aa6d719dc3505301a6d64c029ccc6150cd94e5e27d877ca72b04dc0b65393897a15c29c8c3cb061e4bb49aa938fa63e22129c6c30326724d529c5c069010d4c06980908ea71311ec1ff447988f211d42b85383833e060a980d0750242405c9c1803726014e1e2d08570a70b145c0c25339a672211a9c1c06726594e0631d83cb06060c6c9aa9057108e1404431888708154cb69969280a6ff134c84d537d87a2185421c805707fe100423c847509ba15c4289937b8b7a153a9bcc63324fd4bf697e8846a6ef4d6484b53758c12426a9b9c4730ae14dc60349336a67b4dac99e490590c624129b7c911119a17629b6c6150cdd4dae1049074a6d321fc940536780d24cec0415285837e019c045c63925090226044800101154d961e4803b07cd4d8e0d68352a6c313ec1818184a6930f449a4535fa6121ac29aec51724154d6e2f686b0a6b31c2484f5357848a0dd2939d27310e54d362a5854f098e10e49a6534980b64d229aac1bf0c7607e29a9c887250241d29a8c52521314d3e26384e7269b0f9c845534b806600ec01b904b2116139c1e88615269310e42005347833e40ba9a2c707213d4d0e13881f6a6830f2c0df863b03f2102c18184fb0efd4cfe442931f03ed4cf6847907500d2022499dc8092673218c4439280a66f0f2c31b84ff08154cd62e3854ea6670c1c3c982d906864b32998c015004a187c2728400a65f4bfc043532d90fa243c4018086846308c45f2532b8a2e4c7698e854ea65347cc84d5327a38a21fa992c863110d4c8e00a8021264313a4178815ca45f1df43bf8643245d4c7e45d8844a63b171c84f531b837e10541e486550dd61bb484c909f263220fc423891110c62334439888707ca102c976868d09f642742ec86430f8a1c5c3bc5319837e07e497881f70606427413493178c861f1494793158bda1ba228ac5fb0cad144628a85110ae14c4e32b9311a4fe4c3e92588d8800f41d4847863b00f640bc0018001000e002413892d903ee06544238863110e)) (q (ReplayFast.packedGroup 6 0x22ec42281f704e64d1204fd08f013e41fc83a9093212a081c31d8075079605bc320909d09fe022c1a2c84710c6221c20642b5825e06ea0b7d07f20ea424c00384211f9a104c84590950c2a103c02882070c7601d40df866b02de40bc13881f7107a243c426931d0dd6001c207909505664d6484b824f274a405a0b7c007081e424c209908b08424c8c7e6400f837e0ad2002c207098e18ec03a83070a020c5c965883f108e20f4421904b1222218c48788f109da202c4578859104a426c0b6816f0f2a001400781950a7e0d142d683b90376045409880bd202d027e04f908e863f0134050414f89ca1532053c6c9108e218c47a40a38c2a25ea04fd0750c7601d40df907f0796001c2079095040e053c7e6809f063e17842f186150c22422c84b80a3205e09c498e81f7107e210448888ff10e6205c47d8b87209604ec0268031014e03c25c3c615211617e4977804507d123ee23592fa8147425418f8611212e185484585e30bc2053c7e6809f20ea41fc1038007081e23ec09d804d01462e1c0188115025620fc053901712220104127846b101602fa47dd095063e184c84d86150bf2027c83a907f040e01d4003840f20964bbc16c9343213a022c38c87890e7b211c39e886311f54d0e28b854d0a9e160427b84bd033e060218fc14f1f9a41d483f82070c7601d40df8007081e0c7c817827103ee210447f8817263a03c405492fa863f053c7e68007081e0c7c09780a2970f01d45c3431f829e3f3404f907520fe081c03a8007081e425478e9323063e4274045884710c6221c097809d0032067c31d807526830f2c0c0933b89f6103218fc6410a2e19ac2a6854f0b020c7c38e872309ed0c7e3bf8779063e1f5c2cf87d3025e1b5c908532380a2052e097809c813f053c7e6907520fe081c31d8075000e103c84a9057060e0c5c41f8911103a052c04f904b014604549ce409f8c26426c30a908b25de011404f414ba0ea01d483f820720ae0c5c4238863110e18ec1e5814b26074274283840c829741d403a907f040e415c18b883d121e21340a78fcd000e103c84a86410cd6052c817827126064c7608c92faa6071bac003840f212a4d641599097049e4bee9d390168297001c207814f1f9a04bc0a5908b259f014404e414ba0ae41fc0a78fcd000e103c83a8075040e0c5c09780a3209604dc31d92cb09f620fc488881d008a1534263814a96e3169c8ce414f800e103c84a807f082e08ac84586150cde19040a7909c92f7139c9a4414f829e217684f85c70aa107ce491885d06bd053e83f84e709ca412c17e909b05b21e2461c409f826e4bea01ec1bf023609c4044927903e5001e04f9095211e2dc4003907500ee40bc138806100f2415c31d81bf04520f2c01e90930a02102c43f8885122222ec439881d108a07ec181830f06a24274166864126da422c0a7904b05e2426c98380410316405a0a7c137099a01140a7403da0ea01dc817827100c201e482b863b037e08a421f92c5022a04c480b803d20964c8c84d92cf12f607ec18183530786427a967c5f90c121fc69ba9257211500f609b803d0fe1001e84a809f260601ec817908f20ea18ec7e68b7100c24c74849807b205e0184104811b000e4b3c98f531da11e4d2c99d931ca67b426433b9096a63f06fc1049342a607415c84790750c760f2c030931f21261404205887d121e200c98153258b3a1722981cfcd04124c0a98fd057211e41d47e68061263e42741049390a63f01848478fcd20ea4d2c31d83cb263e102c43e890f10060824043531f80c2423c5b88fcd20ea415c98f820926494cb638e8778a64b13ec320934b07962f940438439100a2024403908b1222218c45d8873110e21149a093550e3a0c0c0b3909b06a62ef430481b126994c7e9a581fd26594bbe30a861326fe422a5b8d08f25de41d431d907f00f2415c1e58061263e424c2808b70a63f01dc03c843f20ea41fc82b8307205e310413893b1182d4bbe847806120fe3f3483a92ef263d463e280918ea63f0834996531d8236020a980c5cb24fd463e1e5918ea3db184c8e4518f841a18ec98e8317860e4d52051c04d0139027e04f811526023f3484a908f062e08a404d918f26023f3484a809f062e08a408a80a3087a422c9629324862f423c08a907f062e415c8f6809b231f463c83a51eda0fe0c5c82b83cb022a07f483a81bf00ea18ec8c7809d087e10f433386610cd247b498f840b110a22ec422935503ee0c0c138934723c54c7e27d907500ea04ec9c68184a3db41d40fe863b00ea06fc1e5811523da102c44288bb108a4d540fb830304d209c48fb902ea3db424c83f90752672427427d931f23da271464f89c10e3a17dc14d877f0ef2308c18f82450dba0a0298fd339213a01d43ca909b0e3a4e343bf518f8c7601d40df8115002e00640259017023240bc0cf811302fe4a041348303263e221218bc3cb022a01cc99e80a30136463c21f843d009a424c845904b0a020c5a99ec073079604540fe90750c760c1c9aa883f108e2444431881d110e102c27d8501212610fc2a6809d098e00cc026904b026e052a8f6d0932116412c266907f21360bf427a91eca31f0c1c83a4317862e4cf42fc8605231e425a9cec1bf026204bc80b902f015209c403681fb270b4b5c078537781161c643b38905108d13e6026809a89eb) (q (ReplayFast.packedGroup 6 0x48f48da920482c322bc0b04905841e4cca414c16d0ece241441448afa09641fc42c8005211e105484592f521360b6417e800520fe2164847841521164bd484d87931871058683f8005211e18b49a3905702c2422c2ff9075041e4d3484e851726224af432a92fd260a190c4575359a02e00129a6c20f0f1a022c9a5d26d0cad058642c92f5087605829a3d07f2096423c83a8005041e4d1a9a4d30f0ca94d1e002862d079621649c8933d2666427441f88472136244443192f510e6238484585ff008a4c6c1f39097098e4c0a9a2c56b0a4d4d0e2d4934188aa123297bd3510ef9228648b88a0a5b31bb432a5205879217fc97b468d880648149b944eb87964b6226fc4eb09bd19d684d871d09da1d0a1f2c005079217fc1f285d90caa118433a86eb0d1a425c30c86b0a6470f241f35305800a4c149918303213241d4314933f837e07e299ec1bf0c5e4e7a985c30326164d52998cfcd257909ee0df937904f64cfa994c62d25fd4c2e423886326154c8e00287932136427c38e931f8f8a1de298ec7b70ef94c2e4438408a60b00143c99328a60718648e452fb8c5a49fa977c5fd0f224af2970c10900614b66280840aa59306fc98552ab89ce1532454c5090ab622a448488b4a44b18bc98f52218bfe18a437a8654a12b048404250178c5a4c427e6c8d9121e21f42044859a11e3f340348005084618b41e5885908112e1e33f857092f70fac2a548fb90124aac32a48efa5562022472c6e7244122be37a909890b3001421182212609213637d8654903b1b242ec88ed1222233224ac071259511d62c384f288030bf416c8c28868b083403386390f124dda159c5912449027e16c8c38800f14dc6434005813e018484783cb212a0acc7e6807900ee415c83a902f037e18ec002863f0c82426484e827b0a0e0c3c1a2400585663f340029095000e423c114936d2116104c84992c5022a103c3378611212e19c404f8077205e41d403c905700c24d14138863b037e0f2c24a88ef11ea23fc43188811082206420681fb029b059c0794005a11e027c1598fcd20ea18ec03c905700c20f2c84a907f040e0c5c4238863110e0014849814d0c824c0a002c09f20ea01e482b8015004a423c003840f212a104c845861507fe10042308004829b027c030908f05663f3403c905720ea41fc1038317107e244440e909508ea422c30a92f524ae028c84d84c7209604dc16c814c88eb027c1598fcd20ea01e482b907f211e18ec03083cb040e0c5c4238863110e4c0c04f8061211e0acc7e6807920ae41d41038317108e218c47a888700ee40bc138863b212a11d43089097092a426429285df07964cec3bc44958cee1bc43644475813e0acc7e68061211e01e482b9075040e0c5c423886311ea20fc48888cd00ee40bc138863b037e008c01283cb000e103c84a866b08ea1c5c38e909b0c12176484f87070e124cf223ac6eb0bee19d436493448567027c0308015004a423c003840f212a3c7421084172126422c30a80a307fe1004825858709ba0acc313863f0c8241d484c909d037e0824139816f03ee415c420807b11fe40bc40b811b01e202a480b84750a2102f616c878901790ace8478007082e422c2109093013e009400a90950c2a103c20084dd07fe161c051904b00c23c74337866b03fa1bac83a863b092a42740b7905700f640bc138811b263e20f4487884d0566144423a84732746405a24ac09f00c2001c84784212126105c8459095081e1854337866b20ea18ec0fe8025002a100426e83ff0b0e4cc484d83cb092a427a409c91111c912560df86eb08c23c7438387092132425c13986770c0607dc41f88471222218c47288cd11ea1a842ec86c7049e1c5c3db90170ef211d42898570868b0d140fd449188aa15c21a1c4910ace125205ec20d06120d0c045409fa11e001c2079095013e02f4849842108263f34845822900a202823f6c90f102503be47f88ee817b0f2c003840f212a02f411492c5063e0284825803300a2012c845901701de189c31f864120ea426484e82730fda216482b4879849e1814235936a90b304549b1830327391fb60df83cb00e604dc18781fb107e24443f692e1276503be003840f212a19c4375866f0bf2184484b824f08d62e1c43c88bb11d21a8433b9344817b3f3484a8007082e422c051904b017a41d4320909d041205bc82b862700d206fc31f909904e607dc42088ff102e185420788af00ae405c0908859032a067c81780a901dd2166003840f1f9a105c84590950c2a02f483a863f2132028c8258641213a08240b79057115e00643138069037e09cc0fb884710c6221c9a0416f80d204dc29f40bda12a001c7e68417211618541e8840f1e3a05bc05e8121202e015c42c40bd9f9a05bc84a8007081e105c84586150cde41d431d866b0dd607f41e8934b00d222bc00c8057202e23ec817813304e24c7c054800f107e4b641dc8911032a06ec40581810a86487c23080bc91f7006483a863b0796067c9698181060613ec1a29354915f0f4478e885987fe10042c384dd08aa1442403d26305651446288937b0ae105be84a8007081e105c84586150cde41d40fe80a3209601a478e9057026e14fc84e816f02424df480b453f861e141c964935482df01a400384172116425420786150cde19ac83a863b037e07f49a58081100e) (ReplayFast.packedGroup 6 0x72416544c587aa13120f2c1c503c90ffe1e883fe87f70f441fd48478b4e239241ec3b1246920a63d39238904b0f448fd426786de0dac1914005a11e001403a907481eb03d401841f98c5e06fc9a581f884c309841b28266902f158424946cb8db21c3a363c6d90e2519d602292048a4b082c29245cd8cfa1ac22a0c05108810f9631686c7241e4af20b0c61b271105361d6919a800b423c00283e5029a424c20f87970f161e4483f909d2136427c38e90750b9a082c9c0414d829a423c0028161081e105484584e710b905860a6816107ca423c83a867520fe1b2c82b909f254e243c46c80050c5a082c292865521321bac2a093188fe3218c42346cb90b20134002807902764c8484d8785213a0c6c9ae467582c2001431683cb0f261e34107909b213a427c274871d2606425c33a9057267a211c431888711c2102c32a84fb0dda207c84c467582c22164002862d00f204ec28b86c7103e243c84c88d925b1193e10f884c87cf083c99e43e5800a423c1f29093083e21640a6862d0796191c83a8c6d0882193c33a8005083e216431683cb00f204ec98683e68ceb001420f862d079641fc1079339213a3f34002841f257a4bbc2fc86748d8f06fc1e5883d10fa07e49b0840a87cb21640a6908f07ca103c00284152116139c92b861b0aa2425c00286470df6327c204c5c70e290f9683a80050c5a0f2c42c83e51176221420444e1852e308a0b0c859000a17e42ff87f0829b0014847904b02c241d40a6841f09c21e2c3c8909d2136427c38e85cd000a107c31683cb06060c6c82b8501272a220c20545cd800a4a3c84c81bf0c5a0f2c10586f504e614940fb85cd108e218c44388f5081621cc36344e1800a423c0a6841f20ea058431683cb10b21384327d0570a020f9e1f3840a89c3138484e831b000a107c31683cb10b20f9445d8885081613ec3be93510a2b082c0df921d04e649ba270c859000a107c316933707cf221445d83e591be211463681bf04162fc432c81f701320a6c58e414da0ea0584847800521260f94207841521160f9c3278649000a216497a909b213e1e1484e904b2656415c09b814d06064b3442188f1104a05b427d9334829b412c09b80050c5a0f2c28a84e1108e2104421886311fe23c444388f5102e20940a6827321321f1499d877c829b412c09b8859000a18b4365811527660f2c0a6840c8d97001431683cb1052426420686cb10e713ec98e482990b21f14947877d0bbe13ec92b816b0a8606543c0c3c30375138642c805107a206fc00281f704e609c484c902f26324a3c38280770bbe027492b83ff0256138429fc455090514569668c49108623c4412816d09f61df43eb854e87cf001483a83e71159144638c8507061e20a21f3c00510b2424c84783e5082a422c97a909b0bfa01441e8840f02c241d40df904b0c5a07f42889057026e14fc84e851506060f9c817827103ee211c43188e10ca61bd437d9099213e425c3e2861b0efa0ffc38bc5a10e8d0f9e42c805100ee0f9c04e451590b207f4002862d18964b341a5884718ba218c4708653055e4e7458e451190b207f400292f5213617f402883d1037e3c7403c809d07ce40bc13881f7108e218c47086530df6425c30d927524ae0ffc27084730a210f9e097885887cb21640b0909320ea412c002908f0c5a0f2c28a83e520ae1c5c1f3909b0bfa1e1484e909f041614945f28873213210ec18186430f8a422c3c084d30a8a2fa2439c0050bfa21645f292cd087620fc8458911008a134c90643e7800a082c1f3481f8c864c7a38bc0050c5a0f2c0fe9391213a0f9c84d85fd0a4a427c84c87c526a6218c42392cd26320c0c375877d0caa13ec9d688d887cf4e4484e80050c5a216497a871d211617fc02283e70606149484c928f213d14960df927087cf00142ff9391213a18b41e592cd26b220fc98d8911212e21cc30c93b487cb2164849904b0796001403c8525115e422c2ff804507ca426c3c284d3213a0f9c18d851710ee0d440c288f1059a04d440f43e5a09621648498525115e422c0228005037e18b41e58717081621fc442891111762334439884511be472c1058859115e422c5f58517213a1d541f251cb800a082c9aa471790b2424c29288af2116011400285ff00f20f2c27d871706061d6c1a88353030a427416681350e3a48bc2a584c723951c5e002820b037e0014316854103f1149684981bf000a18b40fe8717213617f43c2909d0636145c3be8525213249c613986f524e149b693686548e2f21640fe9093037e001431683cb25ea422c2ff80452596102c43f8885122222ec466887311be0f9c32a84c70df6425c1f286190e2e1d0a965c1fd037e001431684fb0a824d540fb83030eb609cc97b909c8a2b41d48478515212522be028843b0651145628a8005115b082c5f8468d8cfa45da2a0c0050a3718b497e451590b2001431683cb03fa31b421d908b0bfe4cc213dc5e70e8505868478161212641fc82580050c5a41d4107827b20ae1404965427ba1262164002862d2096107c83f879720ea083c457908b00a20f4499c909d1e3a4a9c48788ad11b2195c97785150bf2426c84b827b09f6146c28c8541098e1a3213dc71d07a2001431683cb2616216403c80050c5a060c0c2819f005a40bc13d90990c8619f42fb52a7800a18b495348af808a)))) (q (q (ReplayFast.packedGroup 6 0x45448349045023e4a9a09ac1f9205a012c03b809b03f240b4834916323c243242079133026a42940fe863b26a6494c11488d922d218049bb51e183f240b403b804b01392d1e280841908150f9e31f91e0826b07f405680770446089c87890c922d201c431783e7060e1e5c421886d258e236491e911b241204d40b68501226507e6834916326e641145a381f8973f013c04e41f980ee07e4967911a83f302940fe8077016e2e7c9bf824b214a088c11381f921e14dfe04e8bff26f3013c13041f9a19207e48b453758c1a073c8dc9322973f10948a84b47a266458c834937526f214042918b47173e4df69bd9168973f02dc21e911b22a212042338b9ea6f7082c8645375a6ea4de60929150a6eb07f4207906921924dd48788223045242948b4803f0496180431788b923ea236c9bbc6550dfe45429bac32d060e0c9c5865373823241a48b191330a464a9a9b8c62303d54db611490f0a6d30a2c58353638c4607a29aed2cf07ce01e483453598b424e6a9aac0a322354d4e294815f0a46140486490f1064e0c1c6225351899a4da4991534d809e026a9a5c077013907e6038830703f14d26207809ca68f011c300865511b647148fa924f039e118412492e6a67b04ac04d52818c5e4a02243c62f042207da240c4810ac2121a99dc63b00ea09cc49153338d5a1c3a998d1d108aa157424652058c5a106c93f88812496226c46c920481eb04ec07a92b2a137426c82b532b89861c940a244eb80e613aa84ec467213a415a990c3a507894c7e020846721414b562d98849117d42862588899112e471492590a0915b01bc456827725a94c7615f82f6a637062c17e53198e0a0d0a988c2450bed4c362b2856b09254c2e13b8b08a60b1c1c336530181de09dc36452fd89da100a97cc62d0bfe4c4a97bc5a903494bbe34280af048d4bb664f8533191d196e258865b20ad4bae138811f00da02a4020846701e220543f691c51016225c92780bf0962172c1508f1ca5bb18fc30887030cd949062329240a5b7161c96cc45508f94b5e1d88374a5a301e404d52cb8c36100a95ac07107cd4a9e2808b16a51b14cc58b52818bfe1bfc32a88d910da4232938c6ff24aa1962379d27f0de64d22937c30b0a06311292ac8d924a7492c43941f98bfe1e5c0fc523988aa48da91ac155028948ce2fe87930cad415e0209056a45f1824991522da36a0f82914d33f271e102a902c4b10caa118490252258b520ebc0d2521f84e207da0fdc63b04e207ea90dc0510c2a0ffa908c6d906853c761388f1ca41f1904337520d8f2e1962902c5f907fd47fe183907ea3f70b040a251f7a3fe208a8f0c7070cd5472e320932ca0e70b140a24917922e420c10590728cb7226c43a46598cb6172c32c51b18c3614fa8c8c4ed232123c63c688f0a33716ac0d2518f88b202d2850d301249d427e2d48746a13b21d444d86ff0961426e8da908aa133422c2ff804511b6471499150978a66319a849c4610961423e22e8492a11b01b4138862f03ed422e2ff8654a1131e1432940f380da09c40fb92d701e541fe4399079a71e21f283ac271015218ec78e505788ce49027e6c06f1f99248e4918872a0971bfc37e90a0a05f15942b5848e9f9b21cc31d827112453c7607892d703ed248e44387f103ed245e10f820720f12446488909108224232488c42508324222487c55d120107ee9c281fa921316743a349018ac2123a47fc13b256918e631c9254807b082401e48f980f64b72478c62f25b5239603392d091c7108c97545258c5e1492327c5fb0c9d1456317851491c301d48c748d780324a3246ac07b23ed234e03d921091a31eac2b848cf883e4bba466c06324490d161848344817b019c05e48798de221e2463c3d125f1231603a939091770f2c976431780ea0c5a19cc3b9067122e60de921a916f1e8491948b58c2a494a459c1b723c1066e0c4819a8f6b1e843da41d3837a074a0e8c1bd03a10f861e483e087c70f241f143e987920fa20cec189033906660c48198832f06240cb41fb837e07ea205c3cb081507de0df81f683eb06fc0fa47bd8f461ef23e1c7a30f851efe3d187be8f771e8c3dd486f8f4246c23d8c7a10f6110361e5840c8f671e843d947c18f461f0233ac42b0ce920ce4378832903721bc40d4851918e214244ac8c71189218e46388948027218c009481990c62062408c8631021202643188088fe722ec3f9488591762212413c8bb104d203e45d880e8c1f23e4307489391f2224a31ec9090c79214e48488528cf7245c33d4849922e21221afc91706bd224648b889090bf248c42f485592462152458c8f112011fde47f87f6913723fc44d42bd92220af211dc9110475202e488880a8cf7238c33d463d91ae18f2307c8d50c1d176646985d8911b23442ec488b919e17622adc8b90ab5222645a855a90bf22c42ad4851916e156a424c8b30ab5114e44684528fef222422947f39116114a1afc85f06bd0af642882bc8477212411d40498fee0122009c7f3002522b60379378910701e49d5487d80ea4d5243bc42126e11d363d3874c90e701d4940485d87a248a242cc7a7245921361e8921e8e531ea43944247838e091a3e6c7a70f991f463d387d08fa71e9c3e941ed838a07b20f5c1c503d5079e0e281e683d307140f443fd87a20ff2201c3d108051a1e3d586868597) (q (ReplayFast.packedGroup 6 0x1bce31486f2a2df07e49974301a2660c048b7913303f24cec864519180b64642975c135201a10cc214935522c54b2631a92c8a58f089430b92c585da07aa91ec2d7247949e6306924ea47b182c0e8509d882e49fa83ac633006a048c934506988ae1a1a5a9c2bf06492206042927903ed020e3198069006a048c041927e860304d4806841d22a107e609a900d04124322041d265010504d609a81f9060210fc9be41f9860207f40fc840182620292180d133060218ec864430183f204d418090f1080245a409892c488034db4200807721924114846886d11b22202200c1f90096100404e812b21924544822841b1f9910069b6840f258d07e60fc81fd060243c4864822922d218bc11190a5205a00fc12588b923ea236c9b68400910345440fdc6ff083619520fcd151205a04d40fc81fb11020284207843b087e44cc88d91690dfe18b484d488183f240b4028804f22364294130824b16a507ee092806100ee44cc8649075208907e68168125026a0c0487881f900a210ec050806100ee44cc864904503fe082c05490a522d207ec30b8671060619bc1a9863f07861c420fcd02d024a07e4834911b0082119c4408b57208a44cc864841125d52d5e09780a4910304d4207843f226645a403986ff214107e68168135110222bc88d81f9081e10fc8a89169024a42720fcd02d026a2204457911b0652013c852826103f2092c8a88b5388ce12046894881860243c40fe8223045242948b490c90c0218bc9a891f511b610068a886ff0caa106c8994301826a220421f9151247a100481681250602089c5a990a504c241a4125924716ae44cc028841122352d4e0af9151080240b4092923d11020cb411390a504c24324193824b060e2d4a200d23d026a220421f832d009643241808227248e41a4193830726f6446c97a80a322e21004829537b91020c0411390a50c1a43249c8937b26e620fc8fa93870316414a180d23d06014d862338be6a47b43249b0811527224dec0368f1d015248f29c8c20721910c0609a8301110345a44409150a71b493c8da8654a6bb01b49ae4881826a22043c9917125ea446c10f937b0dfe109c84588d922664e2692990c8a70b01dc9bfc12b01394dee47c90c89103432444088f98c7644ca440c88111f14d4601f824b039d220609a8881214a182c3069350910322048b490c9040e0cb409a8227270a41a419383071a8923e644091692192081c19688f920d20c9c1839373107e47d49bd90a5044e35129bdc88122d24324103813526fe446c97a80a322e2414c16c937aa6ff43241038047270e073c829824b031640b247cc88122d243241038135226601d447c9045243e20fc8fa937f22364e148529387008e414c0e8804d02760b3416b815d09d245c29c3c04505aa07429c2c43f009e089c194537f910245a48648207026a4bd405188af22e2414c11382d9214a4dee02181d091f322048b48135226610fc8648207025e01d403c809d0066013c02590a5205a092c0e7883510da492c43e830311f24dde27d840ca6e701c4183933e91032204899536d826a17fc2fe9351a2364bd48b84881a6a222029aec0a902323c72440c13526da446c97a91710bfa10ec86480750c5e081c32b88d910da22049ae536da19201d431782070bfe105498953538c4207aa9a8c41b22a149c602780a0915b0e248d14881a11a4d8209ac13522c644cc4569169083e49c444081fd26da4322938c131026922064409271214a013c816935103d60e249a95351a2c644cc4569169083e18b49a89271214a013c3118621223645c4020930710e2492c275832920d14d4e44091a322c644cc4569169083e4d4409a90c926c2082c1388d26915b44cc8b188ad08324542456c13526c249c485282270c2e4d448998135022a04c481680a9115a45bc31f866e91034d448999271214a013c09a811522c604bc098904522a240b40378419110245a411390938c2e07a2440c62d0dfe49fc98f88812236226c8498824a6a344cc9a981350132103c93890a5009e110430b90c903d64d44878820726db3f349b05351a6a6446c2079271214a458c91582ed22e2414c304804526a14d860979044a6a7103c21e916922a21bfc3169361208a01bc93f888511be4dec9a95361825e04d29a9d271214a458c467865922e21e5c91590f0a69347d446d8654a4e307e40e5813522c604c48168261049649c404c8bdaa4e340b412581cb04c249c2967c4b9270d49c68a88bff083244ca91ec131205904d68b18135226648f493890a5259e00cc028804d0096446c829902d082613341259374a59f04d403c934922c604d48999271259e45a4852807926c218349a95361a59e45a4852923d00f24ddc9b99361223604ec023905326fe21ec3fa81d105aa4db404d5377a59e45a485282cd26ed4e0603a863b25914dfe2669322a6ef48f403c809d087a432488d804703a2494c41a5361a47a01e49bb883f10fe432403a863b10fa4d84205537780f247149bb9353a6a6446a9bbc0472646131c266815d20a54dce03c9353887a0272967d0a50c02107c316923d258f43248a886ff254f495432a5271a26604d48b1804f254e45a493890f104464b42938d0c90f2e107c91e927122a14a9e0278135044e4b4291ec1fd03f242948f0c04f25a107e60ff90c8826b44cc09a91630a46) (ReplayFast.packedGroup 6 0x96c0f4545180ee123aa27c8cb039d51363068047106f20dc0e7544b81ca123aa24c5990335511e2fd82110ca9194632891b520ad461e8c383bca88b190c1955075883a41d2403c273100e4b22470c42111c1233e28088cea8871bd455648cd808e1834a2188cc9e3b01b478e5443a372493a005c46700154c7e36c8280817f04bc247400b88220104258931f1132002c40580bea883040c099526584ba1ada5c5c59924c92d465a8943f16aa0a3c5c5543f85160a645ad4b5196a250fc5b351d9a3b21acaa1fc2a516c550f63199268a7ef01649fb526780d2499c43b537b80d24deaa1dc0750a4950e6034840aa86f0f4422354358c561e2c32b543383be0972043c0690432021aa18c20d010d50be2f286b8a85b13fc467542b887219baa14c0a9023202fa47dc0690df617ec11084230c5a23ea939d273010923a647491f9249d509e44288f2a84b164ca0040a7814e07daa11c3950779508620b9268a693085c9a488b8a83f14dc29c8b988d471a8c35485f6a83b186c30c84eea83715e48d087b2a833044490846838f561a0c2b8541782e605e401854158a46149c25c8550a82712e42a284f0a7ef0bd49fb541187a20f4c23e540f8b22446c91185b2a81b4a8c119836f0e0e0a0288dc39d2235502e22a940708f9206e40d88c8a813197422054078c3e46449a7940581ba064aa01c56b0ace1482a00c19b27ff47742d953fd924246141d193e703361af40728496a68b16849a28496a7f712e42d085452587473428f874f02be4b0a9fcd1031ffe105c89052938f424a4a0cec3a303394fde31081ec850f168424b4283850e0dac14153f582061b6414248b78aee4c1445b53f38fae4fbe36b93eea5274a4c3d9532f84ce0a0288ac7bf222a0cec99753f18c8e1e629f7c3b50fa54fb639a87371cb14fae2bc886ea7d313040a253e7874616643e053e58b4621629f1c45d01694c562f39314a7c315fc3d952958f461d6415d92950f7d4f7e39184c4833b460c0ce51e981ca47a29eec5a710b11ef636187bca7b71f1419153d98c861ba29ebc5750a7216ba9eac14709b1446e2c8911a8f6b1a742bf87b4a7a715fc45b53d18e760b7a9e7c6d90206124a9e6c52f0e661e6a9e5c45d01f202d29e4c6bb22c94f1e3b68773278b1aac35285f6a73b16549ce53c3872e1efa9e0c37f0e761ec2485c89512154efe0ea82c105ed4eee11e81030dce0ed414253b983aa0bda9dbc6c30f814ed60ea822aa7670afc17d53ad8c364d3a949c8511239218e3a7815f064d11b6431846c90af0c4c94987be85bf0dfc16f87b0905f215c41753a98dae0ed414053a592421f029d1c2c5273f12f40a2490d8ffe24329cec7570f7d4e2612e861d03d54e1e34487b2a6b7075417c53518972147a997c7370f350c460f78310a60b247444a85aea5ff44cc399892523124942975c6ad01b2098a66bc3a10746335a963c5330b6d49961d187bf235b460c0cd42dfa35a0b7a917c925231221ba914c2ff231b0dbc12f517186d6097a8b7c57d0e661ec28b4d1a70f6144563fd89269147228c26a452d87b214b488a51518ec61efa899c39d22371d643df50a5857607ca455c8ab1251218e431891ca0b724643fd879ea0a7246c4498470a01b097412086b09fb318649ad87449f8b13a435d4fc380b207927d1c15f0e9e0c920f3c61703cd01c67d1807100ea01cc7e140719f463f640388fc49f470194033806920b5233e03384210c76021c932840a919b18349a844ed8c2e013c0f4430184264d420fcc613119904d603d918c80c745a42768063060204d48068fa3091612240fc8033007200ec01b90a52236414c30b84df269d07e68b89133026a40348a8841d119e07e48b75171a26604d48069151083a45c28b4c40f226645a48b8d389100545be0938084a2d3454420781f9026a40348b1c127011143c603d90c982764822816c63b03ed233e09a88cf201913b609a900d09da233e034913289db44cc8b4862d026a40342119163006600ec88d803720a600d4816927f219242943118135201a45a4211862d110a237c27682ed273e07e427388ce89db4324852862322d207e4878923309d9458e09a900d22d2108c31692ff03f204d4043900ca19304d480691692266108c3168069007245ba822c6ff0ca9233631f9304823b134c917408189f60c0c9144063826a4034864808100c6080c8b880592149018e0318135201a4e1c822406380c6446c09a900d08524542031c081219204d4806904500c6016c8b8811d22c6028c8b492c7214a00e4466932f026a046c80648cd900621b446652c7a192020402d9171023a458c27390450c464d3c899840f1f9945c604090c9026a4034101820d0422429487892c722d104760409045026a40349ce916922a204749759170a73b04d48069045086e4e1e08d9171a73a4e1a276d17105ea13b49cfc1ed01c2100a9ced0c9026a4034822880310da4e744669168a73b200c925808121924544975887322654cbe9978084a6ab01540f440818102414a47cc62326a9020682290c9026a403408d8209006e018c040880310da23e490f539580b24b1a9c8c0590c420bd40f55387826a0224806537d8c460174201537b8c5a108c01c860111f54db612383748d0b1a14123535580ba4d3a47dc8fb01094cbe21a9150919f13b48b188cf22e1))) (q (ReplayFast.packedGroup 6 0x46ac07286bd23065122adbc1e1231956d603c8077034956ce03c92d12b6300640c255af8712062c065951505ed56b617b818b233d56ae36195012307460c9f355a982ee0c82acec3b92b3a5492ad3c595276d569608a81baab474b4c96855a1847a477aacfc3b3233152b635594acab3b0454acb823d0376477e1d991deab37036c12e5599a33e0dbc17b5597852e307aacac0e12b01537e2c494deab2716841d887752b0956460709526ab1f40bc28f558d9faa0814805558b86de0bfaac4c37b0f61561e3ba87d4ab0b1b543ea552faa5e3262ac1d4b306e9477e36c91deaaeb1af4aba47bd8eb21ef2ac0c1d504c155fe3568260848b0914a8b557daa1a147aabdc1db05ed55e60ed82fcaab71b54aad55778b4e4e6aabac0e5273555ce2d395718daa1232495d4d5125555be0728342aadb0da4a9b556ba93255a68c181989f4752647d18198aacf16a436c8111273555960e495149ac735e49f08d62aabb0e5caae51e9a7ce47a4a2451d78dce475aab1c36905ed55863d5824106e9557e35e80e526b154062cc9500aabb244c48f9497a92e5352a87c0e12a1d556e2d387d2aab31cac9ad5529821a54a2aabc077045555561cf819aaaa746243d952e1821e4b82aa8c2c1233104160858104aa9f430c831830721c50c963ba8324a6570e2c1608151028a0bec99584bd0e8550160ab9404a9a303a41cf94d0aa9b15840c9554ba536005494c554989e6551e39587b0aa8b16248ce54b38712094ca59554387121aac0f08264aa83198c225553f8e860beaa9ec15102ae00c2a9dc5a7268154e664c8335188d54de1b78280a9d7161ca75553587d61202a99c6630e1d54c6395929d87164a72a97c33f17d954b633e825eaa570e241b782e504b954a608380309bc70a5c1578de2aa4f162c29f5525855e325aa91c3b10b4e1f42a90cc8d02ce2f42a8fc36f06ca0be2082c105006154761e98496aa370be417d805903d1367634b8d9ca3af0ed48eb55198712056c2c4819304b60bf2a8bc45b0d0d54561608030aa270e248cc91a5058617daa60c58707d653042775511a30a066aa87c58b0325536e3b994daaa1b15ac246550b876a1e9c3b9876d262346949888374a78f1b542d383b1278e1f52a84c18b04c1541e91d929b233d54161618374aa070f44220550181d2066aa7fc3f10e821892a7ec5df0bb61dfaa7dc589032553e61e9848ca9cb0e24a7254f7a33a4a2aa7ac15b298553ce02b8402a9e3009c0c254ef8e4617daa76c077233553ae1f5847ca9d302c412354e78a8a4d42a72c25f29c70b841ba54e18b560edc3ea54df82b6064a371c6e30bed537615482af1af1536e3b685f6a98f161ca6354d9a8fe06ea834c24120d1535e1c891a0a9ab1ffc1de54d38cd21c3aa68c5970335533e1ca819aa99b0e340708262a9970ebc1ba54c983aa51ec17b54c787d64b62a62c1670b2e0662a61c38903aa51ec17f54c18ad611f2a5fc38902b603840c953e18d2a4f82a5ec1dd046952ee1219480a973075411e9180a96f07742fb54b5857e4d6aa59c18b05ed52c636686d10bed52be0ea8234a95b0e240f09467847a097a367c6cf0da617daa32c411202d0ace3d182b289d718ec27554638836518aa23c62f288d506e1bd941aa863019ca1840878842021a933c42124cd4bfe2c892fe8de7106c37941fb8c5a07ea84dc42721354a062139280a5f3105497c403d80ce00f2a03c61f280d4ede1d093b6a36311548d8543f8bfa519a305c60b28c950ae14b943ea13b01a484e537b8c2a50aa9adc38926b5020e20e8082968f01cc5a3537584364dea90fc04726e9425e29e90968f4b01b490f467b8f4a19ea15ec1c3057908ee0e0823a8fef0f343fb4453879a114a3f9c3cd0fe552662cc9498a2a30e748a854ab8b3a4e6aa54c59d2911529e2c1853ea4f3011c93c54558c865152816c07520594f062be93c0823b011408e47b587021ed2846c20b211922ee03988baa92b16a4a4a44778c3a11da97ec61f25f94d8e02e936289db089c276521b887a486aa52c3a3230a24842cc949903321d3c0af8520a9470ed437191aaa94315dc24f85b4a93f05640c9549d8b32244c8c289210336526e13b93e6a9330e8c3df51518b2a4542a03c3fb0b16501aa4bc599230a24840cc830b0f7d52561d981110349524e2c885b2a36346c423f48598fb22162a48c1010685523e3f48186a91b0e2406a814d0ac6064aa45c7e9105148960bd9224a913160c2e4450d8a1a0662a43c5930f4616d415988bd0d7a46148ea80e5033552162d99483a4461efaa40c3ad04fd51fe2d583b70fa151f636a8828a8f70dbc1b181d504bd46361c4918d05f151e61bd916ea8ef0eac628547580b6137c9d654738b5a06eaa38c801033551be1da86d70f9d51b694b8f86a3370edc8cd447780aa096c0f6447388e611dc2b8546b80721804471448780ce121a97ec05b25f951a62c38455259d482e03c920a89d713ac9c79372a6bf18649af54678c561e1432b546585b60742a31c0750de551868e29456a4db49b40fb51b98c1a46e2491c075124546e602391b8a8bf011c30681cea507009494151b9a49e46e40e749238c76248aa2ec12d0925516e46588b8a8b300d49b354578bfe493aa2ac67d0f8a1c1437451cfa39e1ecaa29d1c30f65202e02a94528177202c05d54538c3a) (q (ReplayFast.packedGroup 6 0xcec1de529590ca24849ce42378eb20e740c4859917164a54072823704fd5a0e38e877aab0f0ec4ac353db874a0d2c1e253b1a9020a0c1b793daa65f0eb41a593b1106224a4a4c93e70e9e1af499753b186960e8c2cc9449033203940af93b0ad03065c0af832725461f14a9b468584fa1a128ecc61923b159fe02a967d8c2e07aab3dc7d9030d59e68c289211f460dbc8f456778c2e0982b3ac391077959ce1d39370a3d30e8c8f454c587365312b38c91310dd4dc637391aa905f01749b8431382ce165c189882f033159be1288c34acdb184c3a2566b874e0f129a9c0190042026a747c05526a53a1610b82151fd13a0e1ea83d109dd38be02a805305ed388e7418e231c5d3a0e7418e8f0eb63a12741c7590ec63a0a371c6dd0dc556c6b3395b101c519fe33f8496acd3190c1415667803e005407156658b320e8c0cc544987465122b31c65d0889598664c8c830a7631a2a9cd53918b14b4e9699246aa771b9ca9d565f8b424672b2ec6d9273539a634e8e68acb716ac088965988aa1b9c2495657848603348c7558f8c2e184c17e4e2d8b42563a128c2511c5959560a893e8aca71af4b26c0e505050946128834d2ca558de2f685e50efd587e2a284b923a70fac8e9561b8c321aca128c2511c5b38b460382a318b155e649587c0aaaf071c14042519936586c128964ca9a7168c3ea53f78716537c0ad963684a3587c12886d9136a38b4603961f074e4fdc0e4957929a54fde1c589b52c3e0bec17c815702a207149ab4251ac3e1b6412851ada7ce0e8c2cc91ac84a3587c1d39537136a38b4b0f83a72ca655ec128815b02a24fdcaab96550bea178c3a156558062090c1405557aaae0a0ab29ce2d180e534e14f8bec90970bdcb1981e884a30e2c7168c072ca60bdc0e5961f074e1cac1c0828129a608dc3d7884b04a1594e05b80b90326162c63b54d3ac3e0e9c1c586e52c660bdc0e28281048655ec7168c07022a1a2434e8c770b16064c1c596530e7e064407194d32815594e2fb96518cbe1c3aabcd65106de0b0414292e102ae55e2b28c38b2af60bec0a89357a5c20a0a372c7ab26ad1b7e36f86e50bed593e25c8545061b161c1f584ee82ef2484af887a3073606248c2892128920c3407281f3046e0a120b8c17702e200c2186c39d0b3252641868198ac9b0a9c64b55058f525412b25c05300aa0bf2b24d6491a320a9c6bc5649853e0ab46d652078b0e481a342c0b10d09591ea76809ca80b162c1c59404ac8b16ac9a056438cd21c4ab20c14529cd19ce38e86730e850c961db817b064958fe25c84f709e615140b0563d91561422b1dc4c10ae155ee1c581572af51e663a78798ac7307140e482f895772aec55e8030ac6f58cc9aa82f6ac6b40bc2934fa38b320e8c7d1562bac56307a7d1d18512423e8ab19c2f70c420beab10c5a72c4158c63a78526ab530ebcad454cb857e532aa5bc15b253a0bf416194b6ac5f0be430e951aac5b0e048b7562b993a32646238bd10eb203a45c556298c3a46bab13c07b02fd589603b809aac4716acb10c6d52681587e7168c1f051a301ab0ec58708f9586e7168c06ac330eacaad561787561f641e25611875658429b6c56f0166116c9b656158c3e11f2b09c56d0ac613c2b08c7d92ab5583e2d5919cabb718fcaed54dd8eb612dc286c5970a193916a6e8d4d055a3912b06c4c10a4d582e2228550ac1306840bb817129ed581e03b827eab07560c173c36f05ce097aa97d52f18b1581612d8192ac07325cb00c29b183d45c68b883c4abff190c29347bd87321ef2af5c38905c257aaafec40326fa015c12e55fb8712077cacd55bd8712077cade55f98b4e1f4c3e886db29b556662cc83a3057e0c8cadd956b8e9e057cab54e2d9c5a56641d383b32b4957de06580b4abeb08741108209215957c635e93e6abaf1d6487b55bf8eae2e2aaccd5bf1c5a0efc716836b06d20e24acc95d6abdf4f14a8b85f6ab5b1154aea559983aa56b2ab4c3a30b3255a49f34e2dab3256fa711ce2d0eae388aacec18b04b95666ace95f1068e57bcacc55f3882a3fd2af7d1ab0dce57baaf8c3892b320f148d586e70db21f7aaf7d5ef1939460e1d19182abdf311caf78bd0aba701dcae955ef8736460a7f1cfe30416402aaddc2bf06415676acc823d2b755666ace959918b153b603c94ecabdb062ca615599ab320d34aeb55eb84aa0dd2af4c04b01355666ace959918b1539ea9492f68f8f1dfc3e394e6abcf3a7410f8ea6abcb157440b55e38e0e0d0aaf0c74305f1577e2b78496ab330e241e295d703aa08ac116959903aa0e24af0935b05ee184c0c5815b02a2467c1308743038e08fc38485e70be6577aaf0d59903920dbc160947b233e184438480e101961ac42f785e52bbf00c4048866aabbb01e40bf55db8c821f52aecd23b2536098aaebcc1f05262fb2aeac5a10919574e1c484f92756026c0ef82f706de0972accc1d5071201340259598aba31d0c17f558dab1a3f8aabec5a12af952fe2c494beab5756ac5e855cf80ee572c04d55cd8c821deaae5c017022557262628570ab8f165c1d1915102ce55a2ae2c39f2b55570e1d0939c85cb0b941ba507da1663f8c10c907cab830e240ef815705ed56be06d95ae830b01e40c255bfab3a3162adec04b04b956ee088827e8f871d3c3e155b980f648ea8c1c23d04fe) (ReplayFast.packedGroup 6 0xb8c18d81bb0daa169c06a80fd29f2242e0c980310abe051240bc1db0fb216b440b86d50b4e0ec43ea876d2b2616b43ec81db07161e9c15f837500320b8c0a884c50162091c9b688d1831e2342171c2bf07161c741a480d10bba205ca7440d183d2574200cc1db07161f642d6815700320ad42b0819301a206ea15ac6d50b4e124a00cc01d0daa169c1d887d50ee61db41c587a7234a00649e281df01b6098200cc1db0fb216b415a95930b5a0e2c36a85a707621f5415f81570e3a152c1a4801d0ee61db43d387d90032423c3bf88ff05c64c441fa954091ff315429c8c5c8eff302c2998c0485c70a741458bdc8033564c2d6838b0daa169c1d887d5057e055c38e83490eda006426287a706ea076c3ec881701ca005c123936d11a215cc1718c57182a1dfc5e34817820606ea3bfc597073e5002171c2e105c632b41458caa85c70a4414e8cc485c3164c1ca940083b70e2c36a85a70f4e0edc8d282e111fe076c170890b05c61f643bf90970b4e1b541c587a7076e4694a8e919b29e2069cad994ed102e0754ad75097a76a1b54a7091d7034e1d3c84b8be3161e0a4c60a5097ad825b0a847d097192214c4636471d85f61c749e6477f83b60b8448582e30b4e0edc36a94e107161e9c8d2819f211e53e43bf508fa9fa4cacb5f952885c7169c1db86d507161e9c8d282e311ff056c2c4919d0686067ca9482c1273d0b8e36a87d906a60d0c0ea838b0f4e0edc8d286d529c21f642d3908f045e576c38482e329f251ec391952902a21c7447f8144a11f0e2c3d383b7234a1b54a7085a7045253e4387952926060b04b22490b85c2076c1c587a7076e469436a94e10b4e0afc3b68773211e0dd4ab0810d2caa242ca7b93cdac6654fa485c5a72b261e9c1c583b7234a076c15f86d529c21db43b983752ac25954170908f021a475c3a781a70fb20cb41a494f72a1e5b2c5878c5f18ba314c62b8c55094214cc48593ccad975b04b63cb092d8b0a4458256c1852e0aa45ee54f782a2063ca7b56558716056ca6f858904a6467417f87410bed590644a85b685c3076c36a94e10716055c0ef8d6301b609741b782ff260609820edd6cb2d8e0e2c3d383b7234a1b54a7081db057e0dd4b20908f2caa588c170508f8daa169ca8e908eacab041ca7485ef0bba54a40b8932a85c30e2c3d383b7057e0dd43b691a5034e0c6c8cd94e9253217bc2ee94df05c2539c3a1964582a20bfab20c2bf0daa53843b681a72d9e0d24b1b4d0985460a5c1548d08ac6f5b54b608b0883b71b54b2281daab172c7419a8b0c83b75b24b6386d529c21d3c1c581a703b64a64a6f96d28eff54a4160965485c70e2c3d383b7234a1b542d394f92a520544ac542e18716469417082ed06ea064ca74819f0abe17bcb2041db876e5b1c36a94e10e9e0e2c3d391a5034e00740ed82e30ee21dacb6296c32daa5b1a171c38b0daa169ca7e96370d7253a4a82877f2bb61c3a0edc7a7076e1b54a7081db05c6069c3a796c72da75b54b61558b8daa199438485f70e86116cac58686909b19a442641db8fb20edc2d3835303b6055c36a94e1071658dca7495050efe576cb6996d983265b5e2b0848cadab0a5c1518bf6ada74b9c11756d1894e1284631508fa336423c0b856cf8716055cabd963305f64fdc3a156cd8b1e1422b63d6c72d970444b64c6d506855b1e0d387d92d755b161c594df0b12592c967874108b617da171c1570716537c2c484b900ae4b3c27b82e326d9242e48585b6a9e3423ca0b401f803e53c240bc6d50b4e482c40b8192ad872c3458f8b15163a51e43998539066a241ab60c28b05222ceab5fc5f30bd21dfab5ec29305122d52b5dcbfd182a0a3458756b983662c62957c9150c7e4abab5bc1b3046e2c62b5ac38727b559be8d387b2ac071cd461a4237846e061cb015521aa42311a73dc6210e8938167028e7b1c15381639a8e049c8b5aa472285f6ab9701dcae5809cac93009cb13559b8c2208b2a77c1d72b3553362c484f0a93f108c83f4141863a0502013c0270042044a734d19d29de15c2722d2830056044a0a0c14105971c941654d7d866243d2189c39b062532ee1c6950e846f3274b378237197639126b1c589071a036ca4f4cbb992e592411b8e69047a0e9c0d482ad1af635f465d873506fe5a3c4898d630f5e1a24a664e698352325c60f83a11cd154061d09500ac9308dcb245679875a59e2702c7331c09549602c825c846f549411b56b382f65252b58c37b0f6558ae2c492ce846f3164128962b186a0e1c9ed81a9074e2f4464e8c9b188e32641bf8236ad5f08e41be835eac570e1c9ed81a92c5556ae35694ccaad718741164e8b875a0e8c2cc92a32ad60c8a734cc9d2b56307a6d6d1af0cfa5a226cecd9d1cd636c434c8e8a9b3b36b434a8d9c9b5b39a46d640df83ae037ab56c1d904595aae30e86b0ad5300a40118112ad4b0ec42d396a50db61f5273dc7371cf542961cc90a4ad4f1c843a256a58b4e17dca6d86e10fa9037e06f825cad471c9c26082caad430cbcb3a569f858e0c8ab4ec3ad23055a6e1d691aaaaf30e5cabc569989861ca2b4bd693024a049c7dd5695a082046c8025693a0520484802452d8ec614b2b48c7a905920dd2b47d185124247a226dc3772d0d0f6629d83d909b55a361bf93e0ad17071411656898bb61ba2b43c3972d0b))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c3d986890e1e09ec15f8c4e90970e2ca0284550b165b0c38786a9275a212c0c591d09f6f16b4b6f89df0aa200641c580e50dd616b43f183c10352334c7db870927fe5424984962f06de0afc1618281164a1dec80d90bd21c244f413982071a614c2630c93090d713ede387827b057e2dfa669ccd325312dfe59290d722763ff4810821d049e048459d4b2585c62e54af08b2516fa164ca00849907362dfa13dcb9b0cde09eca8d4b9b8c26185c17c4b95824e04947db4b7d96fa2e545c98b9b0af6503aaf0d5e117315b7e1e196bcadb317fca1d56c38e1211f430a934eaa2700643f14e3f8eb21d8c71f54858af24cce2ba8c88a5ff470c3d849df93be19a42d6844508925af41a6823526fa1154aea854aa5972d745b6828b1721277eb6192ff13be111438793332595277e331865d0e125af497f96c30b5a564420184430a52152caea856b0ade16848bb94f90e12564417180e500320f0c1e081a913be425ca8996490a4e1d3ca4296d8adbb34d46738cc2a90b1644a428b8b2db70e841ce8cd4adb32f642c9940107360e7c6e442e787120b9ab6bc5770aea2ae2b69c9dd13fa503c4fc52ffad8616b497f844508921c3c2a5861b2baa115420152ff8cc61974384838b2d86345c00c85ad25fe0f0c1e0884b198e05440c5853f0806110c2a585a129f245dc97085ed0bed5b3e1e187e2ad8716b400c8d170716055c0c987e30786334a68bc55d2dad34366868d1f1a2e571c6554b3f96962d3ca078b3eabeb1644a42484b83d2212a7ebd5f51fd2082c10f8fd69fd357d47ef82071fd15726160837105865722a8bc38b2aca0bec17c81c52a7941de83b8fdd03fe3f3a83bc215041241da96fc58b08f9277e384838b03520f0c1e08cc725be48ec4ef52df8716331c849884b02a254f497080b10bda545a425c84b25be0bf2b5ec01925ff16b43f14b25964a2cc45958b39165e2cdc59a869d25fd5956a12931187460e6c62748e38f26238a122c73f0e12197c3328245262159160e2822aac6f209417e55e189322e8aae8c53d1639545ea8b931081a7034c018542f891a45dc2b585610d721d0427b5235858248d29ffc5db285d065e2c993ff032d56be2bc8b4c974b15e42bb8ba485eb4d8c27882f509dd551e22583eb07e21ae2aa0c017002a044a946d28d163938c62508e30aa7f186c387501ba1ca3f9c8558211203554761a982fcaa2b19a4224550fa23e44e42118ffca5fb4bf417c5229871248a2a84c61b07f553ce30d94f2a1cf0cb41de4cb39966439c65f8335196153de1d8876d2d3d509ea1386c4a9e347740cc54e38b264ffc0cc539fa73e14cc29c8c8085d30ba4a7152d78f4e0afc96b54ed8b1e16caa74c19f02892d1625384991689507e5f2853d17e14e7e648852b190d4d5e1a982f8856b0ad471f85391c6d4c462fb95571c894c0e3999250a12f01ecadd4cf58af215dc67a40198daa00641a148d186f20dec52241db8af25622068d63711a1006600c838b29be076c3ec85ad01a138d62bc85771c69394e2538e5280330064b644dbd8716362e8d2951506e9349644a85b4975b507c5d6853d1729343e08d811f1ff9234669296bd11a2343a692cd8b1a4a0a7c5b14cd39c5e592c96f86190c261c3a2f3c5e70bb61d0a663c1c50392331a668c6ad2b2133365ea85391799277ea8295ee8033277c84b80d501fa03e409786d50b4e0e2ca7c89df0fb20064666835319a20dac12e81c5260533461c587a7234a1f54a9e871d06de0b04afd8030999b0754ac08709045d332e1cf839b1b79331e2fa85e32bc1277e98883b5071e0da4072801903b60e2c3ec86d50b4e1e9c84b812d01fa03e4a7c89df08aa162c2b8819302a254f4aea85f50989277ea7c838b13be23fc666953d038a17d42f1874305f20cb466385930336461443283bd06f2332a666c2e30716331c2c9819b105a46148c48865199a332c1de832d181a551c17d4ccd86f20a2c1de832d05f61cac3d88c2499970dec60649df85c653e41c594252db254f44ef8cc7999633346688cd3198e4686a3c837b2341332e1458bc0964b2c942508ccaa657164c1ca94708bdb0e2c2f694e92a09439e19f833319d1406e85590e72036435c87290cf0c6a426a988c6d50b4e0e2c3d391a5212e04b407e80f929f24c0ea9e96d899df461c0cd4ce7873e5092659ccb319de0cdc673509783b61f64a394e6593d2274c9e989fa9bab2cb41468cc8998f331c19a8cd0998b129c2508dd4968312846a7431187320c42468c289051a2d02171c5790aee15d473242b58a6614ac71c401983b60e2c3ec86d50b4e1e9c2d682bf07620dd48d287d50eda1dcc00c94df01a20ad4ab09654856b169c36a84930f4e0e2c1d882bf06ea537c05786d508b60a0c12340d1825a06ea00cc2e3056a169c36a951d07621f5400c87730eda0e2c3d391a5057e0dd40ed87d901a205449ab88d1048e536c9e281e12a11234617180190762169c36a87d903b603440a887d50eda564c262845b11a1034615a85a70daa54742d683b10faa1dcc3b6838b0f4e469415f83750e3a0d2414180d12ac24f14a6d81e104c2205e06a81ba856b117415a40d1848e177406842e387161e9c1d882bf06ea169c00c81db0fb216b41718817037603f4a7b42e387161e9c1d882bf06ea02c42d686d50b4e1f543b691a50e3a) (q (ReplayFast.packedGroup 6 0x578a296c127024a3eca245cfd70a590feea7885b487e7122c05880190b5a0fec0b787e307061b643838705078216240ad923525de54141f9868708aa504496f83f7296207140e482f68d0f40bc34343f3a86e112c1f583f307e2038c01494b08d0f13cc278874100ae0ffa296cd0f16450fee0b786d90e0e1c1435e848b1c9a02c400c85ad03760f046a3852d05c60fec6668b3f164a0e8c159452d871611542c5940b08fa14fc47c931a87f71a1c1c583fb10964bbc0c596672a0a4f3415f91e51c5a08cc42e852c9097212c5ca4b3f994e14f46384b23967e2c8c5a7501b88f653ca7dfce4d28e5122e726848a9a1f343c7e381271f7d351e6a3816e9fd317dc12095ee9fbb0e2417696049f8f343c81e4ba797322e9a296c77d21c235d46b78d591b0e35142968d66974f3fc45d390069b1358dc27b4d478e0e1122692cd2512513436a4185b4975b4e9445e48a58b6622942854b7f8b224f0a597c45d091d0ff603388f082df0d0c058c16f0e0a1b6436886cd01620ff47268b7f091646340f08e4505864a72245c5ad0f010ff60b780190e0a1c1c36c80b12d7a122c244959105c60f0c7eb94af2b220e2407283c103525504aec807b212e2cbc1fe8d0d08052cbe7eb8445283e2cba342c1ff042a3f6a2f6d3e70f822c9c1cc8b2a848b07145d640b181625b7c0b786cd0da21b6438280190d0a12242d687e307060f040d48b7f048a58741fb85ec96ff1d0439f8e4481635b7c0b786cd0da21b64383870500325af41e08e4d016117b6a828e4481630e0c66384890bda3914a5e80b125be162c66991b126c6501c98d40b185c6552c245848901ca16b47eb8d0d0aa2507c0588b7e9a1b1124222852907ae4df430f96dd05fa0be42c88147031e0dc42d98571117a22fc25a93fd1142135c65b4cd3888a0f441f685f699634df42224bb3872e0aca13dccbf1962503c661416f8b5a05bc00c87e304f613d61d391aa84f716b413d816f00321f8c1e096df09ea1c24a5786ad0d123934b5492352a324a6c395873f004a01ec84b93c51fae19143be957d0a52151442e85b7117a22fc490918924a236146a3911b1b1113d60b7827b1c9a5b7c3878d17173a56442d680190fc60e24aec807b004a5aa4aa083c1071248d4ac184f4973b15a42b7848c89eb056cac7923524524a74a618253058657bc32e83ff09ea13dc2b291468d0315e42bb8d68848b2e7491a416fadbe09ec00c85ad02de091491a838b0212043c38787e30782555c340929908aa3fa41f584448d0348d42c4815b07161a040b084f107aa159425e8031280a50ba340d5030d0109162d6827b02de3934387815b0b1248d4aa5847b08aa123422285650b42153c278416f8b5a006413d8e4d2dbe1c243f183c1256611542c3853f2c3a504405683f907d6056c0b7810f2aca545c12293f682df16b43f183c101ca123494d85a100f6425c99a908f0efa334c0fe8bb31a1a447c830904f22823ff40b790bc97673f1c2bc8b3717662e0cae38bba9f8f595480d4d0d894e049c7f38fc71fba47fc7fb4cd38efa423c9b18cd3211e41dc68693092b5e2cfa984c4a7051a349a959c5ad003209ec3f183c107065b7c98492b2a6db1684a7c5309a46a4a6694c95371c5d4ace13d8e4d2a9648d61c594dea28f4cd49079414a1cb0e8c69a501b96562cd4a078b389fd357542a74fb7aba22c426c5c4bd24692e565898b2116222c7c2c88499116e2c1a340c44b2a8e0fcc3d586811b152df64a884991295277eaf3821d04423d3213dc27b19a2277a597c5ad0aa22cba4efce4d2d7a0f0c1e082e304f60e244ef80e500322df491d9505172a57ec08494ad0e86545ca7c85690b42053484796552da52e562d696bd078209ec1c48e4d0032277c17183c316fa48eca82855107f65764a83929b0226550c38480b30e862e54aea908e972b1a1c42e91391ffa44048a3842f1ab12df62d6855107f6039403d9097165e55f48474b2f965e3ff488090d720c242f488f8417043a47fa597cb95165e12645be4e4d83525af2678c057269d334e669800497332e6488684172255334e7fe90bd20c2413c8a0911f042a05ba5d6c1c704bd2c965928bac974f10547fb4b99884610bc87d4b7d96fa2e6256cc5790aea2b625ced64b2531242e1c5953d2aca242a597cb2f168a2e9a5cac4a7094233c45a28e5496b315dc2ba8b9c964756645914b45874650925a0d50d0a4d2c9625384a11c9a14e4728485d968a2d045a143fb904a0fec42e861f05f91a1e343821d043e401a343cfe704424392058c303057e425c08980b106ea3db47528f891e6a3d2c343949e90972e547fe812120411a1e10f8fe884f7277c425908f0b424d0442585ad00321f8c0d48ccd0b260f044ef8bad04f65b7c07296d105c616d445e88bf230a4624a24819b19520d541cd87b30d121a1c627484badbe09ec4ef884b280a11542c596c30465212e13d96df109621363848232909716b400c87e303520f04b6f838b19a609ec4ef855101ca1c3c4268687164a3ff48809021227611ac127812116b11a1e38786650cbe59141c582bf212e1a1c084940d06460a0438e83731a2e54f4b2f92b28d0f0e2c2f68e4526da044c058868684f75b7c4ef80e50032212c7db8bad2da20e2c2d687e305c606a466685930b6a22f445f9185231251240cd8ca906aa) (ReplayFast.packedGroup 6 0xdc419083171086216c0a5827f1db609c46e383411f32371439a87331b664a746e043418f5239ec1668340829701dc0a541f5844e07d47b781f5044e48cc202d2531e6d07d6919924b10da088c0fe81f50cea10123c1cf0926723c1233ac67510e63c1233ac62f26e621cc7a2440583ea48cc9258eff29e63cc4039927e83eb53cc0fe923310da07d4202908d03ee4cfc1348675249607f443692c9267e0c0c0fb8269211a15bc3d485690ac61e9c2b6883b0f06190ca9b91fc907713ec20595371dad19d618182230cea54dc769467583fa48cc436808b2a6e3b82202c1f52466492c93f8f3083eb555400081fd044648cc7d388db238a21b420280752ada19d40fa82731ee6190c90e8f5928ae552c230924120ae3dc4760825b25cd07d60fe81f5060654da33ac3730f520db43d38269050207d43218303243a1e0c7ac85170bfe4c8c7b684c70cea4c1c777883b1ee91016aaa82272466492c1b9836d080a0a04798806f1da201e4027812f013a190c90e87a90f4e1104ac1c5170ef11016798806f1da204bc20288d2aaab088c919924b10da5554ab68f3100de3b42ab6d08d00ea3b5aaaad55303fa5554134956d00ea07d41848f76aadb0dc41b683231e62067c0c1840589f61012aaac37106da0c8ca9b55539e8a01d4796554b9e6601d47b55537825e2352972c78d0f163d2a919c8d90446089c0fe8fa71e9a3cdc7b792e5044e07f411188d91f4e3cdc7b78923044e3e6c7b78f3703fa1ea43d382731f2e41fc18188f6a43b1eac3d481c507a2188c2fb520d8c9e48cc7d04fa79f4e4834a79921d04d254dc7988f2f2a8f17fc0fd8f32aa6f248c7ac908b0dfe3daa90ed4f3243a3d147a185ff03f63d1aa79c62d0c5e3cc290ec7ab0f4e193c90e86430dd21bac8458f6128aa3da290ed21d29e63d9c7bb85ff03f63e12a79c78d061253cc2ff907f1eb148767988f2f1e7e1e34a83520d8f561ea40e283d10c4617dc3138643241a3cb479f878d0cb21bfc799520da41a48743cb86590dfe3e1499c8f6aa43b3d543c586590dfe3d1a906d20d00ea48747a58f5525ea50fc7a9521da46648747bd8f910dfe23c290ed2f51f5a23c437f8f82a41b3d147b6923325ea3dd27d3cfa71e8a3cc47b98635243a488491987971eb23dd497a8f6c9f4f18b4a9b8f5124663e9caa38f6325ea3e047c686ff2419551e2ff81fb1f0154de316921d0dea488432a85fd2a6e4cec7975537a6763cb479e879725ea3cd2a8dc5ff0bfa3d92a8cc63b03fe1e94465945ea4db082c03a926caa1b09340e7406d80da082c138926caa13127c34a91ceaa0f17fc20a92bca9e718bc32b54f180e6141c20654c388221194302927f0002493a936c62f24d952ce9189674a81b0e5c2bc940ca8531b0c1595203895603a4901526387021a5c8e752038b2615e4a384e8f866a59d2407c455240520361778e8e89d70804275431f80f20c7a2e5c6f7100d00fe01f824b2852203440785cb10720c02406c7a528522034420507d860621f27ead07d041a08047ea5117a22e530a158c07504e64b2493182b0a22f445c20c94b2a9bf035c24054c3a1fe44b421294b2a97b0c0c436887ca96f00d41049094a4fb019c104808491d318ec93e487988d601044748878a967442c2099128a22f445c2089142a09b0b6c826492b92564f0aa4fc5911a4a4f0aa4ec5930b6a488ca4c4ba1a93a2e5c24c8ba0a93b129c2508e4e9a1b164468654878b0e13baa41c4a509562e4a8b8c38522e151ae1b583c4a86f1a548b9542f8b0a064a8c5c5810a86462a5c3d41d0d621eac5c3540d86f6524cafa88bf119246243ff940bab121e241de44d5920e5622231c5390e6615fc3d084b70b1e4f5c45e88bf1142462426a87b10f5a0d5c231885e85870b0c36f956ca80f4f9ca00d2230b6d4ff637085a709194e961d1939ca6370ddcb4253098b1e14cc2d952fd874257d27eed5eb0ac63f7210dc21b28d5021e01c8086a503082c940460b8086182a164c2c92d310f9603a83e4a5670e8ca43529386f64a4a94cc5a1091d47fe2cc93fca143104485040f580f603d2288c0750a2118e603a8638a39f15e48e75115872e44528c6c38b2a7a559417f51478c2656da870d0e114ce339c4fe50e1975a0e8c84bc3a113a941de1c9949c975b16445d685b2a09f0e5c1c983911b913efea078c269f6716a4080939a9c9b2f542998bce800f14f40034d0185f2464417b4cf187021ec2058c0190b5a1f8c0d980b08f0316442c98cc28d030decaa945ed825a0d0a1f9c641168109ee30a8cf082df16442c9858f1a0102c672685ad03760e2c0b786cd0da21b64383870507e6393405880190b5a09ec22a94050b164b7cac894110bda056c27283f70f0258e417e94b703d117b638b854a84f70f0c1c585290b5a0f0413d82bf0d0248d40ad929d0bda58cc39f8245296617dc1ba83d3164b15a424746818aa211149be92fd05ed17b611993f684f71af413d8ba50bd909ee35e8fd704661a0413d45ed972a16cc45e89210bda2c8213dc27b0b2616cc45e892127ce2c94b6e4d4789ca0bea687c0e919cd2e562c8859316712d3e0749554964b03a469a4b23ac8a19ba425c11b0232047c7da46878ad2577a245c5a10a3d0fce34383f31c9a02c400c8fbf02de1c146a383c3295e0f04ac88fd7283e1a0424546878162))) (q (ReplayFast.packedGroup 6 0xdb419185690ada07d447c88e11e623ddc3c184fb0a3a0d1443b48e1884210747c3840b8ca63dea0fac1f50ca612547bc403d838a185c0408843060e027c3d587a9243a17dc2058f59007600f40cec4291ed500f6798815f03fa1ea43d388e10e9e1de43bd817b060600f44e88975293216640ce48e19e623ddc942884525d250c2205c40b0076105c47088e506e20db419181fd0f4e24145468669156e2a06558875915012a363d38a93151a2bf43c78f410ca63cd2546c5690ada1d8c3ac8a8d15c92a4e1b8836d064615a43d3856d0cea2a3628e86531e8124161848a93151a1d5c39e48e583fa3cfc31d88e50cd2241499d8fa891cb19ac4728fb104e61c1c7d448e18816105c3d487a70ef2145c221899c8e7b41e4474440b83fa1ea43d38f2f0c76102c7b387790ef613ec28b830303ea21f49c7943888173cbc31d81fd06da0dc43a7928506120c8c42288850f4e2a4c0348a8d0eae102c20e8f5a810323844218307013e3a9c750873d243a020474f473d9d3618ec03a81fd06e60db43d383710c8218fc1918eaf05023aac045830904e6211439e888526ed02061eb8ea11d361ea43d38db31d5e0204ac181f4810318ec03a81fd0f521e9c3bc80810ef536ce7508e9b03fa0c2483f8ea108223a8a6a3c42300d2405a5a3c035006e3ad2543c6230f5220ea43bc4e51ee9210e7a28a871e86487404f8e9d03fa23847a6865f0c8218fc7aa8843108a221443b8f4b0ca63d5a543c09f0466027c74e8f45082e3cb40fe8a870c7e2d1a543cf2d03fa2a1c5a3d33b1ea12a1e0fe89050e0e3d5a482c7ab0f4e1ba4134892291c3027c3238232900f019c46f92e9100d233e6a388f890b711ac927483b89ca1d0a403c42f25e5144692592fa860f0dc41b68321013e07f42b4856d046607b418386270cbe18fc29385111d5e3d5479f8f111eee23847c886531f611446038836d06e20c8428888070f070dcc1b682810f4e3cc47b983090f05201e1b9836d05021e9c4038eff1e760c2c283873d1c561b0c71248078f4e022c1848845110a53c4786878384e61cf66e28dc30eae3722288c37306da0a041b883211e5a3c047a28f51061e141c7d344959ed2105c7584307838a0dc41b68321013e08cc30b81ed0f561ea490e85f704660c1c2b4856d0a4e0dc41b683210a22125439e87831d5e3ddc20b8f668f071e9c33a8309061e3c0239ece9b1e62105c797451186e20db419081fd081e19a428886531e8215a42b685270f4e3ec4184867595262a1c3ab8a8c8ca71e9c2e387de8a233cb47808f45118a3d52183c37106da0c840fe83071d3a3cb47808f4b1e8a14447a143078ad215b429383071dfe3cc479a8f3f09fe0c2c543430783ea15a42b68527060e1e0c78843078f4e0c1c5498a87151a1d5c7578f771ece3e44288c03b119d12562b4856d0a4e0dc41b683210f4e2a045558ab706831d8c7aa8f3f060e3c420fac1f51d4a3db420b8f5c83eb07d474f84211eb107d6209842d1d4107b63d487a72b99027e0fe822303ea0d040f68511168e103c39e921d11f24bd4273809f1e8a3cc47138f04813f1cf427392f529e60dc41b683210f4e106c41d809f0efa13ec7a387931e7a3be424a8f0e813f190c1b8836d06421e9c3be918b29e61e9c04f886d11b2194c37587df0ce9027e1b3837105f6210c4038ee9013e3cf2421cf2d1ea2554c964480780ea0c5c9648f0c8e7b53cc1b8836d06421cf420a8f031e5e3d0c18388431e5e0dcc3d4836d0f4e23dc14088071ec5210e3d487a70f261dec3be8f650bb613ec3a1849509d23bb239ed4f306e20db419087a90f4e3d147988f051eb24ad42ff886d11b2216c27d84951dde1cf432987930ef63dd42ed876789d21d0a39ec7a90dea3de49478f728a2307b41a081f5081e088c0fe8db31bde15a42b6852711f24bd426384e70a223d5479f8f111df624147d6451186ce0dc417d94f306da0c8439e8f2d1e023d147758f53026e1e14288473da9e61cf477f8f311dd23cf4185850705b237b239ec78d06121d9c7878ee51e0a17f416c87190e7a21f23b3c78d256a210c45887670a0e389e7ba89051ddd1d9e18484951c5237b43b387311df136ce2b4856d0a4e0dc41b683211b663db47a28f311e0a3ddc3c583070a06389a7d3c2731b853c267ab878d1f611e2e3c587971ea9201e1398dc483db0d040fa822303fa2d1c207804f100e37bc47c92470a2e139c0f64807881e013c1b68371100e0c8c9058b47248e07b46f7cdef0836109c7ac4def9ed610547ad41eda9e6103c027837306ce0dc431188f907fe4bd426382fb03da4bac6f7841b1f0a20ec7a3954b1e663bc47c183090f1a1c6499f82d90e7937be1b3837105f60db41918f451e623ddc7778f751ed60c2416c86ff1bdd201e4038b469b8f371c20a841f1eb9371e7b6842b1eb12d1e5a38db3883e106c7bd4b479eda10c47b54807881e201c2a785c71ef1201e20787a90f4e105420d8779009e491c08a836706e2176c321854d2a963ccc7c08f5b0dea4bd4273880705f609240f6485b8f4e1df241dc5fd1f0519d637a8faa868307d41a0840f009e01e405fc56f0ad202fc04e4341844e3cdc7b7863b04463d340fe8f0b062e2114442834107723e7494b85c71efa2d1c7c44341844e3cdc1118f4d1e160c1c1b6837303fa013c0fa840f1ede) (q (ReplayFast.packedGroup 6 0x185c0ce800f0f561ea40e28fa107b617dc31f8f3907bb4cec7cf43db941a285421f84cb1f150c7e02c800f2126185c0ce87ab0f520714062880b1d5200ec093943d1f3e18fc2fb80d51271031630b819d0f563a44763803b0d621c0c093943d1d9101ce2338465001e4e440ce8843018a35441ed83dd00e60c7c75e8ecb1d8a3a443c9806928ca541a18fc00f2722202c7a78f951f42238c7544073801e4e4418f840100e50316232846710861114062888c80e73adc0398be6818b119c007939100b2031404d806103162f9e75e8ecb1d8a1e4c97c40c588ce003c9c88059018a17840f480d5025e3af47658ec51d661e4c03792f8911b016400781eb02ba187401093ab1d8d210e0079391033a2104176861d1f863e84763888d088a03544214b258de6003c5f340c586e615bc0479517018a04bc05a4afd8de6003c7788db3164a2bf46af800f1ad211dc77c8d378e66359a592cef11b661bcc0ce800f0ac615b426384f72c26188469b84771de62c947754db3801e11942338ef510163ad269bc7a71a9e359c6b585451ac2472c3ab8efa964b1eac3168b251d6a426c37586f90d623bd2592c5ff033a003c4058ef508ca48b43274afd8de63bc457e87a90e863bc40ce800f0f561ea41b38371038a3be417d888d03d6007402780550bee3a542228eb520ea18fc77b4afd801e0d9c2b183710ada187431096331dea3be427b84651abe35a439d8d38952747bc97c47bd8c421ef2546c20b043e3cb2482c4ff1e7d23ae47586c891df492c4398f2e880b4c8c00092fa823b3d7c08e840510e122366ad8d510e7634da421c04f05da4d4c0ae484180b24b12403cf9d0f0a3eba402c20d25091ef600787a92722584c3a1478392da1a544a8472d9ece018c2358ecc860f08247a041e584e6349a0cec40f03ca0c1c412819d0e5a107420b8f5a8e5b3a8c2088e9e833b07942078307104a3a840ce8f58860f103c18388f90de7003c2b785630de50c1e007856f0ac60c1c379c47f101611f2183c6f3060e079405187bd1d423dac2198f6c8de70c1c30b840f001e0d9c2b187a706e215b4338866f0c7e1bcc405967f0e5a1c443c184f305f6171cb674783860e103c00786170cde18fc32081e50ad20db41b8856d05de1394191851d0f7a3ddc3c18f448f7b1ef475184191d491ef620e84211ef51cb6183800f081e19c4379880b0ade158c23e46f3801e15bc2b186f326c611fa379c37306ce1ab413143078de607941838ea68de70794259d26109663a8a0f2c1e50cf701dc1a241f59ede3d7c2088f7c83cb103c0079270813f027c0f28f6d08223dea0f2c42508263daa04fcf591eb610647ae403d801e0dcc1b381e503d61874131400f83fa003c0fa86f31e5e3cc4aa388db238a07d4007809f1d361bcc797842f007a07f423b8f3d0cf6131c46f92e900760474774805905da057409d8eff00ca062c04281211d751bce0fa8f3100ba027c0fa8e9b007a003c11281fd00d209ac2248f330dfe049c902426b9e6611dc79e85fd084601a490e805d0de607ec0938f3b11b2237c321924b25d23cfc45d80851dfe00dc77482ed09ce4a7a0fac00f013e09ac01e81fd0c5e1cb446c886d211a3a4c402924b0f7a3abc9788e971d4201d49bb81f4900b21f475047bd8f7a0c0c18d92cd1d2d1ef63d487a711ee3a849c08eaa8e5b027c01e826b001e18bc0fe851b08ee3ab42fe865524c23a8a32bcea308623a9228dc6ff1d4509ae007826b0cae108c033851a8cf717fc21793648caf09ac43688d9001e18bc01e81fd08ee195c2fe8f748caf3dac21a904484d7003c13584350967108c7b544778f52210a135c03d0f52210c0fe803d001e11dc135880708ee23649298f5884d7546c0fe8067259218bc99f83030966195432b86ff1f0650fc396803b0792121c14d829904d607f403392c90c5e4cfc0df927d100a4ba48e294570cf64d92396c7a90f4e3d9c47b8f628cf71e9c39b87330e5a2234227867b124a1ef4725834d1c1911de033800f007a08940fe92c908ee3e04093884091c31954477927c9083019c964862f267e0c0c3d388411f523dcc04488779006492c9cb88e8908348743a7864488ef003c90e81fd00ce00f43d4864310824ca4a5b887711c212cca1f8905151a11dc73d8eca951b1ea473d8fa0920b188c3d582ef03aa3e84765847b0d71238600781fd007a019c80b884090ef458c7c24841a43a190c84687a91dae3ddc7b592f1024e3c1442092e911be50fc7ba884385de39ea420c07b00ce52dc0428ec1006e02b48648eee89671beca23430f87864a5a0fac3032705003e0fa803d044a027c7538f3700ce07f43d487a71efa049c1a2800f1f2e3dbc83f9367060600ec01a803711ee3d7c7628ef31f3602b418790f11e15003e3d3863504e64b2437b800f10820ee444d84b30b5a1f8c7ce43458ade2c920fac03d044a3dbc112809f03ea3a9a183cf6f03eb10747be41b1a6763e5a01ec09f007a08ca040c7a90f4e1de43bd84fb06061cf201ec08110860c1c04f83670ad20db41b8856d007a197c32086610c7e0c8c0fa81b10a3a194c1e2834483630d9c1b687a703620f1443b88e11c3a385c472c7571f6123863d383351c6638fc7d848778f4e386472f8e5b0ec63ec21a2c34518d906c63d387df0fc206c40c1434598820cd462841f586e2) (ReplayFast.packedGroup 6 0x674092871507b6196c1f1c0b706e60d9c13187a90f4e3e54302885b049e21c46d08f37249623a427d8757103e3e6a1edc0b706e60d9c13183db1f2a093c6cf411d973a1c1408e43db8c5a17fc328411d8c3a002c7a082091e82002c1058ea700160674007820b040e3d3491588411f32047477943298f565aaa18fc81326d506c61d085792be9031637987ab03623d7c30b80c5173a0d1434481b11ebe185c00787ab06e61ea41b381c50c7e17dc00e81e904c6003c0d88f5f0c2e1ea43d5863f1e5e4a0c00582091d3e0bb6095934c8363002c1058f2e818b3d8406286b08017002c37987ab03623d8430e86b1173a1c147b441b180163d6c0ce81b11ebe18b42fd86f90caa23bc46c41b180161bcc0ce800f0f561ea40e2861705da03140d88f670c8217dc50e8a130d2a285a176c7ab0f5228342fb81fb8c7e2e720d8c61700163d6c00787ab0f5207140d886fd007906c6007819d001603147ad87a70dfa360c3ac87570e7a3cba062cf6900e71c1c5ce403d9afe197450d85f680171bcc1e5819d001e1eac3d487a7038a00f4022800b0c0a01cc30b80c508ca353c6b48a13141e35ac92785f710e2189c31f86410cba359c6b286ef0d163ea43a887ea818b01cc30b800b0c0a00f402281470de6067400781c5018a06c42639613264621c443d924b10124e2c751804f087e0ca49078f0711763e120d8c7a90e8503160a387ab0f52158c2b684f71f061004269840b1ae2285434a85f70cba35b2039c00b007a01140a386f3033a003c2b1856d00e6188427b80c50c5a06c47c184d31ae2357c34a9098836349048da88e2818b3df47cc846509a6357a039c00b0c0a00f402286f30796067400787ab0f521e9c0e28073018a3df42328d691426283c6b5924f1aca1a2c2fb88710dde189c4368f970fd6190c79b8f9b0ebe21f2062c07300161bcc00780c508ca1be46b240c58c5a002c01e819d0f521bec06240738016181401e8045033a1ea437581b10c5a195484c88db098e134c8e2924100e506c6375800b0c0a00f402286f3033a003c3d481c51efa11946a78a13249e111443a804f11ce07a4124936b29623e5a005c03d0de606743d587a900163dfc30e86b10dd60c7c7be862d018b426426384d300e71d0c7c1400b80161ef401e81470016584c0ce800f00e6191c2208d51099a134c7c74073807a051c00596130de6067400781b1111a134c6a88a15088611040fd83da801700f4379819d001e002c06280730362223430484d31aa228540fd8f9507b61a3a0fdc00f0f561ea40e2880b0c3a3b142fb865d0d6106c6007936080e718b403986ff213501ce01e800b018a18b40ce888d09a601ca062c7a90c421d0a005c03d028e1bcc0ce85630ada13dc06281c50ad21ea42b787ab001e067431081fb036211dc007836d0f4e0dc40058d751b0e1d3c3b183231a8907ee2a28543141a353c6aa85f7093e355c368848c836311dc007836d0f4e0dc4005874f036235dc3ac83231a8106c63a7836d0f4e0dc43ab875b06463522005c621033a003c3d581fb10161ac435c86eb049206c47668125001506c63d487a723961de479b8643036107ee3d38f952396018a062c4c70c5a01ce37f9098807b1bcc0ce800f0ac61e9c2b68afd272200f426384ef00e6031402084671a9e284c6b583e30a8a21c48e28d671ac221b446d875705da24e442181fb080924e63d587a9038a185c2fb86410cba1ac403142ed833a238c17684058f4e3e6c3be907d1e6d0316039800f15fa4e442b68563007a13bc26386f3033a1ea43d380c51086101434484651a9e35ac1f085450a9247146b38d6111b61d5c4718f9d1f361f7c40f870e91c718b437c908a880b003c9c880c51086131c0ce88e3108218747ca81fb11b623648e2924b0809238e0079391111a0314263819d11c6202c75e8ec50f2618b48f78be691c73d3c7ca87930c5a2a4a446c00f1f42202c76548438bfe18247cc40c5898e003c9c882ed10860314347880b0c123e82421c19d001e10fc5f2468f833a003c062880b1d5201a401d9365024e49ca176c617033a003c3d587a90f4e07142328d4f142635ac2a285490bee359c6b086410cba1d5c3ef8fb080e7003c57e9391007a01641b880731efa4e5494e967c80e72bf437988431efe18b400793911f0618240ce86fb11c6195201ec00f15fa4e44379819d00e63e0c01e8ea300d200ec1768ec30d1e3df42228d511ab61ccca8388df25d24252347c00f27223e0c3478f7f08d6102a347c6170f560c7c358440b9ad234dc6af42ed801e4e447c186090de606743d583730f520db40e2880b1efe0bb430b84010886102c50e85f70c7e3ccc1408f8104e634ca205c5290f561ea47c3840b0cba17dc50a8733143510066a88d5b0e663562176c3cb1efa111431686fb1aa228246ad8d4f0caa1cbc347917e807b01cc57e8059001e10041768fc3111a00f2200c6f3001e4e447c18f4708023dec26587951add1006421800f272201640ce837306ce24e47be9093087e100413149399e8e3dfc7c186090c5a4834471c8db238a216c0c58ec2911b057406a935290b7010442d4843801e4e447c186090f561874358831f1efa210c7c087051f0d210e0ce943b1e650c7e3848f8680e7003c57e93910de61eac592846508ce01cc30b831f07b61ac43818b9c87b7)))) (q (q (ReplayFast.packedGroup 6 0x7ee7778ef51df607ec774426b9eea3e847d68f3d03f71ab437f84ff041635ca037c6ff1ada39d410589051e6100f601a830700164874007862326c615a42b1856d007a10f421d8f951ede3e244058ec5024a01bc91588411f3213cc779937d099e1ab40fd8643068a3e6c28e84ff025e2ea20fdcf3706e60db41408f970dee09cc6ee406f806a002c01e843d08763e247b7921d033a3d3479b820726724cec7cd86431f2d00f60058035001e01742b78569006f51440504035860e002c311800f007a00d442081fb04d6002c90e8627033a003c7b88f6f1dde202c31f80371d823dcc0378f3084d707ec007800b0c4600d4420882f05de00f40ce8f751dde17f401b81e71e6107ee01e8ea0806b00f47508127007a003c00593630492487401a8f6f1e8a3cc431f821d00ce172c7b94035807a0c1c005921d0c4e06740078f7110163b047a28f31006a1bfc062806711e209cc7bb86431ee5020e2e3830e807b002c90e803d0106146c37b8ea70c7e3aaa041c03d060e067400781270dfe1bdc0418f9f1e76102440594590961020e005921d033a003c31f8f951e6e202ca2c8ec4807b0674005921d04d607ec09383070c4e003c01e863f0c863e5479b880b04120ff4934403d860e003c01e8f391e76202c0418eba807b049c183800b243a188c0079363033a1eac3d481c504124cec7cf8f97101619042588fa9006a18e401e88250d5a355a0fdc1fb1d4d09ae0ce826b07ba3a6c755820b26750f76323800b243a1914183800f033a1e9c0348221081613340938085006a12c440583dc899b200ca5e887689634cec764440b860e003c79c8f3b101641d475d426b8c8e0c1c005921d001e0674321840b00d208842588f391e7e202c09383fd010a499c9748f3511be09ac32c878d1e5912c60058069243a190c18384cd00d2067409384b124f91336323800b0c460674007803707fa202c0318ef511e221047a744b1833a4ca21fec00b0c4606740078035168e21041fe440b80164874321800f105e067474d8eaf041601d44788e9d05de3ab492a943e860f002c90e8627033a0c1c23b840b1d4e1be42fd8ea11d36082c953440b801e002c9b1868906e60d9c131800b001e01742b785690816123a23bc00b03f6487223ac4a11cd9101628f877c860f1a24202830687fb3b1475d8ecd07fa3af2202c00b243a07ec202440984123cea202c00b0c460f443d481c529621c3a183c30700fe1a24005921d0dfa07ec224800b0c460674007856f0ac615b441288f91aae120c4ef880d108211d2200c84109e50c1e09383070df2002c0078221080a4d8c344837306ce098c1a2812d16910c1e007800b080a48745ce8643080210e4183819d0f4e3dbc79b8f9b0dfa08246c18d730ec641fa202c00b080210e4344840900161004183897b0016100421c8689001e20bc1b3837126fa139427382fb061e1c52200c00b001e15bc344882526c6158c24180d9060e48740ce8b9d0c7e4cd438a81270dfa2e5a183c6890016003c9b1856f0ac60c1c0708482860f2094108c54526f9079e108862f024e1bfc470406f84e60312005c40100fe01bc379800b033a003c7ac81e71ede11141838f7110163b0423382211a9d0c1e0058f5903ce3dbc037840100fe1114379819d001e11946a782111e61079e200800b1eb200ec03786f3033a003c0e2861708ee3dc43028465249e21d447381e704920c1c7b984b10dd62452183c6ef26d5079e0058f5900de11dc7b88465080200ec0ce8605249e21c443686170792003c3d587a9038a079c849801d0bee19041838f771e623dd440282ef1e89100603786f30016071420086171eb2101423b8f7108ca2e74258c7ab0f5218fc2fb8ac10e0e3de223bc00b0de60ca43848f78880b002c03786f30dd61bf41948f708803002c750806f00163d647b784051ee2013c00784011d823cc49408ed7081701dc99e44018df21002202c00b1eb201bc379800f10160ca476086eb08033cc4a79820b21350f8e10f8f4a860f189c31f86411ee63ddc79886770e3206fc3f542ed8f221e5c7a940c584120484033888080df3dac005c06f001603147be811d84163cca062cb9d00de185c005800f0f561ea40e2863f0bee007406287071f0d03163d587a90c7e4a0c2b785690f4e1ba424781031e66082404d8ea280df031400586f3033a003c3d5856f0f5215a43d381c5173a047430b863f250617dc00e909305da01bc374848f020604441838f390412026c754430786da1e9c2328acd230627a2037c37306ce1bac383826307c611940378ee3060e0f6c75843e3868a3ce41048ea907b704acaf442ed8f561c0c358411d818a003c08e846508ce0bb47ca880b1d890bb6062811d08ce102a08ecb9d018a1bcc0ce800f023a0ca41768f95068a1bf4727844500ee4d340958f9d1d8a0f8c1ed42ed8de6047419480c5033a0d14202905710e221d4925889b024a21cc25886f91e710476007811d05da202c7628401080a3aca176c11d0dd60314005819d001e11dc7ca8ec500de3b6c79b820905da3a9a037c60500de047c25890a11132225c0018813238a492c3f694c301e2174414486a088ef0474205c56f0ad2123c202c00b001e1014205822105da3a6a205c20b00150bb603b82ec880b082c75d44018ade15a4a25411d823a03143758b9d0de6) (q (ReplayFast.packedGroup 6 0x233427d83d11ed2002c7958f79006a21c492588e391d23d02470cad50f4e2b6c2f485f3159e1de447248cf87a20f5427b815b119e23842a288cd14d523863d38a7f14f617a42f9877911ca29da467c00b1e560f447b486091ef2233c207803510e2492c4398f40919f23345598735156123367bc83d111773da42088f869137002c795802f003a0b3416d815d1df91e5e1e88f6907aa13bc3cb8f92912f0f4c1ea8faf0ae1223648993c09103162c0708484908722fc41bd1892781100620085b2903f12842da46518b0a207c328859d0b8a1c1c2e44825844e07aa40fc59d103e16142e4481f903206dc3f048198b0a0c3a406cacd27a6292a328c3d1088218e6007899c88cf469ca3c431793fa03a45334307860e2b0434e8a3e860f1a5434b8a3483ef166c28f40a7874e497a01fc8f5103203c2007c00f007e103c2f485e1014e19ac007840f060e07dc01f8651014d003e01f8307081e009400e8413084a003c05042ed8c0e54320fbc3d1222d029e1e880a721fa10c487c40a7883e1064881403f87a2210c0fe803f03ee42d417691170dd6207c3838709101a029c88742ed807e0f44350881e83ef0f4401f8843060e207c1148881044e20940fe840f0bd2104402390bd00ea07dc89d831705da464c8a08639227d0c5e01f841103ee44ec1e88837103d07de01f830710860f4440f8411217a18ec03a82291102089c41281fd10b6119c41a903d10da07dc43e831704d20c0ca9b90609103433c20890d6814f19dc053485b849a517a31cc6390115119e1269518814f18cc053403fa1720f4487d88812122210c0fe8307223e109c895822921a6216c098803f08ce407a440c3d121f6210c18382272256109c88f487787624ec242dc01d081e009404e830690870c1c2078025003a028241bc709222d20961e889110009207e40f9101082a44e240fc41b08224432406d13d08224442402d64112391fb65cc8421086e10b487e47eb8b4615c23dec413083e3fca3c5c3832c2d0c1e183878a8f2f132c4d5478b87a21e2c7f88ff708223ff23c5c3d10f16107421490fa8f170f448808417223d0fee2c9839b07f51d7ea5985b68ea32ae43998ac48de7160ca0845c58b3a53e2205c75700c5027e2e283d307aa027c28d85c70b7a170c2088f790ae1027e20583d1013d102e1e8840b222d17161e983d107aa1bbc88b85c50b7e027c2b846ef87a2171c2de85c31ed2467231cc8cb2479029e03a8273014d003e18383d10a52445c87c842b224208a411390d1000a42dc023860d0c72449413986350dde1bac38491230cee003c47588348ddf0f4487c842b22421a86207868f8bd21784335463987a243e421591210a52445c20785e107cd0c1e18383d10c7100fe098812f203e00fc81c465b885e57ca32cc477020603944f48ce714ad19462e8812f2bc518e63118fed08323fba311c42508263fd2183c42d060d188615f838927711746012801d0139172e0e081c306bd16ee1cf92028a37171c2de85c31f0e467228ac44307ba1102267c12f088513361e995708993171c88544b18b8216ec8ce447787a616a4080848e881310242d9443d872e0ef2205c5bf0b8a4672204c5910b1e164c2c683d313de2bac246848f0daa040457084ab12b110064d7852b13550ff64e28533135d0f8e4d5853913890f76334809a865324d425089e8861f1e9c2cf919c860f0f44219842121f10bb62078611235107ee0348039106d06763008654823b0e0434b85790f65028e23388cc80df084c86c40378cfa5a243584035808e4c8a007c24d0426073a005c19d0016487401a80371ef601bc0078f4708ee3df4799821f1ed6552c99c85151f0a190c7c0400f80de00dc01a8f7b001e002c41786230ac615b417788411f0613cc77884cf08ee3df408e8d6e80df00dc01a8f7b00164874007882f01463d1c1778f830f221e1c03740a38f1e1e5c037cf850c823df201ecf570f2e3e7201bc037006a00f47be4037806e003c005882f06ce0dc421c80a3119d00f601b80351e8e01bc7c185fd0f2600f2037ca87001500f63238037006a002c90e8627001e20bc311819d06ce0dc439582fb09ce3dac92b8ea313be01a4989403781063e1c01ac00b001e01742b78569006a00f421d8036807b002c90e803d0c862e7201ec30f007a003c2b4856d00de07ec135851d1ae909ae972878b1f2107ee1878a8d007901be187803d151a00f418783dd0f1601bc007800b060e188c1e8819d0f5207146ac82ed07d607ec13594b106510f76007803d061e0c1c7c58f9125ca0f8c37f82ed1afe3e343828f92861f01bc01a800b0c46003c2b1856d24561002176c6bd173909ae7b884ff00c507ee7b98fa909fe3e32037cb9d00164df4311803524ae00f4183921d001e4d8c2b487a70ada190c28e806f1f163cd47c886ad0dfe082c6b98d830eae35fa037c5690016188c01a92570ada4874321851d26fa00f4183800f26c60db43d3837100de09ac0fd939110820bb419186ff151a35fc6ba8d451b0e1ab43b1806280df15a40058623006a495c2b6921d0c86147401e800f07a21ea40e294b100dd09ae2b4800b0c4600d492b856d0a3a4df401e8307001e4d8c0ce836d06e21324267826b24560c8c546830f0d5a3dc47a78f392672018a187c7a70dfe2a346b98d431b0636048a891a70f59) (ReplayFast.packedGroup 6 0xe5c1d086d914a106361bd8381145d00be0c6802f0f4e09f42d58a6a84fb00bc0c68a0915c90636017818d04fa18e44da85a70f4e19648ce8529099a15ca13ec3d5005e134c258827d0f4e2a4c2e046758cea1a848b6878921d91a863c2879321ed19d687a91750f1a45aa2e0c7a7060e2dc42f085f307a216243a19173119a2b4c54c82a5146d134e1ea802f0c721f2426985c10fd1134e3d3919c896309f424dc5ef0bc21aca183c30715ee291c34c8ac887ab06cc1ea802e8817280450988b7143909f6017827d03660f560d48ae4861f494c41a885a84fb00bc40c87e904fa0f448858b490f4e17bc2f085f30b4e2b948ce80d50b121d0c358902922b6454c2358751159109f601788190fd20f4488585e10be622042c4874322b609f423b818f1136134c828427d8dce00ba0c6c02f0c72170c187418181b247aa017c9bd005e17bc2f081810de62d243594181830200bc2f485ef0dd22c9431c85290d7a26d40c68b49054e292a0c6c4ab280e2d2415389d2830300bc2f485ef0dd20f4c1e889310206243c4f4402f8bd217bc37486390bc20f4c2f986b10d421674247827d020600bc0c085490a8e1de44de818d12de259c3c1840b12b106362f085f30e86272c28d84a30b8e170c3a88896830306340c08ac112c212745d08653096106062f785e10d6206044a889670f06126c3249144830317440c0418d955a2aa44a584a30a350606567849d09522b02017c5c70bde178435885e9005e00741e985f307aa00ac335866d0a92151c21f87430ef22be40718585238246740ae818d06e2002c17c83490e5a2bac33a818095d72ddc7c246758cea1d643ad8aea8e5b17a42f9877907a225bc4a8895912ce1d5c3964af98bde17843588585071a4674578c00b04bd1a862f485ef0dd218e435e86a10fbe26d42f785e10d622c942948af90cb23e1c2db8af1037608f42f0801d074e0e141e2825f29ca08940f54af9964a0f4c081848f0b1a16842948af88d4326d42f485ef0dd22c9431c85290d7a0f4c35086590206123c2c685a10fbe2be60d98af8972f0e8c5d64af9936a29dc2d98b97117a1d3c49087bb15f22a945808ae713f91a8635085ef0bd21ba413487df2252452c861820b12451a864da8b990d421f7c5d0c3d1221644a420a914a9733129424c8ac0972f16cc45e918512422e5c57c8acd1732127c8944b97975a4f9c5cb4b9995f22a9456689fd15d645e424f850722b92e5e1cb89e2968f16442c989fc95e322f445f8921231239949f3880d1601286e005837306ce097a31cc639164a11dc00783d11436110c556894b0536294a50dc651136a0f5431c83d30b52123c0cf848b07fa17a42f78b250dd21e9c23b8025003a027450d8a6b15e21fa48a14a1b835218e632886bd0bde17a42f083d1143618e422184410cda02641148ae50dd20e1c1d387df0789286e328800f168e279454a8aad072a286c45e89b513ca164c54a82a5294228c45548b4987a60f442c580e108fd2d1e32885e90bc20f4422184410cda02640dd4a1b9242461432889b507a6164c0cd93e701ca286c2474b2587a616a4088848e8cb319644b084a115812bf62c48e8295e319444da85e90bc20f4422184410cda02645728af10cb3127c32c4af19582128423b8960881310242db4ae78af2164c3fc85ef0bc21ac42bc837b0f664f8414c830714ae28361c68a0c95cb169c01283d3005649642464ae195c225842538aac95c312ac252894a95b72e8424f9482959f0f4456793f9082a2b562118fee959f0f4487c865b22412af61e983d10e064b7a549c5a714d525ee1da897a951f0cec39a874f09a92a1e91883bc94ff0064aad406f842e01ba53dc669013929de2bc857715911f3e3ec83ab10b21f3c2d196be8b6347742d84a6b8b1646723c5c3470f1529661e995729437169c4e84a178dd20d0a50ac3bf06e9283eab183c4941b03548d148818f4e583a1acc3d307a21ab444042df86761cd41bd886f05be247c1ac94d494130f4c1e8858b13d3035c23f49af81ae48d24bdc6d7050925568ca94229273508c8ca87b49223162c06b8192920b03548cf48f1872e23c247cc3d107aa533247ac34726411e5e1c1879691e30ddc94a968691df1f9c11b431385760cc43ad831291d71d6419b81ef2161238683d82091fa5233ea3d935a919b4474269818f20a9226e4aa8a59052e2a623cbc2bf068e0bea32cc4ab12a115ce2b98abd0cb2243a266c4a1093e15cc1e98931137a243c68b8477279e133407286bd21c113461d08bac83a746743cb87a70bd217cc46784c703a61de42a58fb103021ccc580875715cd06063d385f30bd21de47d88f79005e009457285071e2606ac0c041d389f60d9c0058371119e131c017801d07a23da42698efd02ba0be444d87970c123de4466840f09a22bec39788e11f6218dc0e983c790fe238a0e9c3d11ed2002c7958047037a17bc2f083c7238a47d49b7927903a61a4423082490d723e92470c7a700163cac2f485f30ef60d247a081ff143513462a3836700160dc4263802f003a0f447b484d31dfa057417c84d10a521e9c2f485f30e662bc458088e10e9e1dec1a38aa311cf0e5cafa48e18f4e2c041b3800b06e20be47958fb10eb2201c547843f06923d047588203143923364668ab30e662ac2467c79707a23da430488cf11c2))) (q (ReplayFast.packedGroup 6 0x26d40d981a906b229645a383fd117a24848c2846b047a0e9c01791e913f244ccb4d89dc88d700bc2f785e90bc217cc722834287fb00bc1e985b32baa0ff21acc01d031a26d41ac8a768817164440f43dd868e2d4a1e8c5a10a4d0ca63ab949c860f15e46784301878608d20f4c9170426085c0ff90ac80c7488c9eb404190de14cc982401d9302007401783d1266200bc68b83d1003a4b64344834301ca0f4c24685a726860104aea8063031a26d44de86f30a5207a44fd85790702514c20441e98a5227444e5857916890316081834280c7007450482a7126101064ce801d0082018c01785ed018a01040c689b50bd21784570866b159d031600e804100c600949d3406387a2126c2404041803a1cb4535858d07a60f4496f8689141226740078529031a26d403184a70ba20102031c93d0b7a25b2020c3d1159e1c242b9401d831a26d4020801d0d4229dc1e9802f0686039424685a10b4e040c23b80630a9e003a031cab719ae27945558ab10a66509200ec0410bd21784183866f07a207a4194910522460c1c020802f0bd217842f9801d04520d2c800866b0f9e1dec20b8ab71502018a00ec1e90652436c1e89105003a001430681fd005e453489190bf00ea0314964883f23ea0c044069024818b08ac00ec02f03d20ca48a691230c660f448828307008213b485f900104e6105c01d8a53018a0074141812d20490ca62f785e10d710c1e2f785e1060e1e0c35a430783d2010401783d1224645348829145082a1e0ca21401d955228c400e802b01c64ab44a541e983d201040c689b50bd217841838a5914ee19bc342800f0a52102c1948a47149616442d788bd117e24848c4913310de28ac51383a506960afc7d187c8865306344da830700821a140078529081617842f4866f14ee29641948acd159216442d788bd117e24848c4913319e221bc542872b0ea229c41a582bf25390ca634e89ca860f010434741e98f060c1a020c5ef0bc200741e8802b081e0ca41ee86b500821114405800503d207f404c80e310b611ac2fd91030ece408a235c02f204e093c23545fb8bf6007401580e30dda2b0451f896101724074a1d901890b700bc1e89123229a44148a296d9217d11ae01783d1220e00740158a35140211ac04c80e3204d2036973834290170f4402085ef0bc20f7435a8329081e00bc1839123229a44148a2860d287642fa205c02f07a62bec5628a43116e1634246404187ba0ca402083d1088613b400285ef0bc21ad401785e9003a00ac336809901c626f4205917a8083007401581b301c610fc2f785e107ba1ad4194840f005e17a41e8866d03fa0c1c891914d220a409480086330082048493447c98352274a205c24b13010f760c689b514b20ca4207802f0bde178400e83d100561ae40d980e307ba110c22285290cd207a4002840b042a400c7da8fef20021d9e302887887bb00740d9802507ba1e0a205c40b0b222882194c1b3005e0d0c07283d3091a16a42d3858d0ece14a40c689b5065229dca1285b3074622fc580918910191e0e01785ef0bc21ae4387476787a2110c220818d136a009400e84cf07ba1962267c02f06860f44267472d805e2e72379c02507a2540c221866927551bbe0058f1f1e32132c7934685955228c434e8ab28ca316442dec579070216163fc87b28a37002c12680048a2301a4a2643d586e62bc20e9c41b086a3fb20c6c02f0b89027e3428004805f06344da81b7031a26d440c809f154a16142de919d00160dcc1b389cb005e1af40e987050a22097c37989e3145e2a5c9f391a727a5074e04f818d136a16142de919d0ca217842f983d103a63da47bc8f8708220f5454a409f831a26d40d5809e8a2306340d589b4813f027c28843d58a921d0a04fc397139616f40c689b50b0a194435e809f0a36171c37781d30e561cb4489892107aa4f9c2a389e48e5b0dec32887af2b121a24232857d0de62aa42a48ab88b7b06344da85bd0ca1074e0e988968a2b08540ff82171fbd12c61b9800b04b90f569f387c10b2a27ba0c6c4b10a2a14442c8818d0d7a0f540d48a770e5912c64cc85150a22063435e84b113491cb669293e7212e1f0228ac51508ee25d42888591031a1af41e993e7074624a4418819b01ca123c2d083fd14ee2eb228ac6bd0a221cb4017818d12a21b644a083a10aee2eb43508025003a0f4429485148e5b063401784a10db2295c3968297152d1cb6250818d0a2200bc36c8a570d7a16441d087c1125220c4a8081a906511a865be84a1094e2aa231cc15d032517063b382f68ae7442c8948417200914460178a5913a1134e1c188f4899b16443dd44b18aee2eca1eac6d9005d06360c68461005e1bac1e983d1157a162c96f847f0e0a442c894914b174218b42ff8317000a202c0fe908b271a23640008510862f17fc0238217271906361e983d125be063401787030d5a1a2452c86bd07a228241ea8b0112de15e42538ab708821b64294831721c10f5601783d5125220c425889fb12da540436c8a6289630f544948831124a462401785790f660e044e9893d2a021b6451143d58b2200bc35e93e70f820e8436c89d484fb59bc9f3418d88ee00bc34486ad035209f40c68a4712da0a8c551418d8af206343d9427d805e1ab40d48a591226248413e8a4b154a0a2cab38a6684fb00bc35e85910f82) (q (ReplayFast.packedGroup 6 0x3ec41878f130a4e141c6bb414f837a021c7ce8f79007a15a42b6814f0c8207b410d831b0a3e0f9410c414f837a3de42b4856d029e147429383e511760c3e457830e87cb3de40de808707ca3e720a7c14f1f6108669bd88ba829f08640de8f791e8211dc6ba875910fa20fc8fa814f092b126c7c9414f837a3de445d800b029e3caa23bc0871f3a3de41f2c03d078f08a4187ceb1083a3e1a10cc1bd010e3e747bc803d00163cac27d8f4104363ec427f876304323e4c43e8229107e12548fa814f829e4aac7d7860b1df9086e3d487a70c821de210cc0871f3a3de40de84ff1f263e1c5ce84110c7e4dec7b441bd9e82003c7bc80871f3a06f43d587a90f4e08647d5863f043617dc55a84fb0f521e9c3bc88e5155d086e0058f2b0c2a18447b4830f1f49079614081e484334cec7bc41bd9ef206f47d588e3110e1fc49c08f40837b003c0438f9d1ef200f40058f2b0f561ea431f81bd1416356c97185f71f5e17e430a8f69078e081602391c523ea00d439d81d0837b002c79582291e823ac44748039110e202410c927c810f3d047bc81bd1f56021c7c9841f00163cac300943a837b3de40438f931e82107c0058f2b0c02081403a81bd1f6250d49879336837b002c7958205083e190c04040879ef2133c0438f410436002c79586011ef202043218fab28c63e1a043cf79010e3ac4211800b1e5600e47d8821b0c5a180432383cb037a1e9c7a08d47257a067440384770dd60c0c1f2887d0e7a3e9441f87f10eae1d4c8fa85d91cc21a4445c44779ef2108c0058f2b007218b430087a708ee13ac3ad84e5287249340e744eb8e7a1d5c70e44e58492191c403842300163cac01c862d0c020f2c0de875b0eaa50e443f888523ea4dbc46f81d10d2206741668fa50dd6476223bc7a71cc21d6470d43e580163cac3d587a90c32586c3a18249098e139490f8f688433049c7c340879f62086c23b8f791e8201e410d84eb0432021c7b4421980f2002c79586010c8e4bd47d78807287e0f9446d813b23ea086477e44eb899e3de223bcfb11ef23c4c7a084cf1189086e00582171e5508660058f2b00861ea40e8860b059a4adc7d740879f0e002c79580a3274e3b3a01ec2191f3a021c01e84771d62002c795821b1ef108662e08fb108ee3ac47ab84eb1f26002c795821900723de4a168f408b83021c0f644eb810e13ac0f68fb089d73d5c2f68087007a002c1b383710b820be46f883091e8100f67ab803d03da3ec43c4878f1f5e17047c9403d9eae002c3d483670f4e0dc47ce803d0f263c247c98faf0ef619cc2ed85d0810f0c0c7ab800b1e5611dc758821900720db43d383711e820c8c1908f7910fa20fc42291f525d248f40438faf1f26171428b81d1239618047ce44779eae11dc27585ed0bd21ea41b687a706e20c8c19086412b05170600587a906ce0dc42e045ed80163cac3d482cd05ae59b47d745e989d611dc00583670f520dc42f485c18c261704b3645e983da3ec47ab800b06ce0dc47d782f91e821e242f0c3091be113ae7ab84770b8a13aa2e8d2bb09d20bda2e2c00b1e560b3416b82d51f5e3f1477e44eb9f3a11dc7bc862d00163cac3008f57042613ac97a8f69008e10540e8883923ea47e446d8035249e195432784c708c21bac9af8fa489d73e747bc8f5700160d9c1b88faf05f21e4c6fe84cf88363e1a23bcf411f26002c7958f5708ee3c4c7bc849b09d511de7ab8f9308ee21144428f7910e6126e20c8f8688ef002c79582131ef218ec43e902d0f4a0c0c13495371dc51026026924688030db41b8874f064649221fec00b07c73cac0ff8f4087a70eaca69436586de0d9417b40d3801e0324069435997c62fc419d8bde831b0ad462c402b865a59e200ec7572229003e007818d1369003e0078529003a2bf41f1800e803b003c294801d07c6056c47c401d8bc217cc3a2400f803a26641ac89d10b5a003c0154359938a50344e5402f8b4a06ea015c35915c9009625585b6801f06344da8477004a003c3d385a72a89003e0158529001d00ae5a3849b141203940818a77005616ca012c025031a26d452c8ad9093611dc01783e301ca040c5a38409005722f48c2802b12e900be017936c804b009440c89ab004a00742f785e10be626d41f187e90e860f4c54f8aa11546282439986b1286e2a5a1e9c02f105226f44e5897514122b9a012c02f0b8a26d41e9802513a10f4e50496d6804b11dc4da8b4707a622f4490918508ee26d45a3802f068603940819449004a0ff2007c00f099e26721e9c02f07a6575420045bd85c209dc5d644978b3e1f321acc02f14b20d6441443fd803a27d4a678a9e86b300743f4402ba892066c1cf8a66804b27f49db89d4803b06cc0d4802516920072012c18d136a0ff44a8857706b2196449a801d004a00ac24b811315ca4acc4b74497831a26d41fe89510aee0d6432c8961003a00bc1e991d5092e25042d3839f285225ba1fec01d031a26d41fe8577169226921fec1a9031a26d42de8ae5168e0ff445e91850ba225d21fec18d07fa26d22e8c02f003a4754072944913a116f61ac802f0bde17a42f083d30be6391424b85a70b790f761d283dc8b7b26f44e889752b8a26222d7c347242516362c893b68ae712ac28ac3a1285113b606a825c893700bc1a1446bab1a145411090a286b329644e8801d031a) (ReplayFast.packedGroup 6 0x191c1168a8d0ad21e9c2b6808704d614840398d871a8a35d43b18f9108623e12043c5690f4e15b420240738f4e35741b68371064234fc2b4856d0a420d046a94045808a021c01e80350f4e081403982178cca1f840db87de840b003c00587ab0f5208142fb8217045619c210bc65f00e508162f58b2283eb1eac30886b083db002c0f68f171e4e0b6477341eda4ba0b5c16d8eea83cb184404041318e0e19c2043c131068a01dc097809d009a15b42b185690ade4702040c7090d65011601a800b045a01147af808701023dba022c00b1e423d34109836706e20794680804483cb002c79082d705aa3e648c88ef2810f0f5c043404580163c840228d0b049a092c0f6408180163c847a6821306e60db479b84011f36020432181e51f2d07b676281611f29079e005821703d907463d4861f107502fe32b8435086e3dea043cdef03e900d6043856f0ad2514401a80bf010d06f676c841b1dad053e79b8f3108363cca05fc051017d021e01a8045010e00f4005814f037a0744002904b1e423c8c74c8f1b024e088403488fb006648120e8c00b03a212cc10b822f1a2107467be8f951d4e3dbc0938607042a10740fd41bd808a1eac30d86b30e0a2e720a7c04500161eac0a7861b02c21acc3758705037a00147908e991e363ae4792822120e906f61258ec51d863a44760812726e9053e005814f037a049c0e88f231f2a3dc437f937483a306f409380a300ae002c12686fd1e423c6c1108069240906f60058e99049a3aa20a7c51b1efd028e00580a3029e3c8a051c24d04963b1a022c00b06e60d9c12e816107a900d604380351efa3d7c022800b04923c8430680471e6e07fc0e788351ede10449294045810e00d47af8f7d007a093c0438035008a002c041cf2103fe3cda022c087006a3d7c0058f210c1a011c022803d0f561ea42b1856d01063e2405186b908c249e443d87f503a20b343a28f9909de132c16687a90e9639647cc87351cad028e0438f8900163c8430680470ac615b430c941d1f324c1c265887b0fea07449f68e56806b011401e800b0f56028c0028f5b008e183410b81bd1f0218a437a81e71bde488418b88db08c247148fa86b9006a074430c84c71f064fb41028e5c83cf002c00282171eb6011c12488b923ea236c6f79220837b3d6c00580050f4e1c140de8ea3085e086412486b71b5a1184134927910e221b40f34219885e1c140058005008e1e9c8dc88b908c220d401b886d04d2079e2438f32837b04c400583730ade0d9c2b181e68147011401e800b06e615bc1b38563043206f405187050262079e23f9264826319ec1a2804b26fd028e213800b01463c9410b821b009604c404e8f3b00ee4a0476e40a38016028c0f381ed84163c520f3c629084e17fc37f800b03ce3c9c0418f1f0dde1e448f785251e29079e00587a90c321d0c3a284c705e2426477340a38c52109c37f87ab042e028c18b819d08c2236c8fa945f04921ae430c81e7268e1a1a0f3c5ff008e07b20dec03d008a086421385ff0dfe002c3d583730ade0d9c2b181e708fe097435c86b70c321c140de803b0442086c31492212136236c75c81ed83da3b2a10dc00b1e4a028c76441bd837a3aaa0f3c03d010e01140f38218837b002c74c8217008e17fc3d5862924420c5c46d8461238a47d401a945f03a2092435c86191d5a08140de41e7884e1bfc005856f0ad208bc0f38f151d36085c0938d5716861c14a2e41e7884e17fc37f800b06e60db41058d570e0a0a0469382731e4a3aac02381e684331bfc0058f190c0208641258ebf1e5e086c74f84350072079a10dcf2f00163c64300804b1bde01b49c28ed48433002c78c86ff04323a7c09393751eb1086600582191e32180410b86ff04363d8c79794631eb1086e1b9836700160974382821b009615a43d380370e8e03649a5421b9e5e002c78c860104d23d646f7926c84331bfc10d837306da366c3828f631e5e0a041398d8c808b021c01e800b06e615bc1b3856304be11f40228f5b1e323d7c7b086ff0c0e093410b830f1b3234442348ebf043208ba187cf5f0437020c6e34219a5ce3cbc0368ed4808b158c2b7847d010e002c10c80450c4a0c3c18d83c7000a37bc10d43c7801e0c6c37d800b0f561ea423284271c9e086c553870f1e4e17dc3218f290f0a394218dc00b06e60d9c12f8f211efa09342328d9908223dba187c00f0ac615bc23e800b06e60d9c12f87ab0f52189c2fb830f1e423df4126846514650c3e3178def1e6611945534045810e08642b1856f08fa002c1b9836704be0c3c022862f1bde3ccc2328d99049a3c52187c03d00160dcc1b3825f010e3c847be824d08ca3664127c42501063e22022c5630ade11f4005837306ce097c6f786fb0c0a002c10d800508ca36641278eb9008a088414f8e9902622e4a022c00b0caa4e3446d8045238a3b9c1f082f1098e1aea10dc6fb0c0a011c12693488433002c7bf8f231f2a1bfc023860d042e109c10c821b2116236c8e291f5006a074426382cd0d7508667ca8fa10432086e3178f388433002c791860d008e422c46d81eda38a47d4102803503a206f639b8e5c829f093c75c4087807a1e9c5ce8707010d01ce0398670810f0f0c3f0403d87fa06f47bc814f092a00f47bc80871f3a06f41e380871f3a3de40de88bb0c2a15a43d3856d241e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71c1354367ac8a006c01181b5013909aea40828b1309092e1938991066a0a2c4c282830dae1c1caeb89cc83ff07fc311893b054a25720ffc947153a0a9c51641e58b260e04a84408181020eac4e6808103ca0e9c0ff834d12ee2614144897c83ff02042fa83ab074a17ac3bd824b074e09ac0ff8367148223ac4ff41ff838a297c5018759066e42c40ff908486cf0a2414681b3126d09aeb2281e509d202041d585eb074e0ea42f8801b004600a40d98113013a19a450b424b81020e944c841e581020ea44b881e501020eac4e641e58102092c04083a504d626441c7898b0f4606240f2426b8b3202041c78925105a066c072838f0f820f040f3424b874e26120f3c27704e640d20f2c2bb2d5e25f2051c64f14d9020e2a493248103020426f80830102178c2fa85fb0e8a17c40e28f271e7a3ebc12581ff049a0f0c7658fa1031607940f6968b1409020e04085e30bea17ec3a285f10c0e3ebc04187dd0d6628f47d086fd1f05020e0e280810bc617d42fd87450c0e3c9c79e81ff13fe290452287a714923ebc01a8a2514761f7c2bc85910cd221bcb458913069624848998a28810317ec1b381c9038a02041a68656810317ec1b381c9038a195c04185eb0bc619b42fd834703ce020452081c7053e0a244b18a5f04fe0a04381812d014502062fd80810f4e2732040c5f50f4e17ac3bd85e30cda07141f185f10bc6071c0e2870701020a041358f251e2a3ca41398759149d09ae0ff8f3f1e721d641268a2883cf0d1c0f38a18810717ec1b3808309d219641a3826a8cb307240e2865785ee056c66344e9869a5a2a135ca190f4e287c1b385eb0bea07240e2877b140e1d640f38f9b05f20bdc66384e904d5079e50385f50f4e17ac3bd8a1f0eb20f0c7d84083838a079c041464f8e6a2b0a312c62511c118ae53d968a8c53071c0e4838506e9189e5768a790e6a2bba312c21503fe3f82311c2a3055e28f2306c51d0a3e1d3c0af88568c1715e498446079482289439a8a4489bf27044c58735138d121626f84848bff1dd442345fd874a17ee1c391a48bef1dc425945f3875a497a2f7c6d70fa914b6425852d1f7a048480845ed8f121e3c8b0437181c21ac2161c3a706e246641c191a5047a17b48c081e1058517b62f780e10bda17bc12d82fd0c3217cc1d3823d0d6219f414045f3874e08f41c1950506e24694a568205050117be1c1823d04ba0e9c1b888ad0c3a54148d283d509e917b611e837107060e9c0c5952b06e917663f68ba70c461ef47f642138426176410f821d1fa11766109908304423f2a109c2131d090dc61c1837100160bdc1b9959d036e0e0c1b8800b05ee062c1c1837100160bdc0ab838306e2002c17b815107060dc400582f90f52176491a87428bd30a14aab81048bb30e9c1c185d906e2002c17c83730ade158c2f1861f17361d0430c80a3090a06a42f496070062042405a45e980160dcc3d389df046a2cec68e8d1f1a26345468c8cab0b2212849eb968f117917661d38383078a06e42b785690f4e4f3c3ef45d18a5e53722e2d187033117060ca95a48b0b14c425385b68a4b38b41a1815f0d7a55a2290d3c123864f5a28dc58f092513fe3b8876b010d13ae2c98b4e89cb16442ba87f92781135611e80cb02124f8a267c59f0fb60eac3e8403f807e1b22265c4b9239912ce2d187cc89371cd419d84d4892b1b8436d808684b300e41018067289e4cfa12ac25504b20dd2182d02f23990af610492c880a7106c256926b25f5003e0568053001d04e609c8305057a208c0b644938aea16ca243c3ef01ba11fa09ac5a708b61b6c249400f801e04d2161c00f058511f6007918c88ef003c7f44469801e5592217c00f121510160078dbc8803003ca9e4171801e05c21f2c00f2d490f5600786de878f003c3714341801e52c218dc00f29cd0c5e00795f8861f003c97042db801e54a2082c00f02090b5600794da849f003ca854231801e4f1a10dc00f2789081600786ce83a3003ca0b41bd801e1a8a0a7c00f23b503d600780f48143003c9454087801e17da018c00f006101ce1c18a0e808b18ac2fe9088807b013c4124035807a028401a80450c8e002c1168b57096500f60508073008a191c01a803d00160dcc1b6822d04fe021c0e8814f04e206f20e8c74f006a011454680730a5200f400583670f4e0dc469a8d331a62074410282f91a421cd410d41d1806a01145468d330f4e34d43a780a100e614a401e81d10f26086e10c85c71a5908662bc85912bea16cc1aa92fe83a33d0c2138f46810f0dcc1b6827f0016191c1168a8d0a521e9c1b88323010e074410c85c7043634b469a8d331a62348c2bc940e843709c476a84271db108661b9836d04fe002c323822d151a14a43d38f2d1e7e3b443c685c71a6236146c38d7b0742086a043c37106da0c8c1b9827f0016191c1168a8d06ce0be40438d311a76351410c8f2d1e2a0b5c79e421980160dc41b382f904e20864769421b84ee15e45d6421980160c247948fad1dc20b5c1388d20814301143238035001608b401a80a1008902fe2bc85910b09021e04387930f1a3eb2043cf530f0a3d52039c04500e602fc0434205a3220bdc95c40a1951a2f92043c035008a2a34323800b046201ce01a800b008a191c1168a8d00e601e405080511b8e2f92039c035008a0db41b883210016) (ReplayFast.packedGroup 6 0x94c17b4055815e0ebc15f82ff00aa094c9b181710fb613dc6c585dd0aca00a4123810b03490d06a70834125dd200e06d87f08ff348d43fa817101b61fb40d381a901a11fd60cf87ed246a069c0d483af019602bc13f80d08fdb48d40ad82bf07160d24abd82f70016532c05787ed02e2362a3f8cd8b061d1fb615f83492af656a401447db857e4ecc17f834926a90d8e11e8363058a097c8d1805500511f3e7298e6a86730ce41ac46b5a30a248435a47cdabda56023e4c1d504591f1e2bf840a8f7b0f341e788488aa715542a987570a111e9619a833118551e4e61c832f18b91e467028e091cf21cec746478d8af248bc88d4785872e0deca068579077a1e3c3ca916916fd1e0e2bb840a866715e484785b284070ccc628420184023f9c1019080840308041068fce8ef30aec9e8476781fe0a0a3aac76311cd19fe2ce934084df19f433f401b803609ba007c01b001d125600d849489ff006c27f40d38036034a23ec01b08f90e6600d83988ea7006c669442f803610ba200c01b1cd10f9600d840082e3006c0b843d580360f921e3c01b07a90d0600d83c68637006c1a0430f80360c6a13ac01b04e90b6e00d830e85ab006c16d410580360412118c01b05a9086e00d8230840b006c10d41d1803608120dec01b03a1053e00d81bc81eb006c0a74087803603d2040c01b118d00c600d8086805300c400dc01b0ea6020200dc99500520a7400d402992ee00a43a9c24900351d4600c947c8e9715dc1fd472d81ae549a37dcfd52166421c1018fea8de7164c37645818b0215242e446ef8daa55da35cc921230a166435c81988ddb12ac93146e3a2d24e9236fc15f2c611ae643194988d6f0764a3346a1821e0a0a347c7130cfa1c52042c2c527d100e601c8601100620d446c8085039e0a9c32a465b8976203a315c5790e6a241c437406f80de0012314c00b09d9189e19d80a28bfb14a4279425580160952243c58b090d17461cd85d0857b109c32d40838b02020a033c067057917ee02692d08beb0e14b3545ef876a17ba2d7c3a50b5d17c630992ba807b185c01e45e38d4e41a223bc00b1e550eee3e3877a803f007cad84399868211da1b8c6112ad50c5e308914685d3002c174427587620c5a137c5a309fe1f42135c4a70956355a125c4b90a8a122a122c5a12cb907b69639223274907262bc8bf2838f057c9a241c5847a56aa051ca870b65008e06c957e803725f4051801b070a09143448023038e071412e80d501c207240f68a61149a299449f8a5506fe15fc3d9891d112a06dc2058a5c83db09ac2fe85e3004617d40db81a903165aa43a2824b03da256c4f8862701d23b7a125c26f04ea3b420f6c5e30bea1d144968293049628440f68a6c84970a4c1258a7d143e07b61a581ec84d7008c0db81a92d522614135894515222a0c54483a1049509ae1cc826b15fe25a45638aef049715dc125426b873224b44d089b1139a15fc12541c9930a071c0e2838504ba03540d4818b2d521a3c1df83c30bf63d041388ee28047071c0e487a707560dd200dc97d00360e34122401b814625f44ca8371071e0eec0e286890036008c35686df04d6298452a893f06f615fc3d982a9123e280c3ff83bd065a18ac115426b8036008c0e28297052225a44a6893706f615fc3d9826b123e1ffc1de832d013a08aa1b8c3710777261414c89b886e31a2435686df06e2295414b894c86e3071c0e48371071a0dd21b8c7a7006a1a841358a61127e0dec2bf82a90f66280c48f86690ffe439cb45426b852e0a444b4893706f615fc33487b32d16247c19694d484971284159827304ee40ca051c97d038e071405184f50c520e1450d825d0be2178c36c8370814726544be85f10bc6071c0e2824b065a0eec1c6824504ba1a2407086b104d6271c0518913230a24844e683e30d6e25c2125c5f10bc6071c0e2838d048a097407086b1049617c42f1838d048a071c0e2825d01c21ac41358689076625c435c837b138d1a0634088668dbf071c0e284ec8d9f0ed41ba46b9a84619ec4338acb15fe46242bf96b08d6f071c8ef40a3839207143d796b10e5615fc17c80a289db0e34276467b8cf6508a35ad49b289118a61d386288d6702c412846a38a8e148a350c39707262992347c1c9038a0e2417b46878692484a175c59f05d51a162cf93f28cf7219432cd18512420f8a303c32f09bf0deca6b87b086cf15e4178c37b0676255443742eb8fae52220ffc57903b600b68e19308805300a41b385e30bea1d12014c081132a181c0ff836705d60bc44888349036a069c395832d0036008c016802911a2137c4f88a3b15de24e455d44df89be0ef4433918903b6271a2e8c1670ba10f8ea24965327cd0d9e1b383e3034e24b232bc5390925188e8c493ea89bf0e541c889d886cf0d9c1f181ff065a24b44be837912e227041ca942310ce46240da89b1138e15e48d09589134e137c1c586228c9f15e42d94623839207140ad82fe8c0f0f8c49645eb888608a422044e9806a51a21f1c367054625f21b3c081132909ae1da824b838e4c7a0ffc24b2c8a5a2c040899b013219a40ff424bac8a006c011840f013a04bc2f5968b0bc619ac3238081132a27044be837906ce26c429e83e304961d3c1358991066a3a3c486879c87c7591400d8023081e0274097826b004600b40d3817e84d7)) (q (ReplayFast.packedGroup 6 0x464e7878906161e9c3c48579002205241db81a712ca15ec4a4854328d2253c236895f05de29fc1ae41498af227dc2bd89e106f605244f9959313b60cd41c88e8f09be506c43487350d121fec38589d6829327dc4f0880b13d61e9c236946913cd00460a4801112e505264e187890b9e0524196833513261dd41d8865516a6263232ac17b12e5052640587a70af20abc32a886710d221ac8c487fb112a5ac42db868909422034385814928d22afa385c7690daa00643a7870b0c8e1e72406ca7328d229ba3b4c6d50e9a538400c89d68cab0dec1dc85a31d1e0ef41c786550eea2a2c53f8a688cab00242ebc7d10faa1b543f445cf8af2175c2e985cf0e6a126c19d886f09be1da41578919123a22c43fd889511ba1e7c2db82a9094e19523dec5ef0fd11e2600489b288db127c236476593da069c4ab4025861627b401288bf2312047414b8a3923ae296a285c3cf079a06242c992d489af13040b9815123f50c2e2c9830a87970dec747435d951e250a185c189079a0f3c3d08579109222fc3274169922206ea006c009136600342bc89c8802306a44cb400d801226cc1e583cf001a5b348df88c129d900364e4800d132600244d9858f079e0f2c3de850b02ce0c2c4b981a906ba265a006c4d70f4200244d9858f079e0f34181880d10761e8400489b30bae004400683cf0ba60f340ca81690352209c2d992d5132e240c45f835706ba1d948c487890f611ef600487bd13652036004880d1365135e26b89c2907725cc0c492d486bb15e41bd835c805b15e4016886e86bb0f3c1e680a306b60d7496a480d87960f3c2c788a48f7b46fc46085b28f1f12249c982d48b9301449d6457b835206cc49944d789ae0d6c42b4009801220ea2adc1a913d9135e3d183cf07960f342ca87571151115e22b8030801300244d184d70f1e3344151897e89cf156c1e4c5032931002640689bb0792002424bc7d70b3e1b5468b85c8879306ac4e789c9079216644b943c98afe25cc3d183cf079a06244288849125220b40b6d3e72892020e35e956e801300244e7846102da15ec26b859f0fae020c1e483cb0daa125c3e98361076253f487f84e707fe015ca17457b82da020c2a6454392ca254c405896a89af20344dd416d8a8626a429489c3101627220a4caf315a2202c57a4009908a16640c483970f4614a41e483cf079a218c2bd885f0f7a156c432889f124a52644d484d70a520044006800910b6270c27d84db0eb205248fb816c8af715ec2bf8ad690c714a42a1885b90b6270a236c3c9079a0dec2bf846c90b70e5c4d68857879e0f2c2ca87572c7a4e72425c3c9079a128c236c69508da4f82041c1ab010521160d58972907f0cd48d04833891655f471684bf09821c1c220831b07ea0b523fcc72b0f661fb634494c08107020c4b945b98b7200c23c7c1b5125d156e0c483cf079a156c41981988c3f14942cbc0e503362e2c418874f125257c42a9d3bd2ba9133e0ad918a85d70deca11409989fe13cc30f94128107272441d83b9107e26a41758597135a026404142eb9392133c41d87a10fda06243c78553105a1ef42bf89a3036a0bac3fc892e8aa720ec1ca819b01ca270c411857f134606d449782970aa6261a3c7c9c9099e20ec41f89a9072a0dec1dc89cf138620942bf89a3036a24bc14b89870f1e066c072859d010659743f0478fa30a20c4432892928461e3c9e1483f8f4206241e783cd0afa20fc42f891328f2270a41fc3950b32165c4e789ad1386468419a89930bfe564c4c38299137520ee0db8996904b1e840c483cf079a217c4248913124a56243c3949890470dec3d08189079e0f3442f88651226508c3ca958890330e542eb85d3124a20b4433949903324e84a1144cf8fda0f2c89684cf135a27244e181b7132e202c04c89a890170f241e787330afa496ca3c4099932e166c3f684b90132273c3eb89bb10160a944bf82992776261a04cc9c9132e0dec4e187b7294a1f8443294231d1e136c196833f132626344bc82bf0cd23a2c4c38297051624bc4bf8099295d20360da880b855e24ba401c7a1079e0f34428929312521bc43e0475b8abe4c92267c4cf138514263ad839b02ce1432267c7ed07962724267857f134606dc0da8997125e14244e782eb0ff30abc4dd45538dce52aa284c55311564e92267c1890b2e1e841e783cb079a21244288867114e2474284874f0eae273c26789970feb0dec1ca940a8fdb062429485470a9226b44e189a90b2e27242be83c9079e0f343d08733114622223edc5a526a10ff61c1927a8683062ca92815c85df169cac2423583b2199411a4055875e48d40d481a70fda20340d581a90fda0e2c15f815b246a16241d786e50fea0ff4a65814d00aa17743a0873f05de00c43ed804b0ff20cac1a0819f0fc60a0c31f846a8ff31dcc32087e308d51f6e1c5858902b648d43f682bf035606a41d786e50fea0ff4a6580550e7e1d0401887db1b160cac08296688feb1fb40d48be30fda48d40ad8589075e0e2c40582af05520a8c3fc8803033e1fd40b8827f0506036c02a8d1b0e821cfc0e84803a92a1fe640587ed246a0ebc68487f91005202e0d481a70fda48d41d7880b101b1fe440180d090171fb40d38b05035606a40d3829d07fa053458343fda52e0ff2403c10503491f6e3fa81708bbb48d40ad838b27ee) (q (ReplayFast.packedGroup 6 0x2314466836f04821ac4195834f06e11ca646288cd06de090434486ab0e521d3c5bf89251252462444a96b10f0631f2394c72900620c6c32f87128e5312fc39448e18916149c29488dd8e9e239a46dc5291c59234625f8526919b036c0eb8260917722ec19c88c710ca21ac490889516fe524c3a7852902220c12463c39705520ef41bb837b1a7922ee11e88c511760ecc08284d506b923161c694ee917705cca4a48b986ee5a8245bd3e300511c8e06587229163329c29c8c8a915f168496148ad8e9e1af49a248a385c637446da8dcd1146372a455c54506151d7e63f8c8b189e30f465384a10a720cbc1bb875e80c716b43f1834f1bee1aec03148a99c8e0b8ca078e12914f0b342d684e50fc61aec0318e38913f0a5c608440b85c6229c2058c7d113e310a453c2971835102e20588bf052e46249e08c24914b1e0c62948a3a782470c205489f865e1cec26f4311866e0c4244dcb2916561e3459a48979746127c5da433d867a192c82d488b8e6a1cec64348899226139e29484e68ff30b540bc8521837a02843fc406380c638544448dfa80c716440318e0f1c2237ac70984a10a41018e2c88889223637cc0318df4911338ec6be48878b223252442c63f046522068a491d090fb408408c903c8f0f054c3c380f490f74e7c646487983a21c4243bc65d0e251c8e06d80288e1712f438544c58e46050c26248718692075415f92d706ca56a4ae0823f02a200a2031c4a100c5207e2759185117a164c2bb881e90d31f649f748638f4e115442385a727be15c242dc3b514fd215e2bc85b523864f4a412c3810fd920062c9880109d50c1e6498b17060e20940d58bcf0546301414b8c1d055e323c3428c950b325a746228765192103be36480ef1075212e3d49216908b07548c0401382463ac2004c009002520ee004888a904f00249b747ef80121fba412cc57036e0c1a411d4a7275a47aa40ec7a9078d0496092901290330ec43d6c7d72ab51c6639587ac860f1c641838b1718ae0abc6478297183a56841518c0490170ecc36b91aa8bd30ebc97b880b02e215bc1b995f6858308f41c683b3295a5414afd81d1050a17a40a89551058215b4a74480d81c255fa405c1712c121fe622e95f688df02dc1eb846e8f8f038491c471983520c1a348c37f2a110c1e18381ba8cab1fe43d8460380120e041d185790b6a0acc45e88bf12424624a4c8cf10f661c6431886030d2220722b9c0e50ddd0c1e6468b17060e15cc6498bcf0caa323c1568bea8cab164c2bc8c8f192212ac37685b5180a22fc8c4886f0caa30ca3c4c87701ca5a022b9c307162e324c5e78c1d0b76323a183c3072c223252183c30719190cce36c84f4860f0c1c58b85910f120ccc11e83a7192615e45e7968f117a16d42558c8e86670ccc2bc8573183a5714647457399ba15cc67e4789860e2c5c3c4823d074e07144058bcf2d1e22f43e3480b838a0e9c11e8cff1cce5a3c45e87828f130c1c58b8789179e3074a809185117a33443e3c7c718e91e2658b8cff1bc254048c288bd0f063344733407383aa467c0c58072860f0c1c646433399fe3784ae28e86860f2c5c4058c93179e301432c859119220e043f68c810af222f44898783066616cc18387b318ea14a43c4480b962e30141468c1c90070e1496b834704620784a8f47eda2de470c32b47d58de22eca0edc865117a244c1de864f0f2a076a3c4c72b0fd91e1e05093e28ed30afc1a48e8a8ecb0dec899917d1d1d1c2e0a991d28cab0d3416145ef905a2494a4c96650e9e057c1ee45d787621dd428542878a520a1a2eac6db0035174e33187148b9f0ec43b687d48af71dd42f7455b8f0e1ec22a9c3952341150e3f482368a17169c2eb44e792420c2a236c58b08aa168438b84870ae203e407e84c100510f3e2d284550e2e15c424384c105a90f361c680d503250d762d281bd034900360de830e8013002400689b286af12e438b845523a6003c91b4287a8060a1a185c7c10f7e1af43a7855281bb033406e8028804b162c22a8717090e575403d8029092a02b48d8400d93920c2c0068357139e25cc0d481a7132e24bc01285331385009601289a90a72270a012c9ad06f61e9c2bc94691346212c4dd947d0032564c4e1898d004a264c1adc73509bd0d5e2bc859306ae208c4e143578b261e842bc8189079a0f3c42f88bd032a00242da8357037624bc25589cf2c2226ea1abc1b3132d0c2e006830b034e06a41ab892f132e128425589a306b626ea185c00d06160d740c4897286bb16442bc87a1079e0f34424892512e60e8c273430b935a13ec2c885790f4200341e785d30baa0f341ab830b125e069c0d98973132e06241d1882506f621244018925105a20643e09449260223f2185c30b094212ac0d489a31376265c1adccd12ace5b521abc5910af21e841e783cd0b6a22f445f892110be46241ad83570f621efc3c389c2861716442bc87a1079e0f344b9818910be212445e8925105a1f1c9f394492abe268a006c00d0f12272418585790f46142c49789730352265c14b82a3055e261c4bf95a113750c2e2bc87a3034e142c4b941498b1212e40a440118eea149a006c00d002227220a4c54509e5009619d898c802300240088add15c6009454d830b0ab500960048add06161d94574800915ba0c2c4f683b7004a173c56f8a7f14e9) (ReplayFast.packedGroup 6 0x37e43998df48bb7004c1db91d714fe3054160c29b18b5003606580db00190aee1db86a50d5613fc00d870529c1065ea0288c7061d05ce1cb88bd292e2322031cb3127822ca2017c19f1065004e0cb802f0b5a004c03182c11f6e2e940b941978b5a06ec0cb8545097200bc0098063174a169491285db0bc60aec5bc8bbb17722e1439a8606857716441cb872917022dd410782bb0c191ca65858b1f0f1a2c322edd2350ebe1f6a0cbc02f0026018c0cb449b96e645920cbc5ad174a065c160d2250375065e3228173964216442d988c90ffe2c74a078b7b0f0a2e0a0a8d41325720522017c02f0b5a018c009838d0376067c3ed82c10e5100be294815101ca16b40098063174a154425c81730bb6126c0cb874f005e149a24dc49b11ce2e3c5c688e516dd126e5c88bbb1772126c5bc45db9ac616241c685ad0326054c454417382e648d20a8c5db02a216b403180130f261ca23d2c75f03751ca62d687e316b2191435d8b210ce645940dd817b16e6148c46e8b8c8bb705441c682c18e520b02223c5db0c82100c22347298b5a1ca43c9c1bb033e1f6a394c0db01ca16b4031801316b219140cb81bb0a46135c08288ba8c8b191458a42c18b5a06ec2d2819f09ae147c2af819302ae0b520a8c0e50b5a018c00985290a8a2d640a880db032e0b040c581bb16b216943948b210a521d3c287880d11ce041483985e2832f004c0af875f032e2cb459a8b37281a2ce2160c5ad02a205ce06d817282a3004c031854516b20e342d68151032606ec2af855d033e2c844708b0e82a316b40dd82c1292a16b40dd85a50582054400980630a8a2d64294838d101a1d3c293856b097e130431c9149009a01643c996632c16198c1cc479384c200dcaea420f8f4a1e4a0a8c01300c615145ac8529071a16b40a881930376157c2ae819f09ae149c10788bb8e9e20320a8c15102ae16b4454c2d50375227e15f832a901b2c8447392fd16c51a9e35786a700611e6e45d80288ce70d3c35d916521d62dcc3c98b808c8b14e458e406380c61c5a30cc5790aea2eba031c5ad00c606ea2f1cb91171e2e345bd878d16dd158e3bb876f2505018e0318cbb0b4a00d4241c0e10b16115408b40638b5a06ec2c5806300160f3a031c5ad00c60b060cf81ba80c7018c2d681bb0b4a32ec070858b071a203424182c10982178c293920127b256b2241c0e10b160fbc8e842c182ba15143ed4063997616b40dd940502a20b52009c06300261c5a132c11f023240a2009c01300c650142d681738376135c16a411788fe51d424140638b5a06ec00984d7071a018c0b981170316036c16a830f06d248942d282c106a6075413242c1a79a1c744684265a44a169417f86732c69068e3bb8644822f05cc03185ad0376004c26b85a5071a045c0c987e30abe083c16081a305aa077c2938d170c8609942b1836f05fe47248f686190e29158e1c695052a860e62160c38d1101083e1c681930ac60b0440388a3029a077c3cd8260822f05cc03185ad0376004c26b85a502ae22a42a882d5061e48941b5838f27c60f9417187e3113e31fc25090412052045c802843f01220d4c871954f2186452c1078d4889b31ccc26c48a98b5a06ec00984d702ae0b542d681bb0b4a05cc91285230a3e4c3425f88f685cb002c1724881921e064a0b9c5ad03761d7c0cf85a5071a05cc48081928fcb4fe415e8ad521f11e6e9af951c82e716b400981bb033e05ca132c6e9006e09920b9c15702e51d7e06588a880c716b40dd801309ae16941c684b90b12358c0ad9235016e032c0de80290fb614a42a280350ae211343f882d506d20dac1c794150e9e22b4afa89030b6e22fc46088910ff601f405281d505fe0bdc8c0872b065a1a243cd84711ce5004e2d681bb00c6162c070875f110233443f28551079e4744a368ecf0876004a440c063197603842c588fd0ebe018c65d80e10b1616b447a81ba8ebf018c290c0e111d5018e03185ad0376065429094950ebe46f46538ca9187a322c613833b072646823afc521292a12e42c48d630fb614a42a2803512064b3c2db845d117e23248c487ff0ebe2204912810d05aa03d4839475f9bf639249f58e4a8a4305ec0cf81731ac606543af91bc82e705e40b9852091f723ec16a4903894e128472a46398abe130431c48f9855e328a440d04f194e4c6c61e48078766201a031c5ad03761694031858b01c232ec66888f9292a220426085e32b5a57fc37448fd910223ee260848a910323ac44048f991d623d60b9888091d751a491c803491cb1cd410c45e38d06178a471c3f7290d231e0bc819f037a22ee050918e80c7018c456c5790aee31f2031c0631ac616b40dd88ad02e61fe2456c063097216b40dd85a5292a2384293874f0fb614a497e8c1480c70b8c03148a981b606f2453c297055e3082452c4a71c61228e11e88c4913f164420588a5117a24843e088ad0f7d102e81788e084cb090413240638b5a06ec2d2840b11fe018c0bd949511460e8497e8bad0e9e1af45a04729ac1a0b52031c8ff069e018c45388a8881716442d681bb072e22ec3f1840b02f6489444f87290672231c432886b124222545bf87c129261d3c35e85292806575244fc17b0b4a1304470440b8816227a394c6bb0b22068c0cf82d50e52238c3a78b7f125222543c185b5095631e2471c6bb0e52)))) (q (q (ReplayFast.packedGroup 6 0x23960eb822c91c74d3412e487390e62004872830e91c30f0c00648dd99b60fec6e048d1839220a2463d00d04c122ee5ec8801184d22a64008cc30742079c15948a59a5634cc9e08d208b63164c2d884ea913f306c6088c2709ca3092090c89f1f820484809411ba012046c821489f823604647dd487fa01208248624537983614dc60b4207840e3f6a22fc2410052117c3c9426f8c3a098c13786b08d071a0c3744873998632b428a8cbc90ab1e043dd8cc3100234d2106d0e311aa430caa7820d17c120a65ee88011779204e69788011979203612e861d10811fe6013954102b91f6eb0393aa8c3b098c30e825c8f4b5a5c13295cb20811e76861820920091e6e8e6856d8ada5a8c1ba456f8ade57523c9c0290e4602d23c7c5790aee37623b5c4bf2d461d7eab080308e5f12ac2508dd68e5312ac2508d648d9f1994b56469f893e1452339d409040918ae22080510891187eb1d82da8c1b0c6c9a045f783c2198ca7f457b8162150410044b3871253220aac15523a50da63a088e2803316841c486d5003229fc2fb958709c212cc1b4876b073207843a093568abf0c6c24645118a722012241c5a30af50fd63ba8522879f185c33543bb8cca1c3a1acc529199a22c42c983950c3d0c4625088008403168441981bd020e2cba0f1d1851242065ea24957527cd02f68ad90e32186457482880bd2009063e20b914b116a442a0bdc455091a46c424a40cf8f36033c01441458f4e08f4367405b872a4c6a010c4831975004e7f28209215100362d681bb00261e9c2d1805b097216242b8845d08b6063cac986d51ac600341c683b723ae51f40a294e1037a1fc401081530ed61dc427f834f03260eec9d3823502f5063e2d6801300b606ec3d385a3097216242b8845d1ac60edc1ae878f291505eeb638b0e80b716b40dd805b0026564c00686450b5a0edc53f802f0c1a2dcc58e405b8b5a016c0dd4157ab162c3a02fd56109fd016e00987a70b5a016c2a8805f0177162c1e7405f802602ec8cd810d00be1c8c26b815680bf004c05d919b020e043402f842f02af004c2d686730eea00bc1a7800d0c8a1fa43068b73112e438a02fc0130b5a02ec02d86730eea466c287876b0e9e00342d187a700be063c2b884892915017e2d685510c8a0e343f48829092a078c1fa805f087e025c1a9826104ba07a49af951f16962cf41ac862b1699016e05d8013233604340068645032e016c24584c10e45016e00985230eea466c006838d0916157c26088fb0326016c0ab840f062104ee131826100b2028205dc5ad0376004c05d85170b5a19ca05dc17b081e02ec09d800d0c8a004c2d6869f0eea06ec02dc249076e05140ab804d00b2016c1a7802f2156420486790d31fce0804288469f802616b40dd8673876e142a0bdc0bb001a19140098409027616b40dd83b702f60514019815700b2016c1a7802f2156433c8698fe70c760804a104311869e00bc56d90d68177004c2d683110d8a1fa405d851729b102ee00985ad0622157c34f91cd0eea103c006864504921fa4a47912d0ce648640c888d509ae43141db81452056410c4398033015202ec43f469f8b5a0c440068cbb0c8a004c2a8869f0d8b1b5468b469f8b5a1fa431acadb22850c461c687a503250c3e2c99470857734ac65b8d710b7635b2008c5a3002106fe25584a118f105163fc830e801b16b400681ba805f1e74394400d801a004c3d385a3097216242b88d63005e14a422e81bd0fb500be00983b7001a00bc3d385a3097216242b88d630b5a475ca34845b08ba142c0de835d0e9e1dd427f87db061e1e3c1a7854502a60514414964705721fa411a96c1114a16dc45e8c5d182a30fc5f18855062100be0098d630b5a48d40dd875f076e1fc2006c5ad037622a400688ff101a004c01795930f3900be45d8013101a0aec1db88a90d76003444f86eb0a521edc2d682490daa564c285834f0ed61dc41cc85f9068606fc01796d0837f437c86d90dd215219dc31a81bf0d8a23b440988270d3e1cc439787931c0d22ee406947d002522a640680130b5a1d440dd489f99a220362d681bb001a23fc00991d7101a227a23ac4ab08e9227e15782971bcd203629c82af1909065e2d687e928fe0edc2d187a70b16038465d819711fa1154913479d841e1cea2edc17d02ea00a2270c6d50e9a17dc3b58205073219943864039a49600e2006c5ad0376004c2d683b70bb60034270820f0a161dd439dcc4b067630a2270c00d0bb6004c1db85ad055e475c285860d0eea0d3c39d8cd10f3a13823e7c4a118f51e7615d86d50ee21dac1cc91d70e9e16b43c9879d0b6e1284a9987ce8f3b23043fd879d0c8e5ab4b6047938e6a1ccc618473b876e16b42858775069e168c3d387e9105243ac28785172336122487185710942162c63c400d8bb6004c1db873b001a475c53f879309c1065e26b81968f270cd43c6c2af1891003600983b70b5a142c3b58a7f0fd220a424a81e109ae00342ed873b055e31241c882610d12506c650473b876e1dd40bd889e83bf098c130823f03c2077c01881bd11a1176e00983b70b5a176c2f1850b0eea1834394c20f187d18361db850b0eea0d3c35d87b709f6183487490af0fd21f142a886eb057643cc20790d521de19dc31a942711d1183641e834f21e9178e2f18df71c8e1cec71c45e39c76) (q (ReplayFast.packedGroup 6 0x23841c285ad07ea009c7dc95d92536168430e919f04ba00f412a832110960c94102831b03450c961c283d0864323542b68446825316dc40d81288097075c025825d06de0c943ef43018956128423a8e1f281e39c211ac077013a075c025826106e223948d49414827704ec03e800d11c20e142d683ff060208d42a29514846b168411a832108bd0c061fa813b097201f4180854504390c0603e88d5027616b41fa800d11c20ffc35985a119a21f6425c83c1070a0c0429385290e9e14da22fd4150ede1ddc1cc43ff897206a42d083f30a8a08741ff851c819f033ca0a413b80fa003447085ad0276334412943d3897e1dea129c3c1070a0f4c46a95ad08aa03842c593170fbe4ff423f8233116a148a09dc13b11c21e4c2d6807d001a0f04470838504a60f4e0d483d187a21f7c3ba832687a301ecadc929b2bb2212c30e825d04aa0c741ea87de84a716b409d807d001a0f04470838511aa0f4c1fa93b500bf0f4432985a1004e017c94d88e90456198433382530ed60dd4223c2cb0a4d017e31c85270fbe1dc4119866700bd0f462458523088e08cc1e8822a87eb06a4006405f8fbe231c0ea876b0a4e0b2c02f43f38b420fd403d88e911f60fcc1e743f591f64afa09dc07d11c200341c285ad0aa204ec11a83210b42122c2b584bf0abd0c8603d819f109a5762180c2350d66122c3b5856d0cbe23a491d413b8b5a01f447083010aa204ec1fa87de860301ec0cf8113016623ecaea413b91aa148c067c2330c820f3a03ec07d060204ec19085450122025c38580ce87ff1dd43ef4321827613a403e413b860201f400683c111c20e1427784f10642024404b8669010a16240c980f502a604ec11f845f0e0a1aac42581a300610c8625c83c1070a10242c48d63013a56ec19086cf064e0dbc1ff85632d4e1a9427b818b04c513c6277830100fa00341c284f10122025c042852089e313bc180807d097200344708385081213c42c483270eea1ddc28985b089e312e42454409913e1024a7d44ef860201f400683c111c223d43ec84ef0a52151427886cf0b42358c1ff858909720694293874f0aba13dc0ad85378ad2164429b94992db61efa29bc9251252462441888950a6e33142db4569920616dc45e88bf230a24848c487368abb5a0c95d865f0f9113c603e800d11c20c0447a84ef0a8a01e492393a703ae4c6413044ef87820e1427780910cd213c42ae85670ad2169438086cf045a0754497818b125924be0c981490e465a9c9f44701812219ce8f191e50e02064a278c4b909de19a404b80910402122c8e692bf2bba19cc22092a111ad13be25c8d63013a01e448086cf0a4615741ff84f109de056c95d492d81ea08fc05a490d80a2013427848f5860201f400688e111e9240603c935091eb0e1447a88ed0a8a240247ac04b11e92406923887c91eb075c46ec2612b36231a290c5890f0e064a180c07d0a420c0244fc17d01090c0603e88e106021cf43c9c66904651cf62a288ec8e6f14dc5e09499184d14de2758cf525fa341c67293eb1a090c0600688e1085e0f4c11a83ff00fa16b42968235006a1acc487818b09720f041c284f72d4e578c1ba8253060110be00683c111c216b43ef85a30466576c1e743d383ae08aa1e8c66703aa1daa03ec7170a6e003447085ad0aa201f433483d107a61cdc0488085064e1dbc3bb820504c207641cc43d3870a05f40ba8737010a025c050919f068255343c943d18a6e16b42a8807d0cd200343ec852911c20e141e981a90ffa0f440c5873701221cf21e8c5ad0aa214b4048809707a210bc11f919e87a318e41e847fd85c61d3c3e4889f094231ec63f8517a81e4bf46df43d38a6e16b42a8807d0cd2003447085170e6e02441e9818b070a1cf639193bf0d760b24339c3430d9e0c6a1e9c5370b5a1544006807d0cd2243439b407d8a6e16b42a8867307a602140be809100f90f4e43e86730a6e23841e9800c8e6f32c418043d38a2e194c2d685510a520f041c281a907a610fc04891e50e030dd4129822c87a7103c1e945b18d060d0a1e9c15f03fa13ec2d687df07a61af4119822b0c8e07540df86bb05c616dc46e88c311821ff43fd85b10e021cdc89390c123661cf2380cc3711ea1c0434a829b1b7516c62db88bf231216c49e08ca48ce714dc470800d0b5a15442968091012e19cc48089178b42243c1a1902f0a4e00443bb868292030e1428b817504ce117c131861d0d6119ce339887d8b420d0c81793170a4d19ce29b85ad0aa20034486852c8a6f1c5c33988ed11c238b40068537009601e404e8669045a4df4220453792020b8cb688fc70a6e20040d48ccc8ce7003429688ed078223841c2887d0122025c48b867306de02840ba83208ce70974131884b26fa19ca48bce2d001a14b443e890d81220e140d491e3110121f600688ed05c61f64b68887d116214dc1d0890b8566241e35e83429203110c22480570cce100a042c723031605d404248ed8b420d0c24793bd08b623b247ec3710b990f3e11983cf045523ee119822b0c2e0f9a2d8cdb90b62338a46ec5b7117e462446e85b119c233e44378cfa91eb380c6db8e010b76337a476c643251122a629184bf251d227e44f880125fa2f6210ed6490915081e45482b31a69004e009821d040d23ae13290408a83150496848a585362292474c0770465) (ReplayFast.packedGroup 6 0x34036838500264f6c0fe8489049213ec2d68adb0cd600142fc92b1042618443d3818b04be23541b793e9006658ac2a882e315b60aec31a403380e2065416a8033039e20d4410905120c604dc0b5425780da00341c2801327b616842d6822f03b201f412b871506360efc46a82550e4a505212bc5ad262a08362d088f711aa5052103cadb041a40120fcca1b070a53941e2401b8756006a08fc013023d0486120952c80fb0eac2ea406d802601f4368806d02421c0c0fc811f014a57a421f80791c5907e6109852d0cde07e421f8e2c83d70e944254125888a11242a295fc824301b403e86d1001a06a435e801302420034b0c85a1070a1c5408f820504ae0294af487a9097e01e4293824b1c5a1d3c39282e30a520dd41c795f518fe12848a590c30416081a036c07d002600340368703023e08a41139170823f047cb4a406d824a01f4009806d04b61c52036c125001a0e1400993db00fa1b4437585ad045a0d3438a820504ae1ea4036811f03d61c9450a41eb897e1ea406d85a103d658ac9de85270a8a491a0f5c6bb2da20b240488722823f049c08f8fc080db1ea48a58005208218040c8818b077e430c1ba806d0e420ffc207963f0aa10496009812184ca0494475407d8b4201f4090863f0dd2116c24741218242098c06d807d001a004c01b82d925620e1426983a503d6097c042889f06de09042b1832a85b301f40909315001a004c0d485a111ee06fcb4a95a32c69098e03e92b1001a004c1c28037118e098c1b583c510822202090c00d002601f41c293db037e048498a88f7256200dc17681d50e8a5a541118675031641448ad915d2186438c16c85e085db4c54006838500264f6c47b81fd0352062c17683050956128456d872f0a52151467980e90079048609092b1070a00dc4638263044651aa03ec00d002606a4290851700fa1cbc149872880fb5a540528883049613c403e4517837e145a290c00d070a004c1d583c5037e148411496948a43003400983ab0db606fc00d81d90a2e010e0c581fd0492001482090c322964144846804328b50bb600290412186452c8289153211a010c46582ec8a2f004c47542d785ae4132289c5ff0fbd09ae2bb92b2802709ac00680130b5a144619987de89f316841d3823d070a15b42b880a7091213d21ffc5a10f3615b40a0851e84d7004cb39800c80fb0b8c135807c85770ffc15d44f1855a0a4c6104315862a1d7a266c7a70fd50ffe29c8ccd1002306a15dcccd1002308a135c26b0a220aea135c1c910260aec1ff88011a5209ac69943ff996a3304135c6952605084e3089676834713e49a682fc80df112422186151229013e1ff83d0807b1284255872f1cc639c4679857507425092009c26b007a00341c28013009e01bc03b95e9269a084c1b9825c80df003403787d900260f0413585a1007a1c5c1a1902f2bc61af438281a303f214a42a292f70a4e0b8c3a784cd09d312842748ddb1a1e33da274cbad25fa0e8c66c44cd8b6e22f449084cd117501be0278013001a09ac01e85ad09d216b4006803d04d6004c027806f094212ac38b8c7880df0f0c03784e98fbe1e9c109c07707864d34109843f03d101be476843f00de4d3403c8479922e21f21ffc4a109e1013e0068013007a013c04dc07701360f6e0d49540842701dc1e084ef07b64d34abe852328aa0982027c013001a0f0413585a1007a1c5c1a1902f0d7a013c3ec95e30e0a07240d1852903f24bdc29387810e9e16cc45e892110aa1eec2508d6a83f3220c9bc92d083471504716404f8e2e00f447687290a5216dc45e892107fe00f413587170e5223b429485b7117e46240098545205e0d0c00683c30b420e143e2852711064b442fd826f009e0d944528bee802700341e083c304d600f42d681f9034611e427486b30026128410987070cc619741cc95ad2baa15ac2b785a1001a13bc125957d0a4e0b8c63f8c7b0a521d3c3b7851689df067c22f421387861114417821289d304ec23cc1a3001a0f041e1826b0b4200f43ec832100263f5c2a295db0cda184430986170c4a564425084ab1cde11d43998e62834707e413585a1007a16b40d184e90d6613bc25084f10d5a56b450d86cd0e0e1b442228753105e12fc23c826089e335a469c8d291ad6359c9f5837f0b220e8448987ed124222ac6af44ef8b5a1acc1e8819f049620cc2948bf317ea2fa42728bde89d304ec0d1c00d007a1f640d184ab17dd0c862d084490886576c9cc41f9801a0f0c01e8717068613a41908707122a07e418b86170026189425584a108ea39bc39a8e0089d309ac2d0848f08ba00342968717078200f42d684e90fbe1accaf184450892015c294854506ba0f442508d691ad634e42728d5e89d309ac1a185a1091e1174006852d0e2e0f041e1803d0fb223b439485290a8a16dc46888bf06ba46245f78057088a245418b88a488bf55041c288d52b7201ec1fe95d925364e221ffcbef17ba16345fa426b87fe16b413587df088f3344b6843ff8b5a003401e80a504d61f7c35983c30352004c1e8426b807a029401e800d0fb219c41ff832104d50ffe01e800d078606a400988d087a31e040e4807d0b6a22fc8c483d127d634cc4008cc087a334844008cae86430f0c7eb41a3807a07241fa8828827716b43ef407d9a62200465f403d80fa04ec03b800d0782))) (q (ReplayFast.packedGroup 6 0x17c2d6800d070a40bc47680110812154204dc76f2d3d01fe2d0958729ee125203ec00d00be0d2c115823303b2075c03e834b0466198411581d90b42243c1a1902f0d061f14a7b83d480fb00341d291a90646099c19382c5113e05f445b405f80be003403e83f500ee23842d0809a80bf238411581d500fe0fd403e80e511c2003c00685ad2c92092c5ac864500be0e3ca128b0280bf59241259541070a017a04dc3852bb223f495f407f87ea01f447083f280fb01f403f88e107ea00341c283c1068a024448788ed08f210fc339407f80fa0fd403f407d91c208ac0ea842f0e7a103c1fa81fd001e0d0c23c88fd262e057c58e86bb16e601f404d90bb21964a1c7f0409b81363f3483f9047061240da04dd03b226209c437e8b6680fb01f481f8271218101fe969887c80fb2d94593874b16c101b658d8b210a2a2c2201bc2210412431a009d4ad03a213d2007c00d001e0ccc0068013001e17d411e8385006e01b4038ccbb01c22032036c037001a003c027c3a7047a0e1406f80a719760384900800b23e20b6a01ec23d2c0e01b201bc00d070a003c1d3803d021e013c036803680c30e1411e81eb074e0dd403084f50c3a0f1a036c23d0fb6238a01bc04f007a0034007801309f600dc207806d0073286c0fa8eb11f3a3de423b822100d218b401c840680db043c08485f5074e08f41c2837500c25a5a033c10f021216842fa83a7047a0e140fc8fdd2bf6097423e82db03224d7c2608545170d00de027800f007a043c084800d002617d41d3823d070a00dc01a837500c3036c3918405058a0d42027c00f007a043c0728013030e00342fa83a7047a0e149ed834d0ada228c16d9691009e01fc111809d28ce480427a8fd9016e062c47b8149239a0b8c29483010251013e006800f074e0e1411e803d11460b6cb48804f09ea0f1c3338070809f003c0068013070a4f6c2fa834d006e00d40c884f8807b0034053800f809e003400781a92b9e00f2007c013001e0384b4b404f807a00341c2801327b6003c02781a92c92092c1c28cbb01c21fe41a6946b233d013e0078cd1007a003c22a85a1001a0e1400993db0b5a00d446a920707ea572c0678cbb069a1fe201ec717001f01841fa800f007a573c1a1403d87ea0034009804f09a6047cb2480e5007a1bac2d0800f27ca0ee403384a1088e092caea957d05c615ac294852718fe1d3c5c592fd19b1019e80290c30412027a01ec061001a004c1fa800f27ca047c072803d0249013e03e806107ea0034009800f27ca0e142d080672a82589405e8713009e4afcb3e806d00f61bec1d2809a817b004c007800d27ca00f2036c351024100f6072806d0b42575495f856b00ee01ec245824b0a5200f43ce407d806a018405285ad07ea0034009800f27ca0e142d0806701ca02f41d283c508be01f4092cadb0ce201b48028221229502f6aa080a506a202f422383d102431becb3e8fd6817b02941034073869a51ac03940618026003c030964300c2103c00981fd001e06fc8ab91292676430a030c00d002607f400783b900c21bac223809f8492455c89482b12185019e007834280c3004c1fa800f09f62b6c8ab87a50686572c94d900500c244a48618633081a4e3c033407d8e261c44308807d2829026e38987110c22197403e80bd040901f63b78777062901be1e9852280db1ca40e48872806f2b6cb4940338cfa18fc38186e8801f01b40068033013600cc036848900260034007803700de027c03e83a525ba198c50d831b09de1dbc05ec2c7065501f6224854500f9027e1d28385255e4ac4092836f06e6090427794450dd101be019800f001a004c0368489006e01bc2d086bd11aa092c171807d25ba198c50d831b097e15c424585270a521d3c0d4819109d25a4a03ec4450e2a1aac03e406f80da0034957806f256211142a2807d87b6100a01bc5a10756556c3e883210a1e13340c881bf2d25003e03680330912004c00683850b5a01f400783c506da0e94b158120801f01b401985a1002600342d680370da2003c18180bd040a027a05ec3a50f521dbc2779414813f092438a866f0bf2185c04f8cc50526217204fc005200a430c894863b04b1003e036803300fa168424480370da216b4009800f040a1ea425f85710b120482007c3510da2168438a866f25c6177c1098617245223dc0079414806f01b4019807d0b4200342d69315041a027c01b8a1a813f0efc1c284ef282a1ddc18c82410dd101f6009800d070a0eac41e955b00fa0f141a88adb0ce20784002809f229640148948423026d00ce03685a1002600341c293db006601dc05e819d02d61b443348715040a12fc0d4802702fe08740e7824b0a4e14a411187fc839f48ec94d825c82d700dc0b5419d80ee0e1424485a107561f4403e83c502d6186c2f5850f099a0e140d48191247618720b5c077070a06a4aec4137a296430c89492a524a6248c46c829b033902f6036800d006606a4ae5403380da00341c2801327b612242d68033078a08cc115836b06da0eac1d480732c56185cafe87f9024219a422193150a5223dc3a482e3060202f2090c8d5041a154425f848a806700341c28013006601c431f82250cce01f409086690dd101c62248445042208ba019c06d0912168412b822500661c0c332831b1436098425f81910ae100ce12b82250c7e) (q (ReplayFast.packedGroup 6 0x48601c8bc6823f03940af847881bf0a5c9b440db85163032067c299194102f642b93d30d3a155c82940b198a6317c42b8bfc814f0a345fe409d8daa524201cc09d034e00e4584409d834e003404e803926d1027e1458c08813b069c01c8b0e81370a3c5fe4085adaa2c2203fc28b181d01f614c8ca280f30a6463c407185323122036cb8f10ae2d52033c2712189018e686804f987e1d6462e4039809e003401c40619816446c5fd404f801a5b52026c33518250046187932b1995003e00785ad2a260042025cb5100875b5401ccbfd051a3052007c5ad03760d3c00785ad001a00443f185a10daa53848bb84ff0cc61c3c1b880d0801f16b40dd80110b5a544c008800f0e0e010c0868107007216b42d087e3076e0bbc2f8957d1a2e45dc287855109fe03d430a84f6801f010c086800d001d010e2d6803923361f8a01cc8d50b5a0044b6487e2802316b43f4400f869e03441168b9f046500360068011070a0e9c02183c5001e08f41c2804f00e1003e0068011066600340088043001e0e9c1c280a7078a4f6c01e84fb0212043c0308035081e00e2007c00d0022010c1d3823d00960424087800f2bf610140338034801f003400880430222061c1d3800f16422c7c8c1889a80970044053800c8087003400885ad0a220034b398011801a004402583f500c6013426984b9001e58645848b1f0af2010c2948b21115e2c0a031c3f5009a0034008804b001e58645908063013e3eda031c00f00220034026961907ea2c8404d8b950b6622f445f8921231201fc031807907460214a12404d809a01f402584b9001a00441c285a1016201b42a2824b239a240495f87050e0e1b4436685f72bb21104018890f01021dbc8f184f280db572c05281d5069a578c116404d80fa012c0068011016201342a2806c809b0ea405281d5069a01343f88179013901b625c80b10af60804383806c80fb012c0078011001a0fd43ec8b21013601f404fd3fb1605026e6688ba480fb003c008800d1f6e1f641fa8b21172a16cc45e88bf1242462403f86bd00c60e8ca71942502be039449094990e9e4d1203ccb6916d64fac5af4063966a2ca49f58b368097012c03c800d001e018c269864507ea18645848043964201f40219425175a021607281e680870e74021407d966a503c595404b8096003c322861900f22e542d988bd1242021403e95cf1642241c03f407d80c602c4008404b801a0ea42d28063010a0044007838507862c140258709062e286c03e85e723da0b9c3a1956106ea12fc11f852703be38bc0de407d801a0044042806307860ea42d2807d0161012e00683c30752004405895d30b4a012c0d2407dab6a068a031c00f0c8a186403c8b21163a16445b985b300fa22f445f892123120fd403f87b900c64c2ca12406380c62cda042c00d00220f0c04287c90e1256040c584b2810b16b41fa800f00220034322861900f22e542d988c10ff622f449081fd0dd60ee41248b210d762c745b9807d00fe021432387090cca19a43cf88cd0aa217b49a7913f22260adc3028465063e213a042c00f001a186432283f500f22e542d988bd12422c8403f86bd0786168495f88e9068501fe5d693e707422c9a03ed2fd04322daa026c04d06ca56f203cc00d2c220046007801116120a5458d407380a2100a036cd171219017e2bb869e809747840f44011801e0044582404387422d8200dc6c309a1004600d800d070a00449ed81a92c92010c125800f161200d4a34962b15b61224861827322ad010e025800d070a00449ed81a9001e010a025c01b001a00440d4802700be16841c293db001e1e9c1d587d10fa61b6c16584ff09120dd40ec962b1f7208bc333804a80871864036401b801a004402f8043070a006c1e2836b075601cc25c85a10a8a14742c4871702a2062c137401b8022010c00d800d00be01cc25c80430b42151428e8d630b121c5c5c3815103161e1c1308091044a1122039c00d002206a438b838527b6003c5ac806d8c8a2e545908b1d0b66503c58188bd0d6a2d8200dc00d00be1684207800f07561f4c36d801b0cce01b42a283f1088101b60fe8b1d0d762dcc82491351f9a4332021c0110086003c01a800d00be51a4025cfb70b5a1544025405f870a01ca025cb1d0d76126a021c5ad0096004400683850b42010c1e2836b0756231403c890f205e017a021c04b15b6004411182290085017e1a186430d05010e0fe90412186452c021862f26ba40a2025c00d070a004402583c5075616841a1890f205e2214341404b8022003c7db800d077e012c56d8ba500d9012e2d08adb03fa003c12487d1026a1dc427f85f903b244a48028635000a07ec211818e802300342d6805f00220e941a581a906490046025805f002200342d6838500fa01dca9b8085004e3ee494d824b233e01fa042c07d2a6e025c2d295ad05aa4c5cb06407d8786094a025c05f002200342d6807d009655049a5834b04a5012e1c2834b04a601dc025809c80ff0d0465d407d80be10bc00685ad078654dcae585a5046901e604e80792829017e2d08747002300341c285ad07ea017c1a5801100fe01dc7dc929b0c3a01f203fc22b03b201f603f87de8023003402f807d00220e141a583a50122021404b88dd03b2026c3bb832304ce0b1445b409b8b42026c018824104dd00462d687df00fa) (ReplayFast.packedGroup 6 0x3146308ca3294222fc8c48039195103160078253117a24849f386bd0189095e196967917f505ce1528173189104d610481b3001a004409a8ca316420a9c60742538b2615dc00785b30a52040c292420984120904a394209848200342c98209164232a460782358942215a104c00d001e15dc1d1823504120accb29830e84930a7c5f942098942082211ac3a30aee2c1c6068c0b09421e0c68688bd117e1d648c48bfb10de08d4b3c4241841e003a11ac34717f108ce1a6966a845712e42c4815b04963622112c3ad24f5088e3698876844308f4276421d875a0e3411e80d50c3a212c0e891aa82b305640a980f701f600a20c7d48d031e13b210cc6e7018908462d18868841f040c908420d868e0b0a0f0d68f2ce105261d3823d27e9024e049822e801f078460c88ad029207840078b13041a31e4255880103f108360f081491626003cb088c7f18f6083429e853918c631cc9fd81f8841b343c0fcc1a9179507d62558805023907ae494830a83cf14f463141e1801e15dc0fc849f094207d4124814903ce2d9c0f58913123a461444a81e103522cca0f3c14903ea07e42508577001e079c5b593d32c2246245b6812503522c9a0f3c14903ea09240fc84a10aee003c106961103ce244c48e9185112a07840d48b38841b05240fa81f909420e84104c209163d07862c9839f033606642d980e503c108262c8838127a61a7448984e7017d07ee294830a83eb07e4250814903e907e60fd820903f202e461280bd8aee02f20fcc20903f6052400781f916d508260fd8149001a2fda103c1a917ad07ee007814903f60a340fd800d0aee20040d48bbe8403302c29c8c0283f707d458f81f990ae164c0d48b0283eb003458341eb976e4f4c5ad41e9851a2efa0f3cbbb27a62d720f0c15f11b5077eb088c2683b32f5c9e98bbe83af2f5429e8bc8839f30249e98ca0838f1a5434c8c0c837b305c29e8c22826b15dc09a41498366003a038c921230a16848ff966500e2526209ac5910b6a22f48c285a123fe5274b3280718ad61b7a003c00718da14e46324011893e128458d400f80e20044007813518fa31fc63d837b0b220522007c071002230641c9800f1796164c63e837b115a16b463d85d706ce1fb46218c2f18e60cd426f815b0b1212e4051872b0bf9003e0088c1900e20a640078c78834b0e2443841a388ea225a0cec54506ad0046230801083231aac1dd418f85e60b920bfc389277d05e6295851a82d70ee419c415186de177209cc3a507f9047e3d4865a812b0034183407b875a1a1a03cc3950b89006603c8c18802315dc008849f093216840388095023e01ec60b8c6d17920e4c2c98c6f06f60a2c1b381db0fda2ffc6168c65003212e463894a50a525032041c3930b7901ee00880710932127c2bb8095023e01ec09c83970b22020c5eb8bd506f60526a0684e703b504e66548bd9194e0dec2c9839503b61fb48c28c8b029245e203dc5a12b261b5436283432baa45dc072856b00f604e41708529277a13fc331953f088104e65eb8bd517822f145e68393107d020e1cb8082823f327c6108bd318d60e4c2c98139023e312419a8ca106f646842e28c850293057c125413997a6328c041c08327f60d6208fcc9f0eea20f408f85290a72473425c8c84812b15dc00884a1093201c409c800f029216440a88101012a48946368c6f0eca31020a8c00d160e0a2c5844095872e16840808343091e102c35e845d037a2eb404a85290886015c0994149834e2c8209cc011093e12840d38b1a826f15e41bd80a2826b0e4c1cb8dda824b164c492882d117e52649f39665289216cc3a786bd02be0394143407198a60044038849918a104869e98bfc80e338d409081250b5a175c09085a11c6a004460a8071178e0e7c36a86c5068657548bb80e50ad6509403d88fe8253314c2508b0e813b186c38a4099874604a203dc5a10496151403d91e301321472007c5ad0bae0274007947c825316848c2892103360664072815f068640bc35e87c30a4d049660a8bc718c20e849fd88ff010750940418bac8243314c00884a1034e2c3a08fd4e3023e5092038cc53093e316a01cc6952d610046008812100720e542c98071183215dc2da932b1766527c45e80e50d7a1d3c8c281c7033100460388011184d00e60388039178104860388c1481db035491a4071915a00e400880710242164c27d85b501da22f435a8ca882432f2c5ec8bd50aee16442da88c90ffe1e145eb4071802200e46298c61178e15dc1d082b301060c3a008c011024201c42c9878f0b6a23243ff88bf23123064612837b10ae1ec45fb872b18460bac196837b06ce3a3c19f8c11182652d45ee40718242004427d8071115a03b463e40718aee01c2076c3950b2616d445e9185033223243ff88bf23124cac07681890f420dec3d882eb04da218438d82cf027101c600881210b264cac03886d52add01c62da88c90ffe16b43f4883d00e20a6465083cb193d048601c8bcb00722f04008803900da0e4c1458bbf17aa2f5c2bb85ad0bae2f140908335003246845e6412197aa083c1ad8bc280db0a645e94011982a38d401c8011001a37542c9880100da2e22008c5ad0bae38d4090801101ca314c09496c9024904a62c980b0824b38d42c985b5117e462462f8c5b0d2a1a449288c2b01aa48d462a873318b9))))) (q (q (q (ReplayFast.packedGroup 6 0x4f4c489891f0ffe3a3c62383ad034e2f4417882eb186a0cb4a97838b00f60afcb3c86e5193a08c40ee866504590b5664c8c59188e54e416c960309bd0b260d38c59183e0e4c64c8bd10592301c64d857f05e230d416a82d999323164a9c91a101da320a16acc9918b2035491a810d190654bc8d042c998b20a2c60f42c785362f0215dc76917f509be152826e844b0cfc0b58335044a2f82158c2971641072e32681ca850f0abc5f141cb8c922fc20a6cc1518460cfc5ee404d982a013461140ff81fe30544538b0881ff0a6414d8b0e816f03fc0a68c97016e301c0d982a7163102de158814d193631dc64b80ff050e2c641288c352d1a244c05b8c9d03520f045e895c5183e08f4b4740b781fe053463b8c97050e2c642518c9b0d2a094461a968d12360eac4498913230a15fc0d48bd1039602dc2388557169e4dc460f41cb829a03fc63b8c97050e2c6464d8251186a5a3464c891910a60e1415d960119361cd41bf823d028a480430e82b903961ac416e86dd06625a6c62342bba36e5802158c14d046e2c64143c1b301fd05360db80fe82330ab45f940ff81fe04646508c5f029a0a94606414d9942317c0a682991849053662f93bb050d046607f8119029a325c14c948f183d053607f8119036a05341588c7884e30e340a2414d8f4e053458d827118920ec464f82c9054630242bf82f1186e0afc8cc88a684e30b2464f83910afe0dec19a8e8f2342137c4328c850e561cd48c28c37298a133c647414d8532053415d8271058b06ac5e042bb858e0a8c14ac1ab177d09c60a682af23ae2c0a137c2af160d05361bd93e1123e1ffc14c87a7054a0bac1578b07161209bc586814d163a0cec585426f923e1ffc7478b1c823303fc62c81b518b609bc08c8bfc84df0a9c587411998b62c3c08c829b182904661da937081ff03fc64e8c6119460abc0da8b2081ff0b1407f8c9b036a0a5207fc2c501fe09bc62c82bb1166314c61f82710b362c3c25186950afe0b6444782d5125220c4a2480e5023211c4226848e85b3248416ac04f29310aee4598b0f05760b2e1538bfc85772c3cae2969d182909be07f82c505620aec1578b0d163209bc163c1ab160503fe07f81b518b103fe16280ff036a31da07fc1a7072e0a941bd93e112260a6448f87ff077a0cb407f81b517a209bc62340ff858e03fcb3c81b517a10b1e0da8c1e858b316c64b82c518920b1c164c1ab17a50b1e6508c5b0b321d9464f42c5836a2c6c1518c0903562f4c14b969d18410aee15782a5160e0a64584969d0be6044458140ff857606bc07f85f3180d0aee0d78c1e856f0a445f742b1855e2c4a14acc5f050f0abc58f4281992609ce65495c7189909c6ae38c57191e09be2bf837b2aba00e2127c31d049d099e2bc96b084cb0d2c120426383660c1a065c3af071a08f406542619b520a2c6f0425f8e1e1dcc3b682130731096e40b923484b3340c8eb8de8832715640c94253801e0c1a120c3ab0f1259aa115c23d275108261d88a7e83a30ec41c482bf2ac20d1c4019212832716240c9846f09ed043606a834903aa467c1b2823f07ca02349da40a18b1203541c680a082170afc1a4957b02e24a8a065c0cb10961aac0e88280819708f41d7838d2346286c065837504fe042c1b141079ac616242f4819f021a041c16a80f52745079e9f08355273904d68a88cd52b8633a2050cd630326054c04780f501424f2a047c0fd00c7023c09940618eae4bf2007c06100c6314c007813482530a8c589400f8482018463c806318a6079c00793bb0251079e1528c00825301840948c7e826b003458982a3180104a60308c7d115a018c6298c7b01730dec1cb8591281a1e140ed8867124246242ad8b7e813320f424187e880c7018c0308c79001e026463f8129001a2c4c6008c7d0dda164c05c8bca8253018404c812918fd02660308c7b00c631e40d98b13095606a45e58071117a04d40f385b680c70184007806328322f2a031c061001e084463f859100c6090458984a718c6026445e8c7b026b164403093fb0cae31ca058c623117d018e0d4800f0422018463f806103660034375800f04d216444cf8bcb18fa180c60040618162003c09a806128320042030c0b1001e02e400780b12d6604d4030820903520a8c2bb8c61187e0e7403142098aee2c842c885b511921ffc0d48209161d0186b59800d160e303c3c188bd1242018210cc2a5163508261bc82a32b1610f209ac1a7016102f61528ca281731b9c0888342816302c405c8bc7017a003458182a3177d02f609480b1001e02e45ec8bd7178e0dec2c8820f2a122f4a05cc0b1001e04d41088209001a2c0c5df8bd717a602e424f80bc8413003c10c813581622f642c881b3001a2c0c09a8bbe838f00345df8bd3054e2c0a09ac23517ad031636c95d4816304d42d681bb016204d406285770022164c2da88bf2312003400781cf038e17fc104825304b2164c2da88bf231200345838c0d17f60ab492883fb17b61cac399815f069a08ac60142538b26094c12cc857054e2c7a129cc0d0d222fe2104cca524c6302a09ac0c50253086400740b1801e03141da85930422120c120800d016204a42508b1f163a29fc1b38b0a816315dc2da80b111921ffc09a885706f232947478c4c826b303460583cb17f503162d68135037604d410485930aee) (q (ReplayFast.packedGroup 6 0x164c186cb0918422fdc3768c2484cf15e42ba8dde829b012c1998c15066e003c60e8bc1184630642c7830d072a15dc2d988bf231230940ff813704ce4f4c395832d029a1a244678bf6866f30544d78bc11846309460d859306f61fb20dec1bd06050cce0259472864f161c1f584b92c9e50241b4873f029e16e2186c4fb0606308a025c1a9009501861c08326809701840258c1480c3018402581a9185506c62998757036101860d381a900c10b06294830d211d0186030804b0ea20b04587432b8a66317217cc53305f101860d38060864f16443f6406180960182192c6bd273501860d48c5f18c215e462e832500c20c1a192cb0f001a029a191c11d160d0c7e601916f1815092e8a88c3e833b51a401a819d04950c7664587ed194d0c662958c8a862f16a415bc2b726810c56a3482b70add0186299806086130a6461b43038a66307215bc6d108aa047c18d814f07ee58720ded61f0379096614c8c8e80470754011404f8172324c027853325f9069614c82b68097069c0d28c11034a2c240d2830306121d4402580950b1e09641bd87ed1842306ca8494bf183109663a88195055e0962025c30907721d440254309861202546138533072e1d5ca0695f50f1e15d4a5f8dde86130a8c6c885791b2202e46c943039846069614b81a516150c062bc80b885f31d5cafa41a5852e0e4c17c8095001a163c9468b1d163e15e405c813716420cfc5828335034a2c3217cc29707722c7458f8579017250ac3a892ca85ef462432a42f38ec63432176c6ad2b290bae04a96d485cf0a8c5fc42bb8ee61db40a782ba85bb1b5c38942c988aa161c90a92a923a108c62c58230858b162c08b42bb890248541fb8456853b3ffca87841f1fe90a561cc831b2ca10a4e2d081e2847f0a741458d2c832f16840cb4231822e2442116c3f908fd08962d381032cb1045e2d080d708aa11b408b420581fa00a20f9c33b19dd070e11f93ca838307040e181f283df1cd41bf86e283c31d8c62540b78d8602da0c9c4b709b105fe1cb846727390526361827c813f1ccc25b93d48137026c04f8c5a81370a6404d4129857e5564ac4404d809a06dc0a440b798461d5c60e404f994a1d5c649404d829202dc094804d02fe013cad08bc6809f1a14630969d009e2e2c072921082ff05fc3428c7f18fa064cad08bca832731ec2cc87652d3a310a0bfc20f0db25684342817f17aa2f645eb81932d362f120c9c57f072e1d9419a84df0b2a46843958735045a0c1a0bfc20f0db208f434281930afe07840bf81ef163a0aa45f841ef86f607bc1b0836d044a19ea0f7d68f050a219448980e50fea2e2a0bfc37b2d3a05fc017867a82ff1b64350823d108a467c34496b1123e1ffc26a872305d60f94196817e83c31a1436c81930afe329c59082f1187a07841548bf483c30dec11e969b108a313c34486811d1d064e6548ca503265a7462641938eb259345c5404d829201346298c19036a0b22026c149016e04a402688b318ba06d45878c5f0afe30541cf80e9032631842cc9501171620b4418804f0eae22848c48929060e21bc61581e118a207bc1498be283df0afc1c681d506920bdc9ad814702b61cac1ec8c5483c3151c1854193836a1f5c60a839f18ba2c3c62f857f0daa1eb43a6836107621d3c61f81e109c2590c3888713060e125c628865f29a214d40b383130a9a1274102882d0a1a30ac0ad84bb0e7e22440c941e18f5a0ec461f87d7161e3054074819518ba2f8c1a981ef066e40c48549649093a486482c9477264a059c118404d829202dc09481e1009a5b2a116cbc3099e2f32026c04d052a08b41624295872e166414a8c25184615fc17887651822304c1c481d5057e0d2417c872b2b121ae44894295852a15fc1bd829720ee2c7443794790f661ec45858b150d121caca7a404d809a0b7402682ba85bb2f741548b0885770a5cb62404d809a0b14026822d83560a5c581404d872a08b416e8c2518460134609857f06f6137c1de82f10e56219c15d8c1085bb0a541bd857f045a0a5c58e8b0d05e20cd47478b0b09be219c39582bba3124e1c3e64295852e2c7a116c22d1032309a116c29710322c82094c149016e08b414a8c531802083c0944295852a2ff43428c6118be4f4c489918512420f8c4594295841e1a1416e8c0f181630342bf8b0705522f6c14a859905e21d9415d8bf885cb0a8c58f42dd841e06ac173820f05ba0a8c1bc8b1d05ca196443284db1d1e2c2c3b48b0c85bb083c16e42e785462c0a172c29d16090b7634282d985462c8216ac8f1187508b60f0822c85930a5c58942318a8e0c1a116d6bb01be021210ec28b17f107860da814883bb0a2c6114149816e087411695a1016e077410e822d193631dc2bf81491632094461a823d074e2f44b3d8c9d03c23262116c1dd035231dc64d857f183e077405b8bd1045a2c641288c352c223274a80882d231221bc64c422d8366077210ec0b7043a08b461a8251041e2c62116c0b703ba087463b81a9180e326c5e88c990e6a1ed44899185124258441f18c9c843b307c0ee8c07051a5ae20eecc5918ee02dc64c81dd1632094461a821d193615fc178873505462f443038c070196311a10ecc59016e31dc0ee95971631077616481dd193615fcad08c5919362f441ca821d05a907761648c9918b2301c1bc8c9b0afe) (ReplayFast.packedGroup 6 0x6641a382bf070604d496b923502b6054471780af263a07540718193013d06662c784fb033208240f541998b6616dc2bc822c832722f445f91852312534458d8323163d04d61a382bf0706163c27d939f027222f445f9185114204d41cf94d103322c7458f8619162a057c0c983dd028e1c7209acbd516062f5c04f8bcd179606fc2314129809e06cc025814d004607fc09488bd122613ec2c7813903d604d413985790b664c2494687cf211e14a42bc94bf0efe0e0432a413597aa182c5eb4129a30a2484094813517b108c662595c7194d08b665084ab163d082697684ab251908065e98bd516062f6425585332802569a0ffc1ff0366013a0ffc04f2c22012c011814d03fe068c45e9185025208c20d1c8ad03d64c240d141ff809e008c0a6804b03fe0eac27d809f0252461445e81390b4e4f743e8811f29fa12520ffc58b013e04a48c288bd027252fc0ad83c30b4e115408f848d092a1d041fb82fd2c524b620f5c58f258e16d42bc8ca4827305e42c784fb273e16cc2bc8c88825353142758b0c813f163c5e98bd516062f5c25585330af21bb42db8bbf117e52fc65d88a1013e2f32069c58708aa03f407c80d3045a00a2076c7a70b4e1242033d4bf0f160d1c15f8383246a056c94e80cd263a002c09c82470bca4cb42d7404f83d6008c0a6804b0252019c10080ed029a008c0f5804b0252019c10084fb0b5a07fc65482b5009d08061c9858f09f64e7c100857906f616f418e420189f64e7c1c98201190e329c2ba85bc840313ec6448ca90aea013a033c04b029a008c03381eb0252082410081ff01db0a5c58e828b01da302a0ffc37b0af21e840c483930b1e14cc0ff9309026e0b8439588bf065a09b41af82b92539080610481290b5a32942998201056b077c45642018726538c0b38200841304a40c483930b1e13ec9cf82090f4215e41bd864f026e0b8445f832d05220a2c13688a123120c7c1af96b12b120e2415c86890e560bec467814717d2064c5f84209994a32242e8820184123132094c58f17aa14cc5eb83930af2193c09b88bf065a0cd419f828b23122f145de8129177d07ae0a6804b178e019c011839f18be15e41958c5d29c60be40b38c61041230fa0d2cc3f2b8e31820b4c38b02d101b60ef8cea80cf008c0a6804b00ce07ac1c985ad04b601b414c8339190a0a5c2958b1b29c606940b3810d189107ae62d8bc718be16ec5878579073e13ec2d6825b18aa06340bc94e3003623040b38c610ff630fc08683b117c6317428587330c961e62047c08f18d504762d68c5b17fa317c93184ab093e15e408e8b0f18a624744d78895031a16ca04dcc432b8e31fa033c09b0299008e011806704c5045e354871480cf045c03381b30045078e294800f0b260ad4458407799420a3c6064067804605340258067001e05341cf85932c22168418a80770c320c0c2d988bd03c62c8203bc00f0b42003418a8593169e461445e82011a1e124c2bc828d1b49019e033800f073e067403b830303d615e42ba83392b8a3a02181c529001e164c59082b58b2e1c5a0f5c529073e164c5a7830d106207ac6514077801e019c0ce839f00ee0ad2100c00d0c8a0a3410042b5801e0e7ca1280e50e2d01de2ba85930e2e56b407286bd0336461441888bd125216dc9f38bb1095639fa033c00f033a003c2c585a307561e9c1cf8077069a0f0c3e882b50af211542b8850f0606001c0339424856b168c3e887a7001e11542b8850f0606001c05282b510fe0722181c7172b9e0c8203bc00f0b16168c3d3800d0b260c0c2bc84550ae212fc03b80071a1e16cc45f9189160e04746788bab0e662ed2181c00f0b16168c3d384550ae212fc03b800726660ad66878b1e80ef168c3d3858b08aa58ec38b95ad0dc21b6c24a817b03160374ac780770ea508c65e9829b1605045e011804b022e06cc11841d7801e14a4666832703ad08c6007814d009658442d08315066633341188d0509a2098635e95ac8463012c00785a12c22003418a8061977e2f5c5e6806117b1071e1c18302822f06cc0e34023804605340258117179e32442c9830719260dec14587ed180a03b4640411798ae008e00782310046045c0a682b5060e0e7c2d689af10f60d2ca1280e50516334437782611b4e02e46d5434b8af215d473b42b58462008c08b814d060e0e7c4d78e37056a15d4a1280e519a21bbc3968d951c861a243288e408463045c02582308047045c025814d04620c1c6768291051632e40118cce846351cc118872d0f5215bc354831a868b15d400d43398af215d473e43338af215d467d4231871608c20a4c69707020522186c4ab1001045e0a68333061a096406a838b001e162c48884b1022d0c36186825984b2315a186c38b001e24442c581170e5a1e9c6d6856e84a71bdc37e827c829b053460841df935e06ea0e8c3a30d7106f65cb955f28490536025814d036607445e081bd04a6308c5848c19094207b40ef41bd83a2308c5e081bd19a22fda0decc250b260e043f68c1b02b606f42bc85930b6622fc8c48cf10e561e5c60996111f7d0c0e1a6961683a30c0c1298bc118462c246108c190b1e06fca50857703da22f445f8c27230a4624a628c13184a0c3434a871903a10c0e6118339001a0254a5f8cbb0606163c13381470b6622fc4508c250326306a19ccbc1066f))) (q (ReplayFast.packedGroup 6 0x1dfc057853317aa31ec6538ca501c64f4a057c061001e007c1668023179e325405780e38cb2244a064c061001e007c0b782cd004622b42d988bd117e24848c480cd015e032432c8c7f27a6303a064cca5274a32a2057cc7519264f4c60240ab86323252036cbcd0a562f3a033c1890b6622f48c288bf07462eb4afa94492cca172c33b86310eba141441d92d501561fda030c01f0b5a01b40ef806d00c200441668023015e1b5c10888590fb2423c2b280670e7e0b02057c06d00c214a400f80af17aa32946058ca70af20e04064908f19221954ae391890bde312a064cca50af2007c5ea85870972038c8c480c881c724944168196815f01842998263003e00440308533015e14f41668023074e01b42c3852909720c9c59f8c6f17fe0e040718c41057e1da41a393f681c715e4166802302ee244c064c15b2a9102be0eb8bce80db0044166802310b6018400f8ccd00da4e7a031c0b502d2035c1f280fb00c501b605788b080c316b4030801f03be0044166802300da1b5c03085870422071c42c878b0fb203242b2946f0d52038c320920f23e60fac0ad84f681c71f6416e406d8b5a018400f81df00da0184071819d050215e408782311921043e98894e304c6059c17c8c4e81c70b3401182bf068e038c2bc8ca9265e4fda071c347057e0b3401185930b6622f445f9679231232a4607953119e101b60088061003e0b340118bd500da216c5ec40c98dae08440e388590f161f642b3946f0e1a53aca7e920e80db007c5df8bd7070215e42c8940f00da16cc5e288bf057e0d1c8c495310f61018600882cd0046216c00f80610b26038ca4280c881c7329c6548c0f104a322a064c2cd0192008a030c06117a903262c985b30cb222f2036c5790b2216cc45f9189003e16b4a068cc9070245bc03640af8746078a054c6d92b59026e6508c0d054a317a02ac00f013631d201cc1a518ad004600f8055001e22b4064858f015222fc8c48011023a02bc1528c0d00723002008c055115a007c06480a9117e462445e9185019a531407182bf059a008c1d6858f068e3e8c087818518fe06cc008410f80aa22b400f80c9015222fc8c488bd230a0334a6280e3068e0e2c2c782cd0482008a071cc4317f64f4c62640cd83b22f2a064c00f179e31d46478c0503ca324a054c58f001e038a052c395073630fa046c4bd02a9015605289af019a0b3401180a5016a01541c580d712220f9407d81150b5a018c2a880072056410c86280a901f60a0c03d8349011a190c1e740a9815219c48af862f04163c7202ac0cd003e0b3401180a5016a03241c5891107ca03ec06b806300aa03ec046813280ab001c2d6855106a619c4875915f1966087c2c981c90b6622fc8c4805501ef072c5f740c98366029205ac24301ee116406480b4821303ec9d740cd814a0b340118225014a16b40d987e6814b03341668023030e0b3401185ad003e06ec06681290212056c08d80a502de043c18340a58a52161c25c961f05ea0294338846b283d046e06685ad003e06ec26982cd00460424a02815b033a0c1c3be81831b160b6c0d1854f0235068e2c383eb068640bc0df84f682773fec283900e819b04242d682cd004604e406687de821f4a343bf92ed0a661bb465240cda46a0334a0285a70dce203c25e86a10051042616680230212061c2d6801f0b1604240dd83c307060b34011810f0b4e115442380ed10c6572409f871c821f50142c581090f4e0b3401185a30dce068c9cd4109803e16b40dd81090276134a084c1090276042c1834109859a008c1c187170b16501422a8109021e068c1f284690f521eac00582ff2c3658543a141a38b42115430f41a1ad1e2fd20c2cc0f18fe215c65441718546317a0a8c41d2255053e8b6912f0a0e419a01bc0371fc5050e5f28203188104d61258c60823703cc8b3410b89f61df407985ad0a964e7c8b340f3a522078465340678446053c2e98878803f007c1669419004501566a58d5b1ab251e46a8401f859a008c08882cd00465254079806709f60b340118055021648d40d383b30236497c00f411b83421d1a079c2cd0046015408581b1030e03ca085d4bb021503ce0d8806709f616b42a5939f1f260b3401180550252069c1d993af2b3e03cc0d191c303fd03ce0d8806709f64e7c2d6854b0efa459c166802300aa52540d08f93208607f40ca858b08aa15c40a18185225a046c862863701e5015609a82cd004652541668023035205c41d9805506a6054413f4171834e06c40d4806709f60b3401185ad0a964e7c0b881930b6e22fc8c481eb0be607fe2c784fb023a09bc05741eb86a656cc8759009023649120b8c1a703525014b2b92d102e2402408d8353248a43aa0eacca5193e542463d41bf8e821cfc1e341b18b5a06a43f44193802206fc58941398f4e1f7a09ac2cd0222008a037c06f0a3d04a61c18232820b08f41c49432813f16b4a474067834e0b340118307001e0ecc26b9405020a595c1ae404f8a5631ca011c04f004605340258129013e06cc0c98347057e0e9427d81b1026a22f409c80670b1e13ec45685b326124a341888c7a83632f545eb81b117b1064e1d2834703660afc1008135117a066209ad1851f465344590409f809e5844094804f00460534025809e81c716cc98492ed294231ea04fc1b3013d02be0e78c78813f) (q (ReplayFast.packedGroup 6 0x6cc01c403d97ae00f465240d5a47231ba01cc011003200e461580d5187a069c61d8bc30ae615e400882e10a6630e206ac011007230ac61d8579017230e2063c01900220534668821c80cf15e43d0858f00cd01fe668807e8073073400c81a7018e035c1bb858f0b5a0324090802d190e2f5401c80a107620aec28540c986ee00646528bd70ae60692063c20f039a13ec0e38019010623c41458cd118150286625802d1899027e5e0828b178d026e0168c9e811f30f4041cca9005a329a035c16f185e31fc63e81ef18f500ae2bb8c27184605a461040198366006200ec69118bd00660088019185607340cb40198056007404f80188057083c00ec1e30b2600ac00e806b02f50076008801c80d700ac0f1859306ee05bc1ca815503a900ae00881e3001e00ac6198c9306ce3242015c1e3072a004400c85930056053461d828b17f2169c36a8c390a6600f409b8c2902d6086c2e78191052900ae0b781e3072a003c1bb81550056302c14581c88057078c2c98377007205bc1ca81550032312c1d880d50daa086c12f82ee803b0c240a64019803231840f1800f192a004461e837718fe15dc1ca80c68033078c1d181eb0022003c00c802b185d006600881e300d6006461b812918750066035816f0032078c2c9837702f6023c041809b0252073c00e8912811f571c13981291891020eb4e81e280d7083c00c402b83ca31d200ed5c7021204740158256803300440f1800f003231fc64a8c2718c230f4654828b024203c46078c8b09320284638401983c6046c00e81df0032076c008806b011e017c2c48c37194200fe0908c84803b05bc0f1811b0022007462981971856317c090837f18aa00fc5fe810f019100fe2c48c531ac602841e68c5102a612640d0890a803b05bc00881e3001e007460c8c2f18ea31f414581210106300463985310142318a00ec1e30236004400780f5003a30cc649828b20ee03c460293c1093232040508c66803b078c08d80f50dd605bc0088593022a0a2c00e8bf9021600fc24c8c31014230b200ec16f03c6046c07a828b001e020c0ec801103c6164c007801d0142423a07ac16f03c6003c0a68c1d184a0ddc0908c1b01ea05145fb40f58b120f346b181530142068460b84991215031e0aa8ca6811f076c0f18593022a15dc035805f0516302406a83cd018e00fc0858c850932023c07a406b8aee076c0f18593022a05344c18c2106ee127ca5082a5061e0acc68688bd117e230c37886bf0d821bd48c2810922f201ac08e41eb98a6065c0ebc57703ad07964788c7a83c30be45ea417b801e323c0f0817a83c7069c0088bc3001e2f3c5eb802d17a907863488c9283bf314c60a805f18b5076e0078c1d191e017c0bd41d9980a303c4788c0a83af0be462e41cd98be072e0168c5c83933074612802d1845071e60e81c3982a309c4788c22803b003c2d6939f0a961f8c35d91651116178c6548c93194a007464441bf8046012c5e140c3aa22030a0d8c39302a906962c9839503e5068e98d919527d50686063820481e315e43d083950b2606241bb932b0b6a09b445f88c906be46243ff9589059e508a035c7a300d6062428281630eba212422880f1102a08ec41387ef06be0f7c0e682cf0c1d04a61bd85790b2604a43ea91ce803b14bc00e4199801e2f3a0cbc00f18ad03fe37580fe832715f43bc418f832601320bdc00f18e9001e0039660816b161c05a411b872a046a0b9c2e3009905be456804c80470b3401140c7818e070a061c37b03b503062d3817a8007030c00180c082d3127c1944167874650942818b8a82b7164c37688010c0504762c8811c82ab163c2998626828b043c9e9403f8f460e540c48179096e14ac45e885f0b7a0b845d688e729c6113c228806b0c6200fa0a1c6790d921fcc47941298af2094a090c84302f104761cb80a282370e8c1cf8dd2820b249441688bf020a16ca087c69d1226042405f410ba65609dc5d94109a30a2484082c3c92cc900e6197803881f703cc4788e2081ef093486d40f3a2a245f445c40e38e661b8a05ac4bd01d9019e05f869b00cd02ae07495be807b14cc01e40a5878e0b6c142406d820601b2015c39506f2164c2d980a3014a00ac45e40a586f2164c0b985b280f311549e7406d8dce5792031c4dd08e500f61cd81670a121554a71403982ce01e200fc5ab0f7a51fa008c011059a008c009801f075a08f40c7401f802600441c482cd004608f400f85ad016a018c975822b001e22b40b7825b141a1a2401e80a500720a04a0d837b0f66244c48e9185124222548bc85b324de5264055403d801e2f3c5e3806d0079018e00882cd0046004c9dd80b50b5a1fa4008801f00c6038c12d810a80c702d42d687e900220b340118013047a007c06c919f06a652fc0318671000e15448af90eb043e03dc0a140e3801e02d400882cd0046004c11e8c57191e0aac4828bea816b06cc009403d97b21d545e24013859a008c008801f0b5a004c10681ba8027007c2d681bb00220e241668023047a0e9ca82801300220b34011967300220b3401182c3074e08f4174834d012a00341c4801f0efa03cc1e1803d214e403c0cc8215117a06845de40618f4e0ed4aa88389028a036405a8105021200a2008c011059a008c42d80608193048462940af801e3932030c061001e007c16680230192) (ReplayFast.packedGroup 6 0x24a402793a5187213ac4188929009e4e948c288bd0b0a20b48c48011103e00f4035cca518da15e41bf9387298d013e008800d011d00f6006806a80570c1c00dc19d001d0026004803d0036013c04c8c1b029a1184375802b060e30949e082931225026601e804f0746006c2c984eb106224a43e086bd0132027cad68306813f13ec6448579273e343a04cc4eb106224a48c288bd0746164c0bc849303f60c1a027c00d184e00342759185117a322c2c9800d1162124a00dc00f060e006c04c814c8037003c00d8306807b027c01e804f162e0e8c30c86450379013e008804e813f003c1838023009f2c545858121163d006e0b9881f009e343a004c00917a6006c00482c6809300345ec401b96060026008801b00123082015c3a30f46164c0c485750a5612dcafa9425175a4b543b080e702850026004809f00be00aa004c02b013e0024024801b04ce12ac1d1830f05661af40729359060d027e0248009095607b400d8c228133306c0908c248093021400dc0090056006cae280490672017c1cf800909d620c4494801b273a571464f40498012006c0748b8b0e9e571468780490a52132c9764089ac560c1a024cd0f0a5213ac41889292b8a461445e839f0b2601241858c8e809305e4642401b80360034651401b801213ac8c288bd00560c3425580490036017e0ce8306803715d400d4049801a4b1c653401b801a322a004cb09161600f4015800916360e7c2c993b7125220c40cd80e50e2e2c5a004c03d0056118458f8137000715e4090837f0f460e7c2c98189276e1b0c0a48515003624944938929124255a413e84a50a06140427e91890b9605940b181670d261a2c37c88510f6203ac22987f70e622024408800910ea20ec00183e10c7a09e40f8835f01120b4c1688048807b0034590402b807a017c60c800f060e00340154085801a309a02fc81f00be571463c405f903e003463f403d961200345908b1b00be2c4a006c011010a003404c804b0dae1d9c01e800d0132012c0428b0b0546202c5fc409981920064112800d029a06fc01e80c90132164c1c98019010a003461c8573018502660068c3a810b004404c8117001a30dc01e800d055e2c2a02dc3b50f4e162c042805a807b00f40068c2a8133008c006814d0612003401e8023185502161da858b079a08f40ac827e80b70e3402d83cc80ef1bb45fe405b847a47c41a0401d803a314a017c26f1636007e1518c08801b01dc2bc802f0f4e0e3400680191222051c00f82df00b60b14648405b805e01dc006801f003215e41c68911028e0b7c06c87a70242016c643401f80320e34488803d0f4e317401682c518ad0036017807706fe0b3401e800d012a04742c7802d0242317464380c9003e075440582970391007e2d58d63007a31742d68cbb02a60a5c611801f04e205044034077805e01dc61293bb005e01dc612823d194a00f462f8377163e0abc650897b01ca06944058bd680ef00bc01e8c5f00ee069c6528393263621ac44a8377163e02542c281b118de05bc3e3948480ef00bc01e8c5f194a0e4c98d886b112a1e9c5eb8593052e195c58f8c890032036402dc5a724720082017c03d005e006402d8c0b044a077462e405b805e016c2bc803d0b5a00b439a808505e2181c0d38077179e027c04c8bc4810b016c9f58913005a00bc00c837f0f4200f45fe8c57044a00f42d68085034e2f1a042c1890bae042a017c02f163a302c01e82a318b900be02d8579007a16b40168735060e00bc0d186070726021404c8bfb05462c32017c05b27d600b4183800f122603241bf87a1059a00f43d385ad17fa596c0ce80bb0bae042c47f8551069e00bc7a440c9807a51ca02dc05b034e00f462f82e51819016e6068bd7194a00f462f8377034a039402d8119163e006406b859310d6225432b8c890f4e03242d382c9261a203a08cc03d02e1042e60a810b187d01de5df8bfd06ce302a01ec077007a045e1128018807b01dcb3981a9007a584406ac01118762fe45858c370de62f0a01ec0d5007a475c03b403d81aa02542c7816902de58440c785b5117a461408b809b007a0dfc01681d4807b163c1c3807717ae00f46268265023103560b4800f01aa0c1a0b4d53b00ed02c62bc92630b6a02c460540d5ac22045c04d80d502ab0a9c60640d58b1e1bb40168c0a80ef03540d680768083163c6508041193d01de03b800d01aa05540b4804b053607220b4c0d5009601dc0068117060d055603b800d060e035402596110137026c65040d580ee06cc00680d5028b07240a640d580ee06cc00683070b1e008cb0887a701aa04dc0a285bb09562f0c090869106fe2f345e591cf0b1232ec07086890b4e115424241458366003408e8306826f15e461b8b1b06fe04da06ac07703660034183961119422f5c58f94d1061a46140b79485117a03842c280d4826f045461b8bd3024220042758d0f190a063c253882d0a520bdc635411d822e2c2a08dd3eb0e6a0cf203bc1a92c221e9c0d9811b00ee0cda08dc1b300222f545e18bd7177e2f4c581802d03ea06641319469199901de0d9801100ee046c61b85bb1615046e2c981b306fe046c2dd9509163a045c58987ed04c651a458a411b993e2c6c9f5882b09d5045e58f802d1639004e0098b0a821f163c443410b8472429207ac665022d03c608182448073)))) (q (q (ReplayFast.packedGroup 6 0x310c25087831766527c45f87610eba46243d8804f0f6500ae0068377002600642c88009022a3134079832f060e55e4130800e804702a4183400d8012045401583070006006c009802301520032015c02b0af200642c8802d007216cc62e803d0352026201ec0130032571c050400d80121284006805503f2314a011c02b0af200642c88009022a16d445f918927d600e404a8c5d0352008a01cc8bd124200ac2bc801300361bac00c800304d200348a8813503522f141d1808e8057004c00d8009022a000c62f803d060e02a4007401d80320e7400d8009022a000c04a81c50ec605bc686401380120064009801d005615e405c82a3181500ae00482a31819008e2bc85910b6a22fc8c493eb181626fc015401d8012045400e8307001e006c0548002803b00741bf8013003200240168121004612842538c7b18ba302c64381a900d62f54489810900cd008e00e802d0af2004c00c80090046302c4df81a90057056c5ea40238396007600980190012000c62f8c0d03522f5c99782488027000c009801b8032002408a801b003a00ac3c680f3012a00ba00ec0190b22002408a8039003a01f400480190b2200e400e801b022a008c6508c09189208d463c81a917a6571c183819d00e222346424023807200642c88009095602c400c801b001212ac01180030b2200e400e83a7022a3034626837d00820c1c0d48bd7033a521401f40418032006c00485910072007401ec00d0079008e2c8802302f500e600d80190022002408a8095007212ac0208c3b185215e41ce82f28073002408a80950036006462d8c492b8e00e2020c009022a025400c859100060034255802301c201042bc837f239e16d434488bd236e248409a40418012045404a800d18be00f61398206804716440b785b5117a24848a88c4d0d22310a00dc009022a006c0158023005d00ae00882af186d008e00d8009022a0254011809a803700642c88009022a006c00e807d001200642c8801b003a000c01584ab181206a40248bd28057002400c8591003600740158ca1136e30242bc815b007100ae00480190b22006c0588154803b317c03b8c5a8037006c001800b875a0e3411e884b1976038412e861d001601648f880a4803700640048115000605bc0c7801b17661af4b4d802e803705bc00c8591001204540c785b5117e462445e8921001e0c1c008803d0082006c00e802b0352033201ecc3b186e30bc0f38c38803716b400687df001204540078307031e05bc00c85910082007400d96b5035200f45ea8bd7015e046a03ec1a901a9012e61c80f318950126997829f17dd00fe0bb91e6807b2fc40f68bbc807306a45e9402b80060e8c0f6804918164cbc1508bf08037000c1d181ed009209ac63d40198006003400c8bd90056006cab38ca28037008c00d402b801a00645ec91bb001a31fc2bb8009001e043c25085b511921ffc00c8bd9002230f400188b9189e008c65180cb0546303a011c2af0011006e00691bd003300242c98019001a004461e8ca906fe04540418ca7060e1fb40ce8c8a8033164c0068011187a002408a8003001e31fc1838577094216d445e9185298a313c65481850d22328c009c6d92d3500260068009036600440098c3b187a30e41808c2a8027069c0d9801300360064001802317aa31746488ca5025203c464f40238366004c00d80190056008c1cb81a3033a324a011c4c70366008c00c402b8b2252140158377072e0cec05c80a30a723222015cc5f11fe139462a401b834e00e404d801b17aa31740948ca4803700b44788c5e802706cc0068ca9194e31841b381a717b10026006801116422c740098b1f023a16441bf8b170fda006c58a4003800606a40048003034e2c2460a82eb0006012c004800d0385008e62b819d18a9002600181a90046045400483a10006012c01e803f00560c1c0ce82970b2231549e0888909c900ae011803f0006012c016802a807f008c14b8c5e807b008c01e803e8093075c629403f852e029a01ec0230006045400783070012012c01e857702e6314c08380fa807b0454007830707420be4015c29718b9008e0118003034e2c3c015809501bd00ae00181a70012012c0158121162a03cc586810701bd00ae00181a7163d008e0d480028013000c00681a70562065400691bc80070024001802317ae15e40d98bc701722f52011c049000700240018023005606cc60a8129184200e460e80190af205340ce8125106e306a015c0031849008e0428003807a01f40048023000600e401580230366031c615402b86fe00642bc81b30e5a1a243d9918920ee049462b4003807e000c01580190366067412c402b86fe15e400c802b23124e1c396403f861206cc615400386fe000c00c857903661cb434487b3231241dc092809e800700642308115000600fa01ec009007a00340d98c6100fe006203ec009017e01f400c8cd101b502fe067807c813f16b471e8e37031a0d1203ec1b318bd00f6004807d036600f203ec00d00f900f60068c608013002401e8bc0813314cc5ea403d801200f404c81e9074202545eb857903c102660048048807b0024581402b8b260412004c009007a00ac27d8144811f0dfc3d18593031222f445f8921021207048c487c10f7e02fc3d887610eba013e33b873901dd00f6004802b0022002408e84eb1062) (q (ReplayFast.packedGroup 6 0x44047f7814321f101f604c807d024a447a04ccff5023a3ff203cc02d0c2a184496d86110c2a199c05a855080e3185430892d90059016602c8665003d016630a861100b2537c0164059805a199c0a8804d0c2a184405a404b816a00b2001c003009601c41448058801f0edc016965b001e007cb0887ad0daa028c0588fb3052e0132007c6eb001e002c03c801b021101e6016965b001e002c0d780fe801f06ac003400b836601e40168cd1036e013400f807f001e027c04c81a901860c4c04a8079001600b203cc1b3036e02fc04c802d01c601fc03c9611011e020c3ab8381021a030c9d28925124e46243fd80ab0162047c39a8162823f1ebc34494c70d9605249f840ab836e01e4b08808f00fe0264071804d021a02ac061410d862e00b203cc1b700f103ee07d80be81c706dc04c80bf0352030c052807f01c601e603c80be81f70a9c00f40e3ac22023c041838101c5002e00580e7853602c200fc0e70f6e007c07d87e0803f03ec07380850f6e316c0da81ab163602dc00f40e78056039c07dc1b70109039e0738b1b010a167c0168105017a05a40708cbb071a228c13894a3234654ac09e86a7023e057205bc02d02de02dc22a80e1090e03ec33f8909103a043205bc02d0b3a52a40b5802b005a15242a383071212039405b8bd32b7e327a05bc0b717aa2f5c5e6817f116502de8d680b7171505be016859d02d700d401040bd81fe2c6c4538c5a80f301341538084805705bc630808f00f2303c0b58115005a00ac6518299017905ae0b78c61164223e4016807919a2303a05ec16b184d01e60b78c61017a05bc63082d902de318403c828b184d01e60478079005905be0db808e82d700b4484810316410416082802f05962c3a0b4c16905520ab462d4169850e2fba086c2db0026043433f41678df2014a0b2c75b03ed02be93580ae81c715f40714163801e027a015c6ad00550206321808081bf165406f40af881e02ba0adc40f249d0566207927e809f103c027407d885a01f20aac42b00f9054e29d807c82a312a403e414d884e01f20a4c53500f90516211807c8287108403e4141883e01f209bc41d00f904d620d807c8253106403e4125882e01f2090c41500f90476209807c8237104403e4119886a01f208bc43100f9000620d800082171684085403d8e0600f2088c5190989034e01c84008173109403e405f81a602fa001c00301720a4402f410f819a0132086c4c3078d04160178c5a82031764225807c81e706cc0264001809e014c44c800128c102860ce80a080f3167403c40bb889202ec03e40e9888a03a403e40db817e0a94042407d80fa06dc06d8c5081df00d4010802c81b7036c5ff82a301dd036e07780db18d600b40e28297182d03be0778b1081b700b401a807d0b3a008406d40ef836a01f2075d6210059036e37581b5232d02ee07580f301de04147fb404180d61a5c02040138b061154009401d8b1600b200cccd10059001e01681a90202067400380bb252e036c00c4007835204040848551000e043405196232cb60072086c7e301b64f22085c6a90c1904260d3804c8203003c08087170059041e1a4862081f71abc07d410581e6106c80340fb87da4b02079c0eb01de10c420c8ff881df10d4219815081d70a74a87843708424482074c0e90fca0af40e940e98fca03a421484111ff103a67f9841d21f9039e0da808481bf1d5c1cb892a8193118401640c781460a64058405580aa0aac1508070801f003c02640b58b064b6203bc0770e6601aa03dc0b5065a0324063802d014601fc041833b013e04341c581a7280a26bc05f80c3014a58b4152828b1226021405881d100f6023a069c28b016102d6051807f009a0cec04ec00f013d021e05a80d30ddd01ee15f86d7254601ec241824f0506021cb19405580b2017c152805480c3185404e400d8efa1f8c006907080b7018402d4003800608fa06dc0030f21014e001805281af000c47740d580065482067c0032d6d033600182368197000c6ce40c9800654e2063c0032a5d030e0018bd0817f000c60340b98006363a058c003183d02be00184ae814f000c74640a58006320a051c00318b102860018dfe813f000c61a409b8006382a04cc003191902560018c46811f000c64e40858006325a041c003193501fe0018c9880fb000c6344077800636c2038c0031b2d01be0018da280d7000c6d7406780062fb202fc0031a3101660018d4c80ab000c6bc404f800612b2026c0031631012e0018dce8093000c6f2404180063a2201fc06f0da255f201ec6110b9900e63d487ab006100b6001804c80570364a5340238662064a00ec0031bc5006e001854280331aec7d740138b3a15c2008c3972739003e0018250801b000c71140098222427a001c0030012004400d800d002630ac00781c505cd003e00c8011001a30ec2bc80131856002408a8003001e30bc18384a105462ecca4f8bf90d7a1d8cb4d8c28802700440068c3b0006006c0098c2f038a2fe41c0857900321644004811518721fb461881a917860e8c17c805e8027006c00183a70022003461d80190b220024250878310ae22f45fc823d003a5a3c61480cb1785003600d8009022a000c01680230032004c006802b0af202e4008804a805b0064006802b0af20ddc009801b0dd6002408a800304d2003c18380f3131e) (ReplayFast.packedGroup 6 0x317462f8bfd2c5a315203dc2a3181a302ca3c8c0280df018c016800728920394668965d008501b604f802c807b00f4036406181ba48d202dc6690015005609d806e800b005425f8067010a0014006827b01350016033805901d218fc22a92df01d2042c002400b801600e636c805a803320cc047400b8032002a018c02300c655f41a192bf02fa2352005c02300160344368805d0e2201649ff400b80f6017401680590d9a018401c8031002612fc0054061806e1aa403092d880f7008c068406980ce38b2014c097012200a2026c7a90986004a01dcc1b184a45bc6114001a0c600b4000905d1e2600ec026861520be04a409b9065013a3f22026c03b20ce04d482f403b800241740378078800300041eb8094800300b401b846100020f5c789807b1f9200ec82f804d20da18fc031809308aa004c308868d0062034c38f907120de18dc304909d264e056a026c069005a1184093804c80f700b4000843f00f1000600086ff20cd0006016846120ce000482f406f88763f2482f806920c610e4833802d08c201bc09190150152059c835406f805a10ec21c84611f92417c03490670c5a01bc831407580ea019c03d408380820162028c02d020a02f41c680e1240100ce0198087001a026c02880830059021e043806c8163019c04740af818a2352055c023060d02a680d807302c1029e04880ba814b486403540a380f200b2050c0370a7e01643828078813f018c15b4083a696020a043c09f001a021a04ac09520bd027e00680a1023605348974087810e027c8a5409b814a026c0518137201502968a59129028a4012051c1350135028604390ff026a446204fc1212251027693a8012813744bc08c8ffa812b417408d906280db025403640498296020a01ec079007a01249a040999152122a04ac099022e025204cc099025202e487e4099a2060474890409580da05040aa90f880db01b488090fb026a4432036c06d223e048489c406d82360534895400380da000a049c0b5000501ae0358002811f0594001408b816e000a044d2770005004e0098002810f132400140859046000a041c909000501fe2c0800280fb1a8c001407ba912000a03cd4a9000501de459800280eb166c00140738a92000a033c5470005018e2ce800280bf06ac001405d8fba000a023c5c3000500f62df8002806f160c0014033803e000c016867f00661cb4016403380061af40168583007a47440d78063288204cc02f80e501f203f401983ef005200dc01580ed0986030201bd1ad17820a645e34033800600b401e8583236247440318033026602ec2e380e5035e1af42ce804707f201742a68035002612fc24a802b012600dc8d68bbc808f00d40234063800604bc484403d805a00cc23d803d01d1010631f8004806700cc020802c80671bac02d863f0066000c01688b523d604b448440338006016c2ce802d291218fc2c18063121204bc09691b10a7e00e40194063800600b402d859d0092522202fc1b90005016e01680598cfe000a026c63300dd011e03193ac807b000c2c191d102562422019c03d0065010600181031211008e0da800280370714016400f80061f8405b400d8b8e000a003c1b70007003c0168059018600340428007009a006c063805b00065a74015401b801a021405f800f0035001633880050cd5006e15280a2801b001c079800c801f001c079400d8146001c026800d011e003c043802c801b0ee4041837b072e01ec1de8865230a24840b680590185000e00680230036000a011c01b001a010200dc01b0032021415580a28037019c006c7e3005a0034003804d01b21cb46688cbb010a006c16283730c51006e02c8007009a03540c190630dee1bfc8369067006608841139440801b028c016805f01b6001c02680f10019000e003804d041e000a006c05901aa060c00640078036030c0038115008d006e2e0800b005a006c0548cd101620a3405f401b81f6006c005802d08aa13ec03f80cd0272027408a80891976020c0528073028e008c04a40738016021407381150a26043a038c19d005901be057815880db02cc05691c680d7151c9924007800e002a02cc1a9034e011a02acbd717aa2f340bf8bc6808f028c0dd804d005a0a8c02380be801f020c0d9800f00f6028c052807f0aa6030a025d21b2a7e01ca01ec4950e0e00f48d780d903020fbc009813309860682024c131000a0f9a023c04d0352003c66880d68083015404240058c22010402c800500f2199487180cf00f5010630a804a800b184430a804b0cca0214002804d0082001402686110cca006c1c286b7008d010615380be800b01c403c8665042e001402c86150c22184c333856100da010410980d9005901060428049010a010406580832c3a1a5c037807702a644fa024d0db229e44ec3ca806b051e0122023c0e70109001630b8059000a1994042821700f21854308861303fa011c03e90df2212430404c86f1106a455443687c522b2022c03a912680fb011c30b8059000a199404280790c26199c2a8807d05fa0b5c04d86950142153a03ec6150c22199427192d90196062c10940478c2e016400280790c2a184430986670bf207f486d9105229e011c91e883923f2154426380c900f90266023945f01ee48f4126914e80830104053407d808e0fa203cc07900b208a430a866700fa))) (q (ReplayFast.packedGroup 5 0xc02c80410175005e049952704f602eca93809300ae012200ac003000201e400883b90fc100060118001002a000c0418032802b01cc58a40058046153422a8037010a4a6425f953b0182572c002929a8003018c0008035004200360018023005e0042000c05f0002000c011800d00222c6c04582a5160d000602f84c70046018c0338455001a061c042800127be009c24740018046019c0068085002a548c9218000802b060c08895228023008c0038b0e8017018c03a8067006e115438b95ad00be58ecb1380988007008c005806d01d6005c1838019005200b4015801b11e205fc00a809100062c54585808700c1000e011801900da03ac0158003002e0c1c00d8011124a4624014837b11e200b402e800b052e00c401c8043007630443568107031654d2018c0230032005c183802906f603ac015801b052e0a8c06f85950eca00b40058bfb18261cec35694b88037008c00c8b1d05460a5c605801b184500a601180290032005c18380eb00560b546524029804600640168b1f054601ec60640198006017462e80230032000c00b830700ba03ac0158b0f2b8624a441894d100ed006601c800300ba305200bc07100c6008c00b802900060034036805b01d6112401f9537015e1b6422a8030802f00a400b8019015a000c006809a8063000c006806d00b6110402580ba8033008c0188003001a01b4089819f0031005e0368017098205d40374017805200c416d8003001a01b402d800b002e025c0809209045d00c6001800d00da016c053800a8053484402f8003001a01b402d800b089201a40468031060a1b3404487170c56020422e80290bb6235c947401580da016c001800d0891000e00a802300c6001c036801d00d60c1c00188d300be057c03f80eb005a00ac02a83252ad1000e001802c802b023c03640038046018c0268045013a0c1c00580f508c201b402d868f0e26028c02386eb0e8e027c001843b002a00040a780650a0e014a001c06d00b6002c07480030051013600580f500da016c389804d06350116036805b001603d434787130146011c04f913700c601b402d912f2252002c07a84610e26028c02381fd0dd6115418d804f247e227489a88df0089027e031864308aa034a029c05322b90276058806c813702840164095806e218a047c05b0d8d02360338440810f01cc0464085806e03b203dc2ed001501be033848a80db008c036800700be03ac015806f16062c5458e8b0f163e0e8c8d0837b22de0cb40ab891320ee59e4584406f805a001c02f806f178e0a8c14b8bbf038a2f02037c06d000e03ac015806f105a02148c4807a810b018c077407b80f6) (q (ReplayFast.packedGroup 3 0x340168007032a003c03c80ab0a52005c0109591030e021435784b504ea14246098001187d005e003801e801700d4003802d0036007a002c00b033a001400b40158f4e0052006c00d00320042007c0230149000e0118003001d009601180030179008600180230115007e01180030209007601180fe8037018c0104001852e000200cc2af0001005600187e08023000c00f400b80c6021422a87a7003a002c3ba963b097e009403e400d800e3172000c02d0002564400640018046006400180230d5e00441dc8001002a01e402c87cb092a0214393825500a100665838003004608640084017802e00642e4803c8033) (ReplayFast.packedGroup 1 0xb40008007000500060008007002200645e3400380120092000c0070022002c00f802d000e000400a8013032a000c3e38cbb000a04fc04a801c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39832 : (runProg 6 (evenMask 217) (s39832,get4 s39832 0) p39832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h83 h88 h99 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R Z6858 u104 104),(R u1 Z3 1)⟩,⟨Z991,Z4256,Z991,Z991⟩,⟨Z1762,(R (R Z4957 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u49 Z2526 49),Z5621,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3645,Z7515,(R Z162 u12 12)⟩,⟨(R (R Z1196 u83 83) u88 88),Z4476,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z5036 u12 12) u76 76),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2714 113),(R Z5852 u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3855,(R Z7741 u104 104),(R u103 Z335 103)⟩,⟨Z1359,(R Z4732 u126 126),Z1359,Z1359⟩,⟨Z2198,Z5302,Z2198,Z2198⟩,⟨(R Z2861 u64 64),Z6252,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4064 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1509 29),(R Z4846 u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),(R Z5413 u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3050 u124 124),(R Z6616 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3422,(R Z7009 u104 104),(R u65 Z25 65)⟩,⟨(R u24 Z1008 24),Z4312,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1827,(R (R Z4975 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2557 113),(R Z5677 u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3708,Z7552,(R Z191 u76 76)⟩,⟨(R u24 Z1214 24),(R Z4544 u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2045,(R (R (R Z5052 u12 12) u76 76) u126 126),Z2045,Z2045⟩,⟨Z2757,(R Z5996 u99 99),Z2757,Z2757⟩⟩,⟨⟨(R u24 Z365 24),Z3880,(R (R Z7770 u99 99) u104 104),(R u24 Z365 24)⟩,⟨(R Z1407 u83 83),(R (R Z4750 u12 12) u76 76),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2238,Z5327,Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z6380,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4086 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1568 29),Z4872,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5480,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6680,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R (R Z7151 u64 64) u104 104),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R Z4358 u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z4992 u12 12) u76 76),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u113 Z2603 113),(R Z5741 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3760,(R (R Z7609 u83 83) u104 104),(R Z271 u14 14)⟩,⟨(R u93 Z1286 93),Z4608,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R Z5206 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2792,(R Z6068 u99 99),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z446 65),Z3996,(R Z7801 u104 104),(R u65 Z446 65)⟩,⟨(R Z1434 u12 12),Z4788,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R Z2266 u12 12),Z5357,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2992,(R (R Z6448 u64 64) u83 83),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4110 u12 12) u76 76) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1642 80),(R (R Z4923 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2473,Z5525,Z2473,Z2473⟩,⟨(R Z3235 u64 64),(R Z6747 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3596,(R Z7370 u104 104),Z88⟩,⟨(R Z1144 u88 88),(R Z4414 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,(R (R Z5011 u12 12) u76 76),Z1924,Z1924⟩,⟨Z2664,(R Z5788 u126 126),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z293 78),Z3800,(R Z7710 u104 104),(R u78 Z293 78)⟩,⟨Z1335,Z4680,Z1335,Z1335⟩,⟨Z2173,Z5240,Z2173,Z2173⟩,⟨(R u103 Z2830 103),Z6164,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z524,Z4036,Z7824,Z524⟩,⟨(R u93 Z1484 93),Z4814,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z5384,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3016,Z6552,Z3016,Z3016⟩⟩,⟨⟨Z927,Z4211,Z927,Z927⟩,⟨Z1733,(R (R Z4940 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u113 Z2509 113),(R Z5575 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z6815 u83 83),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3359,(R Z6868 u64 64),(R u1 Z7 1)⟩,⟨(R u24 Z995 24),Z4273,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1788 u39 39),(R (R Z4962 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),(R Z5644 u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3665,(R Z7522 u99 99),(R Z166 u12 12)⟩,⟨(R u24 Z1202 24),Z4494,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2019 103),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2734,(R Z5863 u124 124),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z342 103),Z3861,(R Z7745 u104 104),(R u103 Z342 103)⟩,⟨Z1369,(R (R Z4737 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2210,Z5313,Z2210,Z2210⟩,⟨Z2877,Z6268,Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4068 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),Z4850,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5417 u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3056,Z6632,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,(R (R Z7015 u64 64) u104 104),(R u65 Z29 65)⟩,⟨Z1035,Z4322,Z1035,Z1035⟩,⟨Z1831,(R (R Z4979 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R Z5696 u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R (R Z7580 u83 83) u104 104),(R u1 Z195 1)⟩,⟨(R u24 Z1218 24),Z4556,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2049,(R (R (R Z5056 u12 12) u76 76) u126 126),Z2049,Z2049⟩,⟨Z2772,Z6012,Z2772,Z2772⟩⟩,⟨⟨(R Z375 u16 16),Z3885,(R (R (R Z7775 u64 64) u99 99) u104 104),(R Z375 u16 16)⟩,⟨(R Z1411 u83 83),Z4771,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2242,Z5331,Z2242,Z2242⟩,⟨Z2942,Z6396,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4095 u12 12) u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1582 93),Z4883,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5497 u126 126),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6696,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z61,Z3519,(R Z7171 u64 64),Z61⟩,⟨Z1095,Z4366,Z1095,Z1095⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z4998 u12 12) u76 76),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2645,(R Z5751 u124 124),Z2645,Z2645⟩⟩,⟨⟨Z277,Z3764,(R Z7625 u83 83),Z277⟩,⟨(R u93 Z1299 93),(R Z4616 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2149,Z5211,Z2149,Z2149⟩,⟨(R Z2810 u39 39),Z6088,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4007,(R Z7806 u104 104),(R (R Z480 u12 12) u14 14)⟩,⟨Z1441,Z4795,Z1441,Z1441⟩,⟨Z2279,Z5362,Z2279,Z2279⟩,⟨(R Z2996 u124 124),Z6505,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4115 u12 12) u76 76) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4927 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u104 104),Z5531,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3245,(R Z6778 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,Z7390,(R u1 Z92 1)⟩,⟨Z1148,Z4423,Z1148,Z1148⟩,⟨Z1940,(R (R Z5016 u12 12) u76 76),Z1940,Z1940⟩,⟨Z2673,Z5807,Z2673,Z2673⟩⟩,⟨⟨Z308,Z3816,Z7715,Z308⟩,⟨Z1344,Z4691,Z1344,Z1344⟩,⟨Z2178,(R Z5255 u124 124),Z2178,Z2178⟩,⟨Z2835,(R Z6184 u83 83),Z2835,Z2835⟩⟩,⟨⟨(R Z533 u12 12),(R Z4042 u126 126),Z7835,(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),(R Z4823 u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R Z5388 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3025,(R Z6568 u64 64),Z3025,Z3025⟩⟩,⟨⟨Z932,Z4220,Z932,Z932⟩,⟨Z1737,(R (R Z4945 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2513 113),(R Z5582 u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6833,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3380,(R Z6893 u104 104),(R u1 Z16 1)⟩,⟨Z999,Z4278,Z999,Z999⟩,⟨Z1819,(R (R Z4966 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z5656,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z177,Z3672,(R Z7532 u99 99),Z177⟩,⟨(R u24 Z1206 24),Z4510,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R (R Z5044 u12 12) u76 76) u124 124),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2743,Z5956,Z2743,Z2743⟩⟩,⟨⟨(R u103 Z346 103),Z3868,Z7750,(R u103 Z346 103)⟩,⟨Z1382,(R (R Z4741 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2219,Z5317,Z2219,Z2219⟩,⟨(R (R Z2890 u88 88) u104 104),Z6288,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4074 u12 12) u76 76),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1554 29),Z4858,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),(R Z5429 u126 126),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3066,Z6648,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R Z7096 u83 83),(R u65 Z34 65)⟩,⟨(R Z1039 u83 83),Z4332,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1835,(R (R Z4984 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z5708,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7586 u83 83),(R u65 Z232 65)⟩,⟨(R u24 Z1223 24),(R Z4580 u124 124),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2053 u39 39),Z5196,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2781 u126 126),(R Z6028 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z3976 u12 12) u76 76),(R Z7788 u99 99),(R u80 Z390 80)⟩,⟨Z1417,Z4777,Z1417,Z1417⟩,⟨Z2247,(R Z5337 u124 124),Z2247,Z2247⟩,⟨Z2953,(R (R Z6416 u83 83) u99 99),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4102 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1592 93),Z4888,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2457 u16 16),(R Z5501 u126 126),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3181 u64 64),(R Z6712 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3555,(R (R Z7271 u64 64) u104 104),(R u65 Z65 65)⟩,⟨Z1120,Z4380,Z1120,Z1120⟩,⟨(R u45 Z1880 45),(R (R Z5002 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2649,(R Z5758 u124 124),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z284 78),Z3773,(R (R Z7697 u99 99) u104 104),(R u78 Z284 78)⟩,⟨Z1316,Z4659,Z1316,Z1316⟩,⟨Z2153,(R Z5219 u124 124),Z2153,Z2153⟩,⟨(R u103 Z2819 103),(R Z6120 u83 83),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u78 Z491 78),Z4016,(R Z7810 u104 104),(R u78 Z491 78)⟩,⟨(R (R Z1463 u76 76) u124 124),Z4799,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5375,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3000,Z6520,Z3000,Z3000⟩⟩,⟨⟨Z907,(R (R Z4120 u12 12) u76 76),Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4932 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2495 49),(R Z5540 u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3260,Z6800,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z7397 u64 64),(R u1 Z102 1)⟩,⟨(R u24 Z1154 24),Z4436,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1948,(R (R Z5020 u12 12) u76 76),Z1948,Z1948⟩,⟨(R Z2679 u124 124),Z5813,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3823,Z7725,(R Z323 u39 39)⟩,⟨Z1349,(R Z4704 u126 126),Z1349,Z1349⟩,⟨Z2184,Z5268,Z2184,Z2184⟩,⟨(R u24 Z2844 24),(R Z6204 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z550,(R (R Z4054 u12 12) u76 76),Z7846,Z550⟩,⟨(R u93 Z1495 93),Z4828,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5401 u126 126),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3042,(R Z6584 u99 99),Z3042,Z3042⟩⟩,⟨⟨Z943,Z4234,Z943,Z943⟩,⟨Z1752,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2517 113),(R Z5595 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,Z6841,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R (R Z6963 u83 83) u104 104),(R u65 Z21 65)⟩,⟨Z1003,(R Z4302 u124 124),Z1003,Z1003⟩,⟨Z1823,(R (R Z4970 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2553 113),(R Z5669 u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z186,Z3690,(R Z7542 u104 104),Z186⟩,⟨(R u24 Z1210 24),Z4528,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2041,(R (R (R Z5048 u12 12) u76 76) u124 124),Z2041,Z2041⟩,⟨Z2750,Z5976,Z2750,Z2750⟩⟩,⟨⟨(R u24 Z356 24),Z3876,(R Z7758 u64 64),(R u24 Z356 24)⟩,⟨Z1393,(R (R Z4746 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2231,Z5322,Z2231,Z2231⟩,⟨(R u49 Z2895 49),Z6364,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4080 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R Z4865 u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z5464,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3073 u64 64),Z6664,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R Z7138 u99 99),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z4347,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R Z5735 u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,Z3741,(R (R Z7598 u83 83) u99 99),Z263⟩,⟨Z1254,Z4596,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z5202,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2785 u126 126),Z6048,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z420 1),Z3988,(R Z7797 u104 104),(R u1 Z420 1)⟩,⟨Z1424,Z4783,Z1424,Z1424⟩,⟨Z2254,Z5343,Z2254,Z2254⟩,⟨Z2964,(R Z6432 u83 83),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4106 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1606,(R Z4902 u124 124),Z1606,Z1606⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5518 u124 124),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3229,Z6729,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3581,(R Z7321 u83 83),(R u65 Z69 65)⟩,⟨Z1139,Z4396,Z1139,Z1139⟩,⟨(R u109 Z1906 109),(R (R Z5007 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2653,(R Z5772 u126 126),Z2653,Z2653⟩⟩,⟨⟨Z289,Z3793,(R Z7706 u104 104),Z289⟩,⟨Z1323,(R Z4668 u126 126),Z1323,Z1323⟩,⟨Z2159,Z5226,Z2159,Z2159⟩,⟨(R u103 Z2823 103),(R Z6140 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u78 Z503 78),Z4028,(R Z7815 u104 104),(R u78 Z503 78)⟩,⟨(R u29 Z1473 29),Z4804,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),(R Z5379 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3006,(R Z6536 u99 99),Z3006,Z3006⟩⟩,⟨⟨Z922,Z4206,Z922,Z922⟩,⟨Z1723,(R (R Z4936 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u49 Z2505 49),(R Z5557 u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3299,(R (R Z6809 u83 83) u99 99),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R Z7495 u83 83),(R u65 Z116 65)⟩,⟨Z1160,Z4450,Z1160,Z1160⟩,⟨Z1968,(R (R Z5025 u12 12) u76 76),Z1968,Z1968⟩,⟨(R u49 Z2693 49),(R Z5844 u124 124),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3830,(R (R Z7733 u99 99) u104 104),(R u103 Z330 103)⟩,⟨Z1355,Z4720,Z1355,Z1355⟩,⟨Z2188,(R Z5295 u124 124),Z2188,Z2188⟩,⟨Z2852,Z6224,Z2852,Z2852⟩⟩,⟨⟨Z556,(R (R Z4059 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1502 29),Z4837,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z5408,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3046 u124 124),(R (R Z6600 u64 64) u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z960,(R Z4244 u124 124),Z960,Z960⟩,⟨Z1756,(R (R Z4953 u12 12) u76 76),Z1756,Z1756⟩,⟨Z2522,(R Z5606 u126 126),Z2522,Z2522⟩,⟨Z3331,(R Z6850 u99 99),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z6859 u104 104),(R u1 Z4 1)⟩,⟨Z992,Z4258,Z992,Z992⟩,⟨Z1763,(R (R Z4959 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u49 Z2527 49),(R Z5623 u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3647,Z7516,(R Z163 u12 12)⟩,⟨(R (R Z1197 u83 83) u88 88),Z4478,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R Z1974 u104 104),(R (R Z5037 u12 12) u76 76),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2719 113),(R Z5854 u124 124),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3856,(R Z7742 u104 104),(R u103 Z336 103)⟩,⟨Z1360,(R (R Z4734 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2199,(R Z5308 u126 126),Z2199,Z2199⟩,⟨Z2867,Z6256,Z2867,Z2867⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4065 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),(R Z4847 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z5414,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3051,(R Z6620 u104 104),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3424,(R Z7010 u104 104),(R u65 Z26 65)⟩,⟨Z1029,Z4316,Z1029,Z1029⟩,⟨Z1828,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z5693,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3710,(R Z7556 u64 64),(R Z192 u76 76)⟩,⟨(R u24 Z1215 24),(R Z4548 u126 126),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2046,(R (R Z5053 u12 12) u76 76),Z2046,Z2046⟩,⟨Z2763,(R Z6000 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z366,Z3881,(R (R Z7771 u99 99) u104 104),Z366⟩,⟨(R Z1408 u83 83),Z4768,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R Z2239 u99 99),Z5328,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2933 113),Z6384,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4087 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),(R Z4873 u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z5489,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6684,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R Z7157 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R Z4360 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z4993 u12 12) u76 76),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u113 Z2612 113),Z5742,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3761,(R (R (R Z7611 u64 64) u83 83) u104 104),(R Z273 u14 14)⟩,⟨(R u93 Z1287 93),(R Z4610 u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5207,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2796,(R Z6072 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z3999,(R (R Z7802 u64 64) u104 104),(R u65 Z447 65)⟩,⟨(R Z1437 u12 12),Z4789,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2269,Z5359,Z2269,Z2269⟩,⟨(R (R Z2993 u124 124) u126 126),Z6496,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4111 u12 12) u76 76) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1651 80),(R (R Z4924 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2474 80),Z5526,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3237,(R Z6766 u83 83),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R (R Z7376 u64 64) u104 104),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),(R Z4416 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1930,(R (R Z5012 u12 12) u76 76),Z1930,Z1930⟩,⟨Z2666,Z5798,Z2666,Z2666⟩⟩,⟨⟨Z296,Z3803,(R (R Z7711 u64 64) u104 104),Z296⟩,⟨Z1337,(R Z4683 u124 124),Z1337,Z1337⟩,⟨Z2175,(R Z5244 u124 124),Z2175,Z2175⟩,⟨Z2831,(R Z6168 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z525,(R Z4038 u124 124),Z7825,Z525⟩,⟨(R u93 Z1485 93),Z4815,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z5385,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨Z928,Z4212,Z928,Z928⟩,⟨Z1734,(R (R Z4941 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u113 Z2510 113),Z5577,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z6817 u64 64) u83 83),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R Z6873 u64 64),(R u1 Z8 1)⟩,⟨(R u24 Z996 24),Z4274,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1789,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R Z5645 u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3668,(R Z7523 u104 104),(R Z167 u12 12)⟩,⟨(R u24 Z1203 24),Z4499,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2023 103),(R (R Z5041 u12 12) u76 76),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2736,(R Z5864 u126 126),Z2736,Z2736⟩⟩,⟨⟨Z343,Z3863,(R (R Z7747 u64 64) u104 104),Z343⟩,⟨Z1370,(R (R Z4738 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2211,Z5314,Z2211,Z2211⟩,⟨(R Z2887 u104 104),Z6272,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4070 u12 12) u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z4855,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5420,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3060,Z6636,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R Z7021 u64 64),(R u65 Z30 65)⟩,⟨(R (R Z1036 u83 83) u88 88),Z4324,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1832,(R (R Z4980 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z5697,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R Z7581 u83 83),(R u1 Z207 1)⟩,⟨(R u24 Z1219 24),Z4568,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2050,Z5193,Z2050,Z2050⟩,⟨Z2773,Z6016,Z2773,Z2773⟩⟩,⟨⟨Z380,Z3886,(R Z7776 u99 99),Z380⟩,⟨(R Z1412 u83 83),Z4772,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2243,Z5333,Z2243,Z2243⟩,⟨Z2946,(R Z6400 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4096 u12 12) u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1583 93),Z4885,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z5498,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6700 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R Z7207 u104 104),(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),Z4368,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1870 u104 104),(R (R (R Z4999 u12 12) u76 76) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2646,(R Z5752 u126 126),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z281 78),Z3765,(R Z7630 u83 83),(R u78 Z281 78)⟩,⟨Z1304,Z4618,Z1304,Z1304⟩,⟨Z2150,Z5213,Z2150,Z2150⟩,⟨(R Z2812 u39 39),Z6092,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4012,(R (R Z7807 u64 64) u104 104),(R (R Z481 u12 12) u14 14)⟩,⟨Z1444,(R Z4796 u124 124),Z1444,Z1444⟩,⟨(R (R Z2291 u76 76) u124 124),Z5363,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2997 u126 126),Z6508,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z883,(R (R (R Z4116 u12 12) u76 76) u126 126),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4928 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z5533,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3246,Z6795,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,(R Z7391 u64 64),(R u1 Z99 1)⟩,⟨(R u24 Z1149 24),Z4432,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1943,(R (R Z5017 u12 12) u76 76),Z1943,Z1943⟩,⟨(R Z2675 u124 124),(R Z5809 u126 126),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z314,Z3818,(R Z7717 u64 64),Z314⟩,⟨Z1346,Z4692,Z1346,Z1346⟩,⟨Z2180,Z5261,Z2180,Z2180⟩,⟨Z2840,Z6192,Z2840,Z2840⟩⟩,⟨⟨(R Z534 u12 12),(R Z4043 u126 126),(R Z7841 u64 64),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),(R Z4824 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z5389,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,(R (R Z6572 u99 99) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z933,Z4227,Z933,Z933⟩,⟨Z1749,(R (R Z4946 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z5587,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3318,(R Z6838 u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,(R Z6900 u64 64),(R u1 Z18 1)⟩,⟨(R u24 Z1000 24),Z4280,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1820,(R (R Z4967 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2550 113),(R Z5661 u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,Z3675,(R Z7539 u104 104),Z179⟩,⟨(R u24 Z1207 24),Z4512,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5045 u12 12) u76 76) u126 126),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2745,Z5960,Z2745,Z2745⟩⟩,⟨⟨Z347,Z3873,Z7751,Z347⟩,⟨Z1383,(R (R Z4742 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2221,Z5318,Z2221,Z2221⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6292 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4075 u12 12) u76 76),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1555 29),Z4859,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z5430,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3067,(R Z6652 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R (R Z7099 u83 83) u104 104),Z35⟩,⟨(R (R Z1040 u83 83) u88 88),Z4334,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1836,(R (R Z4985 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u49 Z2587 49),Z5716,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R (R Z7587 u64 64) u83 83),(R u65 Z233 65)⟩,⟨(R u24 Z1224 24),(R Z4584 u126 126),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R Z2055 u39 39),Z5197,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2782 u126 126),Z6032,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3983,(R Z7789 u99 99),(R (R Z402 u88 88) u104 104)⟩,⟨Z1418,Z4780,Z1418,Z1418⟩,⟨Z2248,(R Z5338 u126 126),Z2248,Z2248⟩,⟨Z2958,(R (R Z6420 u83 83) u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4103 u12 12) u76 76),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u93 Z1593 93),(R Z4892 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5509,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),Z6713,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,Z7285,(R u65 Z66 65)⟩,⟨Z1127,Z4384,Z1127,Z1127⟩,⟨(R Z1894 u39 39),(R (R Z5003 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2650,(R Z5759 u126 126),Z2650,Z2650⟩⟩,⟨⟨Z286,Z3774,(R Z7698 u99 99),Z286⟩,⟨Z1317,Z4660,Z1317,Z1317⟩,⟨Z2156,(R Z5220 u126 126),Z2156,Z2156⟩,⟨Z2820,Z6128,Z2820,Z2820⟩⟩,⟨⟨(R u78 Z492 78),Z4023,(R (R Z7811 u64 64) u104 104),(R u78 Z492 78)⟩,⟨(R (R Z1464 u76 76) u124 124),Z4801,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2297 45),Z5376,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3002,Z6524,Z3002,Z3002⟩⟩,⟨⟨Z908,Z4196,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4933 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),Z5541,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3261,Z6803,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R Z7490 u83 83),(R u1 Z103 1)⟩,⟨(R u24 Z1155 24),Z4443,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1956,(R (R Z5022 u12 12) u76 76),Z1956,Z1956⟩,⟨(R Z2680 u124 124),(R Z5815 u124 124),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z325 u39 39),Z3824,Z7727,(R Z325 u39 39)⟩,⟨Z1350,(R Z4711 u124 124),Z1350,Z1350⟩,⟨Z2185,Z5281,Z2185,Z2185⟩,⟨Z2846,Z6212,Z2846,Z2846⟩⟩,⟨⟨Z551,(R (R Z4055 u12 12) u76 76),(R Z7847 u64 64),Z551⟩,⟨(R u93 Z1497 93),Z4831,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z5404,Z2329,Z2329⟩,⟨Z3043,(R Z6588 u99 99),Z3043,Z3043⟩⟩,⟨⟨Z957,Z4239,Z957,Z957⟩,⟨Z1753,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z5599,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,Z6842,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z6985,(R u65 Z22 65)⟩,⟨Z1005,(R Z4304 u124 124),Z1005,Z1005⟩,⟨Z1824,(R (R Z4972 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R Z5670 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3691,(R Z7543 u104 104),(R Z188 u76 76)⟩,⟨(R u24 Z1211 24),Z4531,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2042,(R (R (R Z5049 u12 12) u76 76) u126 126),Z2042,Z2042⟩,⟨Z2752,(R Z5980 u83 83),Z2752,Z2752⟩⟩,⟨⟨(R u24 Z359 24),Z3877,Z7761,(R u24 Z359 24)⟩,⟨Z1396,(R (R Z4747 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2234,Z5323,Z2234,Z2234⟩,⟨(R u49 Z2902 49),(R Z6368 u99 99),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4082 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z4867,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z5469,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3075 u64 64),Z6668,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R Z7142 u99 99),(R u1 Z39 1)⟩,⟨Z1065,Z4350,Z1065,Z1065⟩,⟨Z1859,(R (R (R Z4989 u12 12) u76 76) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R Z5736 u126 126),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3756,(R (R Z7602 u83 83) u99 99),(R Z268 u14 14)⟩,⟨(R u29 Z1255 29),Z4602,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z5203,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2786 u126 126),(R Z6052 u83 83),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z3990,(R Z7798 u104 104),(R u65 Z434 65)⟩,⟨Z1426,Z4784,Z1426,Z1426⟩,⟨Z2256,(R Z5349 u124 124),Z2256,Z2256⟩,⟨Z2965,(R Z6436 u83 83),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4107 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u24 Z1617 24),(R Z4903 u126 126),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2467,(R Z5519 u126 126),Z2467,Z2467⟩,⟨(R Z3232 u64 64),(R Z6730 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R (R Z7323 u83 83) u99 99),(R u65 Z70 65)⟩,⟨Z1140,Z4399,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5008 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2654,(R Z5776 u124 124),Z2654,Z2654⟩⟩,⟨⟨(R u78 Z290 78),Z3794,(R Z7707 u104 104),(R u78 Z290 78)⟩,⟨Z1327,Z4672,Z1327,Z1327⟩,⟨Z2162,Z5228,Z2162,Z2162⟩,⟨(R u103 Z2827 103),Z6148,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u78 Z504 78),Z4030,(R (R Z7816 u64 64) u104 104),(R u78 Z504 78)⟩,⟨(R u29 Z1475 29),Z4809,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),(R Z5380 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3009,(R Z6540 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z923,Z4207,Z923,Z923⟩,⟨Z1729,(R (R Z4937 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z5558,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3300,(R (R Z6810 u83 83) u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R Z7498 u83 83),(R u65 Z125 65)⟩,⟨Z1167,(R Z4460 u124 124),Z1167,Z1167⟩,⟨Z1969,(R (R (R Z5026 u12 12) u76 76) u124 124),Z1969,Z1969⟩,⟨Z2705,(R Z5845 u126 126),Z2705,Z2705⟩⟩,⟨⟨Z332,Z3849,(R Z7734 u99 99),Z332⟩,⟨Z1356,(R (R Z4724 u124 124) u126 126),Z1356,Z1356⟩,⟨Z2189,(R Z5296 u126 126),Z2189,Z2189⟩,⟨(R u24 Z2853 24),Z6228,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z557,(R (R Z4060 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1504 29),Z4838,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z5409 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3047 u124 124),(R Z6604 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z962,(R Z4248 u126 126),Z962,Z962⟩,⟨Z1759,(R (R Z4954 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z5607,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3333,(R (R Z6855 u64 64) u99 99),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R (R Z6862 u64 64) u104 104),(R u1 Z5 1)⟩,⟨Z993,Z4262,Z993,Z993⟩,⟨(R Z1786 u39 39),(R (R Z4960 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),Z5633,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z164,Z3649,Z7520,Z164⟩,⟨(R Z1198 u88 88),Z4480,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,(R (R Z5038 u12 12) u76 76),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z5856,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,Z3857,(R Z7743 u104 104),Z340⟩,⟨Z1363,(R (R Z4735 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2205,(R Z5311 u124 124),Z2205,Z2205⟩,⟨Z2868,(R Z6260 u99 99),Z2868,Z2868⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4066 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),Z4848,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5415 u124 124) u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3054,(R Z6624 u104 104),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3427,(R Z7011 u104 104),(R u65 Z27 65)⟩,⟨Z1030,Z4318,Z1030,Z1030⟩,⟨Z1829,(R (R (R Z4977 u12 12) u76 76) u126 126),Z1829,Z1829⟩,⟨Z2574,Z5694,Z2574,Z2574⟩⟩,⟨⟨(R Z193 u76 76),Z3716,Z7559,(R Z193 u76 76)⟩,⟨(R u24 Z1216 24),Z4552,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2047,(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),Z2047,Z2047⟩,⟨Z2764,Z6004,Z2764,Z2764⟩⟩,⟨⟨(R u24 Z369 24),Z3882,(R (R Z7772 u99 99) u104 104),(R u24 Z369 24)⟩,⟨Z1409,Z4769,Z1409,Z1409⟩,⟨(R Z2240 u99 99),Z5329,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u113 Z2934 113),Z6388,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4088 u12 12) u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1580 93),(R Z4874 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),(R Z5492 u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6688 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,Z7165,(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R Z4362 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z4996 u12 12) u76 76),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2626 u83 83) u99 99),Z5743,(R (R Z2626 u83 83) u99 99),(R (R Z2626 u83 83) u99 99)⟩⟩,⟨⟨(R u78 Z275 78),Z3762,(R (R Z7617 u64 64) u83 83),(R u78 Z275 78)⟩,⟨(R u93 Z1292 93),(R Z4612 u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z5208,Z2133,Z2133⟩,⟨(R Z2808 u39 39),Z6080,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z455 u77 77),Z4002,(R Z7803 u104 104),(R Z455 u77 77)⟩,⟨(R Z1438 u12 12),Z4790,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2270,(R Z5360 u124 124),Z2270,Z2270⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6500 u99 99),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z4925 u12 12) u76 76),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u80 Z2477 80),(R Z5529 u124 124),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3242,(R Z6770 u99 99),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R Z7382 u64 64),(R u1 Z90 1)⟩,⟨Z1146,Z4418,Z1146,Z1146⟩,⟨Z1936,(R (R Z5014 u12 12) u76 76),Z1936,Z1936⟩,⟨Z2667,(R Z5800 u126 126),Z2667,Z2667⟩⟩,⟨⟨Z300,Z3811,Z7712,Z300⟩,⟨Z1341,(R Z4684 u124 124),Z1341,Z1341⟩,⟨Z2176,Z5246,Z2176,Z2176⟩,⟨(R u103 Z2832 103),Z6172,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z530,(R Z4039 u124 124),(R Z7831 u64 64),Z530⟩,⟨(R u93 Z1486 93),Z4817,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z5386,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3021,Z6560,Z3021,Z3021⟩⟩,⟨⟨Z930,Z4216,Z930,Z930⟩,⟨Z1735,(R (R Z4942 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z5578 u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3314 u126 126),(R Z6831 u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3375,Z6876,(R u1 Z11 1)⟩,⟨Z997,Z4276,Z997,Z997⟩,⟨(R Z1791 u39 39),(R (R (R Z4964 u12 12) u76 76) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),(R Z5652 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z173,Z3670,Z7524,Z173⟩,⟨(R u24 Z1204 24),(R Z4504 u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z5042 u12 12) u76 76),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2737,(R (R Z5866 u124 124) u126 126),Z2737,Z2737⟩⟩,⟨⟨(R u103 Z344 103),Z3864,Z7748,(R u103 Z344 103)⟩,⟨Z1376,(R (R Z4739 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2212,Z5315,Z2212,Z2212⟩,⟨(R Z2888 u88 88),Z6280,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4071 u12 12) u76 76),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z4856 u124 124),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2382,Z5421,Z2382,Z2382⟩,⟨Z3061,Z6640,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,Z7029,(R u65 Z31 65)⟩,⟨(R (R Z1037 u83 83) u88 88),Z4326,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1833,(R (R Z4981 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R Z5699 u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3725,(R Z7582 u83 83),(R u65 Z221 65)⟩,⟨(R u24 Z1220 24),Z4576,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R Z2051 u39 39),Z5194,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2776,Z6020,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z3974 u12 12) u76 76),(R (R Z7781 u64 64) u99 99),(R u80 Z381 80)⟩,⟨Z1413,Z4773,Z1413,Z1413⟩,⟨Z2244,Z5335,Z2244,Z2244⟩,⟨Z2949,(R Z6408 u83 83),Z2949,Z2949⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4099 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1590 93),(R Z4886 u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z5499,Z2435,Z2435⟩,⟨(R Z3179 u64 64),Z6704,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R Z7240 u104 104),(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),Z4370,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1871,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1871,Z1871⟩,⟨Z2647,Z5754,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z282 78),Z3767,(R (R Z7631 u64 64) u83 83),(R u78 Z282 78)⟩,⟨Z1307,Z4620,Z1307,Z1307⟩,⟨Z2151,Z5215,Z2151,Z2151⟩,⟨(R u103 Z2816 103),Z6096,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4014,(R Z7808 u104 104),(R (R Z482 u12 12) u14 14)⟩,⟨Z1450,(R Z4797 u126 126),Z1450,Z1450⟩,⟨(R (R Z2292 u76 76) u124 124),Z5368,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6512,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z903,(R (R Z4118 u12 12) u76 76),Z903,Z903⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4930 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2491 49),Z5535,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3258,(R Z6798 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R Z7394 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z1151 24),Z4434,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1945,(R (R (R Z5018 u12 12) u76 76) u124 124),Z1945,Z1945⟩,⟨(R Z2676 u124 124),(R Z5811 u124 124),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z317,Z3820,(R Z7722 u64 64),Z317⟩,⟨Z1347,(R Z4698 u124 124),Z1347,Z1347⟩,⟨Z2182,Z5262,Z2182,Z2182⟩,⟨Z2841,Z6196,Z2841,Z2841⟩⟩,⟨⟨(R Z536 u12 12),(R Z4044 u126 126),(R Z7842 u64 64),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),Z4825,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z5399,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,(R Z6576 u99 99),Z3038,Z3038⟩⟩,⟨⟨Z934,Z4231,Z934,Z934⟩,⟨Z1750,(R (R Z4947 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z5592,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3319,(R Z6839 u99 99),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3384,(R Z6931 u64 64),(R u65 Z19 65)⟩,⟨(R u24 Z1001 24),Z4288,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1821,(R (R Z4968 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z5662,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,Z3677,(R Z7540 u104 104),Z180⟩,⟨(R u24 Z1208 24),Z4516,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R Z5046 u12 12) u76 76),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2748,Z5964,Z2748,Z2748⟩⟩,⟨⟨Z353,Z3874,Z7752,Z353⟩,⟨Z1390,(R (R Z4744 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2222,Z5320,Z2222,Z2222⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6352 u83 83),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z724,(R (R Z4078 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1556 29),Z4861,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),Z5458,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3068,Z6656,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R (R Z7106 u64 64) u83 83),(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),Z4336,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,(R (R Z4986 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z5723 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3737,(R Z7590 u83 83),(R Z244 u77 77)⟩,⟨(R u24 Z1226 24),Z4586,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2083,Z5199,Z2083,Z2083⟩,⟨Z2783,Z6036,Z2783,Z2783⟩⟩,⟨⟨Z406,Z3984,(R (R Z7795 u64 64) u99 99),Z406⟩,⟨Z1420,(R Z4781 u124 124),Z1420,Z1420⟩,⟨Z2250,Z5339,Z2250,Z2250⟩,⟨Z2959,(R Z6424 u83 83),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4104 u12 12) u76 76),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u93 Z1594 93),(R Z4898 u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5510,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3183,(R Z6723 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R Z7286 u64 64),(R u65 Z67 65)⟩,⟨Z1128,Z4386,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5005 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2651,Z5760,Z2651,Z2651⟩⟩,⟨⟨(R u78 Z287 78),Z3780,(R Z7702 u99 99),(R u78 Z287 78)⟩,⟨Z1321,(R Z4664 u124 124),Z1321,Z1321⟩,⟨Z2157,Z5223,Z2157,Z2157⟩,⟨(R u103 Z2821 103),Z6132,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z495,Z4024,(R Z7812 u104 104),Z495⟩,⟨(R u29 Z1468 29),Z4802,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z5377,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3003,Z6528,Z3003,Z3003⟩⟩,⟨⟨Z920,Z4200,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4934 u12 12) u76 76) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2500 49),Z5542,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3263,(R Z6805 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R (R Z7493 u83 83) u104 104),(R u1 Z104 1)⟩,⟨(R u24 Z1156 24),Z4447,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1957,(R (R Z5023 u12 12) u76 76),Z1957,Z1957⟩,⟨Z2681,Z5839,Z2681,Z2681⟩⟩,⟨⟨Z328,Z3825,(R Z7731 u64 64),Z328⟩,⟨Z1353,(R Z4715 u126 126),Z1353,Z1353⟩,⟨Z2186,(R Z5283 u126 126),Z2186,Z2186⟩,⟨(R u24 Z2847 24),Z6216,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z554,(R (R Z4056 u12 12) u76 76),(R Z7852 u64 64),Z554⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4835 u124 124),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2330 45),(R Z5405 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3044,(R Z6592 u99 99),Z3044,Z3044⟩⟩,⟨⟨Z958,Z4240,Z958,Z958⟩,⟨Z1754,(R (R Z4951 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z5601,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R (R Z6848 u99 99) u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R (R Z7001 u99 99) u104 104),(R u65 Z23 65)⟩,⟨(R u24 Z1006 24),(R Z4308 u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1825,(R (R Z4973 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z5671,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3694,(R Z7544 u104 104),(R Z189 u76 76)⟩,⟨(R u24 Z1212 24),Z4538,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2043,(R (R Z5050 u12 12) u76 76),Z2043,Z2043⟩,⟨Z2754,Z5988,Z2754,Z2754⟩⟩,⟨⟨Z360,Z3878,(R Z7762 u64 64),Z360⟩,⟨Z1402,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1402,Z1402⟩,⟨(R Z2236 u99 99),(R Z5324 u124 124),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2921 113),(R Z6372 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,(R (R Z4084 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1566 29),Z4869,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5476,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3077 u64 64),(R Z6672 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R Z7145 u104 104),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z4354,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R (R Z4990 u12 12) u76 76),Z1860,Z1860⟩,⟨Z2600,Z5739,Z2600,Z2600⟩⟩,⟨⟨(R Z269 u14 14),Z3758,(R (R Z7605 u83 83) u104 104),(R Z269 u14 14)⟩,⟨Z1278,Z4604,Z1278,Z1278⟩,⟨(R u109 Z2116 109),Z5204,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z6060,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z3992,(R Z7799 u104 104),(R u65 Z440 65)⟩,⟨Z1428,Z4786,Z1428,Z1428⟩,⟨Z2259,(R Z5350 u126 126),Z2259,Z2259⟩,⟨Z2970,(R Z6440 u83 83),Z2970,Z2970⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4108 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4921 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2468 80),Z5521,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3233 u64 64),(R Z6740 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R Z7361 u64 64),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),Z4402,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2660,(R (R Z5786 u124 124) u126 126),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z291 78),Z3797,(R Z7708 u104 104),(R u78 Z291 78)⟩,⟨Z1329,Z4675,Z1329,Z1329⟩,⟨Z2164,Z5229,Z2164,Z2164⟩,⟨Z2828,Z6156,Z2828,Z2828⟩⟩,⟨⟨(R Z509 u76 76),Z4034,(R (R Z7817 u64 64) u104 104),(R Z509 u76 76)⟩,⟨(R u29 Z1476 29),Z4812,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),Z5381,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3011,Z6544,Z3011,Z3011⟩⟩,⟨⟨Z924,Z4208,Z924,Z924⟩,⟨Z1730,(R (R Z4938 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z5568,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3310,(R Z6811 u83 83),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z139 u83 83) u99 99),Z3642,(R (R Z7500 u64 64) u83 83),(R (R Z139 u83 83) u99 99)⟩,⟨Z1190,Z4466,Z1190,Z1190⟩,⟨(R Z1971 u104 104),(R (R (R Z5027 u12 12) u76 76) u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2708 113),(R Z5848 u126 126),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3853,(R Z7735 u99 99),(R u103 Z333 103)⟩,⟨Z1357,(R Z4728 u124 124),Z1357,Z1357⟩,⟨Z2193,Z5299,Z2193,Z2193⟩,⟨(R u24 Z2856 24),(R Z6232 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z558,(R (R Z4062 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1505 29),Z4839,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),(R Z5410 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3048 u124 124),(R Z6608 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z989,Z4252,Z989,Z989⟩,⟨Z1760,(R (R Z4955 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R Z5614 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3335,(R Z6856 u104 104),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z6863,(R u1 Z6 1)⟩,⟨(R u24 Z994 24),Z4266,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1787 u39 39),(R (R Z4961 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),(R Z5635 u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3651,(R Z7521 u64 64),(R Z165 u12 12)⟩,⟨(R (R Z1199 u83 83) u88 88),Z4492,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R Z1976 u104 104),(R (R (R Z5039 u12 12) u76 76) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2731,(R Z5858 u126 126),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z341 103),Z3860,(R Z7744 u104 104),(R u103 Z341 103)⟩,⟨Z1368,(R (R Z4736 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2209,(R Z5312 u126 126),Z2209,Z2209⟩,⟨Z2871,(R Z6264 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4067 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z4849,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2360 109),(R Z5416 u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3055,(R (R Z6628 u64 64) u104 104),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3428,(R Z7012 u104 104),(R u65 Z28 65)⟩,⟨Z1031,Z4320,Z1031,Z1031⟩,⟨Z1830,(R (R Z4978 u12 12) u76 76),Z1830,Z1830⟩,⟨Z2575,(R Z5695 u124 124),Z2575,Z2575⟩⟩,⟨⟨Z194,Z3718,(R Z7566 u64 64),Z194⟩,⟨(R u24 Z1217 24),Z4554,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2048,(R (R (R Z5055 u12 12) u76 76) u124 124),Z2048,Z2048⟩,⟨Z2770,Z6008,Z2770,Z2770⟩⟩,⟨⟨(R u24 Z372 24),Z3883,(R (R Z7773 u99 99) u104 104),(R u24 Z372 24)⟩,⟨(R Z1410 u83 83),Z4770,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R Z2241 u99 99),Z5330,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u113 Z2939 113),Z6392,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4094 u12 12) u76 76),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u93 Z1581 93),Z4875,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5496 u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6692,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,Z7170,(R u1 Z45 1)⟩,⟨Z1091,(R Z4364 u126 126),Z1091,Z1091⟩,⟨(R Z1868 u99 99),(R (R Z4997 u12 12) u76 76),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2628,(R (R Z5750 u124 124) u126 126),Z2628,Z2628⟩⟩,⟨⟨Z276,Z3763,(R (R Z7622 u64 64) u83 83),Z276⟩,⟨(R u93 Z1293 93),(R Z4614 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z5210,Z2136,Z2136⟩,⟨Z2809,Z6084,Z2809,Z2809⟩⟩,⟨⟨Z459,Z4006,(R Z7805 u104 104),Z459⟩,⟨Z1440,Z4793,Z1440,Z1440⟩,⟨Z2273,(R Z5361 u126 126),Z2273,Z2273⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6504 u104 104),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,(R (R Z4926 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u80 Z2480 80),(R Z5530 u126 126),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3243,Z6772,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R Z7387 u64 64),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),Z4420,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,(R (R Z5015 u12 12) u76 76),Z1937,Z1937⟩,⟨Z2670,(R Z5805 u126 126),Z2670,Z2670⟩⟩,⟨⟨Z302,Z3813,Z7714,Z302⟩,⟨Z1342,(R Z4688 u126 126),Z1342,Z1342⟩,⟨Z2177,Z5247,Z2177,Z2177⟩,⟨(R u103 Z2833 103),Z6180,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z531,(R Z4040 u124 124),(R Z7832 u64 64),Z531⟩,⟨(R u93 Z1488 93),Z4822,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R Z5387 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3023,Z6564,Z3023,Z3023⟩⟩,⟨⟨Z931,Z4219,Z931,Z931⟩,⟨Z1736,(R (R Z4943 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2512 113),(R Z5581 u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3315 u124 124),Z6832,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R Z6883 u64 64),(R u1 Z12 1)⟩,⟨Z998,Z4277,Z998,Z998⟩,⟨Z1818,(R (R Z4965 u12 12) u76 76),Z1818,Z1818⟩,⟨Z2548,Z5654,Z2548,Z2548⟩⟩,⟨⟨Z174,Z3671,(R (R Z7531 u99 99) u104 104),Z174⟩,⟨(R u24 Z1205 24),(R Z4508 u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z5043 u12 12) u76 76),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2742,(R Z5867 u124 124),Z2742,Z2742⟩⟩,⟨⟨(R u103 Z345 103),Z3866,Z7749,(R u103 Z345 103)⟩,⟨Z1380,(R (R Z4740 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2218,Z5316,Z2218,Z2218⟩,⟨(R (R Z2889 u88 88) u104 104),Z6284,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4073 u12 12) u76 76),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1553,(R Z4857 u126 126),Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z5426,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3062,Z6644,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R Z7087 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1038 u83 83) u88 88),Z4328,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1834,(R (R Z4982 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z5701,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3732,(R Z7585 u83 83),(R u65 Z226 65)⟩,⟨(R u24 Z1221 24),(R Z4578 u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2052 u39 39),Z5195,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2779,Z6024,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z3975 u12 12) u76 76),(R (R Z7786 u64 64) u99 99),(R u80 Z384 80)⟩,⟨Z1414,Z4775,Z1414,Z1414⟩,⟨Z2245,Z5336,Z2245,Z2245⟩,⟨Z2952,(R Z6412 u83 83),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4100 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1591 93),(R Z4887 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2456 u64 64),(R Z5500 u124 124),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3180 u64 64),(R Z6708 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R Z7265 u104 104),(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),Z4374,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1879 45),(R (R Z5001 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2648,Z5757,Z2648,Z2648⟩⟩,⟨⟨Z283,Z3769,Z7690,Z283⟩,⟨Z1311,Z4652,Z1311,Z1311⟩,⟨Z2152,Z5216,Z2152,Z2152⟩,⟨Z2817,(R Z6100 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R Z483 u12 12),Z4015,(R Z7809 u104 104),(R Z483 u12 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z4798,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5373,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2999,Z6516,Z2999,Z2999⟩⟩,⟨⟨Z906,(R (R Z4119 u12 12) u76 76),Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4931 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),Z5537,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3259,Z6799,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R Z7396 u64 64),(R u1 Z101 1)⟩,⟨(R u24 Z1153 24),Z4435,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1946,(R (R (R Z5019 u12 12) u76 76) u126 126),Z1946,Z1946⟩,⟨(R Z2678 u124 124),(R Z5812 u126 126),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z321,Z3821,Z7724,Z321⟩,⟨Z1348,(R Z4702 u126 126),Z1348,Z1348⟩,⟨Z2183,(R Z5265 u124 124),Z2183,Z2183⟩,⟨Z2843,(R Z6200 u99 99),Z2843,Z2843⟩⟩,⟨⟨(R Z537 u12 12),Z4048,Z7844,(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),Z4827,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z5400 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3041,(R Z6580 u99 99),Z3041,Z3041⟩⟩,⟨⟨Z941,Z4232,Z941,Z941⟩,⟨Z1751,(R (R Z4948 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z5594,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3320,(R Z6840 u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R Z6951 u104 104),(R u65 Z20 65)⟩,⟨(R u24 Z1002 24),Z4300,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1822,(R (R Z4969 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z5666,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z183,Z3689,(R Z7541 u104 104),Z183⟩,⟨(R u24 Z1209 24),Z4520,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5047 u12 12) u76 76),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2749,Z5968,Z2749,Z2749⟩⟩,⟨⟨Z354,Z3875,(R Z7753 u64 64),Z354⟩,⟨Z1392,(R (R Z4745 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2225,Z5321,Z2225,Z2225⟩,⟨Z2893,Z6360,Z2893,Z2893⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4079 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1557 29),Z4864,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),Z5459,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3072,Z6660,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7125,(R u1 Z37 1)⟩,⟨Z1042,Z4344,Z1042,Z1042⟩,⟨Z1838,(R (R Z4987 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z5732,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3739,(R (R (R Z7597 u83 83) u99 99) u104 104),Z247⟩,⟨(R u24 Z1227 24),Z4588,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u45 Z2084 45),Z5201,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2784 u126 126),Z6040,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z3986,(R (R Z7796 u64 64) u99 99),(R u1 Z408 1)⟩,⟨Z1422,(R Z4782 u126 126),Z1422,Z1422⟩,⟨Z2253,Z5342,Z2253,Z2253⟩,⟨Z2962,(R Z6428 u83 83),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4105 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1595 93),(R Z4899 u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5512,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3211,Z6724,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7312 u104 104),(R u65 Z68 65)⟩,⟨Z1131,Z4388,Z1131,Z1131⟩,⟨(R u109 Z1905 109),(R (R Z5006 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2652,(R Z5771 u124 124),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z288 78),Z3787,(R Z7705 u104 104),(R u78 Z288 78)⟩,⟨Z1322,(R Z4667 u126 126),Z1322,Z1322⟩,⟨Z2158,Z5225,Z2158,Z2158⟩,⟨Z2822,(R Z6136 u99 99),Z2822,Z2822⟩⟩,⟨⟨(R u78 Z502 78),Z4027,(R (R Z7814 u64 64) u104 104),(R u78 Z502 78)⟩,⟨(R u29 Z1471 29),Z4803,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z5378,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3005,(R Z6532 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z921,Z4203,Z921,Z921⟩,⟨Z1712,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2502 49),Z5555,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3298,(R Z6807 u83 83),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R Z7494 u83 83),(R u65 Z115 65)⟩,⟨(R u24 Z1158 24),Z4448,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,(R (R Z5024 u12 12) u76 76),Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z5841 u126 126),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z3829,(R Z7732 u64 64),Z329⟩,⟨Z1354,(R Z4716 u126 126),Z1354,Z1354⟩,⟨Z2187,Z5284,Z2187,Z2187⟩,⟨(R u24 Z2850 24),Z6220,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z555,(R (R Z4058 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1501 29),(R Z4836 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z5407,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3045,(R Z6596 u99 99),Z3045,Z3045⟩⟩,⟨⟨Z959,(R Z4243 u124 124),Z959,Z959⟩,⟨Z1755,(R (R Z4952 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z5605 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3329,(R Z6849 u99 99),Z3329,Z3329⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R Z7002 u99 99),(R u65 Z24 65)⟩,⟨(R u24 Z1007 24),Z4310,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1826,(R (R Z4974 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z5676,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z190,Z3707,(R (R Z7545 u64 64) u104 104),Z190⟩,⟨(R u24 Z1213 24),Z4540,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2044,(R (R (R Z5051 u12 12) u76 76) u124 124),Z2044,Z2044⟩,⟨Z2756,Z5992,Z2756,Z2756⟩⟩,⟨⟨(R u24 Z363 24),Z3879,(R (R Z7769 u99 99) u104 104),(R u24 Z363 24)⟩,⟨Z1405,(R (R (R Z4749 u12 12) u76 76) u126 126),Z1405,Z1405⟩,⟨(R Z2237 u99 99),Z5326,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2927 113),Z6376,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4085 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1567 29),Z4870,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2411 109),(R Z5478 u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3078 u64 64),Z6676,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R Z7149 u104 104),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z4356,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R (R Z4991 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R Z5740 u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,Z3759,(R (R Z7607 u83 83) u104 104),Z270⟩,⟨(R u93 Z1281 93),Z4607,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R Z5205 u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2789,Z6064,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z441 65),Z3994,(R Z7800 u104 104),(R u65 Z441 65)⟩,⟨Z1431,Z4787,Z1431,Z1431⟩,⟨(R Z2265 u12 12),Z5353,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2982,(R Z6444 u83 83),Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1638 80),(R (R Z4922 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2471 80),Z5523,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3234 u64 64),Z6741,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3591,(R (R Z7369 u64 64) u99 99),Z87⟩,⟨(R Z1143 u88 88),(R Z4410 u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1917 109),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2661,(R Z5787 u124 124),Z2661,Z2661⟩⟩,⟨⟨Z292,Z3799,(R Z7709 u104 104),Z292⟩,⟨Z1330,Z4679,Z1330,Z1330⟩,⟨Z2171,Z5238,Z2171,Z2171⟩,⟨(R u103 Z2829 103),Z6160,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z512,Z4035,(R Z7822 u64 64),Z512⟩,⟨(R u29 Z1483 29),Z4813,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z5383,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3012,Z6548,Z3012,Z3012⟩⟩,⟨⟨Z926,Z4210,Z926,Z926⟩,⟨Z1731,(R (R Z4939 u12 12) u76 76),Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R Z5570 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z6812 u83 83),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R Z7514 u104 104),Z141⟩,⟨(R (R Z1195 u83 83) u88 88),Z4468,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z5028 u12 12) u76 76),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2713 113),Z5849,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z3854,(R (R Z7740 u64 64) u99 99),Z334⟩,⟨Z1358,(R Z4730 u126 126),Z1358,Z1358⟩,⟨Z2197,(R Z5301 u126 126),Z2197,Z2197⟩,⟨(R u24 Z2859 24),(R Z6244 u83 83),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4063 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1507 29),Z4840,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z5412 u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3049 u124 124),(R Z6612 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u24 Z990 24),Z4254,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1761,(R (R Z4956 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z5620,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3339,(R Z6857 u104 104),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39832 ok39832)
