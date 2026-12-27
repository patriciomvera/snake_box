import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s30645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 1153049060304551992) (lf 57349)) (node (lf 1515685) (lf 116557896908816) (lf 1515685) (lf 1515685)) (node (lf 114362699792520) (lf 819750798149206062) (lf 114362699792520) (lf 114362699792520)) (node (lf 13282196226605860044872) (lf 1130537662458789992) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1188989885118226436) (lf 3408207) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1974417) (lf 9298113855443775946768) (lf 1974417) (lf 1974417)) (node (lf 123709085556881) (lf 8855401031261475225664) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449960495) (lf 891789696731480076) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187981) (lf 9664225296) (lf 1187981) (lf 1187981)) (node (lf 12416639157) (lf 131953610063926) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248956272712) (lf 1130533257969762312) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 136905641205973) (lf 1153035863346249742) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1302559) (lf 918841536971112478) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 9150368773764572102686) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 936838892849070116) (lf 827427) (lf 827427)) (node (lf 1153058410180968632) (lf 1153035863883120662) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1335435) (lf 3211559) (lf 140751447654468) (lf 1335435)) (node (lf 11745452171) (lf 7527046280379342618640) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 1116988373556199470) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016073) (lf 140754334695542) (lf 16712016073) (lf 16712016073))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 117658348077086) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1080973870188331080) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171752) (lf 7305577264003856629774) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1243039678052057092) (lf 1135014318145765392) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516147) (lf 123158724870216) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1130485979371716622) (lf 1728715) (lf 1728715)) (node (lf 66528440148023) (lf 936830091722784788) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1581201) (lf 1008905283517022260) (lf 1581201) (lf 1581201)) (node (lf 565315) (lf 7822338308443889827870) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1130533259983028262) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131228) (lf 140748494766116) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 9003056051943247773766) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 7084360451406527102992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449698375) (lf 954862085505450036) (lf 7449698375) (lf 7449698375)) (node (lf 62129722466349) (lf 1153022668803866632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603766799) (lf 3162479) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857884217955877012) (lf 136350985551916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 9150593983432754987092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248952557) (lf 738668408778031118) (lf 17248952557) (lf 17248952557))) (node (node (lf 10256777044238822162438) (lf 13087801408) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056363) (lf 138552693194836) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1130493676355878932) (lf 14832804045) (lf 14832804045)) (node (lf 1117028513516142806) (lf 8707601875600417259542) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 88255274414894044026257412) (lf 1008916278633300040) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 9298275992726942973982) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 140754334187576) (lf 15638241445) (lf 15638241445)) (node (lf 141303956250849) (lf 936839987327434790) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 1153056758496673872) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 8855301925681393827856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 1008906380545622070) (lf 7583965201) (lf 7583965201)) (node (lf 139104127590573) (lf 9076861008551869251592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898509) (lf 3187075) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 105565196386356) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 698136016694919176) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 9076626824669780443150) (lf 2007157) (lf 2007157))) (node (node (lf 10134659209) (lf 16107462768) (lf 10134659209) (lf 10134659209)) (node (lf 1135012671898681516) (lf 16912466044) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101321375) (lf 891795194289283094) (lf 15101321375) (lf 15101321375)) (node (lf 8121032761) (lf 9076626829067826954262) (lf 8121032761) (lf 8121032761))) (node (node (lf 11745419399) (lf 1080987068958376032) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 9150503889449974857772) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1044943975603830854) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 1153055656166457382) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3359007) (lf 1153056756886061112) (lf 548871)) (node (lf 15637717129) (lf 136349106503696) (lf 15637717129) (lf 15637717129)) (node (lf 127557309112456) (lf 8265006131814288850990) (lf 127557309112456) (lf 127557309112456)) (node (lf 16175145191) (lf 1130534364192292972) (lf 16175145191) (lf 16175145191))) (node (node (lf 1122437) (lf 3244369) (lf 1122437) (lf 1122437)) (node (lf 3557187603) (lf 1080943083862753296) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353681) (lf 9150666030031676768320) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192058031) (lf 8560226075896518934540) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940553) (lf 774708755769425936) (lf 14026940553) (lf 14026940553)) (node (lf 1515703) (lf 109964048269376) (lf 1515703) (lf 1515703)) (node (lf 761883) (lf 140747891343368) (lf 761883) (lf 761883)) (node (lf 139104664461493) (lf 9076870019049658892302) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399830) (lf 1135014319085289502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 7822230222052832739358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1130533259848810532) (lf 1892581) (lf 1892581)) (node (lf 1007731) (lf 1153052356557783062) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1089541) (lf 3375405) (lf 1108015258624950340) (lf 1089541)) (node (lf 24741897609229) (lf 9297933711458680799248) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 9150449850652492824628) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 7305586267904576503816) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702591025331) (lf 138549069316126) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933397) (lf 8855392030659290234956) (lf 5704933397) (lf 5704933397)) (node (lf 132507192107241) (lf 6124994650483552600078) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925139) (lf 10603749406) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 13422805064) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130504671069667342) (lf 1663131) (lf 1663131)) (node (lf 69826975162455) (lf 8560181044298291658772) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 303139) (lf 1008906383028650038) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 9298077834343338311710) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 140754334040102) (lf 7315726437) (lf 7315726437)) (node (lf 9335178535360133824700) (lf 8560226089090658467876) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 738671712145571973) (lf 3277113) (lf 1153052359779008582) (lf 738671712145571973)) (node (lf 34637770711055) (lf 8855247882485865283600) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322848423588385046542) (lf 9298276004821570879540) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 132507057873101) (lf 1098953083654275080) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81604190059559036492267526) (lf 3457393) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772698647) (lf 100067235512366) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 8855446079352376918102) (lf 5839052823) (lf 5839052823)) (node (lf 16175145169) (lf 6789149494732342476814) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671546503) (lf 13691543628) (lf 10671546503) (lf 10671546503)) (node (lf 4362575925) (lf 136353804124246) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1130504671472320532) (lf 1826911) (lf 1826911)) (node (lf 1117028512710705334) (lf 747680006079299606) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15369412773) (lf 109959619084355) (lf 15369412773) (lf 15369412773)) (node (lf 1035937878814244998) (lf 9297969755648862617644) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 138002668585028) (lf 1892455) (lf 1892455)) (node (lf 1157563658807279808) (lf 1107976775717650470) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 1153055660595642472) (lf 13355835527)) (node (lf 1581231) (lf 7822320286348798918672) (lf 1581231) (lf 1581231)) (node (lf 62128917192781) (lf 7822320312737077985344) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 1153056753664835592) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225023080250851340) (lf 3416479) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076626847213796245654) (lf 117659824472116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167561) (lf 1130493675550572552) (lf 5839167561) (lf 5839167561)) (node (lf 66528305913909) (lf 1044913185855406094) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416376969) (lf 16643981379) (lf 12416376969) (lf 12416376969)) (node (lf 4362592287) (lf 7895981169550786134046) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 1062934734277804054) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956300009) (lf 1044917583901917206) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 100617059360903) (lf 1117024662070427760) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028805) (lf 9298113870836938735660) (lf 7047028805) (lf 7047028805)) (node (lf 16040911047) (lf 1130534361642156102) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 1062950674377506872) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1098987168514752580) (lf 1204357)) (node (lf 15637880969) (lf 6715326490739862650896) (lf 15637880969) (lf 15637880969)) (node (lf 13758980235) (lf 7896107279136445759534) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 1108015258960576620) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13490069641) (lf 3342681) (lf 13490069641) (lf 13490069641)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898621072) (lf 7822338331533634011208) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 131957436268718) (lf 1153049057351761932) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1543675923) (lf 864780748316999696) (lf 1543675923) (lf 1543675923)) (node (lf 1515701) (lf 123158187999296) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 1130494775330652172) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618382004) (lf 8559964871516177481748) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14966579351) (lf 1135001675037114412) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028280) (lf 8855256897381701435422) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 140754334023716) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 7674593222366639472676) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 140753998102596) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 7084333429808762830864) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 990906280989769868) (lf 9150485879449511854132) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040943819) (lf 1153011673687425032) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 3228003) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025301) (lf 100067101294636) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433429) (lf 8855401037858544992332) (lf 7852433429) (lf 7852433429)) (node (lf 132507192074449) (lf 7674521152677973508110) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408773) (lf 11678277678) (lf 14295408773) (lf 14295408773)) (node (lf 2056381) (lf 131955086458956) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1062934733740933134) (lf 6510321741) (lf 6510321741)) (node (lf 113039213253971785714155574) (lf 9076861015148939018260) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1400995) (lf 900825489529700416) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 954849990877544478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 1130517868027969592) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544365527102) (lf 9076734923155465437220) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 8781695128555888640080) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 7084369458605781860368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223437) (lf 864791192469504054) (lf 6510223437) (lf 6510223437)) (node (lf 130307900154029) (lf 1153030365385375752) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6420178585566483398790) (lf 3195253) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65425170161703) (lf 116559910174766) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116164807) (lf 1135039055949430896) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 8560036925811680657422) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642887) (lf 14227767363) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 136354475212896) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 1130537656821645332) (lf 6510338079) (lf 6510338079)) (node (lf 8121147509) (lf 8707610882799672016918) (lf 8121147509) (lf 8121147509))) (node (node (lf 1368103) (lf 1080976071694614604) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 7379562415175108132908) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 138004547862596) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 1153030367398641702) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3260743) (lf 1153056760375722092) (lf 1122313)) (node (lf 16174669969) (lf 900799098767605776) (lf 16174669969) (lf 16174669969)) (node (lf 53331750363153) (lf 7822338327135587500096) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007367613317292) (lf 1152999579327774732) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9731956877) (lf 3539325) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120885321) (lf 137997836648456) (lf 8120885321) (lf 8120885321)) (node (lf 139104933028083) (lf 7674737325460087685134) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1515657) (lf 16913031292) (lf 1515657) (lf 1515657)) (node (lf 8523341879) (lf 6641611579735509680158) (lf 8523341879) (lf 8523341879)) (node (lf 141302345474257) (lf 140747891458070) (lf 141302345474257) (lf 141302345474257)) (node (lf 141303956283577) (lf 7674737329858134196246) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11208532105) (lf 86871082516496) (lf 11208532105) (lf 11208532105)) (node (lf 5436416009) (lf 1080958477025542188) (lf 5436416009) (lf 5436416009)) (node (lf 15503777959) (lf 140754334302278) (lf 15503777959) (lf 15503777959)) (node (lf 3162383) (lf 8560181064089500958776) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 1062963868517138500) (lf 1204359)) (node (lf 7181033515) (lf 711647914417700880) (lf 7181033515) (lf 7181033515)) (node (lf 42336231399437) (lf 8855355985369596788782) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 1130538762373087342) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 105563719991326) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 9150548940839411433544) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 6051198666989325418510) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 918823943845543952) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 12885934144) (lf 16711688377) (lf 16711688377)) (node (lf 1827027) (lf 1130533258238197772) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 7674593213570546450452) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 95668451393582) (lf 1302673) (lf 1302673)) (node (lf 1581241) (lf 8855301933377975222302) (lf 1581241) (lf 1581241)) (node (lf 1892515) (lf 1130512369261789222) (lf 1892515) (lf 1892515)) (node (lf 114852565098911132447113276) (lf 1153022670682914852) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 9002947965552190685254) (lf 4630683653)) (node (lf 12684992677) (lf 8855220860888101011472) (lf 12684992677) (lf 12684992677)) (node (lf 1062970472298815628) (lf 9298077846437966217268) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68726792478765) (lf 1153012773199069192) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891447050372) (lf 3260777) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 116559775957036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134155184283858) (lf 1080976069211586636) (lf 134155184283858) (lf 134155184283858)) (node (lf 16175194321) (lf 9076473702282449567758) (lf 16175194321) (lf 16175194321))) (node (node (lf 30238650327059) (lf 12215148598) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 117661971955796) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 140747891392526) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440055) (lf 738672806824542230) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10773132750418740527108) (lf 1080969471201927232) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 1008893186406088734) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1130533261190987832) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751809) (lf 828753595465138214) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 9003074071839315427408) (lf 4764917767)) (node (lf 16040452263) (lf 8855256889685120040976) (lf 16040452263) (lf 16040452263)) (node (lf 7583965257) (lf 9298059833138968330294) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091597) (lf 9002947931467330224136) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 783713206245908614) (lf 3252619) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669479) (lf 136351119769646) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 138004682096667) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 7305739393590442262542) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980123837) (lf 138554572243056) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 1130493676490096662) (lf 1040479) (lf 1040479)) (node (lf 8121147449) (lf 1153012774138593302) (lf 8121147449) (lf 8121147449))) (node (node (lf 10847144912193109418018) (lf 1008922877850550356) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436416071) (lf 8855337969871575646252) (lf 5436416071) (lf 5436416071)) (node (lf 7986798663) (lf 17181139012) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 9076734924254977064998) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205138888510980100) (lf 3457357) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817453) (lf 9298077826646756917264) (lf 16174817453) (lf 16174817453)) (node (lf 123709085556937) (lf 8855392024062220468288) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574767) (lf 828739301813977100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187983) (lf 3473791) (lf 1187983) (lf 1187983)) (node (lf 1405158271937331252) (lf 112162400469046) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8120967241) (lf 1130517864806744072) (lf 8120967241) (lf 8120967241)) (node (lf 139104664576181) (lf 9076689875064563744782) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 221203) (lf 783715955963707422) (lf 221203) (lf 221203)) (node (lf 12953575607) (lf 7822203200455068467230) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 1130504672546062372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445854497302812360888) (lf 9076689879462610255894) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1908903) (lf 100065222246416) (lf 1908903) (lf 1908903)) (node (lf 114912455614601) (lf 7379508373079091216430) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820872) (lf 140754334384208) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522835) (lf 9002947957855609290808) (lf 3522835) (lf 3522835)))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 9076861034940148318264) (lf 155653)) (node (lf 1351817) (lf 117657408552976) (lf 1351817) (lf 1351817)) (node (lf 1044949476249747592) (lf 7379562416274619760686) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196226605860028488) (lf 1130538761970434152) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1122439) (lf 3457359) (lf 1122439) (lf 1122439)) (node (lf 1080969475363537040) (lf 954842294296150032) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 132506252353737) (lf 9298122889031309770816) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735087) (lf 936825693676273676) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 13087408144) (lf 14026940557) (lf 14026940557)) (node (lf 12416639157) (lf 136351656640566) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248956256328) (lf 1130534357481406472) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 136905641205941) (lf 1153049057485979662) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 34636696838159) (lf 963877533244899358) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 9297942726354516951070) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 1130517866685792292) (lf 942183) (lf 942183)) (node (lf 2056315) (lf 1153049058022850582) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 3260711) (lf 1062977062656868420) (lf 1597579)) (node (lf 15772016811) (lf 7822194185559232315408) (lf 15772016811) (lf 15772016811)) (node (lf 100344827885064449117683724) (lf 9150404814656219037748) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063176) (lf 1152999579059339272) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 123155906297886) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 9298276015816687157320) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171728) (lf 7674512145478718750734) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1243039680132456466) (lf 89619862372368) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 516139) (lf 131954818023496) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1130493675953225742) (lf 2056403) (lf 2056403)) (node (lf 69826975260759) (lf 1044916484390289428) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1843345) (lf 1080962874132160564) (lf 1843345) (lf 1843345)) (node (lf 581699) (lf 7896125284738862252062) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1130534359494672422) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131196) (lf 7674737337554715590692) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 1153049061244076102) (lf 10000375941)) (node (lf 1433647) (lf 7379508356586416799760) (lf 1433647) (lf 1433647)) (node (lf 7449862215) (lf 9150593965840568942644) (lf 7449862215) (lf 7449862215)) (node (lf 68726792233005) (lf 891787497708224520) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080514063) (lf 3285391) (lf 2080514063) (lf 2080514063)) (node (lf 9002857885867424645268) (lf 138550008840236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134155184283796) (lf 9298167936022699835476) (lf 134155184283796) (lf 134155184283796)) (node (lf 16175177937) (lf 7305649321597894688782) (lf 16175177937) (lf 16175177937))) (node (node (lf 10256777044239291965446) (lf 13423108168) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056347) (lf 14228111444) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 747682760227078164) (lf 16980353237) (lf 16980353237)) (node (lf 1117028513516142774) (lf 8781388851895389683734) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 12148121765) (lf 1080973874818842696) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044231) (lf 1134993975972691998) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 108862053597252) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250817) (lf 1044926379994939430) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 9076861061328427384936) (lf 13355786375)) (node (lf 1433773) (lf 9150449830861283524624) (lf 1433773) (lf 1433773)) (node (lf 53331750395977) (lf 9150666024534118629430) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 1153051256106614792) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898505) (lf 3219847) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 109963242962996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 1130481580922486792) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329415253) (lf 1153022669206519822) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416376981) (lf 16107044931) (lf 12416376981) (lf 12416376981)) (node (lf 1564735) (lf 6420241643651337650206) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1130512368188047382) (lf 14967038111) (lf 14967038111)) (node (lf 141303956300021) (lf 1153022669743390742) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15503581351) (lf 123156242088032) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 9298077842039919706156) (lf 5436416069) (lf 5436416069)) (node (lf 15638257863) (lf 1130531063107223622) (lf 15638257863) (lf 15638257863)) (node (lf 3383707) (lf 891813885987291192) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 936857579513495620) (lf 77978150488493595035746308)) (node (lf 1515657) (lf 138548129792016) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 8855301942174068244526) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1099008061853302892) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490004101) (lf 3178841) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 9298275985030361579536) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229187940496) (lf 1080969472141819968) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 131957436268774) (lf 8707800028486463782924) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14026940553) (lf 878296495001272336) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 112163071557696) (lf 16711622839) (lf 16711622839)) (node (lf 778315) (lf 140754333794312) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 1153052356020912142) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777399822) (lf 864785697394393132) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 9150395795362336374814) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1130534359360454692) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 1153055655092715542) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3391789) (lf 140753326932036) (lf 872488965)) (node (lf 33538124849165) (lf 774698309201002512) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960662733) (lf 9298023803242437673012) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 7674521149379438624776) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517816152213) (lf 10604232734) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820741) (lf 9298113888429124780108) (lf 6241820741) (lf 6241820741)) (node (lf 141303419363565) (lf 6789077437138304417806) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408787) (lf 13087522846) (lf 14295408787) (lf 14295408787)) (node (lf 1548467) (lf 116561923440716) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 137998239301646) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975031351) (lf 1153030366190682132) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 319523) (lf 1080963973643788342) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 8855392005370522796062) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 101165472186424) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 8707800041680603316260) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1105927) (lf 3309881) (lf 1153055658313941062) (lf 1105927)) (node (lf 61027123585063) (lf 9150395787665754980368) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920488879407054862) (lf 1135006070600597556) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 132507057873069) (lf 140746615717896) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96216999387275) (lf 3482023) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508519) (lf 105564793733166) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 1117010363788755030) (lf 7986667543) (lf 7986667543)) (node (lf 17248952529) (lf 747675608032788494) (lf 17248952529) (lf 17248952529))) (node (node (lf 12282224791) (lf 13690830915) (lf 12282224791) (lf 12282224791)) (node (lf 4362575917) (lf 138552827412566) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 137998641954836) (lf 6510338135) (lf 6510338135)) (node (lf 1112522164304265398) (lf 7305658333195195957270) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413499013) (lf 109964250038344) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 7822239236948668891180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 127553751547972) (lf 7449944167) (lf 7449944167)) (node (lf 1157561459784024256) (lf 140748628983846) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 1153056760107286632) (lf 11208417415)) (node (lf 1433745) (lf 7896107262643771342864) (lf 1433745) (lf 1433745)) (node (lf 53331750395921) (lf 8265042170506912530496) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855504637150434525356) (lf 6789041407241773760524) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225023080250851336) (lf 3441021) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651826838) (lf 123157382692916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885333) (lf 1130494775062216712) (lf 8120885333) (lf 8120885333)) (node (lf 68727329300533) (lf 1071934784022282254) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1220745) (lf 16644595832) (lf 1220745) (lf 1220745)) (node (lf 8523358271) (lf 8855211861385427648542) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490641) (lf 1130534358420930582) (lf 141302345490641) (lf 141302345490641)) (node (lf 141303956299961) (lf 1071939182068793366) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 127005875364007) (lf 1135039060579942512) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899512329) (lf 954857687458938924) (lf 4899512329) (lf 4899512329)) (node (lf 16040911015) (lf 1130537660177088582) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 1098979471933341752) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1107994367903711300) (lf 1335429)) (node (lf 1044936279761125512) (lf 7084261372214724771856) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772246155) (lf 8265042160611307880494) (lf 15772246155) (lf 15772246155)) (node (lf 16175145189) (lf 140753327317100) (lf 16175145189) (lf 16175145189))) (node (node (lf 1646729) (lf 3359067) (lf 1646729) (lf 1646729)) (node (lf 16308953267) (lf 95668115193886) (lf 16308953267) (lf 16308953267)) (node (lf 8855446076609772716176) (lf 8855355999663247949896) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 131957436235950) (lf 9076861010750892507148) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 82814444134824463330082835) (lf 878307490117713936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622837) (lf 131954281152576) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 936833944040112140) (lf 1810635) (lf 1810635)) (node (lf 9150688575524852891828) (lf 1153003977911222292) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12819095695) (lf 864786796906020910) (lf 12819095695) (lf 12819095695)) (node (lf 175926223011896) (lf 819742002056183838) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 828753601303609382) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347516) (lf 1153012775078117412) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483134469) (lf 3408175) (lf 8560226107782356140102) (lf 2483134469)) (node (lf 11068532865973856059404) (lf 7379481334988652527632) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062963875027697804) (lf 7822338320538517733428) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943787) (lf 747672309497905160) (lf 16040943787) (lf 16040943787))) (node (node (lf 918813498284261508) (lf 3342691) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996881045) (lf 105564659515436) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 963882478899740748) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194345) (lf 8559964868217642598414) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295670933) (lf 11677491246) (lf 14295670933) (lf 14295670933)) (node (lf 1564851) (lf 136353133035596) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1130533258372415502) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538391) (lf 1153055654958497812) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1466531) (lf 900825483422752832) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 8855401012569777553438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1044936279022436408) (lf 7315693637) (lf 7315693637)) (node (lf 115457101795695841518534718) (lf 1153035864822644772) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 9003056057440805912656) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 7379517363785671557136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965261) (lf 7896107283534492270646) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091621) (lf 8560226073697495678984) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 711647915559436422) (lf 3228021) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424633159703) (lf 117659421818926) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 137997836312584) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395719213236274) (lf 8781397854696597929998) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429905047) (lf 14228676692) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 138553498501216) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 1130538756333289492) (lf 778327) (lf 778327)) (node (lf 66528440393785) (lf 8781397859094644441110) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 30239724199943) (lf 1080976073842098252) (lf 30239724199943) (lf 30239724199943)) (node (lf 4899528773) (lf 7822284272944942678060) (lf 4899528773) (lf 4899528773)) (node (lf 7986864231) (lf 138004682096708) (lf 7986864231) (lf 7986864231)) (node (lf 3195139) (lf 8560226090190170095654) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133315338247) (lf 3293511) (lf 1153056760912593012) (lf 40133315338247)) (node (lf 1581229) (lf 7822338300747308433424) (lf 1581229) (lf 1581229)) (node (lf 62127843385361) (lf 7896125303430559924288) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 666609715228344332) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 3359103) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 12080627764) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510256201) (lf 891797947497889800) (lf 6510256201) (lf 6510256201)) (node (lf 136905641320661) (lf 8560181040999756775438) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101165137297544) (lf 1335422) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228243487) (lf 6715398556030482104350) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 140754333909014) (lf 15101305041) (lf 15101305041)) (node (lf 136905641238713) (lf 8560181045397803286550) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15637733541) (lf 94567664025616) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874249) (lf 9298276000423524368428) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1130531063778312272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 1153030368606601272) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1071971067906097220) (lf 1335431)) (node (lf 11745468587) (lf 6420241635954756255760) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 9150539919346505515054) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 140754334629998) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 109961766567966) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 9298122893429356281928) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 6124985643284297842702) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 918841536031588368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039993) (lf 112163608428616) (lf 2039993) (lf 2039993)) (node (lf 1827019) (lf 1130538755796418572) (lf 1827019) (lf 1827019)) (node (lf 66528440377399) (lf 9002839851673342902292) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1581215) (lf 819754099167117364) (lf 1581215) (lf 1581215)) (node (lf 17248559289) (lf 9298023791147809767454) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 1130517866820010022) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 891802890871013412) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 9076734941847163109446) (lf 4630814725)) (node (lf 11611185293) (lf 9150368766067990708240) (lf 11611185293) (lf 11611185293)) (node (lf 7449747527) (lf 918833288486420532) (lf 7449747527) (lf 7449747527)) (node (lf 62129722662957) (lf 828737102790721544) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 918828891648401540) (lf 3309929) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424759972) (lf 117659287601196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 120960574963860) (lf 1117004866230616140) (lf 120960574963860) (lf 120960574963860)) (node (lf 141303419347177) (lf 1153003977508569102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 47832447049751) (lf 12214362166) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 123159530176596) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 140754333843470) (lf 15101305045) (lf 15101305045)) (node (lf 136905775308983) (lf 7305649325995941199894) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10773348927599370608674) (lf 105564056043584) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5839069255) (lf 9150666011339979096094) (lf 5839069255) (lf 5839069255)) (node (lf 6778560549) (lf 1130534360702631992) (lf 6778560549) (lf 6778560549)) (node (lf 141304224686305) (lf 7674674288259443916838) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 9076861048134287851600) (lf 4765048839)) (node (lf 12819226767) (lf 9150404794865009737744) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 900819989488533558) (lf 5436416017) (lf 5436416017)) (node (lf 139104396091565) (lf 9076734907762302648328) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 783713206178758790) (lf 3277175) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 138550143057966) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 138005084799003) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880275) (lf 7674674275065304383502) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 15033720928) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 16107159664) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 1130494776001740822) (lf 778271) (lf 778271)) (node (lf 8121131113) (lf 828744799372115990) (lf 8121131113) (lf 8121131113))) (node (node (lf 10847144907794593103878) (lf 1008923977362178134) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 9298059827641410191404) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 17181925444) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 1153035864956862502) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174653585) (lf 918813497277120528) (lf 16174653585) (lf 16174653585)) (node (lf 132505178579145) (lf 9150539929242110165056) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 7674674273965792755724) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 3506559) (lf 14026940559) (lf 14026940559)) (node (lf 1405189058262908980) (lf 116560447045686) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1549291054145634376) (lf 1044920334828765192) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 139104933028069) (lf 8560226076996030562318) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302683) (lf 810737553727979550) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 7895990176750040891422) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 137999715696676) (lf 843877) (lf 843877)) (node (lf 1153058410315284664) (lf 1153030366324899862) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416508041) (lf 105562780467216) (lf 12416508041) (lf 12416508041)) (node (lf 128106595147913) (lf 7084369475098456277038) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196226605860044900) (lf 1062977065811017832) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178773) (lf 1153035866164822072) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3277079) (lf 9076897063737167347768) (lf 155655)) (node (lf 1908901) (lf 123154966773776) (lf 1908901) (lf 1908901)) (node (lf 127556839325832) (lf 7822284274044454305838) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803303) (lf 140754334580840) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13490004103) (lf 3539279) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 9150666003643397701648) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 963875881829974080) (lf 123709085524113) (lf 123709085524113)) (node (lf 110621361578709332567834670) (lf 1044912086343778316) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14026940557) (lf 734173610343907344) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (node (lf 778333) (lf 1130537656016338952) (lf 778333) (lf 778333)) (node (lf 136905641074869) (lf 9076861011850404134926) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 52228882882575) (lf 1080971123556745246) (lf 52228882882575) (lf 52228882882575)) (node (lf 864796144030826654) (lf 783713205037154334) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 843843) (lf 1130531060825522212) (lf 843843) (lf 843843)) (node (lf 1024123) (lf 9076861016248450646038) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3309863) (lf 1099005860212703300) (lf 1335443)) (node (lf 15771984011) (lf 8855211853688846254096) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 7527136372163099492404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 1153002877594271752) (lf 1925227) (lf 1925227))) (node (node (lf 42334217674763) (lf 3473761) (lf 42334217674763) (lf 42334217674763)) (node (lf 93091568025198314593337380) (lf 131951999451166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1117002667207360584) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 8559955861018387841038) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10182981059645083369476) (lf 107212048416784) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516123) (lf 136352864600136) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 1130494775464869902) (lf 1728667) (lf 1728667)) (node (lf 69826975260727) (lf 140747421024276) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1843393) (lf 1135006073083625524) (lf 1843393) (lf 1843393)) (node (lf 614467) (lf 8855355976573503766558) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1130537658029604902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345000124) (lf 8560181053094384680996) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 9076861042636729712710) (lf 11074117765)) (node (lf 25841409253391) (lf 7527082309176361648144) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449665551) (lf 9298167918430513791028) (lf 7449665551) (lf 7449665551)) (node (lf 110016382146554406048989228) (lf 936823494653018120) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3154255887) (lf 3375473) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 11543756844) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1080980467258097748) (lf 1761367) (lf 1761367)) (node (lf 141303419314385) (lf 7674584203072756809742) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671546515) (lf 13422362691) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150015983770) (lf 123159664394326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 1130494775867523092) (lf 16980353229) (lf 16980353229)) (node (lf 1117028513516011702) (lf 1153011674626949142) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 15369347237) (lf 1135017065582231619) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575462789314) (lf 7379481350381815316524) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 138001997414468) (lf 15906676901) (lf 15906676901)) (node (lf 1157563659344281792) (lf 1062940778772856870) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 1153051262549065832) (lf 10134610055)) (node (lf 12953444525) (lf 864770301748576272) (lf 12953444525) (lf 12953444525)) (node (lf 62127843418185) (lf 9298276005921082507318) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 1153052355618258952) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 3375485) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 112162266251316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1130484879457419272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867093) (lf 891790796243107854) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237129) (lf 16107724912) (lf 1237129) (lf 1237129)) (node (lf 4362592311) (lf 7527046288075924013086) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340830) (lf 1130517865746268182) (lf 123160269340830) (lf 123160269340830)) (node (lf 136905775554793) (lf 891795194289618966) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282290311) (lf 123158389571680) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 918828890439909420) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1062958374113345606) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 936849882932084792) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 1044943972181000260) (lf 1106053)) (node (lf 1908921) (lf 9664708624) (lf 1908921) (lf 1908921)) (node (lf 630859) (lf 864786794422992942) (lf 630859) (lf 630859)) (node (lf 16712016103) (lf 1108015258624950299) (lf 16712016103) (lf 16712016103))) (node (node (lf 13490004101) (lf 3211609) (lf 13490004101) (lf 13490004101)) (node (lf 12148170899) (lf 1116971880881782800) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823225868432) (lf 9298276011418640646208) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1080995317913796782) (lf 8781587004781436207116) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1712273) (lf 878297594512916496) (lf 1712273) (lf 1712273)) (node (lf 16711622839) (lf 116561118134336) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608356753915930) (lf 698136016963354636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513108) (lf 9076897040647423164430) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86441664369572064459407374) (lf 918841537910636588) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 9297969747952281223198) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 1130537657895387172) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 1153056754604359702) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 140753461166148) (lf 1409359877)) (node (lf 59926403915789) (lf 6641611572038928285712) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 7896107282434980642868) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 1153003977105915912) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 3162467) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573477) (lf 95669054717996) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852433477) (lf 954875279644983372) (lf 7852433477) (lf 7852433477)) (node (lf 16175194349) (lf 675618013994729486) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283283) (lf 11544059948) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548459) (lf 117661435084876) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 936833944174329870) (lf 1810525) (lf 1810525)) (node (lf 113039213253971786519461942) (lf 1153035863748902932) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1351843) (lf 1080971125167358006) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 9150539910550412492830) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 138001057873976) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529086) (lf 8781587017975575740452) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1153056757825585222) (lf 1006706695)) (node (lf 61026049777679) (lf 9297969740255699828752) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407022094) (lf 8855301946572114755638) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139104127639757) (lf 7674737322161552801800) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911371) (lf 3539313) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508503) (lf 109962840309806) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 9298276029010826690656) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445818464107210014928) (lf 7305658328797149446158) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429708439) (lf 13691805772) (lf 14429708439) (lf 14429708439)) (node (lf 8389140541) (lf 14362329174) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 1130531059751780372) (lf 794719) (lf 794719)) (node (lf 2039929) (lf 7674593214670058078230) (lf 2039929) (lf 2039929))) (node (node (lf 125906229502117) (lf 1008918477656555596) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 8855256905078282829868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 138004279394372) (lf 7986815079) (lf 7986815079)) (node (lf 9482761497348356702400) (lf 7674737338654227218470) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 9076870070726705397868) (lf 13355901063)) (node (lf 1974447) (lf 8855337954478412857360) (lf 1974447) (lf 1974447)) (node (lf 62127843418129) (lf 9150485886046581620800) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368015970476) (lf 639588117464072204) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1225023080250834952) (lf 3473789) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653868811560468630) (lf 131953475846196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272585) (lf 1130504670667014152) (lf 6510272585) (lf 6510272585)) (node (lf 68727329169461) (lf 1107963581578117134) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1515669) (lf 16912769148) (lf 1515669) (lf 1515669)) (node (lf 4228309039) (lf 9297933719155262193694) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 1130537656955863062) (lf 15101321425) (lf 15101321425)) (node (lf 136905775456441) (lf 1098960780235669526) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8486322024707295297670) (lf 131954482593904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 963864886713696300) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1130538759688732742) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 140749836943416) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 140750776483908) (lf 1597573)) (node (lf 3154485291) (lf 7379409277394614468624) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 8855337970971087274030) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835899593) (lf 140754334613612) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 98966650126366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 9150503904843137646664) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 1153051256375050252) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 900809545336029200) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 136352327729216) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 1130531059214909452) (lf 2056413) (lf 2056413)) (node (lf 9298262528114529304756) (lf 7305649324896429572116) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14966579343) (lf 1008901984982138926) (lf 14966579343) (lf 14966579343)) (node (lf 1581247) (lf 7379562407478526738462) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1130504672680280102) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675216444) (lf 7305739405685070168100) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 8707800060372300988486) (lf 4630618117)) (node (lf 11068532865973856010252) (lf 7527055287578597376016) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898132620) (lf 8265060178308352278580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 7305658325498614562824) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 3178857) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 109962706092076) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319253) (lf 9150666036628746534988) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419363537) (lf 8707538820807587446798) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 954862087049461892) (lf 13087653934) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 138552156323916) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1071941932995690510) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538359) (lf 6125057705276382412822) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1351717) (lf 954868685058244672) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9298122870339612098590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1130531062167699512) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751857) (lf 9076861023945032040484) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 9076843033735778336848) (lf 2617368583)) (node (lf 11745452199) (lf 7822239221555506102288) (lf 11745452199) (lf 11745452199)) (node (lf 5436448785) (lf 8265042165009354391606) (lf 5436448785) (lf 5436448785)) (node (lf 132507057823949) (lf 8707800026287440527368) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 783705509597364358) (lf 3277173) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855638) (lf 123156980039726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 138001057775643) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 9076545759876487626766) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488019) (lf 14362632278) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 15033417824) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 140754333892628) (lf 8523604055) (lf 8523604055)) (node (lf 8121147497) (lf 9002758787979561713686) (lf 8121147497) (lf 8121147497))) (node (node (lf 56628540203047) (lf 1135019269370642508) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 7896071249239915102252) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 138005084799044) (lf 7449927751) (lf 7449927751)) (node (lf 3219847) (lf 8707800042780114944038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133315338245) (lf 3342663) (lf 40133315338245) (lf 40133315338245)) (node (lf 1417361) (lf 8855355968876922372112) (lf 1417361) (lf 1417361)) (node (lf 62128917192721) (lf 8855355995265201438784) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929839) (lf 1153003977374351372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 114908697059469) (lf 3383707) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967253) (lf 1130512367248523272) (lf 8120967253) (lf 8120967253)) (node (lf 136905641320629) (lf 8707754993589701623822) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269787) (lf 1032259) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 7084333437505344225310) (lf 8523341871) (lf 8523341871)) (node (lf 17248821469) (lf 747687708499165220) (lf 17248821469) (lf 17248821469)) (node (lf 141303956185273) (lf 8707754997987748134934) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1515687) (lf 95667175669776) (lf 1515687) (lf 1515687)) (node (lf 7047028745) (lf 1116987274044571692) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 1062963871671484496) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 8560226100085774745656) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 1098992666072973380) (lf 1597575)) (node (lf 11611234443) (lf 6641602564839673528336) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 9150548926545760272430) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081641) (lf 1130538762775740532) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476787339) (lf 3539291) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 112160789856286) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1008916276150272072) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 6789068429939049660430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 1008895936393117712) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 116561655005256) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 140747891376140) (lf 2056415) (lf 2056415)) (node (lf 69827109511255) (lf 9076626827968315326484) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1843359) (lf 864790095440904244) (lf 1843359) (lf 1843359)) (node (lf 17248559289) (lf 9298059819944828796958) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 1130531060959739942) (lf 1925315) (lf 1925315)) (node (lf 141304224719037) (lf 936838887815807012) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 1153035867104346182) (lf 9463472261)) (node (lf 15906218149) (lf 783705508455759888) (lf 15906218149) (lf 15906218149)) (node (lf 5436399631) (lf 8265096207105371308084) (lf 5436399631) (lf 5436399631)) (node (lf 68727060930637) (lf 7305739390291907379208) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 123156845821996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 1135019264740130892) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856721) (lf 6125057700878335901710) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777031044682629126) (lf 12886237248) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056371) (lf 131955623329876) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 698140415546802196) (lf 15101305037) (lf 15101305037)) (node (lf 135805995245751) (lf 7674584207470803320854) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10773348923200854310916) (lf 918844286085726280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 9298239963929923944478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1130537659237564472) (lf 15906709733) (lf 15906709733)) (node (lf 141304224686273) (lf 1153022670817132582) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 1153052360450097232) (lf 9597689991)) (node (lf 16040452239) (lf 7527136352371890192400) (lf 16040452239) (lf 16040452239)) (node (lf 7584096337) (lf 8855355989767643299894) (lf 7584096337) (lf 7584096337)) (node (lf 132507057627309) (lf 1153035862943596552) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1187857) (lf 3342711) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 11677974574) (lf 135801968418983) (lf 135801968418983)) (node (lf 999917328870719638) (lf 698134917183275016) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880243) (lf 8560117990604973473806) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 15033172035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 138555109113976) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 1130504671606538262) (lf 8523603999) (lf 8523603999)) (node (lf 66528306077753) (lf 7305739397988488773654) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10847144912192639614982) (lf 1080981571400237142) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028807) (lf 900814491930394668) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 936857584546742342) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 9076861025044543668262) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989884648439812) (lf 3539277) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1581201) (lf 8855391997673941401616) (lf 1581201) (lf 1581201)) (node (lf 114912724066449) (lf 9298113881832055013440) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523735147) (lf 8707691942095406694412) (lf 8523735147) (lf 8523735147))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 1405189058732695606) (lf 117659958689846) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1549304248956272724) (lf 1130531058946473992) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139104933028053) (lf 8707800029585975410702) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 878301993499017246) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 8264925058224903012382) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 891802896575283236) (lf 942181) (lf 942181)) (node (lf 1121531563521933496) (lf 8560226081394077073430) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15637880999) (lf 109960827043856) (lf 15637880999) (lf 15637880999)) (node (lf 128107132035209) (lf 7896026214343152943150) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960349040712) (lf 1130533264412213352) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195157) (lf 9003056044246666379320) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286727) (lf 3326231) (lf 1153055657374416952) (lf 286727)) (node (lf 15637880997) (lf 131951059927056) (lf 15637880997) (lf 15637880997)) (node (lf 1044949476249747592) (lf 7896071250339426730030) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789404873) (lf 1071986464089030764) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13490004103) (lf 3211601) (lf 13490004103) (lf 13490004103)) (node (lf 3691421747) (lf 9298239956233342550032) (lf 3691421747) (lf 3691421747)) (node (lf 132505178546321) (lf 1008911878103760960) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192090799) (lf 8560181039900245147660) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187977) (lf 878288798419763216) (lf 1187977) (lf 1187977)) (node (lf 136902151184567) (lf 12214845494) (lf 136902151184567) (lf 136902151184567)) (node (lf 761931) (lf 1130538755527983112) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 1153051256509267982) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551816850382935736334) (lf 1116999920575774750) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 7527082316872943042590) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1062939682415673380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1040507) (lf 1153051257046138902) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 140753058463812) (lf 7158066364012550996100)) (node (lf 1417261) (lf 9150359758868735950864) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 7822284277342989189172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 6124994647185017716744) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217707533) (lf 3490145) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 136350046027806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933445) (lf 1135017065716875336) (lf 5704933445) (lf 5704933445)) (node (lf 1657386792527921232) (lf 6051207674188580175886) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1243039680132456452) (lf 10940039198) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 94905178124558540946620442) (lf 138551887888456) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 828740405016592398) (lf 2056395) (lf 2056395)) (node (lf 65428660084791) (lf 7674737328758622568468) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 123158188507280) (lf 900819991971561526) (lf 123158188507280) (lf 123158188507280)) (node (lf 680003) (lf 9150503881753393463326) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069)) (node (lf 9445872513899808129212) (lf 1153030367264423972) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074183301) (lf 3211577) (lf 1153051260267364422) (lf 11074183301)) (node (lf 61026049810471) (lf 7822230214356251344912) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879407054918) (lf 1008905281033994292) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104396091627) (lf 1044909887320522760) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154370575) (lf 3408241) (lf 3154370575) (lf 3154370575)) (node (lf 31339772796967) (lf 98967723868206) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667591) (lf 1117009264277127252) (lf 7986667591) (lf 7986667591)) (node (lf 17248952553) (lf 8560027918612425900046) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429642899) (lf 13423370312) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 131955757547606) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471756) (lf 828747553519894548) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9150697582724241866934) (lf 6789149499130388987926) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12148056197) (lf 1135017070347386952) (lf 12148056197) (lf 12148056197)) (node (lf 963880284776317062) (lf 7084360466799689891884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 114359611818052) (lf 16443547813) (lf 16443547813)) (node (lf 1157563659344150720) (lf 1071947978161815590) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 9076897090125446414440) (lf 11208351879)) (node (lf 16174669997) (lf 7527172381168909221904) (lf 16174669997) (lf 16174669997)) (node (lf 44535388905489) (lf 1116992771602710582) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167116) (lf 1153055654153191432) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035389073414974177288) (lf 3391869) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 116560312827956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272597) (lf 1130485978969063432) (lf 6510272597) (lf 6510272597)) (node (lf 68727597867061) (lf 936826793187901454) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1515671) (lf 16644333688) (lf 1515671) (lf 1515671)) (node (lf 4362592303) (lf 7822194193255813709854) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130531059885998102) (lf 1843297) (lf 1843297)) (node (lf 136905775554745) (lf 936831191234412566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15503646887) (lf 1117024657037197379) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 8855392013067104190508) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1130533262130511942) (lf 16577847527) (lf 16577847527)) (node (lf 3211529) (lf 1044936275599589432) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 1071965570347876420) (lf 1138821)) (node (lf 1908873) (lf 6641539514444890226704) (lf 1908873) (lf 1908873)) (node (lf 15772262603) (lf 7527172397661583638574) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 1108015261108060268) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187977) (lf 3277145) (lf 1187977) (lf 1187977)) (node (lf 16308936883) (lf 1134986279391297552) (lf 16308936883) (lf 16308936883)) (node (lf 1080987069898653840) (lf 1116998269160849472) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1080995317913796782) (lf 9002947933666353479692) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 810737552788455440) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 117660629778496) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 1130493675819008012) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 6124994653782087483412) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671546511) (lf 1080971124496269356) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028284) (lf 7822239229252087496734) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 1130538757407031332) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 7305658340891777351716) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 3522861) (lf 140753863868484) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 6715398548333900709904) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472298815690) (lf 8265042163909842763828) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726059) (lf 7674584199774221926408) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 3195235) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573461) (lf 98967589650476) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704818709) (lf 8265105227498765598796) (lf 5704818709) (lf 5704818709)) (node (lf 141303419363561) (lf 7305586271203111387150) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147925125) (lf 11543273516) (lf 12147925125) (lf 12147925125)) (node (lf 1548443) (lf 123158993305676) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1130531059349127182) (lf 6510321749) (lf 6510321749)) (node (lf 113038991888536552793096246) (lf 1153049057888632852) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1368227) (lf 1116992771199623222) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 9298113863140357341214) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1130512370469748792) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902398014) (lf 9002947946860493013028) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 8707908152260916215888) (lf 1543577607)) (node (lf 11142112669538808283150) (lf 810727106220032016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1712209) (lf 9150449851752004452406) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 8560181037701221892104) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911367) (lf 3424627) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258023) (lf 112161863598126) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 1117024657439916144) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 7674593210272011567118) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 14228414548) (lf 12282159239) (lf 12282159239)) (node (lf 4094074925) (lf 131956428636256) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1062934734143586324) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393833) (lf 8560036930209727168534) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412526040113556504708) (lf 1080976068271767587) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9150404810258172526636) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 129752774836292) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 8560181054193896308774) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 9076897092324469669996) (lf 13356032135)) (node (lf 16174817455) (lf 9150485859658302554128) (lf 16174817455) (lf 16174817455)) (node (lf 62128917192777) (lf 900825487046672448) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 8559928838321111941132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 136351522422836) (lf 1515577) (lf 1515577)) (node (lf 8120967255) (lf 85221278515208) (lf 8120967255) (lf 8120967255)) (node (lf 112434528969722038816768052) (lf 140747018371086) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416360585) (lf 16912449603) (lf 12416360585) (lf 12416360585)) (node (lf 4228309023) (lf 774706005782396958) (lf 4228309023) (lf 4228309023)) (node (lf 17248821471) (lf 1130538756467507222) (lf 17248821471) (lf 17248821471)) (node (lf 141303956283625) (lf 140747555242006) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1368229) (lf 138551552360572) (lf 1368229) (lf 1368229)) (node (lf 7047094345) (lf 9150666019036560490540) (lf 7047094345) (lf 7047094345)) (node (lf 16577781927) (lf 140750777180230) (lf 16577781927) (lf 16577781927)) (node (lf 3195149) (lf 7674737348549831868472) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1044949469739221060) (lf 1138823)) (node (lf 7181017131) (lf 9150296708473952649232) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 900815591442022446) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 1130537662861443182) (lf 16712016101) (lf 16712016101))) (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 100066161770526) (lf 1482805) (lf 1482805)) (node (lf 7718232147) (lf 7896161336625625464904) (lf 7718232147) (lf 7718232147)) (node (lf 1974385) (lf 1153052355886694412) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 900827137522073616) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 138551351017536) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 1062934733606715404) (lf 1810587) (lf 1810587)) (node (lf 9298276040562678857908) (lf 7674584206371291693076) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140077751713934) (lf 1080959575597277230) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581245) (lf 7896071241543333707806) (lf 1581245) (lf 1581245)) (node (lf 1892547) (lf 137999849914406) (lf 1892547) (lf 1892547)) (node (lf 14020088513050138345532) (lf 7674674287159932289060) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 8781587036667273412678) (lf 2483200005)) (node (lf 11611234469) (lf 7822203192758487072784) (lf 11611234469) (lf 11611234469)) (node (lf 1062970472097464460) (lf 8855355988668131672116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941613) (lf 7674593206973476683784) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401546) (lf 3211625) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322458773) (lf 112161729380396) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 9298239989218691383372) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248952559) (lf 8781325797102559870990) (lf 17248952559) (lf 17248952559))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 13691240524) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 1130534357884059662) (lf 8389369941) (lf 8389369941)) (node (lf 136905775440087) (lf 6789140491931134230550) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 55528894341157) (lf 1008911880586788928) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 963857190132301854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1062950677531951160) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751841) (lf 1153055656032239652) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 1153049061915164752) (lf 2617434119)) (node (lf 11745419407) (lf 8264961079325340647440) (lf 11745419407) (lf 11745419407)) (node (lf 6510223433) (lf 9150485880549023481910) (lf 6510223433) (lf 6510223433)) (node (lf 132507057823917) (lf 8781587002582412951560) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 783713206245908618) (lf 3162487) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101717107859607) (lf 131953073193006) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 129752774959212) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 828740401325604878) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532435) (lf 14362001475) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 136355548954736) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 738675561106538518) (lf 6376054815) (lf 6376054815)) (node (lf 66528440295481) (lf 9076545764274534137878) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10846928735012479320070) (lf 112163273293900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 8265042159511796252716) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 138005219033156) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 8781587019075087368230) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188959098322862084) (lf 3391821) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1974445) (lf 9150503874056812068880) (lf 1974445) (lf 1974445)) (node (lf 101553901350691461164236816) (lf 9298077853035035983936) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523751535) (lf 7674584201973245181964) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956873) (lf 3408255) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023605) (lf 109963377180726) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120868937) (lf 936833943771676680) (lf 8120868937) (lf 8120868937)) (node (lf 139104664576213) (lf 8781541969884674048014) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253979) (lf 1597566) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 7379481342685233922078) (lf 8523341855) (lf 8523341855)) (node (lf 17248821457) (lf 1130494776941264932) (lf 17248821457) (lf 17248821457)) (node (lf 1153058410315284712) (lf 8781541974282720559126) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1368201) (lf 98965710602256) (lf 1368201) (lf 1368201)) (node (lf 128107132035271) (lf 1135001672554086444) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 1130534362313244752) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 8707800052675719594040) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 1107999865461932100) (lf 1204363)) (node (lf 15772000427) (lf 6715389541134645952528) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 1008901982499110958) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145161) (lf 140754334679156) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 116558836432926) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 9298239987019668127816) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 666610814739972110) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243022085866012676) (lf 1080971122617221136) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 499755) (lf 117661166649416) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 1130484879860072462) (lf 1826971) (lf 1826971)) (node (lf 69827109511223) (lf 891794094777991188) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15101075615) (lf 900818892459933748) (lf 15101075615) (lf 15101075615)) (node (lf 2105537) (lf 900806795349000222) (lf 2105537) (lf 2105537)) (node (lf 1925283) (lf 1062940781927301158) (lf 1925283) (lf 1925283)) (node (lf 141304224522429) (lf 1044925280483311652) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 8781695123058330501190) (lf 10000343173)) (node (lf 15906218125) (lf 6715425569931664982032) (lf 15906218125) (lf 15906218125)) (node (lf 7449747471) (lf 9150539922645040398388) (lf 7449747471) (lf 7449747471)) (node (lf 68727060930605) (lf 7674674271766769500168) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 17043571204107) (lf 3244397) (lf 17043571204107) (lf 17043571204107)) (node (lf 9002839869819446395028) (lf 131952938975276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134154714497172) (lf 963886876946251860) (lf 134154714497172) (lf 134154714497172)) (node (lf 16175177961) (lf 6789140487533087719438) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256777044239291965458) (lf 12885450816) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1400987) (lf 136353669906516) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1130485979774369812) (lf 16980386013) (lf 16980386013)) (node (lf 135805189939383) (lf 8560027923010472411158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10773348927598900822020) (lf 918844288233209928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023060679) (lf 1080950780444147742) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1130538758749208632) (lf 16443580645) (lf 16443580645)) (node (lf 141304224555201) (lf 891803990382641190) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 1153055658985029712) (lf 10134560903)) (node (lf 131403384938639) (lf 7822284257551779889168) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 963870384271835190) (lf 6510223377) (lf 6510223377)) (node (lf 139104127590605) (lf 1153049057083326472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 100067638165556) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 1130480481410842632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 9002839848374808018958) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237141) (lf 15033983072) (lf 1237141) (lf 1237141)) (node (lf 16980091053) (lf 16644030584) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 137998776172566) (lf 15101321431) (lf 15101321431)) (node (lf 8121131065) (lf 8560117995003019984918) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282355879) (lf 117660831432790) (lf 12282355879) (lf 12282355879)) (node (lf 4899528713) (lf 7896125292435443646508) (lf 4899528713) (lf 4899528713)) (node (lf 16040927463) (lf 1130517868967493702) (lf 16040927463) (lf 16040927463)) (node (lf 3482023) (lf 1153052357631524902) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885118226438) (lf 3359055) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1974465) (lf 9150539902853831098384) (lf 1974465) (lf 1974465)) (node (lf 132506252353741) (lf 954868682575216704) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324271) (lf 1153022669072302092) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731940489) (lf 10939924496) (lf 9731940489) (lf 9731940489)) (node (lf 1405189058732695604) (lf 123157516910646) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1549304248285167688) (lf 1062934733338279944) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 139104933028021) (lf 8781587005880947834894) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269899) (lf 900827138461597726) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 8855220868584682405918) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1130512369127571492) (lf 827459) (lf 827459)) (node (lf 1153058410315186360) (lf 9076734915458884042774) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15637733513) (lf 112159850332176) (lf 15637733513) (lf 15637733513)) (node (lf 127557309112518) (lf 9150404811357684154414) (lf 127557309112518) (lf 127557309112518)) (node (lf 13282196222757368004680) (lf 1130534363923857512) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277077) (lf 9076843020541638803512) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p30645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13402590ff1d9e3c647dd818f01a2007c0ae84c509b204843ac8fd89da701241628073009e0144029804b1da63c247a581af03da17bc2f585e503de07d47bc8f771ee63cec87c8f5c9e130b140248ed3009e0144026804b21fe3aa406e80d5013e007c00780d7033a066c8728f4f014601c4784816d1e8e3d447a985e90d721a3c141848f0c56084c21b81c30a8204d2784c04b058a43fc027805121ca3d3c2d68073001200140008f091e1d3b4e06e815f02ce3b4c87390ec824312bc00280010241445e4718816a1f31d5c40e42558ec2095440e84af1e2943b6039805100a601340258ecd1d423b640d781ed095e17ac2f28ef704aa3bca769c04b21fe0ea403980dd00a201340258009000243948738e9b1d923b4425785ad0ec209541da8ed310c617a43ea83cd111a131427f50e7831e035a7a8c073009e01443b0825521f2207425684211e6a3d547a881ad008e171411e82b7039d43961fb90ad8bc6448a784c4af21ce0ed240ec5cb0b5a001c00090f90bfe029c45e81bd0fbb1f7440e40a182fe028276eced3095e0952433c5bb053a219c1da4255801200042d685cb0ec23b72024c0dd215a0954024819d225d09560728073009e0144029804d224e057c0b382551e123bc412b8fcc9e13012c004800107520f1c89184d90b9217c42f18f191fb23f4c25787550b5a3b762ff90cf07690956072807300a201c402580050002102420085e307520f3426284d903f23c647dd8fd9095e1d64090c4ff111a238c3fe8120809342b40248187809a013c06e826d091e15dc75d804f00a2095c7ac4049a15a03740af8167226215dc2b9856d009209b4246404980a2014c0268071009210140c381f91d99061e028805304ae3f42024c2c501ba0144026807100960ea41fb91330092057487683cd003e05f408c8d250b26105429540498096014406e82c522660ea4026814709b2134c3bf84bb00923b2474d8ed10ec212bc59f4049a1ca039403980a3009e014c0268071009606bc12a826303de0124013817f0142102c75280a7030e2b12752c2591e12447c76e911d1d493c2688b8f0922363b82899d0cd04ae034c895801f02ba134c6d4852aa2630374897c26d091d44b6461888ea257027c0695125854230fa856c26901ca013c0288053009a01c402590ad21f6449c0c7814d224a3bc4894c3a9078d449e75882571e9944960c7814d21da3b3a87dc19d01ba43ec1368490a1f7067420b8073009e0144029804d00e2012c004800108f643ec8928ea91e9609741fb8f531e9e16b487c85cb07661d343ad88631eaa3d643ea87cd116e1e6c2fe86991ea144961c1817b04ae065c2b190eca1f701cc0288053009a01c4025818f029a059c8768ecd1d920ea41fb83cd1da217243b090d0a1db078c0fc9107080942b620b826901ca01cc06e80a3009e013402590fb2242159c29e90ad0862148420880d31d62057c0b38ea309763b6c2578b0d05ea43b2856c47916120d2c856512387520f2287dc0e500e603740518051009a01c40259123224a43ec23c84090822034c0fc8ecea24b098c55a512384d2448606e81a6a22b0ea488a511f84ae07bc0fc8ec6a23b0a7486f510f855a171c36c87149013443c4044187952205dc2ae8187089242563ef880e8fc71f8c4044883a12a220a88dc76121f14466315868aa22f1d542e690d09d5b095c75651158be20f22889c1af03d944460ce8a9890ff21fc887c8f5114144360958131004d442e2a084baa21317b4883c3a9079944162998568a20743a42b45101875217c41e650ff835e17c40f650fd90c6238c42350fb8a7a11e421850f98b96434287bc8f510fd219e09288670fff230c3ff48bf91b222fa87ac6d50e1943ce29e8430a1e314fc1ae90ef8f161e9a876c0090002140c86b83b0a1d7238c43147df8fbe220a415c8e910551f8e3f188a10ad143a647388a2a1cf219c3eb87ff024143961b7836506e2438e55590e183362c6286fc009000e00042dd83b3037e4376434889f1035436e2a28436a1b3188420450d790c6238c44650d5862e434e310877ea1a3002400085ad076617fc867c86311c622da866c17b02fe034a865c6e706a21e52475c8f30d4520fe41f88df11d543262f08622a18f16243a150c58b12162c34550c38bce1d0a860c6770f5642fe35288f391e623d446248c98fbe232285ed07f11c91eae3c385590cee1eaa85dc2ed0676098285cc1b103660d1283ec7870cee41f285bc78b06be19943d450b58fbe1fdc07450b3a14e0e2a858c857107b23a441e50af87560eb42954915922e245401350ad93fa2a6c855c0c30ab64222854c21b06b60d12853c8e710ad28560638a14a14b0d6c0e18240a1472054349c8e1103d1a4634885930d254286061908281af035c00b80d8a13f21541c5509d91fa21761c587e18fc2217241cc7e11071426e3c385590f6142663e888ad0b0d425e84887b0a12b232c47c509384a2424647c8835919620d2418c8f51061423e24c84bca11b071c109508b8d461e5c46388e791d2239a841c787210542260bb8369071e062c843c855210b23d440450838ab605dc33b83770f62062c840c8fb102322a4408507f91ea23ca83ec36b0ab21ec483dc38f20f323cc47a8854872711741c8c54d0ad10c761c9831d072141de0bb855106d2062283ac40f085d) (ReplayFast.packedGroup 6 0x134757825703f23dcc0728f71009201cc06e8007000207bc0fa8f3b1eba16bc2ff88b711721f543eb8817109206f417e8227045a0e1c14186c31ee9061e09080e5009e0144038804b030e3d342f881f90812448a0c9c7db1001061e090804f00a201340c98ea9030e3d4c12e8d36830f013c0288121032612dc0268ea9009603740c380d90fa20e6406a809f0e9a43947a780a30eb63d647aa819d0d961f3440e848e830f04840c984b7009e014402590e51e9e061c89185ed0eaa3d5a0c3c04f00a204840c984b7009a3aa43e883990e9a012c8728f4f01ba028c7a4875b04da061c7ac8f5508f243ec3e6912b103b1e6c86d47d180a2013c02590e51e9e1d847a345d38d96124225bc193024212dc028804f009643947a7807304023cd440e8f48896f012c090804f00a2064c8728f49009e01447a38f4f00e23d440b94193896e0484027804d0ba6064c69b8eb68327048425b804b009a013c2e980dd01aa027c04e80d9032a064c86681f503de43fc039807102e634dc6b58f430fa23daa69bc6b90d21174e12b82591d6d12de090804f03f207d425b874d1a6e174c7c14d378e9a1d847b185d3873e15dc36587ca896f174c0fa81ef03f20484024807301ba013c0268007000212dc7598ea71d56172c2d785ff116e22e43ea87d7102e21240de82fd044e08b41c382830d863ad225bc1f503de07e40908073009e12dc7ad8f5f103a3cda25bc04b0ba6037406a809f013a007c00780d9032a064c2f883a9079a43340fa81ef03f243fc090804900e6013c25b8f3f1ace3da47728f110fa3007c007804b0be20ea41e681f50336067469b82dd09a20d1429587d1026615042a1848f04ee0d823e8c01f001e04d414b835d21be105c2a344b7824201cc0278071033a05cc69b84d11d363ce46af852b0fa20a5c14f8135096e3db274dc5cb01ba434440e841708423b047a04d3785ce137c14584990269174e090804f009a095c2e981f903ea3acc3b08eaa8ba7095c0ef812100e6013c0268ea103f207bc759881d1d4d0b5e15b81348243039406e805100a60134025812105ae3bc42e98fcc85af04840288053009a0b5c76680dd031e3f441cf88ad8aee069a433c567034d0b5e0908053009a012c0d78867115a3bdc12c85eb03f207b477982d705c23b6477c85cd0eae014c02681f91de6012403980dd000e00040f781f51d863b642d785ff116e22e43ea87d7102e21240de82fd044e08b41c382830d863bd2456c1211a6e219e06e804b0ba7063c12b80d889a71cbc2be85fe84b7007c06941218ba603940398051009a0024002800102be059c2698ecf1e323eec09087611fa608147e08f91095e219a090c16702be3c6406e8121031e3eec1d4804b21ce0f34069825b04ba16242cc85ed0bc6003c00f8fd71fa6057445682e51f220a2c13181ce8243057c78c84c502423f02269c1670ba60144026804b09a63b2474d87590ec23b5476884d91db93a6e2e9804d00a2134c0b38ec902be3a6c7748eca9dbb0ea41fb85e307953b2e0268051075201cc02590e5079a3b4476585e91db93ba62e9804d00a2134c0af8e9b00e613140908eca89a7059c2e980dd00a201c4025818f21ce034c89590cd04b6003c00f80211dd243941d4821304d2098c77684d3079a3c3c0ae44d389ae1364269852b1b3a1d546d34ee981ba012c0c780d30042003c873825b21ca059c2e983a900e60144038821304d2098c7768ee902a60f34787c5890bda073c784c28b05c93ba606e804b031e034c00f90cd2256057c0ae84c509ae134c774852a9ddb15cc0d34ee99b2e04846a24ea5869a0e3a2e9c5d30be23a92751d117108d174e2e980e500e6013402590ff04ae09640fc81ef03ea3b6c77f8efb1d8a057c4568ea28ba7174c7744eeb844e0a0a774c5f1009643fc752c3a900963a92756c3a91d4b054c1e645d38be207d40f781f904b23a9406e8ead00e601340af85d31dd13a962f883a900963a941e64ee58b76002400084af053a0ed487e82fa9daf2ccc0538ac09d4b136406e8ead00964394752815321fd3a960248073009a054c7524ed3869641f2752c26303ea057c75280a715613ab612b90e68857230c4244049809e014c024842b1eca0b1402780511e923a86027804d00963ab487f442b80a2014c2158ea100923efa760c6c3091d3a86215804901ba014c0268ea121ce3b92750c42b04ae013402982591dee34de029804d02be059c7508ed900e6014c02681f903de3bcc76188ad853a1f4600380010b961d842d788ac88570124028804d009610ac16290ff01ba439c765442b9a6e012407280511f8201cc06e8051009a3b2c0b38243058a012c0c7825d01a644ac87290cd003e057426b84d909a63f1c6cb8fb91f863f2429587610fa215cc7e286c30856123a74fc8e30ff9230647088c09a6f0124026825703f23ba42f88073009207bc12b825902ce057c02685d29a6b34dc69a852a8ba70ea4025800700020f3426c8e9f1dd63b5c7608eed0ba61d842d7829d115b17fc0df8869a22e22da3e8c5d30012001c2d486990c4e17fc45a87d1115a23042c387250d09095644f88688093012416280e5009e0144029804b1da609547b890ff1e990956072807300a2014c025815f02ce3c247e68fef035e07b42f585e503de40dc12a90329e13039403980dd00a2)) (q (ReplayFast.packedGroup 6 0xb2417d8297076545ee028807f0fce238c43187eb113e20948bb884b03560b140ee82fb0b0a176c14b8fb122d245e63a48f9ca2ef01443a687591f663ec48b89175858a0b248b3917389b23cf28b8c1ab03ba075c2eb82431f5a1abc348516f83fa3e5a8b6c7751f6545ae1118344a2cf178c3a386d522cd3bd677a88628e630a5c09a472d8e62160c39651698eca459e7d78f9d22cb00c489e43b3809e3e741d08031076a0ecc3a484a5095e10847d88f171cee132c0218141021e04d23a4c031076a44f42528faf0b7e1d228b1c1ab0bb60b4c0ee47d38fa63ea28b0c1ab0bba07728afc1ab059245360ee914d103d455e2f085dd03560e8c3f387ed0fd6455c4718853113e1acc4578875104a3eb48ae86270d9e161a8aec3a3035617740ee83bd058a13143a34f3b9e760ef28abc5dd03560e8c3f387ed0fd6238c429889f115e21d441283bd03b6131412191570e8d456e7d180531f623cec2ec514d91c21f9403f47d39f4607e47c885dd0356014c1d1807f0fce1fb43f588e310a6227c3e98875104a0ef40ee84c509920b1479e914d1f46014c1d1810101f239dc88d8ec5012e002c087819902b9455e2cd86cf0d1e161c3138faca29b3e4402983a30bba01fc3f6885310ea0ef42648f3d03561fac44f882503b6077416284c50bb23ec412190e71d8a11148a28fac8bb30e8c2ec84c707793eee3b48fb29ebb012c7dd8e2f00c6017c030805d1f463cf47c88f5d1d8a0f748a64fc383563f0a8a6c1ab074613241de8873113e209445d81db0bfe17f4126874d0d2e45327ddc3f51f75454e164875d05423abc86f4fbb9f56012c7dd806f00da3e4479e85d122ae3c5c016807d0fda1fac429889f117a20942ff85fd0e9a454a8abd15702da3e5a8abc5d105921d8486f8eed228d3eee8ab8fa30b9e0e8c025807d0fda1fac429889f10ea20941de8fbb09923cf27ddc04b00d601947c88ec503563eea8acc7e500f9455e7d1802d1e2e05b42e783a300963e5c3b08fc5116a238443683bd0992057c79e51558ba21d3403e87ed0fd6214c44f88bd104a17f48a9c6970d3245368a68faca2a3227c412514f8a3610ba8a6c1ab03ba447c0ed82c51f62090c8a5c5e72186166c34640b5847e02d420b8f9d00620eca8a4c5ad1f39451e2d485fea28b179c3a5859b0d29450e76788b4a28300b40af8f16a27f19a42cd870ca27b0e842db913b895a0ed289cc1f9080d1ff63f388e30ffa1114762818f02ba057c0878f17096200b41508124a26f06043f4807d00fe030c88d80dd1e823b1289aca850cee2a32271c2970e251386270851909c544560379114a267126426f513182d63c5a897c4af0769449e0278141000601f288fc2d321bd44763b0875b1f2e0ac47d7511b805e00ac73b50fd87460ef409e8fc910e1133e2ec84cf077943ee7e2805321f322ec03e90ed913e1faa175c5ed00c60f2a174c2e906660baa75ac1a91d69437e0d58ff8a1a306ac16581dd1dda180284bc1ab03b6422e77c807c9ff3174402b81dc9fb31b543b38746878b0ea41e24fd78356044416481dd02823f364118fc991862012161c06907910afe161832b057d2f260bb87870a9e0ddc3d7908103112f1e0a687178ac6137a388c71118560d4c5e34711869a0d241a58bc88ce31c5c2c687108cdb19c42c5866c9f8f1e1429c80a7103a190c11988ed105b232c4164c7d8dce1ba463e482f90be20ba7e2c5cf0bfd3f0e40f8fbb818a076a7dcc09901613de636a870e9eef0dfc1714f759eb63dd47bb4f6d88c23db27bbcf5b1fe93dd63af90529edb031433d8efe9ed709443c390969ebf214c45e4f5d8b9e17447e641bd835200cc11681bc9eb71d843ad8ff89eaf02640684f55813202d27a9c78b0f8d1d2636a87128e8b1d142ca87489ea317bc0f64f4f81aa087404c82409087237c4214f4d8e861d0417084dc9e9302640594f4782fe02ca7a1c49b0dbd234647188d09e8302640694f3f836208740134f3b9dd201fa79cc2cb03b93cde00d85a49e6b1d6c3b090049e330e8c02d83bc91ab206446188d49e230a2c1a24f0f835e17ac2d24ef98d261f92540ca81149a1b945234a818dce1ba45404ef780f6205e40b8ef591c61f9a776c69311693ba643688e10fc9096e00c825a9aa336f414e8d509dcb1e1484546db8b4a1e3436d852a9dbb0c9c42a88f5109907060d490dd03813b661b3838a9da30e841d94e73806600ec7394ecf91c221b2766c1a903791e4e3c287929d97177c3114eb78f1a3ada760c3a10b5a0f941d94eb78dae14aa75ac29d0b5e00dc0df4eb38b5a0fa42ff4eaf85f6207c47088449d4b1c2c3d240bb829a158c0cb40b7816e003c05d4ea188d603a274dc17706e6031c0c54d3786ce3a92424c7070dee169240ec3530c861e5a400c34d0a66152c3edc569071e109e45388a910b5108e2118507084d1f5e3c585430dfa1ea23d3c5450f4d1f5622e867720b91f463c587a50f4e1b542e185a48f9b002c3ea87d2896f18c420a412180da04821e6c5690f62061e83f88a082430ea426c85ed079901ce2d781bc800f0394027805100a6013409081871ee23abc7a58257000e34dc7bb40078242013c0c3805300a23d2c0fc8f73000e07d43b08f5c800f0484027818700a601447a581f91ee6172c0034049861a1dfa003c121009e061c02980511e96) (ReplayFast.packedGroup 6 0x3e5c7178ec50d9e3ec42f087470daa3ebc3af815f1f5e17747cb8f17057e00b41508b8b018e425a89bc3a3226d45de1ae82b8a2e73e8c79e8f970746012c26481f91f2244de2ee91370b030b248b0407f80fe38bc7d4858122df0ea42f183fb079144c63a486d10e5e45bc41344c38e760ba225fc4bf0a22130a367c05b0d9d21c626483bd10e2230c4028141022244c28b6c73b09c116067d4807f1c5e05c42c05137a2a20ef27e1c5210a36136a2c0c5811f451c9e7ab8ec48b0307fc2c081651e7916067c885dd00b63e5c1d182c92302458206cc8e1100501fe7d4807f041a03647cb457f808604d206cc0d922f215fc0fc8f9100a201f43f5889f104a1d247d887651f5e16dc7ce40d981b245e42bf87271cee001c0fc807d1f221fac44f88251e761d2479e85811f611c9e06e91371e7a3f0c02687269f8715fc06c91371e7a16047d8917900fa1fac44f88250e923f0a393c7271d8916068bc85e30b0215ec26c8f9d0b6e3ebc36a8747058a0b847c8805122ed44de2bf9179009e01f43f5889f104a3cec7e1c1f91f213cee2c0857b10970b240ee40d99f4615fc2c0857b03f208347c88f97226e0362367c5d922a21d2206cc05301ba01f484b87eb0fca090c44f88e1104a3f0c0ee8ec50592460c06c457f8d9e15fc8b6474983561d222bfc6cf0c4218340fc8f91035601442bf8fa307520f2c425917900fa1f9c3f588e3113e218c41281dd0bb63ec43b28f3b1f5d212e16582c922e63ec22bfc1f91f2201443678fbb1f62212c2bf5183831e3cf2281c863095e238c44685028c8b189c322484b9096209a8c0c82710a621d48bfc4c9077945ee08881408d9f0374367804f009a001c79e8ec50e4e39da367c1f91f221b3c7d89179211615fe2ed81ab0afd45de84581dca2eb165c2cc8026a2af0e8c16984cf22c245468a888729097214c43a82de8e4f063c7a046cf83f23e441068f970d9e3e8c8bc884a8d9f1c9c1068f9703f23e4402886cf22ad22be028807c8d9f1f9c3f687eb11c6214c44f88af10ea2094367516790c6238c4d7c7e700f91c9e0fc8f910e4e3e8c8bc80511096459c7cb484b80a201f43f387eb11c6227c4318825109645dc8ba89aea2f300c47ce516989a214aa8b3d16900f91c9e0fc8f9100a23eac393805122ae3e5c8afc16d00fa00b478b515780a201f489bc003226e450479e51378bba014416484c9028243f440288c3226d1c9e3f59157113e0b14393515b813203528a6c24301a90ac602180b2832b0654069407f9f5201fc1584f3982c63c5a03fc5810af601fc79c8fb103f23e448b680510596453279ccfbb00fd0b7e02985d880ff16042bd82df1f6207e47c8805100fe1fac44f88250aff07741658f3885bf15ec2bf858103f23e44028807f0fce1fac471889f10c620940ee82c5041a459c7cb84d922be3cf216ec2dd05be0d122bfd1790afe456a89cc297070e0be22bfcfa322f6169c89c8f9100a615fc2bd80810fda1fac429889f10ea20941de9161098a0b143a2517b9f5616cc7ce51798bc2456a8b7c85311b944ee47188af0b0d235e47088d68c4b026407980d48767000c0a042b19f520ecc31282b1227645b68b68f96a2770ac404087e70fd6238c44f8863104a07e47c881ab00a23cec7d787650e923ec279dcf9d074200c489d42b185623ce61068f9685630ac47d880810fd6227c41281f91f221ff60d580510e93176c79c408180fe000404042b18e923e44028807f0fce1fac471889f10c6209442587fd1f2e0ac47ce47fda2ea1ff44d7c05103560bec0ee82970b0a45e23a4d16f0e92000402780811e7a1f9c26c82e111c6218c8b347498b7a01fc3f387ed11c6214c43188910ffa1d248b384c509fe12947ce8031227a3ebc8be8fb28e9301fc3f5889f10961f9c4718863058a0bec14b8f9d07421d223fec5bd0ebe3ecc7d7917d094a3e743e9c3a100620ed2312c3b31f523e8c1d18053135e3e440d585dd0c4a456c2f0876d0eca3e5c7d7915f1e7a01fc3f687eb10a6227c43a8825077a45840ed84c5058a1f4c121862b0ffa3eb2315c62b0d1d1c9e41291608c4b3e8c2ee8053074645fc7cb8625005a3c5c79d84c922f518962ee81ab00a60e8c03d87e70fda1fac4718853113e22bc43a8825077a45840ed82430d9e3ec439385870c4a1a047d686a90bbe1a3a367c5dd0356076c12183a30d9d45fe7d185dd00a6457c79e91410bba06ac02983a300f61f9c3f687eb11c6214c44f88af10ea20948b081db0596090c8bf49af9f5246047d1805300fe1fb442988750bb226ba8c0cfa90bca0ecc2de913980e244e43e98622a2ff3ec4367c5e122ba166c36785870d023eb4354868ea2fb1b543cd870c8fa71aec7d943b39f523eac3e981f91f2201441d98f9700fe45b48b4c7e711c6218c8b48f9d074200c41da84af05623c5c7d882d322f7058c79e42b187420ac28b4c05103561f9c3f588e3113e218c41281dd0b0a176c7d88f9d056300c41da913d095e1d247d782b11e2d0ece028807f0fce1fac471889f10c620941d9917b059645a47d8517b835607742ed89af9f763ec21d9d17b00a201fc3f388e310c61fac44f882522ee212c1d98f3d135e0b2c7d884d922cd26be02881ab03ba26bc17d85db052e45e47d843b380a201fc3f388e310c61fac44f882522ee1f9447088031096))) (q (q (ReplayFast.packedGroup 6 0x232c3fb46d391be1b4a3e7c8e90f9d0c9e474832690ef23a443b47f991ea1fe244bc8c311b5222646c88888fdf238c3f7400b91c2002a369c8cf0da5161e4598586912b22c42c3450d913a1432449c8970a19213e44c850c8ff3224c28647cf912a1432193c84f064d044e3fc811280171f3c00547d98fb2002a74dc79b0b8644fa73bc5e9078939ce02d916085d70ea417542df87be0b7a161c3a9058516d63c68f42837b16d40de4e2f806e39ca05dc17b017512de1d584b68f4f1e2c3d34d838ab63a6a08dc17d02351b7e3c686de882b0eac20a41cf835a073a31ac78f0c691e963c587a48f471e2c3d147a18f161e821e5c3a907950a560d9829489470eb4251419782f6065a3d4c78b0f5136062f68fa8917b01bc87f489b8a8a42da448cf8f1f36223e2e884d490eb056c0ef80d6816b126426d407f816a059403f486d828a009a26ac3e909a918ae3e586fd0f9107762e881ab03da077203fc62b00fd218e34c85f88fd7143419387eb1135214602b81ab22f63f347fc44d387d2134a413c5ed22450f1e1d484c5078d01fe79e807f1f2e1d844288f91035617441648ff9104e214c45e8f5090a307dc05a481f80c6448a403c03909a5200e2f491228fd722a4428479f90a6209a07bc0f701a518ce77685fc8c5705c405a44d580723acc86784d289a31d5c3a481ed9dda17fa05ace2f00fe0fd471781ed1f22014471780b509a207b47c884d500fe174443a44ff81f2034226ac07f0e9a1d543ad8fb11f5e3ecc26c86d51e7a135478b911d1f3a16b401891551f56170c3cd870e83db07d40f644d580fe00b48c287e711c6218c7ce84d3874216b489744d1816a1314717807f1f460e8c2e78053077a44dc43642dd806201f20f6c0b5098a38bc03f8f970ec218ac16e804b00a2013c0268f911e7a3b140d785f109b2095c7d881ed058a056c26988530fda020406e80071eae39da16ec4ff02be3e5c315807f0bea0b74037821285bb02d403f8f970ec218ac7178f3d100e3ec444885ed09a213546c18d810fd6200c2bd85cb0ba2180c7d68f910d2e09640f6873b0d1a18cc31882dd0a563ecc1cb879f0f89200e43a807e8fd718ac03f8e2f1e7a201c7d885ed0ec202d426288b5117222ec47088c3113e200c40f888f0fd61c9c280807d0102449c7c885670006037416281ed027a09a475bc181034d224603f85f50d9f06bc10944ff9f2e18ac717807f0ec202d42628f17230a1fb43f58853113e224445e882509fe14047d7856702e613640368fb10b9a1d2426991470c023e441628fab0d2e06bc2f881ed04d23ecc3cd87c88c5738bc03f87611f46173c0298874816b02d471781f51f220144717862b1f6201fc2e686cf10eb3adc7ce462b90ea02d479c80b510ea0b6c3678e2f00fe18ac7d185ed1fb207d47d78f910b56174402885ff22f24612315c02d00fe014c87d91850b5618ac7d78f5d1f2121d679e80b522923e443678e2f009e457c03f85d10fda1fac429889f117a20942ff911f0b563ec443a8faea29307d405a46cf816a38bc03f874d0eaa1d6c7d88faf0daa3d747c881ab0ba201443678f3d05b6430c7d681631e2e46143f687eb10a6227c45e882503b619ec8a485fc8d9f01fc3aa8fb10eb63ebc7ae8f9100a21b3c43ac07f1eba3e442e887ed0fd6214c44f8875104a437c1628fd90bda3e8c8a0c3a322fd3d762f782d91fb13ade01890f91d65046675b852b0232128a05ac07f0bea02d410948078996201a05ad1810169304608b852a816b38bc7cb807f0ec23e8c02980b51e7a3d747d88c111f224504315c1ab00fe173c3f687eb10a6227c45e8825228e18040ed8fab0d2e090c3154f5d80a601fc2e787610bb221cc44f88bb1ea33acc7ce4c119f463d747a840b59c5e3e8c029807f0bea101c7dd84c91f2202d47ae8c10900f1d5c166880709a71734269518d835609340ed511b80da441a1dac3a10769212e0d581dc8e4f06ac2e8884a816b090c03f85cf074638bc02983bd10da23843f2886f11c6218c040807d01ba00a4001911b21fa02d40c080c10e4d18ae33d8fad0bce18aa8c5c0df00f53d4603581af05c23d427aec25704b23b142228fac816b0374717807f002e452405a8f5ca2fb170c8be518981f2035a269c8bd11ba134a403c8530fda201c89351878b561d6c7e25185805a01f28a0d14100f9460e0349106a30301bc8804f5f8fda3d7c2fe51799ebe1fb28b8cef900ed45a626a91689faf0ea48bc4fa9875201b426c83ca909b015c7eb43c98a8212f203fc84d1f52178c03f83cf075245c403183c8a2f30f3c1e451719c5e01fc1f58f9ca26301442ed875322610f362a783cc9d5f0b2c75787488fe323843f840db803e036a426cfa300fe3ea41ef820f1c5d201647a884d064d07f640288c30fd101fe7d4807f03fa083403780631c5e01b40259170a2e7185c2d251719f223e5c79e82c91f3a00c403e87eb113e20948b88fb2a26f23843f286cfa2f201f20fec07f1f521b3c0b881fc824b04442578039024913fe25884fe83fb3ea40fe807e90e31b543a041fd8d9e059c0fe8f910d9e012c79e8e2f1f4617741d184c9077a21b447087e522bd07f60fe86cf9f461b3c0308f910bba3e5c02f8f3d05920e8c02588709f77132489b46cf9f2e3e8c025917300d601940a48151029e3e443678fb11f76) (ReplayFast.packedGroup 6 0x44042ff40f5a30e03d47498fcd1cc222ec87680071f9a398407a8e93230e4642087cfcd1cc241b4028918701ea3a4c89f8f05223a418c8cc8fb50b5e463c82d80fd0056172c2fe85ff0d2e41c48c987e70fca445c3498073037e089c087518b805601348c55199a332461c07a8e931f9a39848c98007800e02028c9d1871f9a398407a91931d25466e1008fb4a33340a487688bb20da447483185cb1d661d841009002a32f1f948cacecf1f55464e015807ca32300ac87c518f8056172c072869d1ebf3d7c03d5187a23a418c8b7cfcd07ea398207ad11d20c63f3473083f51f9a398407a804d1e0a01447ee804b020b095c31240f5a23a418c07a8fb50b5e45c483685cb1f9a398403e87e70fca43b488b8693117601cc0df85fd0bfe089c34b869d20b641c4082810f1fba44060fa87612005043e836911d20c6172c7d9884b04860bcc141839b200503d68b88fcd1cc203d4782804d00fa03d48c38f0481eb01140d6917101ea41141d4911d20c63f34730809900d2009c08780f11e820604880807d0fca1a4c06c916f098a055c09e8f84a2033f34730804f00a23e147ee8157220145be03480d5220e090c2f8916ea30f3f34730804d223a418c83687e50d2607bc7ee824d1f6545c67e68e61088700c481440f5a0da110c222843b1e0a03d482d44439f9a3984029906d223a418c2e584430052011402190291f6a3cc42d6917121f217f28b8cfcd1cc2014c8b890ed230945c688e906320e21a5c2d68825103644440399003044e0e6c14181f5048645be7d98fdc888741b422184451e09213e0f78fb488873f347308443005e3ed411d8fb8888740a47e68e6100a6459c88e90630b5a3f347308053014641b42e58e0d1c2201f43f28ecf077a1104221843b076a3b4429a8495084a21e4427515781e23ee28aac29f230d45262df876f0c4544768368fcd1cc2455c8aa8e93005607e47ee85d72292447478280df049a45c40ed515980da42b288ecfcd1cc24474822912f07e2416a8a4d06d03f23f742eb820d20063f3473091551d2600ac8ab914920b644fc78280fd22de45628bec5bb1da145be34981db21fe45ba897c5e3225d44fe2eb802b01be44fa8a4d06d03f23f741028fb51f9a39848aa8e93005645f48a0843b2291461e2dc81bea2ff1fb403e517d879e3f3473091551d2600ac8ab80e500f61f9c875902922f716ec7a1516f8486439c7c2516182660af28afc40f0c69457614582e6a29341148a48f049d473a8c17d51579f9a398402881f91fb9455683681f91fba175c7e68e6100a208147da820d200645540ed90ff048609347c28f0500ca18928aacfcd1cc200bc41290ed22a301f41f59028a29b3bac0dc514980d242b28a0c5d700a2038c89fc24d00f644de77c81daa26340a47e683eb1cc144be1fb82c2a23b3f341ef8e60a2273b4486785fca22300e414e81bea1ff015c164884a90d300ec1ea81bf10d23f1287ec28b06fe0b9a87dc50f09bd4346099908ea197051c08d50bb807616ec85b829d10d61f740df50b7895e0ed217fc29d1d6a3a8c17f46af8bbe1aba84bc06322dd3fe61cf90709fb31adc8384fcd841e418c81483e920523f3410790629f9b07dc10582031f6a3f748018fcd1e623ad440d8255100d3f360b08f8500ae0b2475e4fc78aee12427ddc25d0c493ece2e881da90831f9c3f291170d2606fc76681db10960d3c14c821506da0c9c42082d4887301448c244338866144c21c43b180720ec27d8c5dd00b61a4c8a681da9f5f097c2f591129e7b3cf474c4fad87020b9a7d5c05922813ea637885a49f470a2c15c4f9d852616d27cac2230b492386265872e817f17741d180550356044401c87cd017e238278bc41b1d810ec625783b09e2b14fc3d04ec78bd2441a761c0570e4d140e281880690a3024c4284ebf8a7612ea75ec5ad0ec20772096c12d02353a9e2d5875d0bfd3a6601a8f16912316dc1da4851841e07dc0b88f9102ca05ac4488ea71d323afc7638ebd10a23b0a448c07f112210f47ca4891887a3e9478a876111211abe35786229ebb17847ae4f978522046a444c54109761484218486591122192254c4a910261432301c30d05d11806301857b0c01214616484c910a13e46031912898af326409d8c5691bf1d5c46f4f8f80c623d27aec6d50eca1d027a8c411014135f66be8d7f0a553d361bf90ba9e8710747684f3da19e3cee2d685fc9e7345447394f17883a3b02765c7810daa1dfa762d0c51d953a961f783d91f490f2e2f883ca91eb178c1e548e980b6457208cd0af0231238e2f78f4c91c3016487e48df8ba2434246dc051212d23661f090fa89a3174426848cf80a23aba465c05b1f75230e1a98fc691670f748c348b1859644c2454c0571e75229e02d9156899f0e8c267458180b61602039c1a900e520763c2881c913f1e2c752489d834a44420c5c17703151e663c28798837706a40dd41b9835206e20dfc1a9037d0ec61d083b0876f0e841db418d82ee06320c4c1770311075e0d581d6877b0e8c1de41db8356076a0ecc1ab03b11eb63c387ac8f671e1c3d947af8f0e1eba44cc78521951e563c287948f2f1e143cb47b18f0e1ec2403c3e9100d217e3b1917c8227217c089481390be204a43dc8a9114d214e454887a8fdb214c3f647d9913e1f62439c89f10e521e646588788fef)) (q (ReplayFast.packedGroup 6 0x20e444248758bda207a429c7190f5d20ce42988ee8fdf04dc38c82e68e4f190c74a46b5814e03040c58ea109c71fdc40744438886138c02d80591c4d138e2218e3500ae38a2221c04f00a2014c7a5425f80a20f7c2ee807d1dd20ef2103c3fb1f1d043e8aa829f1d4503d601d915521ba44f2054c0f50152138c4209045021e07e410682071fba400c3f286930b01081e89891710885036e08780db041a400a06dd13101b645c407a84e304be043c2ef8fcd1cc201f43f3911722aa41bc3f7911c81b703d405484e3108241147e68e6107be043c7da820720063f3473080f50152138c420904503e63f742ee917104be20cc46d87e504861a4c76780da8d1f17740ed40db8b0239cc1de80db1f09138e087861f0c4218641e780f50bbe02a47e68e61205200c412e820d040a400c7da85bb0d1e166c22187e721d6445c1da9155037e1294271906e8887097c41940db858a131406d425f81ea043c2ef80a91f9a3984025804f00a2014c7c28fdd208a097c75688bc821f3f34730810f1f6a110c02888748887043c7da8443208a418c07a85e9015201a47eb8fcd1cc21ad4798802d10661f94349825d040207bc8018fdd0e4e3e1407c90e6909f045414a46b5a0c6110c82280f50bd202a40348fd71082043c7da8fcd1cc240a420480310b5a01f43f390ed21d622ec89e83b520de12942e382b7109e1d3438990710b361ad4345484fa0c603d42f480a900d23f5c2ff86010ba21a5c7ee825f20d9110e7e68e610886213a43ac1ef1fb9213e7e68e6120c60f8441987e51d9e173c7d590630b9e3f3473083e110661f9476783bd098a1a4c0548f85109e3f747398fb3058a090c06dc18f00ca036c0ae484f821e213a419cfcd00fa3982087d063015202f407a86731f9a39847068e11005e20cc822805307c2043c0338fdd00fa08ae2d7802f0fce1f9488b869300e606fc7d9834f042a0db2087cfcd1cc2418c419904507c200bc52b8e93021e3f7443a822a821f3f3473083e1005e07d480180070b5e043a52bc0a91f7603d2419c0a901ea01a44198fbb1d2520ce07a85e9015201a47eb8fcd1cc200bc4198875903643b4003483381ea02a42f480691fae3f34730802f04563f7441987e9000f001c03e4833815203d40348faf058a09742f49107098a3f34730906d050221d406b8fc91f0a060402781428457418c7e68e61005e01cc114822b044e16bc0df80f5015209740da80bd0ce6383470881d100a21744109836d104a1a4c87688b500f617f406e869707320a0a1b6c5d100a23ecc425828706da20ca448c36d042a20ce193883304a1210603488028d6700c48b3913c894700b48c28ef509a509262598890815302a40b68248887317443b08eb28493210480191311f9a3984782804d205200c421c807b0fca1a4c3f3911721d6128c7ee80f514ae3e1416487271152075c8318ed104861acc1248101021a3a4c20e905a94af057c0544841870e400c8988fcd1cc23c140269029006210e403d87e908561f9434987e721d602a42518fdd0342057c0d28f8505d20b244548a5705fa13d41da44399e0a3f3473080e320b610e42bb9070887303d47e68e611e0a038c82d86b90152037489890290062128c7ee804d00fa1f94349816d02be400c7c288cb0e4e411483183f709210a6640288290465091601683eb216d02a67e68e611e62091480180a90532418c814810d20b60f9c85d82051f690a6681480a90532043482d42999f9a3984798802d1e0a013405480dd00ee1f9c8758e9902023a4a054cff91e623f3473082452006128c7ee802d1e0a013414c857b0872416c07180770fce1f9488b869303b6090c3f78283044e02a48a68fb48fdf3f6407a40a99f9a3984798802d1e0a013407180770fce1fbc113823b1d26025c0544439853215ec7988fcd1cc2091480184a31fba00b4782804d0872210403e88db0fce090c3f791170506089c8a691911f69454642a838ea29b0a740dc48419e6210e47e68e61048a400c0168f0522de418c8a887e70fca081488b86931f6a210414e824322990a667988fcd1cc200b4782804d230e418c14c83f500f90a662518fdd230e418c14c905b1e6210e47e68e61048a400c0168f05009a1f9c3f287ef222e1a4c75a8fb31f6a090c1418227232308ec749809701be02a28c3c29920b63cc421c8fcd1cc20914801802d1e0a45443f387e5222e1a4c1248243108145467e68e61009a4542420c4a31fba3f347308f05009a076c0eb85dd059241147c283f722b110e635c80f485333f3473083f11f9a3984798802d1e0a013407180770fce43ac85b902884930a0c10282271d9a3ed2122cfcd1cc23cc401684a31fba3c14026820d20c617441fa84390fce1f9487691170d2622ec7d98243230e17f434b907107364644798820d20c6461c838839b041a418c0808e9309463f747828fcd1cc201341fa84390fca1a4c7d98249048a00b47068e112336025c2e887e7222e0bbc0d58073037e21041158299022220143e68855071624fa8c8c2830402089c0398fb4a30f16bc8cd513f902e06fa36cc6d9052944768a4907089af135c8834f5f8b5e3d7a880c02f00f9128e07a8fd901ea09648364117822e128a836c69101e9043e87688bb1f9a39841f087611f8903d688e906320da461c8cc8fb50b5e172c07a810f1fba) (ReplayFast.packedGroup 6 0x445c1da90b7037e12943988d4e817302e41f58cfe8173025c03183d31bc9025e05c8dfb1b9e0fa404b8d1701fe4334698822b01b633fa115c22b1b9e145c292803f0976353c2578b1c845703fc8668dcf017237ec0be817f1a620cdc1ea8de50752200c1158026866f373c07f80971a2e05f40bf891501be33fc0b8820302d636dc6c390bb1a9d08ae69881af1b3e0cfc19b8e0704c2093449840db81be27f204bc08d1bea040c05c8dfb1b9e025c01480450086361c6a784d3011a37d46e7886b0fba036c6db8101873222b47094097817237ec1158de51006381c2e583a91b9e16b40be817f22ea02c404b80270586089c6cf81ad1a62361c02a824d00760402115c0b91bf6373c2d6817f045613fc20b85290162089c11d8d87007645f443587dd1d9914a61158dcf0b5a00a401e8ed119fe21ac029917e89ff08ac6e7817f016600f40218cff1a9e014c251422b87aa373a0ead0cd1a6102e60468df521ca083c6f28cff0172373c1eb80310206433469884451c0e1ac424684171b9e08141068d871b6e45f486e80da817302346fa820f19fe43946f2805302f6345c0fc8d9f0bba03fc8668d310172037c50a87f081ff02340868df481ef043424640db8b7605fc7669111044e353c064c043016102e61ef820f19fd025e0be817f035e01bc013408d812e361c6e785bb0076113c28b8529085e036c698808d1a2e05fc06480dd01fe33fc1f3804d00f603dc3f3822721d602e402182451a9d032622785170a5210bc6e780db1a62025c6c3808d1a2e03247a38227007a33fc07183e7009a03de2dd803b1dee3b3206dc0db01ed04068ea8ecc81ef023468b80f302f603dc12e80d681ef379421d8e0681b7023468b844f01e603240bf817b00d2098c06840c98a52145c054c42f016d025e0468d17008a05fc11d8101016102360468d310192025c06d8d9e812f02a404b80e1840a37ea04bc09719fe0394015805100f61f9c8758e991b9d02a604b8cff005603940468cd702ea361c0548dfb07e616bc0708d9f00a2463c115807a81c3023469880db82fe05ec033825709fd02a66c380a91b9d032604b83f119fd02a604b8cff005603941f3917b10d607e43f68d9f00a201ea04bc08d1a6205fc0bd805d01ed023622785290a2e028c21a817d02fe038404b8cff087e10f47038de5075217a403191231b9e10740468027020e246204bc09700560fc40f7918b1b0e1f9c87581d4812f0fc48c58ef9012e03840268d9f087e381c06d8d690056462c3f387e521da43ac06488bb0152437c6fd81d5040a361a0ead17b1b9d02a6121802b058a0b240ea82d31b6e02a41068dfb0402361c68685af0d2e17fc3a6914a81b7367c015804d07e2462c3f387e521d615ec349884b058a036a2bdc57b1e86373a06dc04d02fa05ec21e8de500da057426c80db0e9216123f8d137231516160b38db682730f3c03c40c983561fc434981db03ae03242c28139001534361f985d11ebd33de2ae818a99c316a42fe482d905a216266ecce119ba037c0708cf699bb33740718d1299c3338468680e51a59478e0bd81a6a13f421484f48ad82f622b28f0c5dd1099477e0628b7a9bc3477c1f48de0a3bf370c1ee8dca9bc30f4c6f051dd861a476e0a9873b05cd476637886dea3af054c0b94d358cee34d28ead0a303b5474e1ef83eb1b8546ce02391b28d571aac2f39118800f00ac00351d180a60ef28e7c5cf1d65473616c8742a39717343aa85fea393014c03e517582fa05fc8ba51c7898e097a8e2c42107da3b428e1ced11dea01ea8e0cef900f546fe1b4838ca37b0374866489f8a860d7444f51bb82660c440b9465589e613d453746498c9219542d24fcd8a663f328dcc5630e76056c26f51b78f1e18c429551a988f619642a28499235212e483a8848a36b126425d51b3856e468a8d8c3ab085d46be32986470b491c2637c87090b493dae10a80c51ed546b62ca85890e2546ae20484010bc6441a7b5c3750d063daa52bc37114ad46a630383bf07fd08d6290851b09bd08c611a831f0461469e3168414a34b17d43be51a38b8e073a8d0c1df05d1467e22990e6a33b1a0c128519ba0f21eba849c68321261eca8ccc5331131230e10a88c2a3270d6487751918a22137a8c3c67922e30ddc2ae87b091d711a4475483984a220e4225483784a2204441b516f8cf21eb2418c83104a1295e2a78a56903b14e440e514d881a1092898c7b7223b1bfc3d250e786d619dc838c55911d5195e0f48f768c97195c32585a4a0df0dac7a5c5551e9541b61b587aea0c71a0c7854f858ab23e1282dc3510dda1e52756c35f1d5941162ad83771f0940a60e182b8a00719e43d84ff985160af27c7c6fd1f1d3f7628d84349fb342cc3ca4fcd87163ed685387969f5f19dc4754f8f86be1edc29f87a4908704cc25e483f86a220fc3ca480d90862032756c53f1d59046e24e811a9d5b1eec7564f858cee1ec27a5c71d0f5d3cc60e182ba9e0b126426e4ee98cf223aa756c65b21dd23ae47587b09103425422547cf86ee1ebc840818a899b17b41e2418d818e156c3c386830896220444287df0f9e204c47c818d099a1eca441c883088d3a8634187b0907f20fc1534e9391ce2262730c7b11106112a71ac499097138a629b86e50f29389e85e87949c231cac3d74e0d86e2295e38f87ae9073)))) (q (q (q (ReplayFast.packedGroup 6 0x71c15f517f8e1612fa3f7c7ef16a545f63588abca2f719643d34ea18ab23a823f7c3110fdd42de1b48de48fdf1fbc1a68b3ba2062d52093c15107821382091c1270006048a3f7d0b7069a2d541b58b3b05161fbc1c751758f9a459684081888fdf0dfc42a908520fe4594551855d0f9a1fbc0c4516590aa41fc4294b3b96762d528a6c5110a4210da59dc36b069a0e3c42a885720fe239c59d8559229945461c180baa29b0dac1a6838f10aa41fc57f87af1c1a1c645a8861d0ef93ece099828d1f65452e14581a710a70dfc0a582e70ab2214a888c4211fc942de5aa90b7069a440e83e8b4e96771b8459d879516a214147068afe843f1e3c10f8344a1bb0d6c0e68703057542de85b8ad49bf715746fd50b784ee2d5485ac7cf15791aa6354885ca0b71c648d2486d8c361df20a4c14910d9400e31f8215045d3f3685a880e9f67051408d4fafa10e06227d6c37303153e560be828d2151033606780cc9067072c09782be83c3207441981e09ed703041b98d869ebf2d4417a8afe9ea71b041204f438e1a0af279ecde515453cde84291509e6b0a2c0ef85289b9f421c0c541e18a72190c6e7408783c2021c1094f3186760cb415d40cd819a009a77cc15f05793bde3108780851f0a3c36f4ef58c421df259dc6e10e0a1e5429b8b3a9dd31e5c75ecd6911e13a660af81969c27150468b84b8906f360c1b988369c2308841304e0fa1723e541a24e0b80d21012703c28f068937ee060818a99ff33fc1604b7d818a030c5be4df9843a03520ddc8b7222e06ea6fac40907fe018c8834de58186156c0c54ddd8ce61a926e7c0a71b8711548a6449b893612e266bc64319ad36de10f915e9b3f0d948594d878aae062a6b4c7e1071d353e1c083449a63087c31a4d2d8276155c0c44d178a4210ba689c133097d3436145814b05cd33fe19d824099c30aac12047398e6a1ce42d24cd7814e08ca344c28b1f591a1e34386890b491ad61b986b494d70dd477443cd8f0e0f3219fc3d5067d025e3608096942b17446704919869a3f3248ac3df2391128e1f484a290d316ec43448e987ca3cf2281c3e90a0522b61f48ebc90c70dd480142d78b960b5a115c5ab045508a62dc82288f9f15647b547898aba1f3a0bcc35b1e61044e0bc81128da71e2436947cd8aba1f323a7c3710e9d13fe1ae84fe820b019c0824861807645f2347c05b0d1d210e29b905a89af0fac8b2424980720922267c5e909ad016602c84ce855f1d5479a4115855e04521e5c06f07951fc6822818707251fae29884690ad11f762a7845d1f5d1f361bb87ae8f47077c7bb474f8aaa3842398c53d08fe15e2358c34b07111aa62ae908520fe062416687ae89c7062c27180ea8c67061c3d7458586d63ba2286c40d0a6a14322bfc50f0a3215ee38288428a53052c1c082e289ff1bfc3d144d3869a38a2253c6650f4d10667a98df8867f00c42d685cf00fa23643f387e521d63b3c1da84eb23a10cde01785af11b1045608a86d885bf01447d942d78b52218a144c5e90d1508ae2e6874f0bfd08a615181be83db18cc0ed41d583da076a0c2c2c903b9060e37e87a482eb01940ae416f82de37741f18dc282df0f4c1ec8dc68203059426f40ff807616ec76640f1803a3cda070c0f11e8102fe35485df223102e62dd9110814b440c3cb40978f3602361cd87c480d71a2c130405f82fa05fc2ce859f004d00fe02f808d1bea025c67f83f91bca0ff46fd85cf1b9e01ac6c385bb079e00fc43090eb1d9e22dc7d58fc51ad21d840b48db6807f017c0468df5012e33fc1fc8de507fa37ec6e7806b1b0e16ec01d83cf02fa0ed485b84a51a9e00fc09a816f052e36dc3b08868812f025c6f28dcf00d6361c01d805f079e147c29280a509ba472402f8071012e10146f28dcf079e1f9c3f290eb1d9e459416f8e0b1eba383a052c0971bca014c6e7806b1b0e16ec01d805f079e057c6a790b71dea461204bcdcf00d6361c01d805f079e02fc03e80bf012e353c0358d87011a37d402f83f71bf6373c2dd803b03520e841e78cd702fa05d40bd87e721d6445c1da8ed1037e01cc2528535094e0a5c1a781350afe003468b8229014e106405287cd051202e469880ff13e203840af8d6881c3060c0c287ea81b713d455340bf811a37d4025804d1a6202e607e90cc812f01ac6c3808d1bea017c1fb8dfb1b9e16ec01d83cf216e128c435804b009a1fb469891bd010101ae6e7805f079e02346fa806b0082011c67f8d4f012e37941fb8dfb100e02e443587ed010102e6035804119fe00340228d1701ba037c0ea409780d6017c02083b9040a1012035c0e100be01ac0498cfe80d7373c2d681ad00be0f3c0be817f006201ac6f283a9004e012c2518d4f00fa1f9c87583b522ca129416b8e0a80d701c42fa805f00c30ee4202405f9b9e02e404b808d1bea147c292810d00d633fc02e806100c6017c6988d9f1bca35a426e85dd09923eac535886f017e05ac6a7406b812e036c6cf80310172012c03e87e51d9e025c0358d6900de37947d585cf03f237ea06dc0310172025c02581011b6e036c03e8d690fce1f94876806d21d61a4c76788bb1bca45943a484391c16383c6fd85e10daa1d944744101811a37d4086810081b702e406d8097009636dc1648ebd01c1036e05c80971b0e16ec018804b001a05f403e87e721d6) (ReplayFast.packedGroup 6 0x31da93cc87b0ad1195632a8a7f09f229a293bc5950b121c328bec1ad036645f293ac34d1d7a214a8bec5a30b2245f2939c55106d231b62b48809031531a66348c7b09e631b2938c5d710992db61b38d37240e2db2607c47108d6303a634c4f909ea31a25d3cba109ea2e9a91ec2bd0daa3d0e0c88f4294530d2c1a68a289233190c48c40198032003409a52298de648a28b7c36b213a3d2a783c54324791b7625086dc99870d348444c458b8e1c3a61ecc3d1986311261ec6e7187905d690a92710b49007e00f81749d2b3a5406f8f069dc745bc771523b801e48ea068c00f001a034a00fc01f00320342938c0f10046034236ec6dd05290b561b782d4a2eb15640629174a4df42743a752578e0a45826fdc3751bf5425684a9256a4db158c8994c3d8dca30f2935c35903050a9e1a482a6a4d30d241c75267869a1e5a900c7330e6e192a36dc5ed0db545d63419256907b202c41e82a68f470dfc0ef83770aba1e8c8ba82e48a1314243cb424f9016203c1938835050a480412744a786be129a932d087243d49761af8344a49f0c2c17252158042006c0684cc38dd2330a5dcc5c3086d2cee1b5921495470c6c3bf413f827e098c59d41438692493a09fd25d16aa2b545dc8aa31bf6204447d8ea0800b050c002813ea4c7052c2a2817b0ac61264899873f0a56103c42452618dfa226a92ecb5524ba2cec13b9260854b0a1c17882a4a4c307945758b4f24bf0d2483e525d83362c4292dc73b0efd496610181728307150c0c15257881a1154225525581aa065a929c03d016549462e8884aa49f0dac926c2f70719491e32c87a096772cec55e4261a10a41fc4f29171017a098291bc09302e52df684292369677491c59d8b7ca4670bc49194b3b96220794575834f04da2cea925c3df0bba236a921c5452485492637e877a84c319cc130524784d22df2922c6d50e85490e32f86fb0f413ea62a287a70f4a193432f8fa8a483178c2d2523f8dfa1e0291ec6fd0f4148ee00680d4a3e70e048f952398daa46b43a1523790aa1ac2630c2f118c148d683e8b54a4670d94358523182d61022917c47b086501060208172a45b158c0a684990e32137a696c36f1a5942c62c4870e901b0dc47c242d58276155c16a880d03110a961c490b1054948ae2df870ea4531c042d252278042004c059522586d63e12117c34b045d488e1b2871f0ab2466c18e4f3586223cd2910c2bd008e0aea854c55d06ee062267bc35d0e16150c3d449e586ee33da4f0c9e50cee27820f2d0a903c938462cb85e71c22009a854c2692151487e1b28388a43b17042df82be9c1b0dac2ac838d20f2383290dc34d20f9486624c910aa42f030c3c45215a13a1ec2909c5c50cd145ae3c7916aa0e319dc2309070a42312640acc541097105560ac8155004d483e1b78de49c0f1e34703520d8086011415f520b8daa431c3865209a0f2481e1a5838e9e7b0e0479e41918572171c15e4119832204626a7c28b1a9d20de10a8836a1271564849520580e203aa901c5450cb21ea2854d0a903c948060e882e4a3eb47d43cb518b825e462a854cb5515aa0dd48548abd042a066c5518dfb101e20d48ce51ff86d60e3a8fec61b0f0147ee30e8780a3f31874366519d86ea03148ce51f7883621828fac5050f6147ce2b1815b032d47c62f68742906f19ec41b4bb986e60dd45dc51ef8a1e12ea8f6c5230a2a12ea8f5c455018a03a2730c6910be5195e2ac8e60829f053c32b51758e3204dc8ba4ec98e3a1e22754cec9059a3aa2147c49f0e661bd4147516586ee15748b29170a3cb0a2c171425386ea094a8bec70d0575347669c8d0901be34728b7d1e51cfd452e2f08742a207155c1bb874f02764592848c37320510aae155834484a71a0c2ac825321221eca85ac621042542a613981e583ca2c42852c3cf0bfd07961c381e4a05319e46fd908122e13e660f382e49ebf0e0c85442538d06094a79ec73b02b60b9a129c0c504a53cc646a86ee90a70d343ca47ef826e06220f2c1e516aa1fbc177830306260dac8f6917c8fdf2d540f287ef1d32440a3f7c0dd03ca2d547988e9906d60e3c42a907f22962d543f781e51e62214c5978abd014e037405b8f3d1ebe1bfc3da84ff0d7e1e0279ec45523d5214e74c835d06d645ec3da838f10aa421483f916f0516214c79e4f3183ca2df65be8b549d330d2c55e4b7da16a2b520f2c2630fde07942c283130dfe20cc44d8b5506d6070c0bc82bf1e620ccc1458aff169e2cbc2368b7d0c6e439a5becb4f11362cbc2368ad506ba03743d490a50a1e028c7a48f990fe603a474c8b7c9f33421483f8dfb0e9e2a8c05d8b448b0b196c3da84fe83cb0c4413181c316aa09dc3f7835d0f96129c8148227052e3e64145817903ca18dc327895f12b62b545a78b2f0e1211b40f385850a52157455141e58f960374877850f034e052c2948381032e07947a74f999ebe03745a78f9902d6057c7208f63009e00bc0dc881b21da01f41e7847309263fea8f6c85520fe45be5a88aff0e3e15643d750298fde0d748b7828b205145be1318b5504ee2bfc7af836b063a215483f8ad516a22d3c38f916ea3d739fc3658e7aa3d31c1409982bea3cf179c3a551e581be39028eac61b080d472623091bc995f11b465751bd9bca030c7e651a58a4213728c7c55721111f4685787d0a317)) (q (ReplayFast.packedGroup 6 0x7e07d818f003d3ef67de903d07c64052799c29d053e3cca963c3eb20294a5694a8e4b07c6397294ac3f107d64082803c3d307be392a7dec3b907b24b1a448c40f086921ae017807a85370d3c14d843b11211fb63b4876d1fda1d94803820f1c82135c43587ed00624a540fc88af1f793c662ee8f18a52b1db43b48fed0bc20f3c94a52c99fe60f4c7f652c7a0420f4c81e52bf9fda40bc7d08f6f1f960b2414f82fa8b071bbc2c190fe91ab23540df45d58baa426295dc29f203938f67f183eb1c794a6603190e4a3370dac2aa919b219549e62a7927920d94a561e983eb1c82207c7f9526b86520cac6c083cb05c5493e7e883d31f95476e2a88569030e1f328b0c55f1e09453e28c8578a13b4274536846314e94276238846b192541d61b886338a9e18ca0e0c1c1076d299e237847514cd416e29e914f0af13ed67d383d31f41384629d908e99ff0d6c0e18cfe8fdf0c643e191fc8fab153c1a6836b0ad2228445188ab20fe239c3f0906d0f2a0e3438c86e105de1df2351c28b06064582219c34d0c7e3ed4903437b8dfe4a82153c45d0cee0e4c35188c9114903262829295253214bc5008433019227ec506836b06f6282437e889b13e60d2c3d58a07054e0bbc3ea8637071e215442c907f119241b482d86a68fab0a9c1779299252a14bc500837b14121bf444d89f3019227ec3d58a07069628341b5850519ee1f5c4fb832b06520bc44fc91db0faa280a153d299252a14bc500837b14121bf444d89f3019227ec3d582a7140d1eae32c92c0854f0d2c1534717a0fe3e121bdc0c913f628341b59299252a0dec31b86590fba281a1bdc0c913f614bc500929919ee27dc1a482f706f641d4503437b93f60a9e506836b213a3e12064ca0d253214bc50083151412493c24c80c90e321c7c4fc82a713e2056c38b42a7a5324a548da924f140e19dc064871908661414283904511f21f7c22383b90fde1382064d299252a46d450387ab11f6204447c87df0a5e2804927849925320c545049295236a281c296835925760324219878b11fe240c28285070ace124433b84470896442c1dc80bd09721bdc0cd8131025627c41538bc91b0604dc4fa84e109ba0dec28f8e0f0bc217bc70880850809493e94c852f14020c5450491c189de280a8dac3590f7a45ea3ead07b10c61d3c83689f513f21c640ef924e819314bc5009299252a4afc50380c914121bf444d89f3062a27ec1a5907d14190c563dc926a819314bc94c92950a5a47044fd83150bbe03242978a010a5a13bc50183bf236a126e0b58400819328041ac92bb11fe240c064864d0f36126c2d245df89f227f218ad29906b24afc50384330a5e280447f8903252a14b48c987a50c9a212418a89fd0bee415c2ef87d514190c5694a8433253214bc500890311fe0d6429687a523261934424860f062a1d8482b431588660c547fd51c1a57e281c219852f14024a6494a8387258e129c44f89f705ee3fec14181f50416080410682431fb6397403f905700a200bc16f85f723814b1e1c392bf0e9a4b162b387caa587178c1e252bf8a5e280494c92950cb24b0450490758a5e280447f890325324a5427c84ef13fa46a450144338a5e280447f890325324a54296844f257e1174503865901934a2421990750a42104442484c111360322960c7b51e0d4afe95f844f08ba115c50389fd0c0e0ffa95fc44f0a5e280447f890325324a54296845d08ae281c4fe8659235210cc83a92bf0bd22124883889b254d4afe32c92890a4210cc04d8a03257e0d7c95380b1220e010c2f184c10f3a1b3295fc65919ee27dc8bd87d70f7a282450689fb22df0d2417b916ea57b19348af52bb8cbe1c1c3d4524d86ee3d2a41dc34924990a9e283855108ba0a9c4fa8d830cf6031c44042a78a5e280424c929522164a648bf852d09721b844fb811d050a4ae441d826913f60bdc15352b9a0fe4ade8228a0c8fdf23ec40883770a9e1fba95ac7e106394ace18d8ef6a2ff04cc8bf433f80a60cfa04bc771012d24560178914a3170c448c54ea186ea3a82114c0370451133e03684cea56300bc03f418d86ee0632052c533014930061b5836706ca3002324c3a9035e1922957c3530f294ab60a9916ca55717b43a551e9862647a2954c0db153d07f609481fc980f153c2a8854b176d2fee5fd8c0d2206301a7d6c0c11f594a9e00b800d01614a962f885a4844b089431a52a38a9e1f6a289c5210a2612f2950c35d0f5149e693c88fa8c6718cc2b4529f8a9e41b294ec33306520aea94dc54f06d61f6a906c36b07993d269068f48a53314cc505529788d611c458d412d893a04b294ac53113fd353e0bd8d4e98e314c42978c70a1970d348ff41fd8942432a09ec1fd02794a4e4a384f912d5325656684f915b119262f886489923054c8f24c5788e211ac64884f5192929be62b8a6ea523421c903528f86962b02946c36b24e9332e298852f16552bf638f8afc997f332c27784f5197d332e66584e7198d4a2e1ae87090f514a262a2842e8d9f06b43674c5788c629da146c4ed09de315a096c28d0259432e14690caa50f13bc58a52858a6614c459a52838a6614bc5a05111a2223fda940c34b069a2b0a93fc0a71539373e1b48dcea4fb063c0b9527b829a1372033c06500ce47925d4c5330a622ea24c8c34b069a264263bc5330a62) (ReplayFast.packedGroup 6 0x430c06c8db8888701441e3c8bb21da0b721e2c3ed1b590a26101802d19da36540288d5d040a36d488f88250d2643b445a828907ea08ac6de91b3230a352217cc78d0f1616b41f685ff04561d346228dbc851308140168db5040633b413b823d1b720fd42d48d951aba447c34988b50e32174497185fd0512036634c8dba80b300ac2d491c4805b0814101878f0f1a06b40168719088601646ce8d6700a20b2c2ed87fd104620947e490ed1b9a00c403e83cf25a20f9c1d48df305f20a5c1e383c5038a03642d243c5a346073c7008589116213141e243c7801a011c6a683c710990be63fe882308560b2c3c588cf05f21d341c38e050d961f1206cc2051b3a014413b823b04c609d468a802b000e01dc1e780df1a5e398406b8069030244a4262800480b300b422180590afa124c2f98da10b521a641fa80d88be715f424987570b9a110c02887fd104a1a4c87688b517fa0b746e8457d8eae110c34b857d0c020fcc1f68dc90d96376a2bec8b511761a4c87687fd1ab6013c16e8d9680b300b4221857d00b2368c35b8da880b3016402883f511bd15f602c84930be616a42be8da08be71d5c2e685fb116a1a4c06c87fd112e368a06cc5cd0eae17ec06c805109a1036645d90ed116a03646ad82cd0996449a02cc7570b9a1a5c249857d1b42356c6d185a9112e17fc45a8ecf00b217ca44bc3e10be70a246cc44938f1e1e2c249457d80a21d2434988b5104a43b43ab85cd119e0a5c1fa84d100fa001c8a385a70052073c11e823b1a310a263c78288888708141018cfd19d6339c3ab84430afa160468185e919ea0f74453457da23e1a4c45a8823112e0b2c3ab85d10bf615f447045818f1e1e2c34b86991a02124e11e92128887447c34988b50ba2080c3c7878d035a33c42d691cf0bf633d434b83a90b4a171468086990d16340a016c205067a0ce417182030f1a00b42218cfd19d6339c68385d11d8617b43498743116a33c43a68eb288870ea43c785270686147428a81ad088636746ad8da7009e1b6c2e38d971b4a17cc16e444380a2110c2e485ed1c0635bc76188250d2643b445a83f509250b761f682dc888701441d4878f0f1a06b42d285a70b8e110c46588db0b021d2a46dcd6f1c3a1d740c245818ba201443c6851d0a46137c3a1874d030a17fc6af8d6d0b0222da465c4431b9a1acc70045f38fce160687584d688870fd4125c3eb1b9900b6102833d06720b8c101802d25c2110c3c685f3049633f46758d0719e20b243a185ad0e9a0772125c5f30b02092a2f9c78d1ace35bc6b18d5f25a61d2c3a184c50e9a0ef48a191ce8b030b242f985811d86378a2f9c78d104620947e490ed224e01f426280310e96375a125c78d1b3a36646d38d970e8616b4018874d11b100b61018443040a17241258d9d19d6356c6cc83e1232e0f84003807d1a2200b411d8d452366369475391951169092e2e482030886081412585e71c06341c6b78ded07c23b0c412869321da22d4249c00700fa3a9c68d802d1c3a08ec8d98d52849717241018443040a0cf419c82e30be6092c1648ce71ace358c6b588db0e8a232c45a86930d1e19ec6af83e10925236e28e852309b9092e28e852309ba17244258693116a208c2158589040a080c3c7878b0e8a1d3462d824b0486098c136866911b6316467e8d031a022ff62d486990bf5236e2e4820311b633f48a38d0091b716242e488db17fa0bea62dc5c90406378c62d8ea71be21d8c6f54c5b87ea33d2125c7450b92212c34988b5104a43b4411842b1f920814101824b1195316610183e125a12ff614b8029039d232e6738d6707c23a9c6b987631ad9092e12583cf1195092e3a2874d0f162ff41258d031bfe0f8489382fd18b2466c62d424b849a091c12590930992317a5fec4c917f94b9616582d31ab94b8e6ca8d5d1b5e229c6df52e1a5c233c41ef8dc4a5c30f4c1f58cf4a5bf0fa41f78dc8a5bb37043ab8e20a5b71d543b08dbea5b30f741f48dc4a5af17b426c874aa5ab36bc02d8d94a5a7173c2e88d98a5a3378c6e683d719f94b3e85180fea59b005c20a52cb88d218f405252c7895a16dc37752bf8ba217fa94cc7651ef107b62e881ec84a30d9c1c7831f04a14a5633c83cca26311d406088469f270da42a887da906f031c41b48a986a618fc05248478aa214cc63647fb8186117c939476d86ba14fc898458385ea487a0e0c5bb038100de0888037023e1fec0c98693103622a40df44938062173c87c8f3a87671fb43b687650ed21d341e7861d0766160c423820903fe3f6c7e58fe11f2616dc256924f00764554103881910361314896825509fa0edc2b384170212124a423c769108e401e80392c71ca1211e3b483cf0b06211c1f588d1a22a38e2423c1f91f95160e3a687690eca1fb41e78583205e083c10290071c963e8480a802f1b02043c1648f6e8b071da41e783eb07a6160c6c0820f1ca1160e42382050b05211e3a687690eca1fb43b683b307a60fac825905f2532399a2c1c74d0ed21fb41e984ad0b063ed47bd8845853e03ea2c1c74d0ed21fb425683eb0b060a7c07d820f1c59160e3b483cf0bc2207c71843b3879e113c94a8fbd041207fc1038d81098a160c1f1902f1f424afc7b788450592015c06c83b3021d160e1f18fca81f70b2417d884501f61a4c45440fb908e211446886930b05))) (q (q (ReplayFast.packedGroup 6 0x17142278fbd0aea15bc089816f0a551cbe85191548b6716cc1d486db1c860f6472246db87c60f4c72645b387d616ca369c30319211a8e1b991308d03030c4f2466f87521884312c0930809171631285770ae61712312d0211b92371c300c56f0aea42ba2fdc091080117ce2b1927a8b8b37646ed856d215d16ce1d483f107be402a2c3c5890b2619aa2c0c5b90076235496343f381be01da03dc04d01c60fcc03d457d809e4402268c5af0bf9130624c91ef1e0912ce38586a2892f0d4c31f85330f2d124e3ae810e876b00ec1da44438e6e136a220c4c91ae510e66e087611c090f8633b8e1a878f3eac6ae43b18a3a148c26d8ceb1a0e33d416584c718a50e861df84da873b13743a243438d361912124c6cb049100b689e90cf00590b1e12e869085130e7c3e2425f8f1a17bc8e6425b8e4a44ea124c78b073a15dc3e44245873e1f2211dc9dd0cee277a100c9210c7a246a0f7c67b0d0632820ebc1d719ea0fc46ef41d787be0f6467c41cf87de0f646f1411382260f8c1e98dde822737141ec8dc881b31e3c3c683a92549019629987d4800f07bc100800680b31e348f8404587de33e2016c75b1d65007e03480d4800f00b406c801f00b208146ce8007008a37340188e030ffa2094876805107d601f2022cdcd0226080c01881cf008a22bc3f390eb00ca37f42d981d7048a46cc6a640658f1e1e2c11e866f2366105c1d88d4c808b080c0e7803102261e3c29385150f1601146fe823d09261ab4337826d05021b0c6ff8df308624504697806522b5073e1e78d8125a1011670085b702260cc419e81d71df218dc70085270a2a148c0e78047008a35342608d15086e0a8425984211865075e01880510476345421091671da1044e02882030f1a16242e38dcd0062075c6f192d10bba044c42582c50e96131412f41d79b9a01443c7878d1b0213641e7874b058a044c42581d70bae090c6ff868d0d6e4aca089c0312115001e1028059003e0364016878f0f1a06b40038dcd0742044c1d485a50b4e17142e381c51bfa380412484d90e8109266ce81ab06721e2c19e82e51c06176c16587fd0ea61b443cf8c65179e18e42c34113840a007c0038d9d0406378c968811303871e343a08743098a0b14040400780b2007c1028d9d00a200b42e48597022617b42f38de31bfe070c3a282c51096209487682491a2a0f7c00342499bfe378c12484451a5d092602281ad00ca0264079802702aa096a0e1c4c504be1114014802b1a5e345411d91568227007c1028d9d00b2036419c833d05ca380c16587fd104610ac089826d1c0a1adc6ff875918ce1a0c5ff41138f1a1e2c2498dfd02261d4c7028e010f8a44e462241138f16318c632863f179e381413987c481fb1ff441290ed115d020679c8f1880b3007c101820519f900d63c7878d0752490200fc0d9005a080c19c833d00b233ac67885d10b5a00d467a808100020154671812105ca341c3ab82cb003e4afc2fd83cf0b022104681401f8406341c2d685d10f1a1e2c45b88b521d61a4c46b81d90486007c262872f0da20fa426a8d05076a33942e38896803f01b410191070bd2340c2c080fd003e33e207ec20311d23b0466f8417008a08ec0798f548103080c01a8cf50ba21e3421c88b50d261d244258d07058a4b5a01ac203087216b41ea805b09a2341c1d085d10356334c09b8783116e22d445d90eb0d263b3c0ed884b077a090c16282c7098a154c8a28d03088a110421d868119c633e489d80650c4a03f47d8849719be025401a87d9076a3b4429a850d1126044c12486d280b3036401685f300b2020401885ad11b102061f080530b9e365c0408dd70512070c300428987c2014c2e788b50d263b3c0ed884b077a090c16284c5228a374c222843b1a56007c6e440818ffa3bb414440598be6036401681ad00b2365c02880810ffa1a4c45a83f50513174446f81c3a28e1a5c2498dd0810337143c68dd7078e13642f68d810b4e1d2c1e782c503b901662f980d9005a16b41f680590386020487588b70bfe4afc96981211b4d020606c85f300b20fb42d6828921da22ec95f8080851303642f98059088602020e1c3ed0b5a17342ff88b7116a43ac34987fd0103135c6d2405987da16b4018878f0f1a1e2c2e382890b9a17fc45b88b5117643ac34990ed0fa63b443fe84a5082e1c540e381c30cde368402c807d0102344402680dd1eaa3492144c5c707da16b43c785270f1a0d0c28e8515035a0a241d485a50db617242ff88bb21da15f244bc4a5056e1c52144c3ed0b5a00c46cc92bf117643b414445f38ec203622becda70887014416e43c78f1e149c1a1851d0a2a375c6e283c587521b6a17cd1670fa50a261fa88ae81b336b406c8daf040a36d4101833f19d9072660b8677182903663c7878d035a0ea406c8db50b82490206ccd95035a00b41018ced00a203646df85db07520fb40e485e91b76110c79d86970d32124c6dc41c98b5a176c1018ced00620e8402881ab0f1e1e340d685a50b8a171c0e48db91b7a0be436888b7116a44ec87586930c4e3c5c0ed8dbb1b62090c35c868c81b30ea43c785270f1a0d0c28e85151b0213642f686db079e1d2c3a085a70c2e0b143a681dd1b6900b61018339067a0b8c102802d19da36546da80510ba20a246df83c51b5a0f1c2d6878d1e7617fc34b874d0926) (ReplayFast.packedGroup 6 0x1a2e0fb8da88aeb001c6c885af0ba21d842ff88b7116a445c3498eb51d8635540b08d72875317840e1439188be0e4211dcd37210e37ea100c4750fb5042619d832d0571008e218866c802b00544af810900464a4a0cacea12102360a085c30321f9008e0ca801502161a2c01181a6832b0424474897706d600544af854d032a204447d929f0f62217411d84ef12d5065600a895f11b6242c47490770aea14cc34581090f9625dc1b5854d0752080444b885520fe065494f87b1099608ea2bac0150aea257a44bc9e508fa24342538907112d217600a810911d225dc1b5895f0a9a0ea438c84e1026e054c4899077102223ec3d8867710b9244e08489770216261c38f897c91b700544af88e912ee042c2a68201089e15a4450908520fe236c474801512be25dc2a68201089e15a4450907f253e4214489907709962562489c10912ee042c4c3871d1305243634089209217042c495490791d20eb61b592068217042c1d6810912d50eb61d483ad09de17cc4ac49038e3a41b2474c68b128123863da917a832b421483f9077032a41b246fc73b0bf5236e1b583a920da1c64270813720ee3e144c248d98a9e218a46bc47511ab0dd494a48cb8a9e00fa453c7b909fd225e061890a91271f0c43cc61b0efd1a2e13f81a104d21a2c22781a512be066c4498879120e0dcc4864893912621e44868925252a247a449c0c910f324d44b2892b212225da42ec9ed13d2295c4d6484186ea1a0c06286568ffb0dc41e647d986d2481a3eac35d22391a2e10087d48cdf3f340c5466785e20d249328d2c8bf70c2c8d045d3a13a11a453345c590f222922d0c367071d167622885688b2f4214696458f9d26228a2bac531129915c61c08d0c8ad71c1468944e38d921242190c2f70dce0d3444c883f11e20c8442e44c18f7a227a240d0a7237d0f8637283aa85ab0a1c179872105a90eae1a68fd886830d4485988428563150c25d41f386f20b8a0cac1370e321382086c5f50809042e00a895e8213042c3378946807f11ac2b440238752121c2fd4015802a1f5430f8108803b031c78540158346008c2bb80150216008c0f9891f089e00fc29f859d0b1e007419790ef0c6e19ac139891321ce249200ec023021a00fa00ac02302121f541fe803f00461f5423c8577003a005408690cd1a3904363c58574802b1e2c00a8f470ae9008e1d5803f0a7e04342188023002a15ac33280b0821b165c01f81090b1e0ea408687b70c46083c200410d8b3a165c01f868b0a7e042c2bc8561032a08044e189cb137e245c4bf867708a60432100c3a9020d063620684550319041e0498400807f042c4a38965021600fc1d48401020e06744958903214225da086c0c31dfd00fe2ce85970d16163c2bb803f0cce11e415889c3139605ec33b8e1b0ae900fe2b9856d089e16742cb868b040215d40bd810d007e0ac44b2817b0ae10ac60f984791386272c850897e840315dc2ce85970d16080423c89c307c2272a100c59d0b2e1a2c4b28577040227bc4eb863d1c2908062bb83e082130ea43ea840507fe042448183a90faa0ffc20284c109c615d43c581710402067c4a0896512ee486c4b842018faa13042ce858f07520ffc23c84050aee15b427185750f16199c2cb85730d16001c1a08331067a0424085801d0b42008c06984810402174c12082b10fb20ae438a87810b89138e227807102f624ac2ad80c309c60ddc4bb47d58216251a260c3a909060ffa242c7150f01080622789c713d6275424284c10401174e2e989d30c86263a2e9c63d0c7e26322e2c44f0b3a163c3338597003a008c242868b01a612042b8891f130a27a40618d290ec234ba2b8c023003a034c1d583ad040213044c089d7018634d2260c63d13de2624206867706ee030c32b4481875234cc6f384451c1107ce23c8481122d05be2af84dc82270424248410b8216044c0b787d48227044c3658113079e17147e3416f841e07ca085c3e307d20f4c08981f3079e0ea41078de11bc640cc0b7810b0ba5044e0f981710ae21ff40f983a90226210480a83e902ca05ac8218f7b1e5608240ff84af1f6a493c260829d01720b2427c8ea290830ea41e983dd204e05940b581ff1ede3c948f0924e8ffb0ea496447d9875a3afa2b8c1f302d615c2260c3a913b213044ed47d587521f5480683ef20151f561ee83d9202d1d4e29f86c58abe15e20ddc5a905ea0bc40dd8bfc832b007401181948b8b04240f945b38bae43fa0f9c3a90ea61d742e283cf0b2e163c1ef83eb0b66188c3a686c51c7a401c1d99149202640440f9859d0b2e0ea44f0868b201d07ce36883eb07be0ea427684f311623efc0f98f9b005e16e48aa829f1e611b161d487530eba0f3c2c785970b66188c3ba90068b670ea43a985b30eba1b14803475d87be0fd41f5900c8ea716cc3ae87d50d8a1d4a3eac3a9200d1d4e1d487530fa70f4c1ee8e46838300ec0e0475d879e16cc2e2810d092117161d492e10b6617141e983df19de15d23a9ce430c030fa472745c58b660ea497085c519e615d22e2c5b307524b848e9857587560eb42e24571875a13b4274895f1d7e254a2b5c53d236105be1d583ad0ad615c429541138aea0ea4089860102de15dc1e98dee822715d41d481130aee0f4c6f8460187520eac1d686011f7a17162b9856d0a5515d61d483ab075a)) (q (ReplayFast.packedGroup 6 0x114000808d001217443c58073116e008e2fe8023257d01ce07c807b015200d40fa820d01020114000808d001217440d5911700e644ea07cc03503ea0834040804501520004046800905a21744177878b1392271438f839b0bfe26cc45a834d07161a4c42a82df01e741fc750407b806a07d41068081008a02a4000808d00120b3c16885d105de1e0c3c586d10e361c942ff8ca5194e22d43b883170d26336c70b8c6f05be091c1a68edd071501ce01a81f5041a020402280a90002023400482cf05a20bbc3c1878b00e6329c1cd8c6f069a0e2c42a885711ce01ec5ee826304ee305c65082190cea3364402407b842e18e4284880480e7174400387830e3e17fc45a88bb0d2643b416f867f043237dc6c58cd9005e06fc039807b069e0db2004c2c5000e35dc6cd8da3035216bc34e80f90b9613440048053116e36640198da701e644ec3138da10d8219f465040f38da21c6c3928da50ee23292046c0010152011401a820d03ea0204003878b011a362c6d1839b0b5e174402881dd10961d3434987c5116a1a5c268408d800202a40228035000e1e2c2e581c300a203cc425808d0d2601fc6c788b507361a743b58a150f8a1b046c441c38152000402281f51b3603e402781671ab503e60038d77005e172c34e90f909a103ce2e5800700a2212c34988b50456023403f8d8d0d3a025c50a8d88811b172c4258693116a1e2c2d784d103ba008e34b874d011900060b880a9008a00d410681f50102001c3c18cf919d6340c6748cd30736174434e85af09a210ec45b88b519ea43ac88b8693118203946718023014603cc07c800100ae06fc0398ce7044e360468381c303b2090c14186c11a0247dc67841c3869e00240d581d305a20a1c0e1825b0d09070e3148627053103e60038ce90ba2134445b9117004603cc03488b50d2616bc0f6884b04860b140198f571a0e447c0c78ce680671dac02c4023800e33a429385150f16337c01981bd00e6340411386c100450396126805503d902a610681c3006a0e6c3c580a906361f12054c20d1be600d40fa80811bfe001c6c28d9d008a00bc8a08d2f01f2149c28a86c11bfa09dc0548d15086a039420f822d144102a6293851501510116106804481031e2c1cd86b70f8a1d343b8876b02e20b1c04041c9800e16bc2d58d8c810307540eb8691048602040e48cf519f210f467141d5800e1e3c2f4868d0486011404081c91a0e33a46718ceb0b9a16bc02a81d4839307242d7802f03f622d40f7869305be366a0fdd2bf0bfe17346d341ef916a22ec34990ed05be01ec69241c9800e35dc6c68d8f05be3bb41154081800e36146f98d9d1c0634bc2ed805519fa038c0404045808a37cc1f881c382e233f2022c17107ea01120b1cdff0876378a040d13710d5016e0f781c8806b016c702820d0069016e02d82e11be2388426383dd0a46147426d8b1e80b70b846f883dd006a058c12f8da90386162402d8745058a0b6c220808080b70b846f8805b1c360f740038d910b9e00d428e8523098a137478c816905fa00bc685416387ba173c0038d910b5e1d343b385ff1c3e22dc45a91171d9e08a47d58d5502c635ca02dc2e11be20f742e780350f1a1474291805b1b5217ac19b88e305b207ec3b3874b1a16387c26291d1228622ca19bc0150f1a1e3c1708df100b636a478785eb035e0f742fa803505de14743c585231c42136c2638755193632643bb87030dc248a46168c971bb612ac257883f050e0c2c629405b87ba001c6c885af00b60cdc71091cb2286176219bc05b000e36441ee85cf0b5e179c0e1874d257e077445a82c51d9e0ef217ec0071b221e3c3c5886f10e6445c45d807309a2089c34b86990cd23852176c74d0ce1040e08180b685c30b84710851d06720cf42918ddb05fa35cc26f84cb079636a417682d318a60fa41f58e05040e342a17ec2e11c420bf48ac8e0485fb376c01a85cd0eaa13540b18d5485c300d417782e11c0a1fb4184868a85c317b4170881f1a150b866c08d73006a001c6c8802f009e0fd403e87e50d260b843a6825f00b236a4162925085c336046b980071b2200bc1fa804f00fa43b445d85af257e44546d44035800e364401a8e0505c20bf42ba8d0b0872445419b8df0887300d40038575042500d617082fd1b82001c6c884391c4200d470f829f0da216046ed4035802a10e471085751a16001c6c8802f0f1e1e342df84930b4a00d42f28df1238e36a2249c4391c4215d46858dc105c206bc6d482cb134e0fac6ed4439802a0b846e080071b221e3c3c68331067a178434586170eca0ecc2d28e1f05760a7c4cf42fd9b821d3421c868b0eb23882170c4d7087215d468584d71c0a21741708df1000e36446e0802f058a124c6ed83ed0796131419c878b067a054c6b982e70afa1cec3f48ca5194610ac89682fd0a0214cc94644d790ba06bc1708df101b237040038d910aea342c01785bf1c3e376c8aa881b04aa135a170c85d05c207e470242e1877221740038d910aea342c3c6851d06720cf429182e105ce0cdc3a688e285c3001c6c885751a16217417092dd066d217616280071b2215d46858339067a36a417282e31b0237c4739882521da2452345c78d22950ef62f3878d21861d2c26283bd07ba0ecc70245758aea083c70283e91bb515d63458575041e38122bac5751b81) (q (ReplayFast.packedGroup 6 0xa8e6a182c91a790a6e2cc81af0b461d0417442998186249a144cdcf0639097e19482e284b71c2c868424d8bc6460a125c45708ba29b20efc1df1e1109263ae86db048f1f4c7214245802e0034059422d82663842115c28b06060af2114c3691e6e3eb2111c55308b60eec226421984464af2073c64303b9018620684550fee1f7c073844900e2018210bd0871b0507ee2df90f483eb1a040f7c809072106360bb818c82af12840ab84de83db15447d641dd869a3ba20ecd0851b05075e09f891c810b022c042802683ab16b402882dd22f24afa0e9c03107ce01448e1402b809a00ac1f941cf867a1e2c198800705721c5205ac55f0169005600a928a839300549144155802a05520e1c01524c5052600a8148830b00549004163802a3ea2066c015019903fe00a8e0e81fb005432540f9802a1a1a07ac0150e7103c600a910c81cb00548d740d9802a46a2054c0150e11025e00a8f3e81030054424407b802a1692013c015004d00d61d185d48047010c8ab400984d209b43e4400180f600240118001006a020404b85af01b202a46d68dc50b9e3f1445b88b51176445c76790ed1d6a3eac48a8d4b1abe058467840a981b202a46d785cf0b5e0cfc7e284d519da22d46a481611d9e0f1a06cc78d0a3a148c3a688e325b502a62d7878d0a3a148c3b080f503ee036419f8deb015200ec2d7878d0f1643ac88b83b510c203fc0df84a5052e1c542e18de71e2e19043218ddf0d96327a06cc5af0f1a14743c5852319ea34144348fc5052e22dc8759117076a218407f84a50e2a19c42e187631a02136c6838643098e326a054c8b7239637b43b188e2812f001c293851d0a2a148c6bd8d7d067e07dc6744081a22a002203dc02300120fd41ee911503ee33d2004c0230bea00040038009042501ce2a788e511de41fc43d87b10d3a15a202cd0bd0f9900de370928c8013008c01a80070a4e145400486c10d9609dc1408059012e02a421a80371a1e01fc6c4841f163500de01a80090d8209dc14080970002008c02c816b01521adc03d85d10d2e16bc26888b7222e14542918007067a0cc415c83390f16059471782e315ee06fc9728081006e01cc6df40a9807a3ee203dc00700f5025e01a80010046002402c86b70d961b0434b8007012e01ee6ca8d771b42368c3b082d7116e445c75a807a812f001c04b8d8b1b12348c2d480e4812f174426888b7116a445c34980971a523ad47618d1f02c2348204bc5d109a222d434985af00aa03944258dbb1bee0b2c164843d1c3235ac6c08de880b31b2c96f40458fc20bc490f40338a3a148c02c839c8013008c00080350066059400440378ec612ec3384009806e00246ca8d5b0ec2011403dc16b1a8901163c58eb5053a0bfc40c838708561f1417d876300f5002601b85d1001205ac6a48007067a0cc415c85150f16148c6d684bb05da1352004c009008a05ac69f40458ec21e2c75a829d05fe20641c3842b0f8a0bec3b182cb1add00263b085af00ae06143c5800925bd00de0038d771af200dc0b28d58806f001c1648057115a35ea019c1650002008c01a80330bea018c3c5839f0f8a209c3be403380020ce419e82e3004607242fa80350f1a14743c5852309ba0e7c00487c50e9a1df43a585e725b24b4c2ff88b50d263b3c01b80331b5e3b0c6b140379b3200ce7d58d65087635aa011c033041e00cc01a8001004633b43638339067a07e401b8d05229217842f182e525c20ec201bcceb000e33a4676878f0f1a0cc419c833d0dc21d7c14f82bb008a341c3b4803725c230c2022c0150e320b2c172899b008a308a011c03303f2001c01180d90152025c6c640d9800e0fac6bd4097800e35dc02886b31af5008e0198035000207e401780970152008c01b80fd01b236fc0788da681b300bc011803701fa03643ac80f9053e233a07ecdbd1b4a03f470e403786720cf46c082e3006d03e66d280f51b2d03660178dbd1b2a01444d790eb227a36b2011c02f0f06008c06c8cd51b7a36c46d78d9525aa16e42ee807d0fce1f9488b8693037e3b34347884b087a0a6a06cc02f01b237ac6cc80f1a2aa205c45740d9805e014c48a87e70fca445c76791550bb2369470e8769075102a601980350d8e1e2c3b78288812f00d43c580a9006600d400086c70f160a2436385e3229207e43c7878d0ed2185c07888f5098a025c1f58dd51bae22c46cb40a98012075a04bcdad07d633b2046c76f2455020600380811af236341508d408103354414f82a31a9101ce03982c900f70b346d340739a7e42ec6af40458c1a45ca01bc7690d1500ce0038001006a00cc1098015000e361467e802f1b6a1e3c3c6878b035e00dc6b380450afa1f9c8759117001245546f98e0100e60364787816280e7001c6c285c31b9a47dc6fe404599fa008c1f88df2806f33f41258db51b9a001c6c290bb02be3532019c0071b0a00046da803506620cf40118df302d6059415c8d4d1ace0a7401b9115006500de6b3851d0a46073c6f184dd099230b2019c0371b39008e3c580098d9615dc1224001806a092401a8007015200042d785a90392025c6c44001800200d40fa820d01020114054808d00120144162800700e6008c45a88bb1d9e43b401991011b1d00ce02880070ed600cc3a284c51e3244046bf40238ba21e2c0114073815200d40fa820d0102) (ReplayFast.packedGroup 6 0x13cc4d841f384d20e541cf878b06b242e40d985450f4a0e640d7822d02d6059410782cd03e608ec3a6893905ae0a8c49b42d79b26351c6d9888f1b5508ee16685250b22168c8858712845b037411d92151a3906ce06e878b0b3e16440d9822d073e0d6411d83952172145c8c9866b0d8609bc90a8cdc845b08b416ac299224108b616b878b02f60b541368383045a42e41a389490a6224f494d897285ab252449682d5069624f216ac46b127a14c416a92a312e50b5e14c895a836705ac0b8807105320b3416d81b301da0b5c4e68471012626f216bc46b08ce024c4e041b3929224dc3fb8859053224b40d982d712b506ce06e81af0366069c49e8529246624e216bc23b04d2249c49885510d690b360d981ad22ed0a6614c82cd01ba034c136819d242a0b5c1768931018239c216ac36b06ce2662166c7bb0533067414c42c1927a259c49b895522de25ca14cc92712c225cc14c9082847705ec3c58316845b11ac23a89d083bf14cc0ee40e7861a0b32035d1910af100de18081de804b00dc012823b127225b403588ff01ce0ecc310894281cf039c04786ce81cf08b44a7831301ce24da035c2c112b60094035831312da08ec49c8037045a253c29b8365069a06cc0d6927503ba0e3c37088570576239c1ad892d05f60ed440e89610abe25243e08730858325b411d8939004a00dc116894f0a6e0d941a6838f0537216c43d8390845b1c641b2834d035a47a4035893712b60bc41c5885520fe4a7c4b9412388ea258201bc025047624e44b68387035a00dc8f4806b02461b8418d877b0efa1b1c3e4412380d6256c2998937016b0bc41a68d9f0f2900de4b980b512da253c29b8036816b25b44a78025047624e405a80e7126e0c4c3bd40e786ca0bc41a040b592da253c012823b12720d9405a82ef06260d0449b40b5929e00941c380b500d6039c4ad40b592da253c29b8025047624e41b281b3035a0aec1ad892d0246256c3e080b4824700944a783870ace039e3e4886d09e6250a05ac43312c1009611d893912ce02d4012871f12e502d611d85990b461d0a012c02501ce08ec49c896705ea25b41b281ad045a0a5c14d84a502660afc78e86e102463a7c44680b50a660eaa05ac4a5098a166400d895b09f63f5c05a429b92ce25b42c885a3129e1c341d8402581ce08ec49c896705ea166400d80250b4625543a38721053605741cd8926853708ec49c896705ea039c2cc85a30e8e25543909009070e060417687c6845b16442d1870f126e0ce480240e792da259c11d8939069a039c2c1885711ce0c4449b833907520b52073c96d047608b44ad853306da14cc4b38939036606b414d86e10dca253c09982c106b624b424c893906ca0f24073894885370d3414d83a8845b25b42c885a3045a14dc29c839d129e252438783bb82664862116c23b1272259c17a896d06ca0db411686e1075508b611683e1129d0db611d893912ce25b41a6893711320a6e47887e10b0508ee4b685910b460eec4b3829b12aa054c1de892706d20db4387893705ee0ce41e3895b04760eac1cec537129e05b4708423b92da0eec4b383bd124e0a6c4aa815306da24dc1e3895b035e06cc7bb8973126208ec1ce436d835e06cc0d6830323ca0ca41b643c78a660d3417b848111310ef64b683bb035e06cc294819d05de0c0c4ad8973126e14cc1b5833907550a6e1dd89670536249c0ce84ef12b50a6e1848557098a25b41dd834d077a0a6a1ddc96d035e0c341668955036614a44938557069a0eec1dec13706d23cdc0c443bb835e0ba438c919b12e50ed649c836512aa25b44a7853713220ef41da8ebd07750ef618d84eb12cd0eee4b6892d24ce4abc17d86e112c218743e08780876b24e44aa894f12da16642c885a312ce1c343a382f50e420ec63729004875314cc429439d834623fa16ac939126e256c4aa82d505d90e6e09d8f60814b0d4c31f846f01490df623d842e86db0ae4099917c867f1ec434d8568867325b43738966866f0f94889431786fa0d6485c42ffa0f23b6217dc96d0c7e24b2035c1a311fe0694035893d05f60bb217ec2f106390bee1b482e524d10bb60ce892685cb2154170d0851bc901ae0d1806b121e26940d2819d133a25ec16fc0c30ab6330a0f9c1af036607ca16ec30b1de90b5e75682d705b724b4053894885b311e42bc406b833a249c0d1806b11fd034e00980210162129c913406b926e1edc0ce806b05b2068c009801b0042034c16d8ead01620b5c4a48299125a029c73542db8f6e067403582d106d20b6c253892d16fa379216dc1a3003600843db819d01a624dc03582d905a2004c01282db026a25241b48177129e14d414c855b1bca103469384a91d390b6e2cf859103063c1c1af866a85b3068c47f830d05a20da41a48939213e483a16bc53f0e6211fc32c8fdc85a3069449e406b80d6249a0c6c093216901ae0d2818d034624dc0358ead127a0da413182d680d7069416781a505de06bc0d982e302ca006c01080d30b3e16640d781b1035a084c30e806b0505063649b82d1034a068c49e87b70652060c49b82f105b245ec49c837f12e6253c47f89311292255429a818c85b30d8c167837f05af25844b988ff205224c2168c2ef035e069416682cf927a0bc449c42cd82a6130a163c6fd211d0a8e0d781ad05460a746ab82c91ae9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f405d429385264762282c28f09fe1bfc18980e50e6e1dea1d3c3970ca6191c1d2c7370e6601ea1d1c62d21dd0c9633087a883d31d443ca4037806e25740f485310a5e14cc4a5895112de0c943d5831512c6160c49f432592d20c9449f81e90a5e254427c89450a6625bc298894b09de255c06c85b8864b07a4297895109f22514299896f0a62252c277895701b2258c282819b125225d41bb85d883d307a422f89010bce0a044b141e983d2255c4ba854d0ad2228487b85d5017a41fc1d383a50f0e3a843fc893302ee454449441e98a9a15a445090f70bca19cc2ea80bd20fe0e8c26285af064a05dc49489751d421d3c3d7893312761c64265814b1e9a07ac0f491071ac116be45085af12e9179e2f3867712e9179e22e85e68bd314c447d887b0b39179e1c9887f0bcb0e8c1d2854d088d177624c86fd097117661d183a50cee1ec447c87df08ba111a2eac3a3074a173e2a684488b73258c2c1c58312e916d6186886c8b0711742c145af874e0e943c385550ff110fe8b8843f13c916ae2af9132897703c425d45a589961f322c1c55907460e942c145a38fc2050a2cfc5ed058510562c584148b230a2c79e4037833a00dc49445758dc21e5c29ac6371c2500de4ba85910aea14d43dd87b70f7e0ddc1d280c30b0226e44f381951bca1e244cb90850e321c7c42a89ab02860dfc01b89a28b0319dc23086568a6b16044a585750b22129c1bb8de5210a215429a9207125d16669488de48b0316042c8c1a31201160e912867711051606061855d13ca203c3ef83a3074a1154224457d869a46fa2bac96f0a6a0d340d1855b1202030c84445578996466a16cc53d05b1154e04881728a7310440784535834a24fa294c5631e09149e1aa8f108a2b03140618b7e854703141b3845f0a9a0a8c3ed8391063e20c44504509819a065a26bc45114f11356220850710811346326807a8987186c23d840889671a94479917089574a748f244a9987a310c66086ed1999124e0618a8489031af4864444b86d60d34299838d0eb21d7c713929e88830dd422f8683079910e61b387da886b14c4465442b86964a6a1f9c89b0f910cfe42d887b10aa41fc1b5854f0a660cfc0ef43c5918a231c83f88e723e90ef67c28461217d058e2e1862d00f5004e0098162872f004c1de40858026021200ac0130029072600981c8872b004c1e24155802605520e1c013038505260098148830b004c0c240cd8026033218bc013062d03f600980fc81f3004c07c40f5802603d2078c01301e1039600980e481b3004c06c40a9802602a2040c013010101ee009807a804f004c01342d180ae458a13ec37d0a42442a130c545248d075e29881d386924a6a0d8c55f220d06be1b481dc80370d743894013802609f400d419f842e34da012c63f0049006e00d893c81a7117433d80c7054649ca00ec67b0039006e009819904ea09ac0e9893100360e3c42a90851b06249a012c45d0a663b9200dc36706d225e2009c013004a006c069826f1279034e21580d3003606bc0d883f3033e25840eb8911124624141ca826504c22424472849683af034c1f981d712c1067e0cd819e83af006c1318269131626ec2a7802082eb154401040d381a6075a00dc013004a24f4139801a81a7004c01282d0803723fc00d85a30b22167c2cc8175033e0e7c1ca839701a634e469d90b8833f004c012893c80370fcc00d893d033e256a00dc01b0857004c4b6401b87e610ac00d8973125a153c010827f12c1006e21a83f3003510d61f9839f127910ae0cd891087e7004c01240d58a660e42010c4751151006e4dd859f0b32006c01089930d2a035406290628027004c47f41638f720d640b143e78a8a1ea21f0c7b71e2900be2dc802f122a0a7c89f43c9917e234a173c73505260b9a1dec5430dfa1ed496086530c8e1e943bb832b0c0a16d403d43b58ef60ecc3c042f980620be21d8c3eb0d6505a6270816908090a961a482a486fb15041be41cf8f1a073a1d5c54f12050e760bd8f5e87370f7c3e943998b962ff21c5c53b0d890b1e2a182c682af158c0ab436d8a7638d21b1c35d09650d062df9298867319446db43178f161f420e1c78b03850a36262828c854b0d9415242fb85ea488a176c35319ad0b6e1a9900285af0dd484942d58626495a167c30d24b50b3614986de85130bdc14442a386ce1414283844b1072221418f8d6885330764450423b8f164972116c53924cd074e1a5892c835b16ec0e941238a9a1f6a069c0c5018625e2009c29901ba1e2c009835f01a642e413991e281a70e541b1801306be06c40d682d507060e0415182cd0246034c120863712c225cc498854f14d5034e16a838306c60e0416682a30246004c1af829901ba028c16b80d3244e1514332889b04760dec3eb87710d9e01c404980ed0fee2164116831d059e24da069c0dd01a50b5e14c80dd0f96034a166c27700250a8e14c89a913c607944d089b706920bc41c4885520fe0a8a160c0c124e506ce1a48200802703740098021016206ca151cea1132908ee3d387a90ede1f2a0d9c2990366256a0f9c16d097506ce22f892d059a08ec06e829903e6478c0d9878b06960a8c1c190b906ba15344b9836b20fa4a6c1c789610a5e21544a7907f0f5641b491682c0859b07cc49e42a392e624b43e78930847707cc16a422d936a) (ReplayFast.packedGroup 6 0x16c06489f713e215342b488ab0fc20bf44fc873b23e61d0441d471595c22c5c58a91990dbb43a406a466f8a5e2c3202dc56700b6069a2cfc0af0159166693685398e6e19ba14acb5f05ee2bca0abc7b5094d016e13b805a819f448c00c817280b7159c248845f019e05340ab926d0a52126443a85ed052a1f4c05d87cb0b1a0e0c72e862300b60fd482b4157819e31a42b380cf02ae1f2c253882e87670d7c288849f0f4a14e48774295829a158c5e3859f09b9055e22f92830fc64a0c41840cf88be159c24880cf093220240a68bc70a521cdc1d982c322a2016a067c0cf02ad061e665818709e631e45a188d51809061e59484d51805055e58484f31619033e067845f052a129c0ab8186852b033c22f8567092205340ab81870cca0fcc11a928882af05342b1817b04360e0c05d823b02ae20ec95686dd09b9055e88a80e70586165439b81570529061e66588410b322ca2067d2830ace12443e48847070602ec067871510761c647de8b290a9e0e440c3906c8e2b448c85685950b121cdc38a8776908f159c3e4845f2506016c420c4f315ce20fe0e98b429077063c27048399682226459f482f9996315c41788319652074c571472195021c82417c4710fc5209e32d92c0903b11ac35b4817829a1c9421743b38766415c1f49020901305343e4835f0b891c863908a7e8ff32a0c53e88d5146d1f965198a7111aa29b23f1cc6909f213cc61f81d3198d1f4e8f9874287e71d8c1f9432586be1bec192465786be182c3b787090f5102b632b80ad004d1f4622e845114e91efe1a484388f5f0da441d47a388d229723c6c55118d909961328bac8f071e0c6148c8d0dda31ea3c1cc7d18561b94613477988ea11ac63a47718bd617f451c476b8bd629d23b3ca7709ea29ca3a3d2ad0e83445407346a986d6228435488aa8b230c142c84739951a13d454147258a2243ea390ca8b0dda292a38dc33b19c11b2e331865100f5195e32b80268d8b1bfc44d405b8d22016c82e46b58ec61dac15e42ab800e0aaa30ac60b0c2a01ea284c3830a111a8624f84de8d370f041ff876909c1007e3c58563093249b429486f70a5617b43a1808123e6104c00f45c5a4da17143eb4685a36e0ce2337c4990392056232bc0971ea118ee7a987c88b8b198432783a48b33016c906457b995a13d465d410b82a6042a0a3c151028d14e633087128a170a4411d4425877213821bdc34d253509f62978531174109e624c85410af5099637686e51715051e0a38026847308e413c80f8847303e413284230ace0dec50186d1094e09f424782388847066c07c437b8da203e450187bd168e2d340cd90a1154108e6501823901ae3c0213ec6b50cae332207cc0f90da20dec13e87bb0cb211fc82d427d84fa280c36880f906f63ab4362850b0d36108c21285390b322e8a29ccead0d8a1a14550450b98e62e5c3428c84884b2f7c3428b68884732cc5db8bed014e11548de437d818619ba1bdcb47161e280c13e869b0d4219dc5a642c18186156c3408677212909f60ce80f981f22d12118c5c5084503e631d823105822c3c5018b4d084a1b4432c80f9169213d459c84f9163e0866917837d04fa4a9c29c40f98cb215143da92431e0e1e8437880f9043201ec30286cd089e142c1bd463b8462280c1338b4d084b191456942c1961e280c5a682c10e1e2cb4235837b88562aea160cb0f169a08c43688a0308be099c38782c106f64a6c2c2842486f7153c2b4929b114222ac212907f0fc24a7c18e87190d960bbc2b842c188be0b02118cb45168e1b445018b0f04622aec1a5907d169908c623a835f0462151425386650f961f5c1bd8b4d084a4a6c285c52f167110961a48ae884631c3c2f58b4c836f18ec0db823085831c3c56982c115410c8e1a590aa84670d2c23a8531014e190419187eb0a16109443e87e1105e08ca191c34b114622ac41587e1046708cc19192068467029c32082328e1f14c459647098cc2193c03d46ef869218b2022c8ab0692011236dc5ef0e951b463688b4a807f07b484288a10aa214c401f46d18da2069436d46df848a3d0236dc6d114060674587834d21562a82368c6d1168a2c3c501834d0a662d3422f929a80cf019c6fc46d1968a280c22f8a030336301c55086391699163e2c783908d9f14cc2b490e910391b2e5a48afd169907be0f781ec8473030c8ef4237846e08e41a246c5965a029c55d46b78aa21f8c0f646b588ea32ba342c45501861a12359c61d0ef11a86350908121362d322acc55916751a866f28aa08d370dac1b48bb68d1b22fc346400b8016205201bcea11699002e01b800a8d1b00dc44a468b806e4262343c21d02a90bb610a82ec8d0b3f344f2467d87fe17b46fa42a38cf60a8a33ac531085500961a980248caf11d42358cb08c970d44965464588be13521e4c64507921bba2bac5750f2918e6299856911424214340424f86ee05dc3c38dfb018208543c48719049d10362a78451081a360c0638683110118b61b5907b10c518a6253862b113517fe21381428bb30dac1a5907b1d410f1629985d8867f0cfc69b4073878a01cc35045fd88a21a0c90645eb88ba179e33b920c8bcb117445443a986e611740638846871b2154472838d0ebe0ea22ecc81d21d2167229ac6e10a6917561b492911b0516e614583010f4516be19f90ca8b07)) (q (ReplayFast.packedGroup 6 0x185c3c041278ace007c1dd81a7029a007c0fe835b0ace2f1c270849f02f21a4419c8655077e049c365807b039a3d3c2cf914c82f32f1c24f814d09c20c4c36287c90ef61dfc38185e300f61a4419c40298052159c190402984ee00a209ec45114f501e62f685e1080d00a60bc856700ce123c19987d10ace069c00f814d03fa158c284812f0052060403384c5258a3cb47c0865502220f3c0458e5d009e04f403c433382f2019c06487670ee21ce204bd23b06b64a8428884dd07823d3c04b82ab19fd097619992310d6905e613b8567003e0c4c0d3814d03fa158c03384c502f20e0c28480bb091e1f4409788330dfe1f2412e82571ff63e04796905d24e23f6a0bcc567091e019c06487d10d220e841d1817920ba1dc454481938cf628f20bcc567003e0c4c0d3828f029a07f48f1835b0f921e2c37f883302f202ec7a4869b012e0d1420c87370e12064a20cc725062d0e8e3fc84f30fc90e863b58a7a82f3159c3e486ff06260ccc0bc406d8932136c036913286430c840d3429589320a52033c567034e019c190c499003e0a560a68bc70a5246ec049887483271c6c67f411f86d60d945c940b58bc61382033c567034e047c00f80b504ce0a540c9878b064214bc1c888a1115641fc3f0806686432d0c3228ad083274a0c1c888a31156239c3f08192852b099c3629283052902d608f8567016a1f2c25392830722228c45588e70fc20c841d08b610bd62d621d0c44b09a62d0a190cb570bd62d7a05ac01f016a047c22f86c5250606e61c888a50fee14e205ac0b5037213d459e82a315a106e65ab82a315b102d608f801f0d8a4a0c1c888ab0fc20c842f580b4823f159c0d3844d19960e4408f826719960e4422688ab0fc2228c47388a120fe007c0c9878b00cf0c741ad82ef00ce0e8c322929f15b21c7c564419383262d7427a8b40832734dc4298ad90dca2b4208fc56311561f8422f801f052e089c2b3848f08320e841c18f950f9605342848f810052072c097807f1e5a044408f8193103606e21d0c56708be123c20c801f06b60c7417783a100cf353c1c0806723e50e862c082a3074116065ab82f5160111362b381a7003e332c1c888a50fee117c22685850a72332c14ac39111561f8405a8645052911361c888a50fee117c00f844d0a730e0c0fe8313029a02ec06680bd025e48140b9444d889a135656b85eb15b91136220840b85462d6a1d1cb5f05ea2c1a1d0cad905ea2b22190cb591a6e2b5a18bc6570ef90a5605a90cb15b502d656e8d3716c100562a2801480b71b9493a401f803e27ec2b381a7052a016c18b801f016a28241908a0b074222ac3f0814314190e862a680c90726167450380d913fd0c862a680c911320c84477811d10f648641d040b5852a153418b8499003e032429c91b9141627e405a82fd0dc2216c908887b074316744ff4317803e0c5c192ca0909ea280218bc567034e016c14a801f019228342f58a070c360c5c133815713ea17f44ff43178192280450685eb140e282c3768065016a113c22889f9029a27fc39d82350cba205a14ac9f7003f016c00f8325052a2a6418b8715089a159c29883a316150c5e18b88a1210a1a0458c4317872203542988b1724c22c2a14ac54d08be158c0bd805b064a126418b801f0ace0e8458a87150f16150c295840b16320e8c58585310b3a228483f90f714ae0a5457a43a3a422036431584a68743153422f8539162e0e8406a83511146239c3ca86e124222c2c9658b13163213541d14325803e0c945868a990a5e11360fa8b18864b0c9400f8449961a13d458a4325803e0c5c2a6845f00b62c3429783911142228c83f90f711ce210c58b832515ea2c6440684d516260e8e1338aca862f007c5704295a3e6056c05e85df0a51007e22f8567034e158c0bd844d0ace160414a849908921e2c1af85430a5605342f98bc70bda0c5c3e5865b04ce007c3d4431787460c5a224c4990a9a17cc5e383b90bda1c642c191f3017a1714283853308922d745b085a3110917161c888a1114641fc473929f16c222645af45838e324914908928507222284455907f0fc24a7c17e8b06876714c457c42958b0211341d985830a5e0e4445587e1052a13540a1826715b10a5614a831c8b072d0c26a826715a10ece22685810b06159c3e583b3094e332c5e383910e32228483f929f16be13d45a14583a5060e4445188ab11ce1f8441c884316ba050c5b045818ac605ec2268aef0b8a2bc43c585dd15ce12642a1852b08162bcc1b584d5158e0e0c1338af315da160c2c045df8772173a2eec52f0bbd171606a88ab0fc2112c579444d88be159c22681a68a730d7c0a685c4889b1f4c1a4805b089a14b429783a10a72135483e85dd15a2099c59e45398bba2d0a1d0c52d0ac605ec941928509324844342853907420722226c05b0fa615341c888a1115641fc87b87e105fa1f8c1928b0706d613547c28ac904ce2c02192c73b070247cc0ad91b922da02f411a8725093e0ee41df91dd064a1134384807b067619cc31a47e38fc6074c5b047e3872222ac3f082fd1146239c450907f108620fc24c91b9160e0dac7c280650c362c023e9c5df0a5a14cc2978af10bba2b9a2efc391114241fc579836b09aa3e14563826715d9016e02d89fb00b6177c3a0c45713f9177e2b38eb700b61d042ef8a088e83) (ReplayFast.packedGroup 6 0x8044fa834d0472152c299845d087108061a685330472152c23a820108720d922b8ca0b05462b6a1e4c3c915b616bc56e43c9a5020d9c1c7885520fe23645b0853308662b12079c0f30791087e1ad831302f60e04145857121ba087c07a43c9855627d21b2c36515910aae56d8add03bf117c1bd40f381e608e415581df149a2924527823906ce14cc93a919b0dc213b438c872b148616d451f41df8e9a089c1b387fd0a66200493a81df089e11ac370863709ce0f246208e1318750aae2d88a070b6203cc5058a0d01920d9c189823924ea466c27686e10e321cac155886d14a50f261a6854b071e49d40ef83c910a916c607985b104710f2683f83c88b63152c11383670e9a0bb42998d37100249d40ef885508d6139c83f882d079316c48cd87b10e460f22176c64516c103ce17680f28e230e3c42a84e720fe2a0c3a78a5481e70d9c514838f141a03cc42a42ed85da2bb41c387110b42215483f836715e22bcc299927506f64a7c37084710e322b8c18d886c85db191440682ec905f11ac2738cac85db4a042d0885710562d8456282ed166d20363228367101a1b44416cb61102f117c400480da502168442d887b04f24a0c1c84809869618b23fec64518951fe63da87e58a8a1f5225dc54109751f8e186817282bb0044006815c86ff213c1b0834480531f8c014837e8fc70f8c1f783f11c8d1f4e752807e8fa30cd419d830905c51ea63a292450bda14a2148c27505021ea212fc32b04bd046e148812b02351ea60d08b11169e3a6491a4779a522062200ac65f002908be10a863b105a08ba158c0f105610aee3da82ba8e870c34960877924911ace1b5926e825304a409780268d0f0c6c869450b98c2311a0e5c1cb004d0bfe8c3834905ee0bfa27fc0e521dd0dfe80b83eb1ca5086e10d837f0a15091e3ae8246860b117453542bb8dfe13fc18286530c8e03d435942ab86b605ec1c0830505163fe491082bb043e437415580f50d0d0c0618091e484771534213859c82f311440bc421d84421d0a0aac28b070205ec11d821d06b6087c0aa46898f6a227a343c6870d111e8e2c3911882ab0c1437f90dd244203d40aa915c8ef3194c32380f4889718743bf41e9869a0dac225838d10ae41fc47381e9253d1dde22f842a8ee319dc8b2476b8f721f523b3c3650fb5056e0ad88de8d9f11ac367474386fe3c4239cc34d15511cd633d80248e3711a42358a388c87190c668471588ba2e92384c0a715211b2e8228a928d6b360c555469b95ae1a0c5ad45918a9a1672209c45f08250e761ce85908bfb14c42fe459d8a621672125c45f04950ace22f87d085570acc1554685826212fa282c7b50a0917962a685e48a4f0de429344818b7a120208fc369023d08e600f823885271cd414941fb8eca07ea0ddc5cb03750cde2d68336805b0fa4016466386ce0dac1b48b848cbb0d3459a413d88be04f232dc45d1625195e2988ace8ca30d9c32846558c7a077a0bcc37302f1194632181de8c770d9c903462b95ae489456e45f3814e47aa1d3c3a725810dee299837a8bbf2fc431e8bf68827114452e43ed851e1c0c03d422588260892033d28100ce1c420eac3ed03a9177622889fe8b8b051c03484dc8b4707c40b9459f832a27d22c8ca3d018e28622c6c5e309b5160e0638a3a88df14c412e427388de235200fc273003d16063f88a3c8a732a242348a7a880f101c2704523818a030c5c0450f8c2601ea269d08316bd12160f58418889b14c40fa44438dd22eba158c49905610efe1df85e109c111062c690c688331cfc1744407893e1d0a1f9c64515e50f0e2f69244859b127c16643a3a22a21d417443a18a22143c392887509b90b3639e82cc873b030c0628b8483831dfc0e087808673456426d43338a9e154455542998a1e146c21b4169877e05a43bf41cd9d9612120e0c5c7074906e61d2877e812f11d42358c1880cf0d4458b402987ea0fa4722401f8ace069c00f82950052112403382670052007c04b80c914c2299422e86770fe21ff4509859114a1025e0dc841700ce025c00f8297044e159c0d3838303fa0c4c19080bb039604bc93e808b0226117c8108f2d00fe12bc0e041b980ce00a400f856719961de40dc81a680cf09dc0334179818e1e32033c567003e019c3488339034e07340bc40678052332c0338a3114c2299452e825d88d22352033c01f051e025c12e86ff0faa019c288850f0e6e110c3bb83bf078642b204bc09704ce0a62190c563029a142214cc5670f96007c3e486ff0f16025c433856307063e54189814d1066142204bc277012d09760148b1925061104565406187220184452425b85320e4a0c3c54304b5025e2b387cb0052025c5308a310192007c2b38a650f92235436287a2812f159c3e5801f0ace07f40d3814d0ac6478c1ad828f06261f2436286ff030e106424787370ed21c2412e80bb1e92025a0c3c029003e159c3e486c50ef215ac0c342a98a22345a093c36506ce28ba057c41322d1019e38484fe8053159c0d381270706007c10d835b029a07f42b18509039600a405791e31c0e090436586630ca219941dd806705520e9419242a98436007c1ad814d03fa158c28481cb001a159c5e384e10c76148c1df90ad073a19543bb82a90efd049e13b80670ace007c01483bb024e1a4419c8325039b0c4c1f983a50e06))) (q (q (ReplayFast.packedGroup 6 0xea2206c85520fe3a8442a90850d690ea631d8a90860b007c5b6885520fe3a84555428f95420eec954427984f608e210bc533155105560aa8b4702aa10cc10b870f165a11a446a8b4c842f05541d4843301aa085c06985530aa20d7437f83e7190a18dc1824217842e2ed42998b971a6e216c43d8392842f2e5c3628b69180e20245db4155886603540aa8217154a2cc42068b5a842f035421983a902aa2c4c5528279042e34dc5ac4279851e0d7437f83e70cbe193403d83a5062609e43be827d0c1613cc0ca8ca084fb06546624155875210cc06a87b102aa034c13e83670ca909f638a818704fa10e238ac4690e2910e646a8aaa82ab034c13c843906ce0d7437f86c507ce153431b87dd17622dbc22e81548fbb0d9c3ee47b18866035454c87b10ff631dc12d47fb830e31c412d47b181aa10cc1d48a990f621fea416c19516311fee13c928304b5198e23a86b687530ea45a384330cc60ea40698b0e875310cc33187fb0752034c1b98b5916ae0d340ec838c84a3203c842883510aa09421d4cb1308660ea458b47fb8cc61fec4168b5709ea061c59e482d81a610ca3fdcb130cc610cc3d8c1870cde096a331c0d515420354219866315322a9421ccaa90a9a1174299834d0871195654e86551551198e06a8187255116be06a8a988aa70ea46414433958e077e2a980d50866077a2c2c28b05a913560d08238886710cc54981a10a6627d40fa8adc886710cc56d86ff0a0a0aac3f78ad309d22b32219ca9315ba2b5c155852f0fe10aae56d831515a1077e2a984d503be2b2c2c282ab050213542198aca855716bc1ad87910cc60aac14582d515a10aae1558a2e8cc708e488182ab147916be1da8281086716bc56e43b589ce08e20efc4d50a66154c18980d50ace1614565836903be1c141da828110cd0ed63c887c91dee0ed45e284331829077e3d8828109aa1614565866303be27d2331c5330ff628f22d8c12f02e516be2d78ad68b0b035454944d58aa603542d88adb0d8a195c54986630d8a195c2c284d48cc716144188c0a8b6320e406a882d15b6023c8dd8137030e0d8c33185b117f5198e5ba866316c520b606a855315262b6c3d8850505762b4c40bcadd22062b223d8cacb107613522d8d077210a21542d84663970a198c5bd8b7324121d3a2a9cad90aa606843d884ef04711ec606a882d155a1ec454985510f2227d43678acf09de0eec368455395b203544168817152614cc565836903d20d341c684f5210a41dc09b84ef09f22b4441c855304ee20fa2a9c1330606154c60b483f89ea0da4568883f15922ab417a8918902f2b6456b80d5105a2a4c2a884ef15960d349658817107f2b3c1dd8ad2905b035441f8adb105a210460e84e718360d8c610910317fd21062778ad2907f2e045c184ef09ea2dec0c38b78907714bc568483981aa219a213c4270fb120ce18181530e7e0ba42f884e08d9741fc3658adc90631fc4606482d830e205e3d88ad8901b117456b45b18fb22ab206ac5b101aa066c56547fd8a8a1daa3d8c4f515a11cd62ca90b08b6316c406a819b15c11c6e50589f30e6a281a2d8c1990b610c161828c808e2323643a78c4c8b6303540cd85b08b6b139c2778b3e8b6316c42da801f162a13bc58745b5963216844fd45b1963227ec2d0801f161e139c2b58b0c8b431f3c559418f8e3a2c0a096c18f025915c61ba88d91e962d5a1f9c8e70ae903560cc80d48793153c33c864111d508061ae82008247114409142fb8bb22b0a10fc0a1029103ce33d8cd081ab03540798ac684031c2c44f92030f9503ce07980d513e903ce06a80f30402087c11c84ef15b10bb62738ad0843f2b645568add08be0bec2158ac90a5e0d8c568420181aa03cc56c8adb04022b7206ac0d513ee03541f942018a6607a206ac21f01aa03cc10082ed070e13bc27a80f9030e288c2ec8a8285db289c2ec8a8c8403007c1c3820101f1087e10f823901e613bc3228b5e854714c4599421f81aa03cc10f82a309ea19145a142a3870e061c27780f8843f45fc10f425d89da2c9210fd28f043e0a6c2d0421f8a5e2cfa06ac0f301aa282c064838706ce282402d84ef01f20a54500420189de282206ac36701aa08e440b82ec81ab0d9c079838725020e3c42d887b01aa2d741c884ef250a4a0c1dd80f882ab0d2c29787da824f03545b040f381e6080411c82a304ba28b42c286c502aa032451a8127145e28f438d821e84bb0a8c10080f313ee161436280c9140e27fc12e8a0c8547080411c80f305462b1c2c286c502aa025c32b8c011592087c56e42a385460fcc1b382390b0a1b140aa8b5b1662117c5808531043d080610083c913ea27cc31d885520fe236450643c984020a8c5568ed315b90806079838704020f2451c8a2d0f6a141444f80f909ce28da1e4c20101e627dc1c38a0713e60aec3da85050696227c07c83670e21087e3958632840303cc1008ac706261bfc56b8aad0ff21ed48fe8add0cae303c215420181e60fcc1c3821f01f20f2429687d50f6a08021e4c3c9157e1ddc5ad43c98a961bfc189836705761fe43da91fd252e15a43ed88a1069641fc1b2cac50e9e2ac210fc505040319145ad40f381e6080410f823913ee2b1c23a836710022bc210fc0f30402087c50e8a4d145a125c853863a843f03cc10082a3158d08061e4821f0ae2) (ReplayFast.packedGroup 6 0x2408c8122851b0a5c187831109820d8c00481df06e604cc091854b09de0a340c4881111f615c45af4311852e00242da8122860b13bc55342b595522a9401089f0854f023c8dd400984d60022146c137246e0a3214ac5df17c9092e27391031795091e5f584e717d908765e984e717a907ae55c8abf0a5e1fc456241e99756139c5d941cf967a3b4c5a141c78fe22c620c7c5e5140d0026004856704d2069a0a4c1f5158904f659e80211681047e08f838e825f139c55c41298b2e2c0a08cc4ef158104162998ac281971c2493f8b648083117c061878c805f0a2c0a78129002b05fc10e400983323cd4188800902d601040cd8015005e4a1400481650126022409780cb010644a407c856709161c140f58fbd09ce2c72065c0f90ace122c3e38745048e04f4209929709ae07a45374009862200bc2b38009231604bc06581050f021dec959861d099a122c159903d20be408472e80530761041600a81ea8197066c8c5812f01f20c4401780150ace1f1c0654009862200bc00a819b0ace071c0c787030dea1c1407c8547001205240f186211eba183403d81190c3a122c0af810482330c442b3927d02e6073c08c826d22b20acc2478631060905261888148838f0c4401781c7002a066c2b387c701f2032e13680ca838f05342d8812e820b0acc123402f820a0c4c00a81c7005e05ac020c203057d00be02083130ace07ac95987810ef618743f684cd0496124482f8e5d207a00bc102807e83d7159c00441c7820a0c4c00a819b0ace1bd4382818f01f213b42738b1d012618840f18149838e05220f1c21300120f220a4c38302f6001c15a910f056e05220c7c31303c504160cd8105231604bc689818e825f07f41904105802a066c08280f90a9a04bc7d9813309de087c0f5826d0ad2113c066824a843f14cc5ae41eb914241fc0f5412f802a04140cd818e820b0c441c18563029a02ec0fe82950642482c93b812f0112071c05482c309ca1444290849f0e1a170c90e8437020a084a0f5cb5f0e9e2c0a066d10b1112146495391ab02ca022c28440a9811605ca00ac78b06ba0054145814b0606053c6a78f77044207ac09480a8802b005437f918b06ba0a9c05b80cd0ace0a9c00a8345091e087c37f819b008203e419d84ed09ce29a21a2c6ff06261ed48fd433b8126436210fc2a7002a1bfc10f82b3252e1ed4959421f854e02dc00a86ff2316066c02080f906ba139c1a280cd9f6615fc09982d5019a1424289833b043d0d162a58ccb0ad2228483f8afb0e9e2d0a153c0150dfe066c02080f90ad60ab422f80150dfe0d741f3856b0c6e480c0cd804101f2139c1538b3d21ce2d0a153c66f18fe0a9c63c42ad89ce2802020c3130ac605340fe8509025e010415f401584da00520f1c3830ac6053405d81fd0a1204bc044927c831f16d407c40158336159c3e5818f01f20c4400a80cb8e8a159c159848f20c2032c8c084c7207900561ae85450f4a1be400a87a70c9a01ec0f18311113e1e2c1c1817b0ace0e6c065824b01260af48468213056e0ab40a4c345044205240b940cb8e8a41847ed8ffb0596032a1cdc6f9002a193403d81e30a8a0c443c584910852024c15e811904260adc0b942479f02132c830418f8ac605340fe8509025e0c4404481728197063c58340ab9686440c57d40a18442032c20880ab014100562c4858b002904b6123875d07361802066c12d01990f2636d877e8777117c50540b1816210da15ec60f0c3201ea08cc17b023102a61c1817b22d602a415e43a9880e1372182d03d1e02111482e427d84423d420f7cbab092e2d9a0aac3670c76155c7d7412383de048c26a80d5086605545508b47106e2aea0aac12302aa09f406a843304f6068400f830509821414954427d8866055429881790246055421980d50342007c13e430593e22a444618aa884fb2a445558aa506ea0f22139c9ff1662235c59b415582aa07be13f812282ab048c0d08154830f06545ad415582aa10cc13981ef250a061c66541ef83de096c53a42738866055413e83bb003e09ca13ec12302aa10cc00f87fd030e0c141d484f504b609f21d4c25b150a333c3e78bee871b13d4504428f9416198c5ac4273a50607bc38d4155824610cc06a81548453457c03d415583420552100cbbd178609cc5ce415593e219145554123824610cc06a815504f62a820aac12304022cb2091c20102aa10cc06a8123071a0a3c13c82290502007a114c50504510e36147827b15310a3e54e81d9832a2cda091c1230866076413dc53102f10766091827b086608040aa828f04ee1974219837303b2215431d8be3071a2f82147c187032a15ea13dc2010892061c63b8123161605e4219412381aa10cc10085af051e09ec5d483a9069a0d9c09143a98402035454e428f955209ee0c38ba704f317f4555420182aa080414080f884030a3c10081550ff209ec219827904530a042a892810452067c0ca8a8e851f10cc416827a84030a3c13d81550866080413c83bb1b064a041b9908510aa18ec1d4838d15810ea65f484f517e508062b3820104f206546c1908510aa18ec5fa84f517d50c16297819516850a3e13d843307760a3c27a8195191d0a3e0ca8c7e84f7055421980d5051e09ec5cb87f9176a34dc42a907f1d422eda13dc15501aa0a3c06a843315321fe4182840d04f6)) (q (ReplayFast.packedGroup 6 0x3a32055ca0d13ee27ec8b78a0881172b145ad802116c1003e0cd819900120044007803d01162bb45ab916f1625022e00492871da62abc8b78ac0807b13bc5af4011828a03541258349045e0e3c42a907f0156102c56e400f8ace04640cc8011033603fc0a5811b061a003c0a2845f03c6142428c803d16260dac40082a716b100f62a581c9007a04142f58ab2807b00847698b16801f1504007800d026212ec0b98521007a022c08984308393072408c41e3833605142a58ac516b600845b081c98dfa1a14284851902b105165068a0713e63b4c4fd41298bda460a07fcb0715622c047698af4804b024c3108213117a1012008c0110012066c01284ef16be062458a40b19efe132481d4025858a2bcc557820115c20dc490440118336066408c84a5051e0044012824b069204a4205815a802304640cd82c5098a00242b382d50f920d8414d86f30e02004407f811901621424095849d221502c60cd8383058a066408c817b00121464885851d0a360d842a0811506fe45ac1108669016103fe8d186f3070605ec0a2816702ca1b648b581c90c1a078a008c1190e021bcc1c18541033205ec0048567001e004400681310db212ec8f6916b0a4203fc334914d085e00f42488615080a17b4551429b82321a1414d82db02b2046216ac1190dfa1a1414d82d505b7146424e850885ab0464153c6fd02b10a6e0af84be8497092c4fd402595ba2ab456b834f0cee04a401282ab15950a3e00489f715e62abc576837120e218dc31f8af1062a1f5c570834720f90a3604884c2850b1a0c33b8a38849f117451c421f83362aca0f7c30902e5046608c819915722d0c50081ef03362c341b5920710aa216c83f90f710f64a7c38c821f029a28041c180bb017a117c1c88507048f10942e741ef823207bc0cd8b0c83df046459c8b430332280455c800915ce0dac0c4920715f6215483f929f03de087e3e78ad083df052c38c821e823307bc08c8199048e066c125cb190b422b2a123c19b13f507be08c822f01aa0d2429781990a9a07bc0ad422f86ce0dac56e41ef88be1f6a0adca0d13e617644fa41198332066c27380f9029a07bc08c821f0e76112208cc19903360024297811902b627cc562845f03a5087e18491a082b700240cc852f0336139c07c811903de153410f852f0eee05340ad885520fe41b427a87190bf628220adc14302b6282210fca0d072222ac3f0831d05ee056c5af41ef801214bc0cd8119030207bc57a90e313f60dc422f83cd0cee09b458941ef8a5e00240f789f315620a6c17e41ef8a9a053429781ef10aa215c42d907f11ce21ec4218569077608748368719046a15a422783911da6167450389ff0cb24a2210ec45f1419046608c8ae083d30d9410081e90439046608c8aae843b2c643a78af484032bcc3a78ade83df04640f4c2fd075a2c1a08ccaf3023210aa0c4c74f20f20bf201bc54d15a62cb42f4803682ab2c3c5698b4d0bb22aea097ca0b0f9e2b6a094c2f10d65046622f89f681573a84315407388ba19dc259400980e614b40558119052e0024091854b01aa077c10b876b0faa1ed45488a9915562024552407383120a0414b80090246077c06a80ab025204bc0f484ed02320c4c2b387c900e61c143bd92b30e322e540aa820083d30a5c004812309ce04bc09480ab023203540ef8a9f23d233dc0da8637045e2a620c4c29700120354097886682ab466c5cf412f834204ba039c4c509ce07a45d88baf03de18fc33c837506a601ca097c297001204a405581230a96035410f827f056904a60558297025102ae0c48119015615ac94140ab825e062414b800903be0dcc091854b0156139c10e8353048e3e4c0aa865103ba49d42278b430a6a2cda123c297001220b40ef421d852e00240ef8b6105f62c5a055c12f03120a5c08c83130012048c0ef835501560a2c1bc82d509ce06845a08b4314020d4c12740ab84fe0a5c004812309ce0d5409781890232077c05591e905aa06d414281a1042a0dcc0bb828f0f0a0d4c1938805101620a46968f6b05b62962097c24b03120a5c00481df0232048c2a584c501aa159c09784ed09ce0a3418985670f92087494082470e0a3bdc5ed8bd9067e2f72123c2470c5a2f9a10ec21d17a21c14959412f85160a5c08c800902460d5416a812e84970a5c00480d50ace0c14125828d8502069a125c30503120a5c08c83130012048c0ef85670f92092c146870509da0a9c3bd92b3026e1c645e48bdc860b09fc14b80090246077c0d0828d851a440c50f909117990a36515866317e1062608c82970012048c0c486890576139c0554189860a087c14b80090246152c0ef84e703120d8c5a18b3d10122c320c4c2970012048c10f830509ce0a3414b800903be0dcc091854b01560a9c09b8189210a204442a88fb0c761c4458c430f9952218c6564305852e002409184e722fe2ae2125c4c50496091a146c297001220e410fc29702320c4c0048123098a1dac28b87fd0f72229c37f878b0ef61e0430b861d0b0e19ac2cd862f0a4e1d2a08cc119052e002409180d5060904a600480d51521046614b8009024613bc10f812903be0464146819f16290a3627785d51919087e0d08129052e002409181df09de087c1b98041141104a614b800903be0c440918363051a13bc08c92870c7604a442a4119852e) (q (ReplayFast.packedGroup 6 0x7d45b041598c361f0c23d86cd04de1a520aac01302aa05642a8852f03ea022a0acc0ff02aa283429787f1140d055607f8013001e036e19982b48027004c04bc27f0045004e27a80970a5e036c00981f516bd036e007801301b504ae27a8aee812f03fc1c68013822614bc07f8023063204ac0ac815b02aa05a42358179002609cc04b417989ce2d1a0b4c6b715ad056e01184750a5e198c3dc90d504d21c648ed8adc80271ee41ac801324861e9c326860b0371056607f81130256003c55280230a5e003c1348a9311ae2aaa095ca07001e27c42a8852f025615a4227833a82ab09a4011412ba572228208dc0ff0649044e00780ff09e614bc4fe8a9b03ea2ca207fc1a10045016602c879481d32b9c57980591c51028623580a70c82028407680e9036e013417c40d3916a0e62063c73702d1028623482310fd502462a8863880f318fc65e407386ee030c22f8de507221e2440785070e321f7c123400b807206a400580b880cb0ddc1b98c0c808b413c80b84211d11008e0078567034e003c0118073153220b45654037a10a41fc21f402380e6003c05080230226159c01b8091090e011430d8079018e04d4942817908a22b740328ada818f003c0954045801e034c2a88009018e04d4022853102f216442ff8ad880f3150c1cb87b525820e9c8ea80790306194c3238565220e0cbc966839481a72a7413c8a92806f01cc050800f001200dc03392850a9a046c09a80d308c63e4a01bc073001e02840118113006e00242a680ff018e065464a413583b22b3a022c195086500de3da83a70e8600dc022881704f60762095c54d02372a4454e83c5155103fe54a8a9d15562a9c11d8142808b003c2a68009008a2a52069cacd033e2c9a050c0a100e6008c069811281b304d421940d38aa20024069828d018e03fc2198ad9078e45bc56d80d902a9034e0698c9501ff00242a88195018f2b745798b5f018e0a22069c7ab01a603fc55a85d9159903fe069800900ce13b40aa8747032a15445648adb0d52115c88240d395ba2ca45b0853302550286039800f15222a4c2ec8aaa80e709c40114045953613b427c845715422a9c1d38747042e2a5c02285688047034c58980d31566008c07f80d3106e2b2a011c0ff01a6044c0078b13163201cc0118b0a80e714c43f8402381422c6458985510cb6008c3f8867711f2141c8b287df088e1324587815916120f7403940ff8236034e07f826b01a62b5c2ea8abe81a709ac07f815b01a62ab20adc7d910aa0d2c2a8800f210a1b2c31686b482b3024423e921908020f04078414d86d62aaa09acad322de2b62098c00f152104ae1b980c708ae1e32089c2810225046e0078a988233421483f85a52151044e089800f0cde2a640e38b1282270a0408981eb039e044c21385510a5e15a4135880d0726061a089c28101ff003c5488aa51da62aaa066caed1f0a2bca055c13502fa3042011cb191626411454c40119dae2822007c19b0232003c0cc80f90ac6053489980230022033407f845f250a1c642a780090ad249e408988a30e76239c58a8ab3015646640c44113a4f218cc1b88af481ff008c0cc85dd00460464007819901f203342b1814d22661c64008928524f227ea066c119001e066407c80cd074e0b1c098812b06420a0a008c19b0332008c00780f9023203fc0088113019b158c0a69133093213740bd878b0a8645a406691f300d2027c15840cd8ac6053489984990a861ea425c4011804603fc0898199001e03e40a681190ac60e9c1638131025614240084023833604640cc800f019a150400480f90ac6053424c84dd2266046c8f980692216484425d802303863de42088bb882370464007819901f2158c0a69133093203343d48158819b108c2a0817b0ac6053424c84dd226616643c7840f22d102ae22f80ab184a078461540ab88560dec2988c38801f003c22f819901561774007c00f01562adc56285310336002455781d31565003e0cd800f01560024066803d250e45bc151842a801f066c055800f0a96046400480cd0236056c94281890d9e2cdc2158b0a83132c5c2158b6082b70d3c2a583970f6a1c643a1815b03122c2c57a853120e906260c483b30855056e59b8b19160e14c43b3411b8332072450640cd95ca2b8433a8af281570334055800f158a117c0048aaf0232087c8b78ac10f560dec56140cd833602ac22f800f0232046c0ad80cd0a6613bc2158b14819b056c08c800f0012033408d9287033204648b78b5d0cb2086412e415b823206640078009019a046c0ad8533085609b4125415b82321eac0cc8b1706d606249038b0510aa052c1c0830d20fe0b9c94f871909da131c26582e9164e11ec10c86491ee1046e58c803d0f562d84400826d045d03365798ae106d6481c400885515e241fc3d583ab15dd02ae0cc89f3001e075c0f180ff033606642628119001227ec055818913f2052c08d815b089e1d04261816b0199078e0cc800913ed075e07f819b039300240cc854b019215a445587e1114241fc4fd80ab03d249e431d830d02961c648d089f481ff0664506400f801e06641598567091e02dc0c0819b0392078c07f81d7166219d455f41d780123b4c55781d7156d078e8718ac516b608cc59b41c9833606640a24113958a2cdc0f08b6081ff2c2c5598b130c82029c33b8e8b0f46) (ReplayFast.packedGroup 6 0x1efa009c0410012035400780730116004c5b0823924c200f2009c3670472152c00f8013141a06cc0608cbf02ae2d82020c00901aa01cc020800f0472152c045836709de03fc08287bf036611ac65e8cbb104e32e2082c073141903fe2a5804100e6283441787be81b7066c004408ba1c20022020c531166d00260398008807f113c1f94037904e003a017d1b5034d004e2978b428013022c004801315561914549401393e20026009803700820dcc004802f03da204447d8b5b1e9600fc2b58b56807f139c59e402f940e002600980370082002484886630d4614bc01f80fe80130104004835b005e283488184ef13f21614504402f855a0102009c01315ae036c850802e81b72b74009c02f0c8a004c5ad40c1998a0ed40934013805e004c33186a30a5e036c01fc4ef1686003c5b0926116bd00be0178a3901921602017c1951512032412d4013805e004c56e803f2142306201fc10515a610d408c88a0802704140f6803f0182202c40888e711f604343c885330d461b4435b8cb9186e273c3c4917106a2004c39187290cfe1e543cb86eb0d1a0d0a086c1ed102223ec060803f0aa203fc8488789196e32c438c872b0e3a139c276800f18ba32d41878c9306be0c340c186fd0a863e7418b40ff807e2cda017c551005e03fc2198a390c9628d207fc9ff005e1544086846f01fd043653d8a4f0c962a22017c9f5021a0414501811b023a048c0178315141a03fc23784e714e5048e2a8812314f629143778a748247003c1af810514061544298812308de440c524834909ce3e4c53e85d30fae1bf43278a590cc203d416e4123949e14e43df411d951a2a142378a7682372a3c543846f14f1043608291c0805f29945308a5d08de28c200ac35b06060054017828b1f46053c0e54105803e003a07fcb31140e2b5c01f8aa481b708e400740d9a41e42dc62840c7a4763ee444840a5a36605ca050c30d01ea1dfa04bc0d9159502461b78369189d022e13b800e80e709d400740658c16031a017c303005d0186003823680b70da4032405982fa086a009c2270025010614b8122806f0a5c0ef40238a6e016a010c6770779003e00780230026008407f8ac500b200dc0ca826f143500de1bb8037008101665628377006e010408d40378a622ada007c00f00262a42010c0130042041407f89f30026003c0a48a908043004c01180ff13e646d455f800f15224284562401380b203fc03080130aa2008436780db166d00862a883c513fd004e009802100e611ec03083530a6615d4477887b11ca03fc02c85510ad200dc10e406181fe01cc011809100c2022c5b04061804201cc01180130a861ef48c9864706b21e9438386f700f6181c07f8059012e0184134844d026901862a88b370a62029c0618060812f2834137859e812303fc0398023236a2d848da808b84de04ba039c05900e603fc0458a0701b62d6a045c49711ca41fc0ba92b680e70164011807316b22d840d090a1141501ce0048013094a016401083cf01fe01cc0458091140e1134598409180e603fc0098009094a016401083cf012e022e2a88a0d15e62d6c59b87eb1146229441587f7014101ce07f808b00b202440528a0716ae13bc0618681168e1e24842871f11422c040a98072814b024407f8059012f428406487f08123004c011835901fe150c0458059001228345af8af316b60d3c41b8add01222d3424c9219242207cc08e815f0dc2025c5838485010219341cf90ee812f0bcc143883d241d024601e808b80460c6400983150042016404b808b0fde224c3708719012214cc95788e5210a41fc0f687cd04de2b72045c059012e008c00983150aa2022c02c8097014a036e29981f4814b008c009831500b2036c04bc0ff00460c640098315004201640648a0b012e1fbc44986e10e324abc472907f02d1025e0118013062a03fc0c78a0a8043025c0104091a42e2d82010c0ff00b215440868021021a1e4407f80590aa2029450384710122022a086c02301fe01640868b2313fa2ca484882691599043607f8059021a13e45ab8b5f21422822086c0230026016407f8551062a282c04583151416036e8508b5880432c8c01089fc80b3025c0078aa5001e008c07f89f108ea0164555854f0126036c47c88fb0fbe232443d85690a0e19dc22386a50772043206dc54f10c609a4549405981fe003c06d8023001e004c54d831509f22a9a009c05900262ae202cc01300b203fc297814913e5049e01181a1002601640938ac50a5e07d2093c52f023728ac3f88a2480b304c4009c0590026008c0078009153e046c093812b25062cfc573858f168104ae8da8ccb165620741378ad080b3004c07f8023001e04ac5008a9f027a4a0c5a08b4306a61f0c18c809108e22c7402c91fc827b154409e405991261b8438c80588257004c011800f0f22046c09391b504de2a7c6658b2b103a0aaa093c0130236003c54f8b4321422cf208dc01301fe2802009c0130236049c0ad86dd1085049e004812a8237004c08d4113a12e1382009c11302aa008c3f780130f86002418c861b039a170c2c585890dc2224c38c852f01fe003c0ad83530f2a2394477907f10f6056405b817902f61f34093417ba4fe1c9c54e41798a5e0d4c3f786e10f2a239483f831911261c644f881698f9a28320adc0130a5e03fc0078a0b1552))))) (q (q (q (ReplayFast.packedGroup 6 0x69c0b5814b1f2e0212098c48b080a04c40d3814b0fc504c600c82cf220d04be00987b521de187436684830616112c39d926b024e04ae09680ba824f0ca419581f702ca0b8a091ce81023b0fa405d410b8de20a4c28887a081ff181430880130f6a09848bd86f1065a08a2009c61d002501263b2844a80271e4434b80ff00121ed400986530c8e0282009c0490f221a5c07f800905761ae43da8013059e0c343c0877f0df6133407a80bb0c620924082814904ee080c3e9928903b202dc14e807302e9004e07f810502921ed435c80490f221a5c004826d04ee0c2c3bf87190e761334009824902d605e2024c7910d2e03fc00486b90f6a012439d867c81ff1ab430e86b90f6a14fc2bc81d707c243bc378832b065203fc18d809323aa1dfc8c084cf05c6479a07fc7b50a7e43bc194832b07c21bc430e86b903ae39dc18d877f23ce03fc0b280c681ff0b8c0fb80c7849202ea062c1d31efa3d9c1ea8f708027048c08e812b018a004a05dcb2901fe069458481271646031c59380bb164a1db492f8ae281772ca407f81a313fa06945848127164602ec0ce8a9b21222b3408588fd0fc20c7417a85b915ed042e0938b2301fe067454d81a313fa4244566855d034a2c2405d924d20da2c7c38c871f02162bda093c0ff033a2a6c0d28b09034627f40638b271d5a04661918168817703fc0d28b0915c6067454d81a301761eba063c0c71612069407f40c79652031c08c8a9a818f031c05d90ca8233067407f40c7834603fa05dc855210a42dc4fe403f807e06840a44069807e052202cc7bb0ea500de0348ec6805f00bc59f86ed16b900be01781a5036500be0d9802f033a0162017cc490f060d340d981a32156292a004c19f03d204d401b802f236a053c06e831b0c3a1ed413680c708f6098437091b511c20ca43f28009011248ec05d80f9024e084c0e88118824f003491d80bb225206d409681268013037418d861d0f6a09b406382610de2055c470832d24861f9432c91a30d72457c03d8009042617bc3bf411982320564129813e8013238419686590f6a1f9418d861d02ae09b406e80c70d72457c921844f236a04bc1a3832900e2020c0b2877f0e320e9407c815501463ee407681970fe61fdc2a4907f10b204fc00481c3026100261c480090d061eca0aad0db0532071a063c7b511c20ca492181570cb215148fc877f228a02ec06383a4805f07a406e8135033e00bc01bc1e9026a00dc06e827f034d04361698eaa806f07a409a819b02b6055401b810d05fa215442c90f70fee06e40b485f304da04fa0dcc267027e45d40ac414f806e056c06e81b9021a053c1a48e0d02b107a6082814883a7074c1f283db1ec9036e5ae86e9168100de01b80da83cb1f04241861b07fe1dfc76592aa80e7119c0f0807283c7175c8c6417b9cc61a64732417982f23c7c1f48f2882f30f741e98f22827b1824287412f825e04f41ba8130825f0dac1b3812e824f049c0bc82a502f507860538168833312bc0cc41df8cbe13420ecc1d91fca0fbc7f341d987d20f8c7fa41d78abe046a0e9cf7d1ee60f447b441cf9fd23fdc20e8e7c832b0c0c8eb4169832a2a440ce8168832b2b140e789f3032a428455f4195832a09b455641cf834605a20e5c75920d50326064805880f30a540e5864100f1072e3218cb882fb05f428f852502fe171401341c9867a001c15c41c7882249520e1d0f720fe15541ba8683018a088c3d981790e3221e20dcc15b030a036c17b814e830b00dc0a440fd830a1a8407e40e78626054c2d180e6836f1d840d4419987d2201c86b81988013002428541b3801212a20d4c0090a05067e0048b528333002427d418f801213f20c4c0090a01060e004847682f7002462a4179801231aa0bac009186905a60048abc82b70024588415980122d520aac009165d053e0048b5082930024502413f80122b5209ec009181104d60048b4e82630024643412f8012307a095c0091939049e0048c2e82470024609411d80122f5a077c1330e1612f202ec05d1c15026604c80ef24a5046e29f87b70af1010607a804082330024086872b16a904360048afe820b002414840ff80122c8206dc00915d5035600481a3052103260648b890dca2e32064c6e7088503061c7809790aa421485b408b81160abc7fe875920cd022e3708751055e1d7c7ff407d9f0a23f43f086b080e73a0c1f48e8880b309945e0403f801204fa01ec31b23f500de00481e4802b0f3c03e4013842a0b5a007c78b00b20052004c00f04c60024007807304710026004819b01b600f407f8073098a030401f80370026002406a8adb08be14cc0e94037802600dc04b403f802627d201ec00900e6036c01f80ff00260354007803d0182022c009824f147203242f3403f8026195c159803f1462179c51c40ff80260bb206dc01315b9022e56d8ad70a66022a060c013159500fe0098657007d022e2a7836b036500fe2a7801300120354565836b03662b5a00fc79f1095004e06d801f0c8a004a00fc01f001203541a48013001e01cc11c808b0182139c50080c906ea1a0c75083cd007e23da060c00901aa004c0458073001e08e48b7854f069218b45038a0902ae282a045c0730bfa27fa020c14b0c0500f62b38628803f01cc4fd40138012066c039800f0472152c00480d5002614cc58c810508be) (ReplayFast.packedGroup 6 0x87e0d2806883b7012481741bd806a1aba08bc4b5022d067e0cf8455166105d60ad8fa6825b076c7f240f38462407201ac1f90b8204b401a807f041a16f42df86130c3216240798ff7203241647ea803b22aa20543498175103e0b0c77e90c5037905d609680350b7a03cc30c820f045103ce30990c50b8204b401a807f041a16fc30c85890b4e05d440f82c32246456406280d501e606ac0f381bd1db63bfc2d98eb083cf02ec71b41bd829602ec72b41ab9f82406c0a58ee681e7208488b81bf01e6208488b8ecd044e06fc0de81ab03b702ec71f41ab853e4a9c7474175825a1864107823281e74aec7f24035841e07e430c80d509c615dc30c8215006a083430b861901aa138c2de85bf1e2a1704961915906da08ec03a8721253a0c0407980bb095a39043af8a7e81e73f2c7f6875f0592296a03ac2471ccd00d630c8035046e01d40799115042903ce71c80bb1f9501d630c8237006a16240ff881f1f96056c7e840358c26186406e84910aee162430c81e70586185c3098ec501ba12442de85bf1e2a06ac2468417041a17042d3807502ea083c10f8e411cca392c7188e510c4e00ec8aa881510361a4c01a825501e61a3a0bac20f1ccd01d60388075043e076c81781752095076e02885a703b63fb47d0901522aa205434987491ce640c4162844083b701440d5817520923fcc7d385d70c4e455440a881b0d261a2c12a81db01e70edc37180f283cf185c30c86131d8a083410781e71c4602ec77741e78b8216fc1248075048e170405d8fed1f4240b40f39154849339047328e671c9638c40a5803b0e5d091e05d902e84773dbc05d8e2c842b08540c380bb202908e67a0912b086d08de309861901ba3f1a00fc2d3003d08ce1198e45030e402a119c0bb02b63932114c229203108c605d8e58845340d40ba8e54825b184c1148619025a08be0d98a06825b184c09682298c3206c2111c04d0271078e10e907c803f1cb42ed801f11b905560aa81e2839f0da410e81ce844305fc01340db81b62bc210fce63208e05d481541cf9f5e047a062c07f256200ec7224073839e0314039421d869605a210dc21b2042065c725421b827602ec72e4219a22a08142554069820a01a210bc483090e01a2058c0b10996131c7b842159c96056c72842019cbe047472541f583ea3bec0bc8ef283eb055c0c28ef083e707cc3ac87511dbd07ce786875f1dc107b6736811d1cdd048e0c2812283d73a0c08e8e8883d312c43af912483cf428c0a541e5808205ba0f1c0c70089076616681de83af0d4c0b441d38a221c9443a816e83a33e940ad8f9e839304ec81241c7a09a056c81841c39fc23e2c169907283730f3c2fc4189879e06220c1c3cf030506d61e78ed081770fac05d407580ea02ea0d9c45b017506c622c80ba834313dc05d419f88e602ea0cdc3e50175065e1f880ba832713c405d418d89d202ea0c3c3df017506161ee80ba82f30f6405d417587ae02ea0aec3d50175056e1e980ba82b30fd405d415787de02ea0aac5f70175036634080d8824f082c093407d86d601f2079c68301e503be2a180ee829f0c6c0c6414b80aa078a0a4c331039102863b680a0804b0c6c012413f9f224b0c014413b87c602ea09ad13309320ce2086c135021a3ae41648ee0821b0b2c08641359d523b52098d15902e5006e877801b0f4104be39986a081eb03d4503412d834604d2085cf7d0996415207fc5f100de06c207ac2850325033e2918583142d032e56b8187154900a601484090175031e23280ba818b107c88840a1820a0612039c1cf1cf2106c73d406b8806031a024c3af01750106288914e8027157c03540098636187405087b50efe00246c08165025500263da87910d2e0104004877f0f021bec050923f009211fc2b68ead089e3b2c0d281a3033a1db43a6801301f2133436d80cb02e601c43c8869700123ab405d817900e613a4062813b15f501ce03989f101da1fdc42c8a9909d22e3c17e8b88819705ac8d98212802702843c886970082002429f87b50eda004c1d287370c8e43bc19686350a42137440f80ce818b03147b483d31ee503160d483dd1ec901ce06589f080931e4434b804100121ed43c0877f1d96069405081a3033a3ab43b681d700921b6c26680ff01ea090c06b80bb018a01cc101812c80e7076405b80f9042605ac4288179053a2b7c09d8a0f00e62e1a07fc15d02ca468c10940f58f6a1e4434b804100121e0475680f52366496207ac7b501421e4434b804100121dfc0eb84cd1d961b6c0d181a501f206743b6821302d609b406b885101ea2bdc5bb8c030cce2fe207ac17903b2031414e8adf02762dc2050c7910d2e0104004848303ae0c6c0f2408583c22caa024c0130f6a196407f86cc8083012432386530f6a0284020853f00921ed435e860501ca453c149404180820c1c02486530c8e03d43da86bf0efd010608281a700920c3432386530702052c02082e703ce0392024c08500261ed4082848907c21b343b98048810b1ed40858013010a490c8bd832b06520cb48af813100f502163da8085025e1bec30e80a0826303d41868f98825f004c3da861d0d9a0f8418691fd09150216009812f0a7e144411285930f6a18743668f07057609fc042412f802608942c987b50c3a1b3478382bb21de464c19686350a4204bc042c48b0262)) (q (ReplayFast.packedGroup 6 0x8c00981d716be0b045ab41d7849e07bc115879b035e025c009820d033a18dc0eb81dd01960c8c0f2c26302d107762368f5b0d4d075e0d7809706d20b8446241af802603544ff8a070c6e467c5064097812e06745554191849e21d4080416f82de059403540fd849e00d4091858c812f094c0ce80d513e2004c0ce8aa506d618dc83840238026067410f8637049e046c011809701fa2e6c5de8bc306d641c207ec097049e046c5b08377012e008c127811b002618dc8388b58812f008c009821f032206bc07e8097219506be0c88023043e0b7c58c4191833a2aac129819d0c6e0d348ff836b10ae077447385370f262a7c370825e81fb42845894023849e046c009821f01aa281c50589fb24362832009c20d043e035412780590d7e1b04115852d00461e043708013141627ec9468a0c802709d410686c10d7e008c3c0805902ca093c370822b04b6004c0f285ed01fa14b410f8637035e2cd40f081910fea21dc6e141af83ae1e6447687f703222c2c9468b36832301c40f0845501d9008e12786c1045614b413a81650026096c10186bf02d6072402c820d033a087c06a863704d60afc0c8802315de3dd413d81af152909ee22a8c38835f06bc57040239496291c5078a4d14820da4011419184ea05ac101820d00b207240b286c1002609ac15f86bf01aa131413d8721032109ee02c827502d6080c10681c902ca1b04009826b057e093c12d86bf0126039c01786e91eea1b9c22a8caa832306447998fb684d7170c87a41c9893209aa073c0e702ae0722109c21304da22f2096c12d0276065c71d42798ce21e0c046427580521aec30f821a841b05c41068028816b00d409180b483bf09d40bc81de84eb3f940ad8fee84e709cc0ab8185206d09ce81f817920a109c62f69277011502a62108b3080d302a4034426fa1e201a20f2c1e500d105be0b7806884d73afc03440ff81fe01a2134d0f300d1099e16c806880830104034405980b201a2009c01300d109967c780688237046c0344261871601a212fc36d00d1097682d806884b71cc40344253913a01a2127c55f00d1092e29d806884931584034419d833a01a2123c47f00d108be23c8068845715e403442298aee01a210cc57300d108062b7806883e315b403441ef8a7e01a20f4c53d00d1077e09d8fe283b301a42bb810483a7187424641bd80ba3d020cfc0631d8d03ce0cf80f313fd06ce202812a834f3bb485241a59ec613247f94035806a188a0cac1b306f902a6250816e808f011c05441919fd63ff40cc8f1a824f1f0403440f3818e067c50340e7a0a6047480e408d811a03ca072ce9b03b1021603480850aee039a042c0d501ca01a4042836c81cb039c04282cd0e8e054c034819d0abe06940938171032205ac1d184e10e321cfc07287310246068c0d3875b030a3fcc0ca8f2a834f40040f48f2e8347412c0c2906881cb123407280db01d3412c0ad902e81b700bc064878301b60d3437380e8824f054c0938309042a445420c9122824f02140a9812702da006408282190429049e0a981ee81cb039478a41058402056405d902681cf054c07380690026079443a821a807f4584294803e81cf1d1c0a980e709c2049c082806a827b065c0bc813b1c85049e0a980e709c20214166874702e2023c044808300d245840b7819102d612840138127024604f40aac1b1045d04f67ba8155027a3fbc79381958962449209ec15b030a405a093c7bb024e04f47ba802f02ab40e40c29052827b055c0bc813b1fc641043af802e824f06f435d82250279039e0a980e702e20e8a073c153222a039c0148747020b1b1c091403f807e04140d34123806a4322046c19702763922042c153034601a42af8577010a16ac1238f050e7a1cfc43a802922921eec046408582a60214270911501cf0c2417440858346049c03487bb0aee1cfc8a4808510ea00a2042c1a300d2049c3dd873f22921cf43ce879b0aee069406a819d0e8e054c0b7806b0a4205ac07392890e26171c04280b70dbe07d4131839d019e068454f80c3140e291c52f82ff146d02160358085048207dc3e8408583a6048c0088085140e05544ff4127834601a43a38671032a05ac09380e683a702dc0d080110247048c0f581791d0d06563a386710606068c034857702a605cc014819503f613820d1c0690e8e054c2af81d303e214ec0d1838b22663c1439e873f222a08ac0b9813304be077c622922b0425077e877822903be1232115c49902da3afa0f8c30903a61d1c0a9817303e204ac88a82e90e7e448c00c82b7042507c60f8819509c212040f241958b7e445485685e305d20064311873d032a07ea0f8c55f03e2445485682e9003243c40fd41f18b7e138426e873d03f6144400d41d383e2054c0b883a309c21cfc39e81d30456077c877832b065207dc171422b83e2054c0b883a309c21cfc39e81a30abe074c2bc848d024e08a20f8c15302e20e8c270873d22c205ac3a386710516049c7a1419586ba08a20c8c30302d608ac15f832903e21b4a073c3030516091c419855f02a606541158fa3032215dc07381f123ca0ba47bb83350e7a48f442f807b00b21a441d191a50c69091e2af830302a604cc78283a3032908a63dd8228846f0da43bc42319ef6132c8264211a02a04748218215042200d47f990c90eb2071a114c53f09fd) (ReplayFast.packedGroup 6 0x3ca201dcf23030a3c7a00dc4e100361d34013820903fe1d943f680e9009216dc0ba8f33007606fc40d8255095a0eda013c09d02b63cac0d49042803702d404e815b1e56410c10881a88027020c04480930016015c01380090452113c0b581c9002207a4042816502e2067410f80d500e2425c43a912303221dfc2ca85890026006c253842d008a02bc0484045808a289c5038a631da62a32022c28304fa02f407587f3210a03645534013a246164c2c48045002619a2022d09710ea1dfc891927704e2445422781e900e208e48a680ad0146080c15f8067008a047c42c87f716be05a40768ed3140d01163c181c3189d004e056826301ad004600482470017004c004809302ca093c154819109b900260498083011205940b8816b008a08a400880730f021dfc39b8057004e020400483ed0d861ae411240098efe21d400480950f0207240e685c703ee002a034c1851fc5015e0b28068801702740ad811d1fe23dcc7948fcf1f4a044402b800a80e70044022809301aa074a024c74d0fda3c947b78fcb09620a8407d4011812602140418165049e004405a860922460ea2008c049008a0864114816b01260724042808302ca05c40ce80d500e61e2c0408011011e01f489191ad0115023e27092390d861e82040c09301aa1234022407380920114114816b012607243388073010200bc0ed8b3e810305ac04981c9009219c40228229010a05940b8819d043e022c38c803300fa036c0d1407d8432024c041808900fa0204110916880e705ac03940818a42064203ec4a1032101a6250819100d10126022822902d6024c04481c9010605940b8819d01aa07f4013807d011e09bc02480a7010202467f68761204d02060bf8149043208a404884210102040c04d827702b608448b480af823a072c80040a7839208a4137804900230044246409da02a02660c290268123419408e902a802309dc05b801104da035c06781ec811f011404980d5091a1b0c02240819cfe1d84748407d82d6024c039c1c900f9012610482bf03f6044a022c16b01260724024804500e601f659981a116550126039816b012605c410f80d513fe0124079805913fe0724042813b010219c4390807d1fd502060798013004609dc05b808e809305ac0e48093010a05c410f80d500923f9403eca090342295417a8a5e80e7035403e808100e6281a047c13b02ae408c20f8e84810301f40228073166101f60b581c900fa093c08d821f166e2c2c32e907c80fb01f40498013018e18f4024901880fb093c08d8045011e282a039c093049e049c1158165074101260478045012601245004045841e024c041804508aa01cc401804080e7024c22a80450106405c0ad8803206501160498455082e0214009807d0102027404c81eb008a0784053811d2036406410180728103024c22a808f040601fc0408091222a010404bc15b2065024620b811d008a41447e98efb016e052c11392ce8103406c80c90170082445443a81ab203e1a4c3aa80d280fb024c0418089049e009c0a384a100d221d426f40738d3201fc1208357041609dc589807303762c02020c185023a402a011c0410046178c01a86c70435010684b80238046010408381228083008c0ce80d5012e0204009824f09c2136c7e1813702ce059424f804104c61a4469882bd055203cc1194041840a0424020807d015e024433980c101a22e645dd8b91177e087417a855881a345941918c8a81832dac8b28bf0812318d404882bd02a902be2fa84611bba024631a82bd046501f646288cd210a1f8406c80e704a5010650381690122284450c8a1714260bd403e402380b2025c0408023049e01042f081fb0752059c10282be8083093c26d86c70081025e040824f02be13842f083a88103021424d830302a648da011c08100461b1c1304081839205ac0144023893207240b580230392057c01f824f226604cc0b583c101e200a40bf85ed0496097c1a0878b015e0202011c0fd0051004e06081d724220304009821f01aa077433280230289018e10e91fe8047038403180c103ba1934332824f03d208ac04b80230026067410f80c301a20efc15e80e5093e036426f90850e3221543c48b1901cf087408f40d1812e156c06180e100c603040ee866503ae008c009820d033a087c06a813702a2054c06880e703e6073c64490a1191d039e0b280e102421002068c64d0f1607a4127912b01a205f4295849f0579038603180230026035405a915902ca055411940918ab61dc411b8a6480c7093c06081e90456077433281d7012e008c009820d033a03540f7802902ca039c031816f09c2077c29086ab0ebe09a413992a701c244d406181f480c707bc0eb80c103ba00a40b280850cca025c0118013041a067410f80d500c6207c43a91150202022c13480a301c208b408684930122096c8e48a8c84b742840f18a62845b319c52d90a118c507be049802883bb030410f824f03d208ac01180130f89040612785211f8604042f1802883af093c06081e90456008c009821f0f361f12060c0c1043e2c2c06a821f018227ec0608013043e2c4c04b821f01820b0458c41af835e27fc2308b30835f11542298a068183025c0098637035e075c06090b71016239c1168b5905822d82060c3690cba03020ebc1af012e004c0eb8b3121422cda0ebc1af012e))) (q (q (ReplayFast.packedGroup 6 0x35400b82490036007c12780f9154e27c454c8aab154a1c748378461218223f43b092b4803f006c00b824915322aac552907d06921ce40508a948037035400d801f00b6093c00b80f9049200ac0228d87102223ec024402b8056428400d402b81aa006c00f859e80370354124801f00b615241ce818b002e006c4fd80f504a228f200dc0d50492007c00b869101ae2b7400d8b5a803f007c0158369163100ae06a824f003e005c07c8519141a2c640618de505be463c4088b61069223ec06680ef01422d0c2758b5e803f035400f89fb005621541d681e48057035400f8017140e0ddc38b401fa142005c589802b0402007a015c3771bca421442a90cb002e2d6200fc01f01aa093c07c849506ee1e1c0bb80170a92379419181691026129c2868b30803f0354127801701f22cf406183231d9205a41328b56803707c47b640138b3e27c2006c22902ca0002005c00122b20852002c0930001000e2e882c9034e437a000c001000601cc00540038002425c00081ff01aa00040048057000a005c091876501d208240b88002800b071c2638230800700540c68193099206947e888451f4d000610d8105042a000400690e48003000c05d802f049e131410a912f1c46005c01a8001002a00143b98765226608d439288d11cd239043a680410bb60a5c42680ab1c49001605d802f002e085401a84c51a121d342f180d50002005403a84ad031e222c349848d222a07a40408e3922d20b447344003802e03542468017042a00d43a6912f1dde0054725804f0bc6376400081e9222a4b0c7e584c5010245a4818801f05a20b4c41188251f9243b40a080050056000c1bb801300ed005600d8f81002a08bc0168f8300623dec84b823a8063006c7c08015045e00c40c38e2c806300b41078f82805b006c7c08015045e00c200ac0371e2600b471680151f063dbc0db81711ec500de016816b1c5900b600a8f8300363e04038802d036500c608e8f6e802b006c7c0801701aa00541fe848c802b38b400d8f81002e0354246821f00363e047b7803107ee3dec029801701aa07e410280151eb23d143f3924b0b76445c1218eeb1d99006e7b7813b007238b401f801b082e00dc227826700b203fc1268f591d76038c0d682051e8900e601f8037089e0fec12e8f7b017e10ec7c44037807e00ec01c80368077113c045806704d100e67c180d50d3a3e2434f8f87089e022c11f80b700364a9c7638fbb1ef610f475d4037807e00dc0218f830b5a113c04584170306221c87581b5007200ea021c44f01163e0c716803f0062105c7608865030500de227808b1f0600fc20b801b008638b4035803101c63aec01b8f890b960cda021c44f011600fc00d80dd1f0616b413383ff0cfa37d412480ff033e3e342e481bd1eb23e243aa8ebb02963bb40dc403b82d63c4a016ce2d02b208647b7802d098a00ec73a804303323c4a01dc02d1ae635c402e8f8d22d213147168f6f006208bc01d809f1d76013406f84a304463c4c3f4912d02da06243b08f62805b01747c685ed1c5a3dbc01885f52302441c7ac804b0ba200b42518f8b1e26010c73a80510e9a21c2021c06f00da3d648c08e2d02b208bc02e8f8d01aa010c6b88d730166026c03e406f8bea00a2036ce2d1ede07543b0816d1ec501761fb8f830eaa0fe47b785cd0b5a429445c912d00ba3d648c084c503110176716875503a901467c18f6f0b5a00c402e806f1d763d6406f805080d345a4884403b802e12dc8d38f891f0e1a6405440239cb638ac1698e368037093c1334011836605c400d816b002200ec10f80d501f2008c0ad84c91ed205940d940238366403403481d1053a02e440c87ff024a05940114069840606ca008c011023a08a404e40678a36099a02cc40100cd01462e88051214a45e409c403f81aa005c0d740358bc600d201ec0830d3500ce00b80f6805f4b0c10a402781aa03e200bc0170c3e085c0f74019843e27ea00bc0170d92006200bc0170032009c7c881d8804f035400b805702560064114816b0326009a005c02f00164052017c15b0131008e7b9811d1ec9006600b813f00d2004200bc08f003200240ec801680331b2400bc017007a023c06a80590066002403390ad22b2087c0ce802304f219c400c808d02e600bc064872105de06840484033801200a200bc24b093212e401e808f010a093c00b81350daa452a00bc24b093212e40e4803d011e02141278033002e00243c580890a56057c1e182348067072401f81610365005e0e48133007a092c24c84b90e6a023c042824f103e448c0448029002e0544036824700663de420a9168807b049c047803d001218740b3877f024204aa01ec009063605cc093808f010a00f430e81b304ee46cc109409196820da4172857c811f187c00482170051022e7c0819b1f05022604481590176372a044ccfb023a33ba041c6770cf62b72040c24f025e103c30b807a80fb08648b4405580aa079c7e040558276065c719401b80aa006a039c0091f2101a61078067827a08ca02bc21f01f1015602a815b1fcd01561dc815d00d101267508ad68037006c7f840458a2a281a020c0551d5d006e08e8fe28027156c0ca40118022055c0204011802205e409d900c8023025c80b400b823a410a004c16502d6024c00484170022002c1148013003500ee01d815b023a) (ReplayFast.packedGroup 4 0x18841ff84d90efd001e10d800707fe1dfc2f6911a800f188410d40038452000c117801902ca002c18d8229001a36043bf4003806600dc312802d006a0e1c1148037004a00cc01c803f22120fe409081290bda460402782290076012400a821906364acc0a78ecb02e6013400381c5047a007c03d801b0c6205ec00986990b52000c7ef40139d2a004a01ec3230025005e00b803c80430084009404f81aa0912026cee30025012e8ce80128093347400940478186004a00dc01b0a55011600b8b12808711840094041802e1a4201fc0d5002e0a0c18d8093256606cc8848121014a021a012c0d5002600b401a8037007200cc1148219070e002416780650e6606cc09083c106364acc91b803f016e46cc0a7802504ae096468e803b00821e2c034816302f63a5434c8f0b01be3a5a020c0d50026005c05b866d02f63a540f18078807f0f04090831b246e0b3c959811504c60e1401280470382017c030403b8026397c78180df1d2100e601982290d0d00de3108032806b00b400b8031154a0464009403184c6005c065402f802e2a92016c21f002e2c4c10f8a99163200ae8508012801b003409540198036099c0004013833a00ac00c82630025006600c801701aa078c503402b81aa283200cc0d50031004e06a8012803f1b5c08b401b843e)) (q (ReplayFast.packedGroup 3 0x26002802b043e2c62003c03d03c900160c0821f008a00f401881688007011c0c091890082005c1148efe8003067401a80010006011c2694003954e00060028621000200143b48003005a0e1c01a81b1000e00240b282070162009a003c03500060004002800702be1dd43b4876f03620234096820503f2031403f829f021e008c05d8055119e407a003c77502620162002c001000600b41c38035000e00a418d81b1001205940b5802700220f2c1758005023a042a003c00303dd00167f28f67202e3c847e084cb22a6407c3b1901c8003000c003800100160014204400b800e188400040078006059c0b2821b000e) (q (ReplayFast.packedGroup 2 0xc003836b10aa41fc7c2802e800b000c10f8a99000e0014004800b000e1eb447c88350002000c005838f063e0c7417a80070286018c39c8a95152e003c0258a9280170dac003400980060534001885520fe1eb4555400780062aaa002c6770069000e002804303020024003802b00064624020801d15b9) (ReplayFast.packedGroup 0 0xce821f00062a6400180010012001c1b58005005e00843ab831c8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30645 : (runProg 6 (evenMask 217) (s30645,get4 s30645 0) p30645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h76 h78 h80 h84 h88 h98 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R Z7722 u64 64),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4761 u14 14) u78 78),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5531 u127 127),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2653 u20 20),Z6664,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3682,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z4887,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2071,Z5739,Z2071,Z2071⟩,⟨(R u39 Z2803 39),(R Z6992 u98 98),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R Z3979 u14 14) u78 78),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u84 Z1441 84),(R (R Z5134 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6012,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2986,(R Z7151 u64 64),Z2986,Z2986⟩⟩,⟨⟨Z724,Z4220,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5232,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),Z6370,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3104 u108 108),(R Z7376 u64 64),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R (R Z7747 u64 64) u98 98),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4804,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z5585 u127 127),Z1943,Z1943⟩,⟨(R u84 Z2674 84),(R Z6712 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z244,Z3758,Z244,Z244⟩,⟨Z1323,(R (R Z5067 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R Z5785 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7044,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4044,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1473 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6108,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3009,(R Z7249 u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4450,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5278,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6432,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3205,(R (R Z7530 u64 64) u98 98),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,Z7784,(R u65 Z64 65)⟩,⟨Z1146,Z4827,Z1146,Z1146⟩,⟨(R u39 Z1989 39),(R Z5637 u127 127),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2750,(R Z6838 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z308,Z3818,Z308,Z308⟩,⟨Z1358,(R (R Z5099 u14 14) u78 78),Z1358,Z1358⟩,⟨(R Z2187 u98 98),Z5844,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u88 Z2881 88),(R Z7085 u98 98),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4148 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6180,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3046 u127 127),Z7315,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z908,Z4570,Z908,Z908⟩,⟨Z1800,Z5310,Z1800,Z1800⟩,⟨(R u113 Z2552 113),(R Z6532 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3307,(R Z7589 u98 98),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z7817 u64 64),(R u65 Z117 65)⟩,⟨Z1200,Z4855,Z1200,Z1200⟩,⟨(R u39 Z2040 39),(R Z5701 u127 127),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2778,Z6876,Z2778,Z2778⟩⟩,⟨⟨Z357,Z3866,Z357,Z357⟩,⟨Z1406,(R (R Z5116 u14 14) u78 78),Z1406,Z1406⟩,⟨(R Z2239 u108 108),Z5958,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2946,Z7126,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4174 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1552 u78 78),(R (R (R Z5192 u14 14) u78 78) u127 127),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2412 109),Z6257,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u44 Z3072 44),Z7351,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u84 Z968 84),Z4696,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,Z5478,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6578,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3339,(R Z7631 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3460,(R Z7732 u64 64),(R u1 Z11 1)⟩,⟨(R u84 Z1031 84),(R (R Z4765 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5537,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u84 Z2661 84),Z6676,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3691,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u29 Z1260 29),(R Z4900 u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2076,Z5747,Z2076,Z2076⟩,⟨Z2820,Z7010,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z397 80),Z3990,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z5138 u14 14) u78 78),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2301 45),(R Z6026 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2990,Z7168,Z2990,Z2990⟩⟩,⟨⟨(R Z747 u16 16),Z4248,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5240,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),Z6384,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7394 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3527,(R Z7761 u98 98),Z35⟩,⟨Z1101,Z4811,Z1101,Z1101⟩,⟨Z1953,Z5605,Z1953,Z1953⟩,⟨(R u49 Z2694 49),Z6770,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3763,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1337,(R (R Z5071 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u44 Z2140 44),Z5798,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2867,Z7055,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4123 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z5156 u14 14) u78 78) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6128,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3016,Z7259,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4494,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5283,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6448 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3209,Z7540,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3585,(R Z7793 u64 64),(R Z87 u98 98)⟩,⟨Z1165,Z4834,Z1165,Z1165⟩,⟨(R u39 Z1999 39),Z5650,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2763,(R Z6845 u98 98),Z2763,Z2763⟩⟩,⟨⟨Z321,Z3829,Z321,Z321⟩,⟨Z1368,(R (R Z5103 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u44 Z2198 44),Z5853,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u88 Z2885 88),Z7096,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4154 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1501 29),(R (R Z5180 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6192,Z2382,Z2382⟩,⟨(R Z3050 u127 127),(R Z7322 u98 98),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4587 u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1814 u103 103),Z5441,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R Z6540 u98 98),Z2575,Z2575⟩,⟨(R Z3314 u127 127),(R Z7595 u98 98),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z7841 u64 64),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4861,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2044,Z5710,Z2044,Z2044⟩,⟨Z2782,(R Z6883 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3875,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1410,(R (R Z5121 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u44 Z2244 44),Z5976,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2962,(R Z7131 u98 98),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4179 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1556 29),Z5216,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6274,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3083,(R Z7356 u98 98),Z3083,Z3083⟩⟩,⟨⟨Z979,Z4712,Z979,Z979⟩,⟨(R u44 Z1832 44),Z5492,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2613 113),Z6588,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3355,(R Z7692 u98 98),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z7738 u98 98),(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),Z4772,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1906 109),Z5545,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2665,Z6683,Z2665,Z2665⟩⟩,⟨⟨(R u76 Z185 76),Z3732,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1292 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2081 u103 103),Z5754,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7026 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4006,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5143 u14 14) u78 78),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2314 109),Z6052,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2995,Z7182,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z757 80),Z4362,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5254,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6400 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,Z7493,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R (R Z7768 u64 64) u98 98),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),Z4815,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1972 u98 98),Z5614,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2719 113),(R Z6805 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3769,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1349,(R (R Z5090 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u44 Z2152 44),Z5803,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2872,Z7060,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4134 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1488 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6150,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3024,Z7285,Z3024,Z3024⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4514,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,(R Z5297 u127 127),Z1734,Z1734⟩,⟨(R u49 Z2527 49),Z6504,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3235 u64 64),Z7544,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,Z7804,(R u1 Z91 1)⟩,⟨(R Z1172 u24 24),Z4838,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2032 39),(R Z5662 u127 127),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2770,(R Z6855 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z347,Z3843,Z347,Z347⟩,⟨Z1378,(R (R Z5108 u14 14) u78 78),Z1378,Z1378⟩,⟨Z2229,(R Z5871 u127 127),Z2229,Z2229⟩,⟨(R u49 Z2895 49),Z7101,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4163 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1507 29),(R (R Z5184 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6224,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u44 Z3055 44),Z7327,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z936,Z4606,Z936,Z936⟩,⟨Z1819,Z5454,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R Z6552 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3318,(R Z7604 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R Z7848 u64 64),Z141⟩,⟨(R u88 Z1237 88),(R Z4867 u127 127),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2048,Z5718,Z2048,Z2048⟩,⟨Z2786,(R Z6900 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u80 Z381 80),Z3879,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1414,(R (R Z5125 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u44 Z2250 44),(R Z5992 u98 98),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2973,Z7137,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4184 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1566 29),Z5222,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2475,(R Z6290 u64 64),Z2475,Z2475⟩,⟨Z3091,Z7362,Z3091,Z3091⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4751 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1836 44),(R Z5505 u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2617 113),(R Z6600 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3382,Z7699,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R Z7743 u98 98),(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),(R Z4783 u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1931,Z5555,Z1931,Z1931⟩,⟨(R u84 Z2670 84),Z6696,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3738,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R (R Z5062 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u109 Z2110 109),Z5776,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z7039,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z4014,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1458 76),(R (R (R Z5147 u14 14) u78 78) u127 127),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2318 109),Z6084,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,Z7219,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4418 u127 127),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5264,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2514 113),Z6416,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3183,(R Z7521 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,Z7773,(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),Z4822,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1976 u98 98),Z5623,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2743,(R Z6817 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R Z298 u78 78),Z3797,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1354,(R (R Z5095 u14 14) u78 78),Z1354,Z1354⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5813 u127 127),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u88 Z2876 88),Z7066,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z524,(R (R Z4142 u14 14) u78 78),Z524,Z524⟩,⟨(R u93 Z1492 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R Z6166 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3034,(R Z7310 u98 98),Z3034,Z3034⟩⟩,⟨⟨(R Z904 u20 20),Z4539,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1765,(R Z5306 u127 127),Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6516,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3303,(R Z7578 u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,Z7809,(R u1 Z103 1)⟩,⟨(R u88 Z1181 88),Z4845,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z2036 39),Z5670,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2774,Z6860,Z2774,Z2774⟩⟩,⟨⟨(R Z351 u103 103),Z3854,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1395,(R (R Z5112 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2235,Z5938,Z2235,Z2235⟩,⟨(R u113 Z2928 113),Z7119,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z555,(R (R Z4168 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1530 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6240,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u44 Z3062 44),(R Z7331 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R Z958 u20 20),Z4656,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1823 44),Z5469,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2589 49),(R (R Z6566 u64 64) u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3325,Z7610,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3675,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1242 88),Z4874,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2067,Z5734,Z2067,Z2067⟩,⟨Z2796,(R Z6982 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3884,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5129 u14 14) u78 78),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u44 Z2259 44),Z6000,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2979,Z7143,Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4198,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1580 93),Z5228,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2482 u108 108),Z6360,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3100,Z7368,Z3100,Z3100⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4756 u14 14) u78 78),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1851,Z5511,Z1851,Z1851⟩,⟨Z2649,(R Z6628 u64 64),Z2649,Z2649⟩,⟨Z3410,Z7709,Z3410,Z3410⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,Z7725,(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4762 u14 14) u78 78),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1867 u98 98),Z5532,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2654 u20 20),Z6668,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3684,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u88 Z1251 88),(R Z4888 u127 127),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2073,Z5741,Z2073,Z2073⟩,⟨(R u39 Z2807 39),(R Z6993 u98 98),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z3980 u14 14) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u76 Z1442 76),(R (R Z5135 u14 14) u78 78),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6016,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2987,(R Z7162 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z741,Z4232,Z741,Z741⟩,⟨(R u93 Z1593 93),Z5233,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),Z6372,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3105,(R Z7387 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R Z7754 u98 98),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4806,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1947,Z5595,Z1947,Z1947⟩,⟨Z2675,(R Z6747 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z1327,(R (R Z5068 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2133,Z5786,Z2133,Z2133⟩,⟨(R (R Z2864 u24 24) u64 64),Z7045,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4046 u127 127),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1474 29),(R (R Z5153 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6116,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3011,(R Z7251 u98 98),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4455,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5279,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6436,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3206,Z7531,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7786 u64 64),(R u65 Z66 65)⟩,⟨Z1148,Z4828,Z1148,Z1148⟩,⟨(R u39 Z1994 39),Z5644,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2754,(R Z6839 u98 98),Z2754,Z2754⟩⟩,⟨⟨(R u39 Z309 39),Z3823,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1359,(R (R Z5100 u14 14) u78 78),Z1359,Z1359⟩,⟨(R (R Z2188 u98 98) u108 108),Z5845,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u88 Z2882 88),Z7086,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4150 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1498 93),(R (R (R Z5177 u14 14) u78 78) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z6182,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3047 u127 127),Z7316,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u84 Z920 84),Z4576,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1811,(R Z5312 u127 127),Z1811,Z1811⟩,⟨(R u113 Z2553 113),(R Z6534 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3308,(R Z7591 u98 98),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,Z7835,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4856,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2041,Z5702,Z2041,Z2041⟩,⟨Z2779,(R Z6877 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z360,Z3868,Z360,Z360⟩,⟨Z1407,(R (R Z5117 u14 14) u78 78),Z1407,Z1407⟩,⟨(R Z2240 u108 108),Z5960,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2952,(R Z7127 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4175 u14 14) u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1553,Z5208,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6260,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3079,(R Z7352 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z969 84),(R Z4706 u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u44 Z1829 44),Z5479,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2604 113),Z6580,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3341,(R Z7688 u98 98),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R Z7733 u98 98),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4766 u14 14) u78 78),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨Z2662,Z6678,Z2662,Z2662⟩⟩,⟨⟨(R u76 Z182 76),Z3725,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1281 93),Z4901,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2078 u103 103),(R Z5749 u127 127),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7011,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u88 Z398 88),Z3992,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u84 Z1448 84),(R (R Z5139 u14 14) u78 78),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2303 45),(R Z6028 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,(R Z7169 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z748 u16 16),Z4326,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5244,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6388,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7396 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R (R Z7762 u64 64) u98 98),(R u1 Z36 1)⟩,⟨Z1112,(R Z4812 u127 127),Z1112,Z1112⟩,⟨Z1964,Z5606,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z6771,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨Z1341,(R (R (R Z5072 u14 14) u78 78) u127 127),Z1341,Z1341⟩,⟨(R u44 Z2147 44),Z5800,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2868,Z7057,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4124 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1485 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R Z6132 u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3018,(R Z7264 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4499,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5294,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6494 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),Z7541,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3586,(R Z7795 u64 64),Z88⟩,⟨Z1166,Z4835,Z1166,Z1166⟩,⟨(R u39 Z2001 39),(R Z5652 u127 127),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2764,(R (R Z6847 u64 64) u98 98),Z2764,Z2764⟩⟩,⟨⟨Z329,Z3830,Z329,Z329⟩,⟨Z1369,(R (R Z5104 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u44 Z2199 44),(R Z5861 u127 127),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u88 Z2886 88),(R Z7097 u98 98),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4155 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1502 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z6196 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3051 u127 127),Z7323,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z926,(R Z4588 u127 127),Z926,Z926⟩,⟨Z1815,Z5447,Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R Z6546 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3315 u127 127),(R (R Z7596 u64 64) u98 98),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7842 u64 64),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z4862,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z2045,Z5712,Z2045,Z2045⟩,⟨Z2783,Z6890,Z2783,Z2783⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3876,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1411,(R (R Z5122 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u44 Z2245 44),Z5980,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2964,(R Z7133 u98 98),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4180 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1557 29),Z5218,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2469,Z6280,Z2469,Z2469⟩,⟨Z3085,(R Z7358 u98 98),Z3085,Z3085⟩⟩,⟨⟨Z980,Z4716,Z980,Z980⟩,⟨(R u44 Z1833 44),(R Z5493 u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2614 113),Z6592,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3357,(R Z7694 u98 98),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R Z7739 u98 98),(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),Z4773,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1917 109),Z5546,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2667 84),(R Z6686 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3733,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1293 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2082,Z5757,Z2082,Z2082⟩,⟨(R (R Z2838 u103 103) u127 127),Z7029,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z429,Z4008,Z429,Z429⟩,⟨(R u76 Z1455 76),(R (R Z5144 u14 14) u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2315 109),Z6070,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2996,(R Z7187 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z758 80),Z4378,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5257 u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3180 u64 64),(R Z7500 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,Z7770,(R u1 Z41 1)⟩,⟨(R Z1119 u24 24),Z4816,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1973 u98 98),Z5618,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2720 113),(R Z6808 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3774,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1350,(R (R Z5091 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2156,(R Z5806 u127 127),Z2156,Z2156⟩,⟨(R u88 Z2873 88),Z7062,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4135 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1489 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6152,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3028,(R Z7291 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4515,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5299,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6510,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3237,(R Z7545 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7805,(R u1 Z92 1)⟩,⟨(R Z1173 u24 24),Z4839,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2033 39),Z5666,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2771,Z6857,Z2771,Z2771⟩⟩,⟨⟨(R Z348 u103 103),Z3845,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1380,(R (R Z5109 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2230,Z5874,Z2230,Z2230⟩,⟨Z2916,Z7103,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4164 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),(R (R Z5185 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6228,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3056,Z7328,Z3056,Z3056⟩⟩,⟨⟨Z953,Z4608,Z953,Z953⟩,⟨(R u44 Z1820 44),Z5457,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2586 49),(R Z6556 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3319,Z7606,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z148,Z3649,(R Z7852 u64 64),Z148⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4869,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2049,Z5719,Z2049,Z2049⟩,⟨Z2787,(R Z6907 u98 98),Z2787,Z2787⟩⟩,⟨⟨(R u88 Z382 88),Z3880,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1417,(R (R (R Z5126 u14 14) u78 78) u127 127),Z1417,Z1417⟩,⟨(R u44 Z2253 44),Z5994,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2975,Z7139,Z2975,Z2975⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z4186 u14 14) u78 78) u127 127),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1567 29),Z5223,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2476 80),(R Z6292 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3093,Z7364,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4753 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1837,Z5506,Z1837,Z1837⟩,⟨Z2626,Z6608,Z2626,Z2626⟩,⟨Z3392,(R Z7704 u64 64),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R Z7744 u98 98),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4799,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z5569,Z1936,Z1936⟩,⟨Z2671,(R Z6700 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z227 65),Z3739,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,(R (R Z5063 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u109 Z2115 109),Z5777,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,Z7040,Z2843,Z2843⟩⟩,⟨⟨Z455,Z4016,Z455,Z455⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5148 u14 14) u78 78),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2319 109),Z6096,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3003,Z7245,Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4422,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u88 Z1650 88),Z5266,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2515 113),Z6420,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3195,(R Z7522 u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,Z7774,(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),Z4823,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u39 Z1983 39),(R Z5624 u127 127),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2747,(R Z6829 u98 98),Z2747,Z2747⟩⟩,⟨⟨(R Z299 u78 78),Z3799,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1355,(R (R Z5096 u14 14) u78 78),Z1355,Z1355⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5815 u127 127),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2877,(R Z7067 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z531,(R (R Z4143 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1493 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R Z6168 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3035,Z7311,Z3035,Z3035⟩⟩,⟨⟨(R Z905 u20 20),(R Z4550 u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u39 Z1770 39),Z5307,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2532 49),Z6520,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3304,Z7580,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z7810,(R u1 Z104 1)⟩,⟨(R u88 Z1182 88),Z4846,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u39 Z2037 39),(R Z5671 u127 127),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2775,Z6861,Z2775,Z2775⟩⟩,⟨⟨(R Z352 u103 103),Z3855,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1396,(R (R Z5113 u14 14) u78 78),Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z5942,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2933 113),Z7120,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,(R (R Z4170 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1531 93),(R (R (R Z5189 u14 14) u78 78) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6244,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u44 Z3066 44),(R Z7343 u98 98),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z959 u20 20),Z4676,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1824,Z5471,Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R (R Z6568 u64 64) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3326,(R Z7611 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3677,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1243 88),(R Z4875 u127 127),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2068,Z5735,Z2068,Z2068⟩,⟨(R u39 Z2797 39),Z6984,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u80 Z388 80),Z3885,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5131 u14 14) u78 78),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6006,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2983,Z7146,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4202,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z5229,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R Z6364 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3101 u108 108),(R Z7369 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4757 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1854,Z5521,Z1854,Z1854⟩,⟨(R Z2650 u20 20),Z6654,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3412,(R Z7711 u64 64),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3427,Z7730,(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4763 u14 14) u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5535,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2659,(R Z6672 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u76 Z176 76),Z3688,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1254,Z4898,Z1254,Z1254⟩,⟨Z2074,(R Z5742 u127 127),Z2074,Z2074⟩,⟨Z2809,(R Z6995 u98 98),Z2809,Z2809⟩⟩,⟨⟨(R u88 Z395 88),Z3982,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1443,(R (R Z5136 u14 14) u78 78),Z1443,Z1443⟩,⟨(R u45 Z2297 45),Z6020,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2988,Z7165,Z2988,Z2988⟩⟩,⟨⟨Z742,Z4240,Z742,Z742⟩,⟨(R Z1604 u127 127),(R Z5234 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2497 49),Z6380,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7390,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z7756 u98 98),(R u65 Z31 65)⟩,⟨(R u93 Z1088 93),Z4809,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1948,Z5599,Z1948,Z1948⟩,⟨Z2681,(R Z6763 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z257,Z3761,Z257,Z257⟩,⟨Z1329,(R (R Z5069 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2136,(R Z5787 u127 127),Z2136,Z2136⟩,⟨(R (R Z2865 u24 24) u64 64),Z7047,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4048 u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1475 29),(R (R Z5154 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),Z6120,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3012,(R (R Z7256 u64 64) u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4462,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5281,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6440,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3207,Z7533,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,Z7789,(R u65 Z67 65)⟩,⟨Z1160,Z4829,Z1160,Z1160⟩,⟨(R u39 Z1996 39),Z5645,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2757,(R Z6840 u98 98),Z2757,Z2757⟩⟩,⟨⟨(R u39 Z310 39),Z3826,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1360,(R (R (R Z5101 u14 14) u78 78) u127 127),Z1360,Z1360⟩,⟨Z2189,(R Z5849 u127 127),Z2189,Z2189⟩,⟨Z2883,Z7087,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4151 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1499 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z6184,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3048 u127 127),(R Z7319 u64 64),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u84 Z922 84),Z4583,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1812 u103 103),Z5421,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6536 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3312 u127 127),(R Z7592 u98 98),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R Z7836 u64 64),(R u65 Z125 65)⟩,⟨(R u88 Z1229 88),(R Z4858 u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2042,Z5705,Z2042,Z2042⟩,⟨Z2780,(R Z6880 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z366,Z3873,Z366,Z366⟩,⟨Z1408,(R (R Z5118 u14 14) u78 78),Z1408,Z1408⟩,⟨Z2241,Z5964,Z2241,Z2241⟩,⟨Z2958,(R Z7128 u98 98),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4176 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1554 29),Z5213,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6264,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3080,(R Z7353 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z970 84),(R Z4708 u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1830,(R Z5480 u127 127),Z1830,Z1830⟩,⟨(R u113 Z2605 113),Z6582,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3351,(R Z7689 u98 98),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R Z7735 u98 98),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R (R Z4767 u14 14) u78 78) u127 127),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5541 u127 127),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u84 Z2663 84),Z6681,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u84 Z183 84),Z3726,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1286 93),(R Z4902 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2079 u103 103),Z5750,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2835 u127 127),Z7012,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3996,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u76 Z1449 76),(R (R Z5141 u14 14) u78 78),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2312 45),Z6030,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2993,Z7170,Z2993,Z2993⟩⟩,⟨⟨Z750,Z4336,Z750,Z750⟩,⟨(R (R Z1629 u16 16) u64 64),Z5245,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6392,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7397 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R (R Z7765 u64 64) u98 98),(R u1 Z37 1)⟩,⟨Z1114,Z4813,Z1114,Z1114⟩,⟨Z1966,Z5611,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z6778 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z3765,Z283,Z283⟩,⟨Z1342,(R (R Z5088 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u44 Z2150 44),(R Z5801 u127 127),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u88 Z2870 88),(R Z7058 u98 98),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z495,(R (R Z4130 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1486 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨Z3022,(R Z7271 u64 64),Z3022,Z3022⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4500,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5295,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6496 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3233 u64 64),Z7542,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R Z7796 u64 64),(R u1 Z89 1)⟩,⟨Z1167,Z4836,Z1167,Z1167⟩,⟨(R u39 Z2002 39),Z5659,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2768,Z6848,Z2768,Z2768⟩⟩,⟨⟨Z340,Z3832,Z340,Z340⟩,⟨Z1370,(R (R Z5105 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2205,Z5866,Z2205,Z2205⟩,⟨Z2887,Z7098,Z2887,Z2887⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4156 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1504 29),(R (R (R Z5182 u14 14) u78 78) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6212,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3052,Z7324,Z3052,Z3052⟩⟩,⟨⟨Z927,Z4602,Z927,Z927⟩,⟨(R Z1817 u103 103),Z5450,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),(R Z6548 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3316,Z7597,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,Z7844,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4864,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2046,Z5714,Z2046,Z2046⟩,⟨Z2784,(R Z6891 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3877,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1412,(R (R Z5123 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u44 Z2247 44),Z5988,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2965,(R Z7135 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4182 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1564 29),Z5220,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2470 80),Z6284,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3087,(R Z7359 u98 98),Z3087,Z3087⟩⟩,⟨⟨Z988,(R Z4720 u127 127),Z988,Z988⟩,⟨Z1834,(R Z5498 u127 127),Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6596,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3359,(R (R Z7696 u64 64) u98 98),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R (R Z7740 u64 64) u98 98),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z4774,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),Z5547,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2668,(R Z6688 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z1304,(R (R Z5060 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z5758,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7030 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4010,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R (R Z5145 u14 14) u78 78),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2316 109),Z6080,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2997,Z7206,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z759 80),Z4402,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5258,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2512 113),Z6408,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3181 u64 64),Z7513,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,Z7771,(R u1 Z42 1)⟩,⟨(R Z1121 u24 24),Z4817,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1974,Z5620,Z1974,Z1974⟩,⟨Z2731,Z6809,Z2731,Z2731⟩⟩,⟨⟨Z296,Z3793,Z296,Z296⟩,⟨Z1351,(R (R Z5092 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2172,Z5811,Z2172,Z2172⟩,⟨Z2874,Z7063,Z2874,Z2874⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4136 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1490 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6154,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3029,Z7307,Z3029,Z3029⟩⟩,⟨⟨Z883,Z4526,Z883,Z883⟩,⟨Z1736,Z5301,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6512,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3301,Z7559,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7806,(R u1 Z100 1)⟩,⟨(R u88 Z1175 88),Z4842,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u39 Z2034 39),Z5667,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2772,Z6858,Z2772,Z2772⟩⟩,⟨⟨(R Z349 u103 103),Z3847,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1383,(R (R Z5110 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2232,Z5910,Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z7105,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z550,(R (R Z4166 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1527 93),(R (R (R Z5186 u14 14) u78 78) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R Z6232 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u44 Z3060 44),Z7329,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z954,Z4616,Z954,Z954⟩,⟨Z1821,Z5458,Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z6560 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3320,Z7607,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z154,Z3651,Z154,Z154⟩,⟨(R u88 (R u84 Z1239 84) 88),Z4872,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2050,Z5721,Z2050,Z2050⟩,⟨Z2791,(R Z6931 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z383,Z3881,Z383,Z383⟩,⟨Z1420,(R (R Z5127 u14 14) u78 78),Z1420,Z1420⟩,⟨(R u44 Z2254 44),Z5996,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2976,Z7140,Z2976,Z2976⟩⟩,⟨⟨Z618,(R (R (R Z4187 u14 14) u78 78) u127 127),Z618,Z618⟩,⟨(R u29 Z1568 29),Z5224,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2477 80),Z6350,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3096,Z7365,Z3096,Z3096⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4754 u14 14) u78 78),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u44 Z1838 44),(R Z5507 u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2628,Z6610,Z2628,Z2628⟩,⟨Z3393,Z7706,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,(R Z7745 u98 98),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4800,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z5574,Z1937,Z1937⟩,⟨(R u84 Z2672 84),Z6704,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,(R (R Z5064 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R Z5782 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,Z7042,Z2846,Z2846⟩⟩,⟨⟨Z459,Z4030,Z459,Z459⟩,⟨(R u29 Z1468 29),(R (R Z5150 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z6098 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3005,Z7246,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4426,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1651 80),Z5275,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2516 113),Z6428,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3197,(R Z7523 u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R Z7775 u64 64),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),(R Z4825 u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u39 Z1984 39),Z5633,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2748,Z6830,Z2748,Z2748⟩⟩,⟨⟨Z300,Z3800,Z300,Z300⟩,⟨Z1356,(R (R Z5097 u14 14) u78 78),Z1356,Z1356⟩,⟨(R Z2185 u108 108),(R Z5816 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2878,Z7082,Z2878,Z2878⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4146 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1495 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6170,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3041,Z7312,Z3041,Z3041⟩⟩,⟨⟨(R Z906 u20 20),Z4554,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1789,Z5308,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6524,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3305,(R Z7587 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R Z7814 u64 64),(R u65 Z115 65)⟩,⟨(R u88 Z1184 88),Z4850,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z2038 39),Z5676,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2776,(R Z6862 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z353,Z3857,Z353,Z353⟩,⟨Z1401,(R (R (R Z5114 u14 14) u78 78) u127 127),Z1401,Z1401⟩,⟨(R Z2237 u108 108),Z5954,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2934 113),Z7122,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,(R (R Z4171 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1533 93),(R (R Z5190 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),Z6252,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3067,Z7344,Z3067,Z3067⟩⟩,⟨⟨(R Z960 u20 20),Z4680,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1826 44),(R Z5472 u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2591 49),Z6570,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3328,Z7625,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3679,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z4885,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2069,Z5736,Z2069,Z2069⟩,⟨(R u39 Z2801 39),Z6987,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u88 Z389 88),Z3886,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5132 u14 14) u78 78),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6008,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2984,Z7147,Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4208,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5230,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3102 u108 108),Z7371,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4758 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1863,Z5526,Z1863,Z1863⟩,⟨(R Z2651 u20 20),Z6656,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3413,Z7720,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3430,(R Z7731 u64 64),(R u1 Z10 1)⟩,⟨(R u84 Z1030 84),(R (R Z4764 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1869 u108 108),Z5536,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2660,Z6674,Z2660,Z2660⟩⟩,⟨⟨(R u84 Z177 84),Z3690,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1255 29),Z4899,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2075,(R Z5746 u127 127),Z2075,Z2075⟩,⟨Z2817,Z7003,Z2817,Z2817⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z3984,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1446,(R (R (R Z5137 u14 14) u78 78) u127 127),Z1446,Z1446⟩,⟨(R u45 Z2299 45),Z6024,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,(R Z7166 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z745 u16 16),Z4244,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z5238,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6382,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7391 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R (R Z7758 u64 64) u98 98),(R u65 Z34 65)⟩,⟨Z1095,Z4810,Z1095,Z1095⟩,⟨Z1950,Z5601,Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z6766,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z263,Z3762,Z263,Z263⟩,⟨Z1330,(R (R Z5070 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u44 Z2138 44),(R Z5788 u127 127),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7054,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4122 u14 14) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1483 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6127,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3015,Z7257,Z3015,Z3015⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4474,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5282,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6444,Z2522,Z2522⟩,⟨Z3208,(R Z7538 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3582,(R Z7790 u64 64),(R u65 Z69 65)⟩,⟨Z1161,Z4831,Z1161,Z1161⟩,⟨(R u39 Z1998 39),(R Z5646 u127 127),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2762,(R Z6842 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R u39 Z320 39),Z3827,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1362,(R (R Z5102 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u44 Z2197 44),(R Z5851 u127 127),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u88 Z2884 88),Z7089,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4152 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1500,(R (R Z5179 u14 14) u78 78),Z1500,Z1500⟩,⟨(R Z2381 u78 78),Z6190,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3049,Z7321,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z923 84),Z4584,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1813 u103 103),Z5432,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6538 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3313 u127 127),(R Z7593 u98 98),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7840,(R u65 Z126 65)⟩,⟨(R u88 Z1231 88),Z4859,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2043,(R Z5706 u127 127),Z2043,Z2043⟩,⟨Z2781,(R Z6882 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R Z375 u16 16),Z3874,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1409,(R (R Z5120 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u44 Z2243 44),Z5968,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2959,(R Z7129 u98 98),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4178 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1555 29),Z5215,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6272,Z2435,Z2435⟩,⟨Z3082,(R Z7354 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z971 84),Z4711,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1831,Z5490,Z1831,Z1831⟩,⟨(R u113 Z2612 113),Z6584,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3352,(R Z7691 u98 98),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R Z7737 u98 98),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4771,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u109 Z1905 109),Z5542,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2664 84),Z6682,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3729,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u93 Z1287 93),(R Z4903 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2080 u103 103),(R Z5751 u127 127),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2836 u103 103),Z7013,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,⟨(R u76 Z1451 76),(R (R Z5142 u14 14) u78 78),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2313 109),Z6048,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,Z7175,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z755 80),Z4356,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5251,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z6396,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7492,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3534,(R (R Z7767 u64 64) u98 98),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),Z4814,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1971 u98 98),Z5612,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2714 113),Z6798,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,Z3767,Z292,Z292⟩,⟨Z1343,(R (R Z5089 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u44 Z2151 44),Z5802,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2871,Z7059,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4131 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1487 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6148,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3023,(R Z7282 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4503,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,Z5296,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6500,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3234 u64 64),Z7543,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,Z7803,(R u1 Z90 1)⟩,⟨(R Z1169 u24 24),(R Z4837 u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2030,Z5660,Z2030,Z2030⟩,⟨Z2769,Z6850,Z2769,Z2769⟩⟩,⟨⟨Z343,Z3837,Z343,Z343⟩,⟨Z1375,(R (R Z5106 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2209,(R Z5870 u127 127),Z2209,Z2209⟩,⟨Z2893,Z7099,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4162 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1505 29),(R (R Z5183 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z6214,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3054,Z7326,Z3054,Z3054⟩⟩,⟨⟨Z934,Z4605,Z934,Z934⟩,⟨Z1818,Z5451,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z6550 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3317,Z7599,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,Z7846,(R u65 Z130 65)⟩,⟨(R u88 Z1236 88),Z4865,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2047,(R Z5716 u127 127),Z2047,Z2047⟩,⟨Z2785,Z6895,Z2785,Z2785⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨Z1413,(R (R Z5124 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u44 Z2248 44),(R Z5990 u98 98),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2970,(R (R Z7136 u64 64) u98 98),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4183 u14 14) u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1565 29),(R Z5221 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2471 80),Z6288,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3089,(R (R Z7361 u64 64) u98 98),Z3089,Z3089⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z4732 u127 127),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u44 Z1835 44),Z5503,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2616 113),(R Z6598 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3373,Z7697,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R Z7742 u98 98),(R u65 Z24 65)⟩,⟨(R u29 Z1051 29),Z4781,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,(R Z5550 u127 127),Z1924,Z1924⟩,⟨(R u84 Z2669 84),Z6692,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3737,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R (R Z5061 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u45 Z2095 45),Z5768,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2840,(R Z7033 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),Z4012,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1457 84),(R (R Z5146 u14 14) u78 78),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2317 109),Z6082,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2998,Z7207,Z2998,Z2998⟩⟩,⟨⟨Z776,Z4407,Z776,Z776⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5262,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2513 113),(R Z6412 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3182 u64 64),Z7514,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,Z7772,(R u1 Z43 1)⟩,⟨(R u88 Z1122 88),Z4819,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1975 u98 98),Z5621,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2734,Z6810,Z2734,Z2734⟩⟩,⟨⟨(R Z297 u78 78),Z3794,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1353,(R (R Z5093 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2181,Z5812,Z2181,Z2181⟩,⟨(R u88 Z2875 88),Z7064,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z512,(R (R Z4138 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1491 93),(R (R (R Z5164 u14 14) u78 78) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6156,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3033,Z7309,Z3033,Z3033⟩⟩,⟨⟨Z901,Z4534,Z901,Z901⟩,⟨Z1737,(R Z5302 u127 127),Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6514,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3302,(R Z7565 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R Z7807 u64 64),(R u1 Z102 1)⟩,⟨(R u88 Z1180 88),Z4844,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z2035 39),Z5669,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2773,Z6859,Z2773,Z2773⟩⟩,⟨⟨(R Z350 u103 103),Z3850,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1394,(R (R Z5111 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2233,Z5935,Z2233,Z2233⟩,⟨(R u113 Z2927 113),(R Z7118 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z551,(R (R Z4167 u14 14) u78 78),Z551,Z551⟩,⟨(R u93 Z1528 93),(R (R Z5187 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z6238,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3061,Z7330,Z3061,Z3061⟩⟩,⟨⟨(R Z957 u20 20),(R Z4620 u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R Z6564 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3324,Z7608,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3672,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4873,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2056,Z5723,Z2056,Z2056⟩,⟨(R u39 Z2795 39),Z6951,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u88 Z385 88),Z3882,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1426,(R (R Z5128 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u44 Z2256 44),Z5998,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2978,Z7141,Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4188 u14 14) u78 78) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),Z5225,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2481 80),Z6352,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3099 u108 108),Z7366,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4755 u14 14) u78 78),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1850,(R Z5508 u127 127),Z1850,Z1850⟩,⟨Z2645,Z6616,Z2645,Z2645⟩,⟨Z3395,Z7707,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7746 u98 98),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4801,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,(R Z5580 u127 127),Z1940,Z1940⟩,⟨(R u84 Z2673 84),(R Z6708 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,(R (R Z5066 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z5784,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,(R Z7043 u98 98),Z2852,Z2852⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4036,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1470 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6104,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3006,(R Z7248 u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u80 Z813 80),Z4430,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z5276 u127 127),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2517 113),Z6430,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3200,(R Z7525 u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,Z7783,(R u65 Z63 65)⟩,⟨(R u88 Z1137 88),Z4826,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u39 Z1987 39),Z5635,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2749,Z6831,Z2749,Z2749⟩⟩,⟨⟨Z302,Z3813,Z302,Z302⟩,⟨Z1357,(R (R Z5098 u14 14) u78 78),Z1357,Z1357⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5842 u127 127),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u88 Z2879 88),Z7084,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4147 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1496 93),(R (R Z5175 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6172,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3045,Z7314,Z3045,Z3045⟩⟩,⟨⟨(R Z907 u20 20),Z4556,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1799,(R Z5309 u127 127),Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z6528,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3306,(R Z7588 u98 98),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R Z7816 u64 64),(R u65 Z116 65)⟩,⟨Z1193,Z4852,Z1193,Z1193⟩,⟨(R u39 Z2039 39),(R Z5697 u127 127),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2777,(R Z6873 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨Z1404,(R (R Z5115 u14 14) u78 78),Z1404,Z1404⟩,⟨(R Z2238 u108 108),Z5956,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2942,Z7125,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4172 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z5191 u14 14) u78 78) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R Z6256 u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u44 Z3068 44),Z7347,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4692 u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1827 44),Z5475,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2602 113),Z6572,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3335,(R Z7629 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3680,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4886,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2070,(R Z5737 u127 127),Z2070,Z2070⟩,⟨Z2802,(R Z6991 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z3978 u14 14) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5133 u14 14) u78 78),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6010,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2985,Z7148,Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4216,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5231,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6368,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3103 u108 108),Z7375,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4759 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5529,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2652 u20 20),Z6660,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3417,Z7721,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30645 ok30645)
