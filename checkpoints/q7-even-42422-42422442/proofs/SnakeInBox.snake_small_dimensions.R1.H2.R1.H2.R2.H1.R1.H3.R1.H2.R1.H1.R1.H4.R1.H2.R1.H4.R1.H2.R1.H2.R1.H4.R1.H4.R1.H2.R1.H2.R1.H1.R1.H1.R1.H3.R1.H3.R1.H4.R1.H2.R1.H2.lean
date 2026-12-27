import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s25551 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 8265006119719660945432) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564831) (lf 78074452492296) (lf 1564831) (lf 1564831)) (lf 6510338079)) (node (node (lf 1677795335) (lf 3342691) (lf 1677795335) (lf 1677795335)) (node (lf 15772016811) (lf 138548935098396) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 81373390077966) (lf 128106595147973) (lf 128106595147973)) (lf 15906676901)) (node (node (lf 12013723795) (lf 878307491057238046) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 8264925065921484406828) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 127554489745446) (lf 5839167571) (lf 5839167571)) (lf 1958119)) (node (node (lf 48932092846103) (lf 12885426211) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703129) (lf 8265042165009354391606) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603593) (lf 7674674288259443916838) (lf 48934106603593) (lf 48934106603593)) (lf 16510599358))) (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 30239724199943) (lf 7084261378811794538524) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 127552476479496) (lf 1630403) (lf 1630403)) (lf 12987084341976450695248)) (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 15906218125) (lf 7084333437505344225310) (lf 15906218125) (lf 15906218125)) (node (lf 7969930299079227113608) (lf 135249460641806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638257831)) (node (node (lf 86321931657349) (lf 900812295390167080) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 8265042159511796252716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 114362363281476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577880275)) (node (node (lf 119307280490633) (lf 14362001475) (lf 119307280490633) (lf 119307280490633)) (node (lf 1007667) (lf 116561655005256) (lf 1007667) (lf 1007667)) (lf 123709622493385) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 9297933718055750565916) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 747672313524437000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 942147)) (node (node (lf 95118293049477) (lf 1008913529116033048) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 9298023791147809767454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906611397) (lf 107762072190996) (lf 15906611397) (lf 15906611397)) (lf 15638012073)) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 8265006131814288850990) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 130855843250256) (lf 1761367) (lf 1761367)) (lf 139104664461493)) (node (node (lf 10478020865789331144716) (lf 9297861658262689251352) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389140541) (lf 747675606019432462) (lf 8389140541) (lf 8389140541)) (lf 614427) (lf 3391773))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 15637749927) (lf 9297978754052024352796) (lf 15637749927) (lf 15637749927)) (node (lf 57730333745223) (lf 7231790286609372577804) (lf 57730333745223) (lf 57730333745223)) (lf 1597603)) (node (node (lf 95668115988614) (lf 878307490923020316) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308953267) (lf 8264952085320225423400) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879407054918) (lf 101166076067876) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1639378441399468076)) (node (node (lf 118208171532435) (lf 864790088998453300) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558569) (lf 7379562419573154644020) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441649815) (lf 135255768875116) (lf 119311441649815) (lf 119311441649815)) (lf 16577650871)) (node (node (lf 105014031999119) (lf 8264916047727113371672) (lf 105014031999119) (lf 105014031999119)) (node (lf 9298023808193998979228) (lf 15570526312) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8389369941) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 88255274414894044026257412) (lf 8265096191712208519192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806492703664705601592) (lf 81372987424776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15101321431)) (node (node (lf 4899151881) (lf 3309929) (lf 4899151881) (lf 4899151881)) (node (lf 59926403964965) (lf 7379454321087469649950) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906183) (lf 7969669057857863204878) (lf 128107668906183) (lf 128107668906183)) (lf 9003074085041038983332)) (node (node (lf 29139004497941) (lf 1008895937332641822) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 8264952087519248678956) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 135251071254566) (lf 14430134419) (lf 14430134419)) (lf 16040960209)) (node (node (lf 48932092846089) (lf 1135012667535679552) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495992472) (lf 9298167919530025418806) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106505241) (lf 8560226090190170095654) (lf 48934106505241) (lf 48934106505241)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 8264852999531353325596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 135249057988616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 123709890961617)) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 9297942726354516951070) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663051) (lf 9002749776382260445198) (lf 1663051) (lf 1663051)) (lf 16577781959)) (node (node (lf 117108257235077) (lf 783720904101576748) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930791) (lf 9298113870836938735660) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007239381) (lf 134153572876356) (lf 134705007239381) (lf 134705007239381)) (lf 2007157)) (node (node (lf 972861642219094152) (lf 15033172035) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 117661971955796) (lf 1548459) (lf 1548459)) (lf 1008925627905638552) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 95667980976156) (lf 57728185999399) (lf 57728185999399)) (node (lf 963880284776317062) (lf 828737106817253384) (lf 963880284776317062) (lf 963880284776317062)) (lf 1990885)) (node (node (lf 1171471) (lf 13087473688) (lf 1171471) (lf 1171471)) (node (lf 1581231) (lf 9298113863140357341214) (lf 1581231) (lf 1581231)) (node (lf 990906280788394124) (lf 129752305074196) (lf 990906280788394124) (lf 990906280788394124)) (lf 16040960235)) (node (node (lf 47832447049751) (lf 819750800632234030) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 109962840309806) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 127557845188696) (lf 48934106488855) (lf 48934106488855)) (lf 1135041812513980596)) (node (node (lf 103914386137229) (lf 6641539518842936737816) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 11140382747) (lf 4094009373) (lf 4094009373)) (lf 1810635) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 15637749925) (lf 105563585773596) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874309) (lf 101164465455116) (lf 57729796874309) (lf 57729796874309)) (lf 7047258181)) (node (node (lf 5435940873) (lf 1008892084880957468) (lf 5435940873) (lf 5435940873)) (node (lf 31339638579221) (lf 8265006128515753967656) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879407022094) (lf 118758262374436) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 15906726061)) (node (node (lf 118209782145159) (lf 1008913530995081268) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 9298023803242437673012) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 16509829238) (lf 135804116164759) (lf 135804116164759)) (lf 2072701)) (node (node (lf 999903581552459926) (lf 7895990173451506008088) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 16510050422) (lf 4362592287) (lf 4362592287)) (lf 1843421) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 82472499068936) (lf 12953575609) (lf 12953575609)) (lf 14967038111)) (node (node (lf 110511187370117) (lf 3162479) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865973856059428) (lf 9297915704756752678942) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 107761669537806) (lf 114912455598217) (lf 114912455598217)) (lf 7047274567)) (node (node (lf 83418980732527781374738436) (lf 1134993975838007326) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 7896026213243641315372) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 114361557975096) (lf 48933972254741) (lf 48933972254741)) (lf 1941737)) (node (node (lf 10330573028832560971784) (lf 13423370312) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516157) (lf 9298059838636526469184) (lf 516157) (lf 516157)) (node (lf 53332287234073) (lf 7674737355146901635140) (lf 53332287234073) (lf 53332287234073)) (lf 3260675))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707719) (lf 7895963154052764991516) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490495621) (lf 7969732104954111623176) (lf 13490495621) (lf 13490495621)) (lf 123709958095056)) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 9297969747952281223198) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027415693) (lf 7674674275065304383502) (lf 14027415693) (lf 14027415693)) (lf 1621353597059760168)) (node (node (lf 117110136348821) (lf 819749701120606252) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 9298167914032467279916) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771093) (lf 127556637229126) (lf 134704738771093) (lf 134704738771093)) (lf 68727329300533)) (node (node (lf 972878684850651272) (lf 16912449603) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564827) (lf 138552827412566) (lf 1564827) (lf 1564827)) (lf 778333) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 7896017197248293535772) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 8560172030501967134728) (lf 1646665) (lf 1646665)) (lf 1990887)) (node (node (lf 385039) (lf 756694358065217564) (lf 385039) (lf 385039)) (node (lf 1581225) (lf 138549069316126) (lf 1581225) (lf 1581225)) (node (lf 1062970472298741900) (lf 90170020102166) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 15772246187)) (node (node (lf 118207768879251) (lf 954858784151855150) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 8265105211006091182126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 135254426697816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1135041811574325428)) (node (node (lf 990895282651873428) (lf 86871619387416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 13154607172) (lf 12953559197) (lf 12953559197)) (lf 1826971) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 15637749897) (lf 9298059818845317169180) (lf 15637749897) (lf 15637749897)) (node (lf 57729259970569) (lf 118756651761676) (lf 57729259970569) (lf 57729259970569)) (lf 7852564517)) (node (node (lf 149538950201352) (lf 878294296917508126) (lf 149538950201352) (lf 149538950201352)) (node (lf 31339638464533) (lf 116559507521576) (lf 31339638464533) (lf 31339638464533)) (node (lf 663625) (lf 134151425392676) (lf 663625) (lf 663625)) (lf 2072813)) (node (node (lf 7896026202252887867526) (lf 954863182198366262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511056563710483300376) (lf 117659824472116) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076798002144061571270) (lf 747687706687225892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852565098911132447113276)) (node (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 1048699) (lf 12953575607) (lf 12953575607)) (lf 16980353237) (lf 3391789)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 6346391615862070296604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 107761266884616) (lf 581699) (lf 581699)) (lf 70925010280529)) (node (node (lf 900812293645844612) (lf 3211639) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12684992677) (lf 8264916051025648255006) (lf 12684992677) (lf 12684992677)) (node (lf 128107668971721) (lf 127552879132686) (lf 128107668971721) (lf 128107668971721)) (lf 7986798631)) (node (node (lf 117108257235091) (lf 878297596123529256) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 7896071249239915102252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 134152767569976) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1990771)) (node (node (lf 101715094462601) (lf 14227767363) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 117660629778496) (lf 516139) (lf 516139)) (node (lf 119311441764553) (lf 8560262135479863541828) (lf 119311441764553) (lf 119311441764553)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3457353) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 6641602571436743295004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295801989) (lf 738665114269679624) (lf 14295801989) (lf 14295801989)) (lf 876645)) (node (node (lf 3020005381) (lf 878288798956634136) (lf 3020005381) (lf 3020005381)) (node (lf 16040452263) (lf 7822284265248361283614) (lf 16040452263) (lf 16040452263)) (node (lf 14832771269) (lf 936826796409225230) (lf 14832771269) (lf 14832771269)) (lf 1621353596925313064)) (node (node (lf 7822230220957885309074) (lf 900814488306475052) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 7084369475098456277038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 13288603718) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664576213)) (node (node (lf 1302683) (lf 7084252369413516525592) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 9396248588) (lf 1548349) (lf 1548349)) (lf 761883) (lf 3326231))) (node (node (node (lf 2617319431) (lf 3539287) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 7084369465202851627036) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 8560262102494514708488) (lf 40136939708425) (lf 40136939708425)) (lf 1925315)) (node (node (lf 783713206178758790) (lf 878297595318222876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 9297933724652820332584) (lf 12282405043) (lf 12282405043)) (node (lf 7449747471) (lf 108861718052886) (lf 7449747471) (lf 7449747471)) (lf 68726792429613)) (node (node (lf 100615582834823) (lf 11677491246) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 9298167915131978907694) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 135255500439656) (lf 119311441748119) (lf 119311441748119)) (lf 16577880279)) (node (node (lf 10551816850382935736334) (lf 8264898033328603856920) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 13288562758) (lf 16980091061) (lf 16980091061)) (lf 1810525) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 117658213859356) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 134149814779916) (lf 57730333745161) (lf 57730333745161)) (lf 15638241477)) (node (node (lf 3422724115) (lf 878297595452440606) (lf 3422724115) (lf 3422724115)) (node (lf 93089501971846011145191444) (lf 9298167911833444024360) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712329) (lf 107763280150566) (lf 1712329) (lf 1712329)) (lf 1957999)) (node (node (lf 13745439023113) (lf 954868679756505152) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719529) (lf 7822284278442500816950) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061472918) (lf 828752499980042276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104060407996)) (node (node (lf 1368227) (lf 7379517368183718068248) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 936857582399258694) (lf 12819292319) (lf 12819292319)) (lf 16980353181) (lf 3408175))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 105563317338136) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 8707502788712033533960) (lf 1581121) (lf 1581121)) (lf 778327)) (node (node (lf 2751537159) (lf 3178857) (lf 2751537159) (lf 2751537159)) (node (lf 8633859947400709554314) (lf 6346436652957855711262) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 6051198666989325418510) (lf 110514274869385) (lf 110514274869385)) (lf 16443547845)) (node (node (lf 14161207443) (lf 900806791725080606) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 95669054717996) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 129753513033766) (lf 14430150867) (lf 14430150867)) (lf 1958063)) (node (node (lf 31337759285257) (lf 12886237248) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 116560447045686) (lf 101716973658265) (lf 101716973658265)) (node (lf 48934106603545) (lf 7969822193439333613606) (lf 48934106603545) (lf 48934106603545)) (lf 15973728446))) (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 7379409283991684235292) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 129751499767816) (lf 1663171) (lf 1663171)) (lf 12987084341976450662480)) (node (node (lf 2885804043) (lf 3187075) (lf 2885804043) (lf 2885804043)) (node (lf 8707709974640019669132) (lf 7895990176750040891422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 9530507278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577847527)) (node (node (lf 99516339658901) (lf 900812289283219496) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 109962706092076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771155) (lf 118760409858116) (lf 134704738771155) (lf 134704738771155)) (lf 16577880243)) (node (node (lf 119309428007061) (lf 14362894422) (lf 119309428007061) (lf 119309428007061)) (node (lf 94905178124558540946620442) (lf 117661166649416) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 123709622493337) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3490127) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 7084333436405832597532) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 7674674271766769500168) (lf 127008023060679) (lf 127008023060679)) (lf 106994141370981130044981282)) (node (node (lf 10537246853) (lf 10200834072) (lf 10537246853) (lf 10537246853)) (node (lf 11745468585) (lf 8265042151815214858270) (lf 11745468585) (lf 11745468585)) (node (lf 14832672909) (lf 108861583835156) (lf 14832672909) (lf 14832672909)) (lf 1049465172316979368)) (node (node (lf 30238650343447) (lf 11544059948) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 105564793733166) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587159) (lf 134154378182736) (lf 48934106587159) (lf 48934106587159)) (lf 139104664330421)) (node (node (lf 10478164998020038606868) (lf 6198817661073102192664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 10403102742) (lf 4094074925) (lf 4094074925)) (lf 104576584825608356753915930) (lf 3440925))) (node (node (node (lf 2617434119) (lf 3440987) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335497) (lf 7822284264148849655836) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964745) (lf 82472767504396) (lf 48933166964745) (lf 48933166964745)) (lf 8929278100447367282850)) (node (node (lf 783713206178758790) (lf 954852741669879836) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 98967321215016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322848423588385046542) (lf 107763145932836) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16980484331)) (node (node (lf 100615985488007) (lf 954862082686738484) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 7822284277342989189172) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415255) (lf 135255903092846) (lf 135804250415255) (lf 135804250415255)) (lf 1112522164304265398)) (node (node (lf 122606218043535) (lf 94568200896536) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 16375513115) (lf 1564735) (lf 1564735)) (lf 6241820701) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441222253865320508) (lf 8707529810309797806088) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1843423)) (node (node (lf 4899282953) (lf 3342697) (lf 4899282953) (lf 4899282953)) (node (lf 59927477723173) (lf 7895963155152276619294) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502125705) (lf 90169483231246) (lf 119310502125705) (lf 119310502125705)) (lf 1892455)) (node (node (lf 46731190542357) (lf 10940039198) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 98967589650476) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929188018558074372242) (lf 11141120038) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1958125)) (node (node (lf 10330428896601853558792) (lf 963880277192015939) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 833265998702641304) (lf 138550679928886) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287332425) (lf 1044926381605847078) (lf 53332287332425) (lf 53332287332425)) (lf 3187075))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 86871887822876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940565910645915652) (lf 9127854088) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1013431976714764496)) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 7084360459103108497438) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1925323) (lf 6789149494732342476814) (lf 1925323) (lf 1925323)) (lf 16577781927)) (node (node (lf 117110136316053) (lf 878297596391964716) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 117659287601196) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 13154385988) (lf 121510599237781) (lf 121510599237781)) (lf 68727329415253)) (node (node (lf 972878684850667668) (lf 15033983072) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548443) (lf 123159530176596) (lf 1548443) (lf 1548443)) (lf 977398781112287384) (lf 3490065))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 9297942725255005323292) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 7305793433487435923464) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1876163)) (node (node (lf 3154239499) (lf 1134990677303123992) (lf 3154239499) (lf 3154239499)) (node (lf 12953428137) (lf 8265105202209998159902) (lf 12953428137) (lf 12953428137)) (node (lf 1062963874826322060) (lf 134150351650836) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 15906726091)) (node (node (lf 84023517546404981246148614) (lf 878301994572759086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 8265096203806836424750) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 129756868477016) (lf 65426915254295) (lf 65426915254295)) (lf 1135041812513849524)) (node (node (lf 121506572181645) (lf 6715326495137909162008) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107757) (lf 11141341222) (lf 8389107757) (lf 8389107757)) (lf 1810587) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 9298023790048298139676) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 107761535320076) (lf 44535120437257) (lf 44535120437257)) (lf 7047258149)) (node (node (lf 5435924489) (lf 10940022812) (lf 5435924489) (lf 5435924489)) (node (lf 64325255864371) (lf 105564391079976) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322920488879004368910) (lf 127554355527716) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16980484325)) (node (node (lf 6715326495144419672198) (lf 12080930868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638497305) (lf 109963242962996) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804653068487) (lf 6789149506826970382372) (lf 135804653068487) (lf 135804653068487)) (lf 70926889558125)) (node (node (lf 999903581552459918) (lf 8264925054926368129048) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 16509788278) (lf 4228309039) (lf 4228309039)) (lf 16980386013) (lf 3375401)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 9298167903037351002136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 90169080578056) (lf 12953559225) (lf 12953559225)) (lf 1826975)) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234469) (lf 6641602572536254922782) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906181) (lf 108861181181966) (lf 128107668906181) (lf 128107668906181)) (lf 7047274535)) (node (node (lf 83418980840614172431630340) (lf 774711505823563816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 8264961094718503436332) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 118759604551736) (lf 64327403610133) (lf 64327403610133)) (lf 1941713)) (node (node (lf 84122774184073) (lf 1135017065582231619) (lf 84122774184073) (lf 84122774184073)) (node (lf 499739) (lf 8265096213702441074752) (lf 499739) (lf 499739)) (node (lf 12691760790363645214744) (lf 7969885260326791331908) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 8264898035527627112476) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377215173) (lf 8560027915313891016712) (lf 125908377215173) (lf 125908377215173)) (lf 123709958062288)) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 8264961087021922041886) (lf 11745452199) (lf 11745452199)) (node (lf 15906463941) (lf 8560117990604973473806) (lf 15906463941) (lf 15906463941)) (lf 13282128667113555558440)) (node (node (lf 117110136283269) (lf 864785697394393132) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 138550008840236) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470204565) (lf 129755660517446) (lf 134704470204565) (lf 134704470204565)) (lf 68727329169461)) (node (node (lf 237595) (lf 16913031292) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 138553498501216) (lf 1466539) (lf 1466539)) (lf 761939) (lf 3162391))) (node (node (node (lf 1105927) (lf 3408215) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 8264952078723155656732) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 7674737322161552801800) (lf 44535120453701) (lf 44535120453701)) (lf 1892547)) (node (node (lf 3154370575) (lf 878294296783290396) (lf 3154370575) (lf 3154370575)) (node (lf 105564794618024) (lf 7895981175048344272936) (lf 105564794618024) (lf 105564794618024)) (node (lf 5436432455) (lf 91269531746326) (lf 5436432455) (lf 5436432455)) (lf 1071986469458493610)) (node (node (lf 87421443301511) (lf 963877534318641198) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 117659421818926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 14496563288) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2023543)) (node (node (lf 990895282651873420) (lf 9297870665461944008728) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980123837) (lf 13154345028) (lf 16980123837) (lf 16980123837)) (lf 1728715) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 8265096193911231774748) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333810761) (lf 127552744914956) (lf 57730333810761) (lf 57730333810761)) (lf 6778560549)) (node (node (lf 149538950184968) (lf 774708756708950046) (lf 149538950184968) (lf 149538950184968)) (node (lf 64325255864357) (lf 8265105207707556298792) (lf 64325255864357) (lf 64325255864357)) (node (lf 794705) (lf 135250937036836) (lf 794705) (lf 794705)) (lf 16980484269)) (node (node (lf 7896026205551489900678) (lf 12214362166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 123157382692916) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 7969822192339821985828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104597410012)) (node (node (lf 352291) (lf 8264952076524132401176) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 1098968476816801819) (lf 12953575583) (lf 12953575583)) (lf 14832803997) (lf 3440941)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 6420178592157042720796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 108860778528776) (lf 614467) (lf 614467)) (lf 106390194929471084095537232)) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611185293) (lf 94568603549726) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013001) (lf 129751902421006) (lf 119311039013001) (lf 119311039013001)) (lf 6912794663)) (node (node (lf 99516339626131) (lf 810740302842593320) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 8265006130714777223212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 135252279214136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679219)) (node (node (lf 119307280507017) (lf 14228676692) (lf 119307280507017) (lf 119307280507017)) (node (lf 516123) (lf 123158187999296) (lf 516123) (lf 516123)) (node (lf 119311441764505) (lf 8560262136579375169606) (lf 119311441764505) (lf 119311441764505)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 7084324429206577840156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 6789149491433807593480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 827459)) (node (node (lf 3020136461) (lf 774708756306296856) (lf 3020136461) (lf 3020136461)) (node (lf 16040452239) (lf 7896071241543333707806) (lf 16040452239) (lf 16040452239)) (node (lf 15906513093) (lf 972855593428254734) (lf 15906513093) (lf 15906513093)) (lf 15638257865)) (node (node (lf 7822230218758660702340) (lf 954857689941966892) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957927) (lf 7896026214343152943150) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 118761215164496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664576181)) (node (node (lf 1269907) (lf 7895909108658213191704) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 675618011243266062) (lf 4362575925) (lf 4362575925)) (lf 778323) (lf 3375385))) (node (node (node (lf 4764803079) (lf 3178841) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 7822239228152575868956) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852103) (lf 1044909888931430408) (lf 48933703852103) (lf 48933703852103)) (lf 1925283)) (node (node (lf 86871016292486) (lf 810737553593761820) (lf 86871016292486) (lf 86871016292486)) (node (lf 12148170899) (lf 7895990182247599030312) (lf 12148170899) (lf 12148170899)) (node (lf 7449698375) (lf 118757322850326) (lf 7449698375) (lf 7449698375)) (lf 1639378441399517284)) (node (node (lf 118207768879239) (lf 13087653934) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 138550143057966) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 15570305128) (lf 122610110881991) (lf 122610110881991)) (lf 16577880247)) (node (node (lf 10551960965571011592206) (lf 92369177608216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12684992669) (lf 13959913552) (lf 12684992669) (lf 12684992669)) (lf 6510321749) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 9298122869240100470812) (lf 11611234443) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 135249326424076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638241445)) (node (node (lf 10134659219) (lf 810737553727979550) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 138549740404776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843409) (lf 108862791794726) (lf 1843409) (lf 1843409)) (lf 7449960495)) (node (node (lf 31337759301653) (lf 963875879145463872) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719513) (lf 8265006136212335362102) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 8781532974780047196196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139544861982818492)) (node (node (lf 1400995) (lf 8264961083723387158552) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 108860242092102) (lf 1564855) (lf 1564855)) (lf 1826911) (lf 3457327))))) (node (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 8265042148516679974936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 9002650693891923230728) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6376054815)) (node (node (lf 4899020807) (lf 3211625) (lf 4899020807) (lf 4899020807)) (node (lf 1417261) (lf 6420223629252828135454) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 9002677718788222386190) (lf 128107132035271) (lf 128107132035271)) (lf 16443547813)) (node (node (lf 7748434236364146507923) (lf 954849988058832926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 9297942734051098345516) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 130853024677926) (lf 16309199059) (lf 16309199059)) (lf 16040943791)) (node (node (lf 48929945329673) (lf 12885450816) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288604825) (lf 117659958689846) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287348809) (lf 8560118003799113007142) (lf 53332287348809) (lf 53332287348809)) (lf 135255903944894))) (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 7822131141761518780444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 130851011411976) (lf 1728707) (lf 1728707)) (lf 12987084341976316444752)) (node (node (lf 5033287691) (lf 3219847) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 8264925058224903012382) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 6789140487533087719438) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040911047)) (node (node (lf 117108525703317) (lf 1008898686447255592) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 9298059827641410191404) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 127556503011396) (lf 119311307530389) (lf 119311307530389)) (lf 16309182643)) (node (node (lf 119309428007049) (lf 1135024762163740739) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564861) (lf 123158724870216) (lf 1564861) (lf 1564861)) (lf 119311307448473) (lf 3375377))) (node (node (node (lf 13221568645) (lf 3539279) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 7895990175650529263644) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 7969822176946659196936) (lf 118210990497927) (lf 118210990497927)) (lf 1892581)) (node (node (lf 11611119757) (lf 10939990040) (lf 11611119757) (lf 11611119757)) (node (lf 1433773) (lf 109961766567966) (lf 1433773) (lf 1433773)) (node (lf 15906414733) (lf 114359142055956) (lf 15906414733) (lf 15906414733)) (lf 7449976939)) (node (node (lf 47830836387863) (lf 1135001672419401772) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 9298023799943902789678) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 135253889826896) (lf 52232775720983) (lf 52232775720983)) (lf 134705544077493)) (node (node (lf 10478164998020038606860) (lf 6346391613663047041048) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 11006148635) (lf 4094074909) (lf 4094074909)) (lf 1827037) (lf 3473693))) (node (node (node (lf 4764917767) (lf 3473755) (lf 4764917767) (lf 4764917767)) (node (lf 12416524453) (lf 7896071240443822080028) (lf 12416524453) (lf 12416524453)) (node (lf 57729259986953) (lf 90169349013516) (lf 57729259986953) (lf 57729259986953)) (lf 7315726437)) (node (node (lf 1006739465) (lf 963856087936163868) (lf 1006739465) (lf 1006739465)) (node (lf 1482805) (lf 8264961092519480180776) (lf 1482805) (lf 1482805)) (node (lf 12322920481182422974478) (lf 108862657576996) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 1941739)) (node (node (lf 118208171532423) (lf 963869282075697204) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772715033) (lf 8265006135112823734324) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164807) (lf 135256305746036) (lf 135804116164807) (lf 135804116164807)) (lf 1024123)) (node (node (lf 855771350710796430) (lf 9297933715856727310360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 16375832692) (lf 4362592311) (lf 4362592311)) (lf 8389369885) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 9298113859841822457880) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441222253865320504) (lf 9002677715489687502856) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 15101321375)) (node (node (lf 79791760605869319544422404) (lf 3195245) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 8264898036627138740254) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 91268994875406) (lf 128106595147913) (lf 128106595147913)) (lf 7449944167)) (node (node (lf 46732801155093) (lf 10603749406) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 9297969755648862617644) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 107764488110136) (lf 1744981) (lf 1744981)) (lf 1958121)) (node (node (lf 10330573028832560988180) (lf 13423108168) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864792845495894168) (lf 8265042170506912530496) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 53332287332377) (lf 8560226100085774745656) (lf 53332287332377) (lf 53332287332377)) (lf 3195139))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 9297870667660967264284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295834821) (lf 6125057697579801018376) (lf 14295834821) (lf 14295834821)) (lf 1013431976714764496)) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842320922066958) (lf 8264952079822667284510) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1663115) (lf 7674593210272011567118) (lf 1663115) (lf 1663115)) (lf 15503777959)) (node (node (lf 99516339626117) (lf 810742501865848876) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 9298122878036193493036) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 114362497499206) (lf 134704738771141) (lf 134704738771141)) (lf 68727329415221)) (node (node (lf 7969822186296669536392) (lf 1135030259721961539) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564851) (lf 138552693194836) (lf 1564851) (lf 1564851)) (lf 1008925627905540248) (lf 3522833))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 6715425576528734748700) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 7674728314962298044424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1876131)) (node (node (lf 3154370575) (lf 734173611149213724) (lf 3154370575) (lf 3154370575)) (node (lf 1417385) (lf 117658348077086) (lf 1417385) (lf 1417385)) (node (lf 1062970472298791052) (lf 135249863294996) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 16040943819)) (node (node (lf 87421443301523) (lf 864786796906020910) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 116559910174766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 130856380121176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1103514964915290292)) (node (node (lf 846763051944411276) (lf 7895918115857467949080) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107741) (lf 12349300792) (lf 8389107741) (lf 8389107741)) (lf 1827027) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 8265042150715703230492) (lf 12416524425) (lf 12416524425)) (node (lf 57730333745221) (lf 108861046964236) (lf 57730333745221) (lf 57730333745221)) (lf 7852630117)) (node (node (lf 149534520999944) (lf 10469531676) (lf 149534520999944) (lf 149534520999944)) (node (lf 29140480991253) (lf 8265042157312772997160) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 129753378816036) (lf 1712209) (lf 1712209)) (lf 1941733)) (node (node (lf 7895918115861830975622) (lf 12080144436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953443865) (lf 8265096207105371308084) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804653068439) (lf 7969741127546529169444) (lf 135804653068439) (lf 135804653068439)) (lf 114852675792889672658288700)) (node (node (lf 8191210140077751713934) (lf 95667712540696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 1048603) (lf 4228309023) (lf 4228309023)) (lf 15101304989) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855906) (lf 138548666662936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624304824) (lf 91268592222216) (lf 106115624304824) (lf 106115624304824)) (lf 1843297)) (node (node (lf 756688309476966532) (lf 3482023) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11611234445) (lf 7084324430306089467934) (lf 11611234445) (lf 11611234445)) (node (lf 119310502109321) (lf 114358739402766) (lf 119310502109321) (lf 119310502109321)) (lf 7986864231)) (node (node (lf 86321931657363) (lf 878296496611885096) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460773) (lf 100067101294636) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 127555697705016) (lf 64327135043605) (lf 64327135043605)) (lf 1908945)) (node (node (lf 101715094462613) (lf 963886874261880899) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007677) (lf 116561118134336) (lf 1007677) (lf 1007677)) (node (lf 12691792317210304249880) (lf 8560181070686570725444) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 92369446043676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111478853765) (lf 8707601867903835865096) (lf 117111478853765) (lf 117111478853765)) (lf 123709823844560)) (node (node (lf 1155085) (lf 734172511369134104) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 100066161770526) (lf 12819226791) (lf 12819226791)) (node (lf 13624713357) (lf 9002902898769591320590) (lf 13624713357) (lf 13624713357)) (lf 13282128667113555558440)) (node (node (lf 6641530511650192507012) (lf 878307491996762156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 8264952088618760306734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 130855172161606) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13724936101522781798452)) (node (node (lf 253979) (lf 5829873772398985314328) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 10402988040) (lf 1400987) (lf 1400987)) (lf 761931) (lf 3211543))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 10920724715757726105608) (lf 98966515908636) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933166964805) (lf 7969885227341442498568) (lf 48933166964805) (lf 48933166964805)) (lf 1892515)) (node (node (lf 96217938911371) (lf 774708756574732316) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 8264916056523206393896) (lf 1466419) (lf 1466419)) (node (lf 7449747527) (lf 101165136543766) (lf 7449747527) (lf 7449747527)) (lf 1941613)) (node (node (lf 100615985504407) (lf 1008901984982138926) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 9298122879135705120814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 129757942218856) (lf 119311441748167) (lf 119311441748167)) (lf 1684411689229664310)) (node (node (lf 8117414155484147122316) (lf 6346436649659320827928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 13288128539) (lf 12685058221) (lf 12685058221)) (lf 1663131) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 129751768203276) (lf 48933703852041) (lf 48933703852041)) (lf 15906709733)) (node (node (lf 1204243) (lf 878296495940796446) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 117659019165736) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 11006902308) (lf 6510223433) (lf 6510223433)) (lf 1941677)) (node (node (lf 7896026205551422750854) (lf 1135007169977540662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974313) (lf 9298167918430513791028) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571222) (lf 8560118002699601379364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104597409980)) (node (node (lf 417827) (lf 98966247473176) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 107760730013723) (lf 1581247) (lf 1581247)) (lf 2072797) (lf 3457325)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 6641539521041959993372) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 114358336749576) (lf 680003) (lf 680003)) (lf 12986944728738600517712)) (node (node (lf 900812294652502150) (lf 3277175) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15906218149) (lf 9297933719155262193694) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035209) (lf 130851414065166) (lf 128107132035209) (lf 128107132035209)) (lf 16577798375)) (node (node (lf 117108525670547) (lf 819747502097350696) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 105564659515436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974708232082422267924) (lf 12349079608) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577896691)) (node (node (lf 119309428007063) (lf 1135023662652096579) (lf 119309428007063) (lf 119309428007063)) (node (lf 1007679) (lf 9298167925027583557696) (lf 1007679) (lf 1007679)) (node (lf 123709622509721) (lf 1098997064925085784) (lf 123709622509721) (lf 123709622509721)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3408207) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 7822194192156302082076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 7969741112153366380552) (lf 1630279) (lf 1630279)) (lf 843843)) (node (node (lf 95118293049483) (lf 878297595049787416) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971407) (lf 8265006123018195828766) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027366541) (lf 90169885884436) (lf 14027366541) (lf 14027366541)) (lf 15638241481)) (node (node (lf 7822230220957683957892) (lf 954857684640227372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 8264961095818015064110) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 127557308317776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134706483601589)) (node (node (lf 1269899) (lf 8264843990133075312664) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 10403037198) (lf 4362575917) (lf 4362575917)) (lf 778267) (lf 3424537))) (node (node (node (lf 1543626759) (lf 3277145) (lf 1543626759) (lf 1543626759)) (node (lf 12416524455) (lf 8264961085922410414108) (lf 12416524455) (lf 12416524455)) (node (lf 57729796874311) (lf 78074720927756) (lf 57729796874311) (lf 57729796874311)) (lf 1990851)) (node (node (lf 95667109314694) (lf 819744752848519196) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 8264925063722461151272) (lf 16308936883) (lf 16308936883)) (node (lf 5033746447) (lf 135249997512726) (lf 5033746447) (lf 5033746447)) (lf 1639370194860933164)) (node (node (lf 118209782161559) (lf 1135002771931029550) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 8264961099116549947444) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 130857722298476) (lf 122610110881943) (lf 122610110881943)) (lf 16577781975)) (node (node (lf 10551960982613777399830) (lf 6715389545532692463640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 14496235547) (lf 16980091053) (lf 16980091053)) (lf 8389402717) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3260771) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 123155772080156) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 9396289548) (lf 114912455614661) (lf 114912455614661)) (lf 16443613413)) (node (node (lf 12013707411) (lf 819744752982736926) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 7084333445201925619756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 114360350015526) (lf 15101206729) (lf 15101206729)) (lf 1648378493627318318)) (node (node (lf 48929945346069) (lf 1008911876090257472) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107875993) (lf 105565330604086) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777753) (lf 8781695104366632828964) (lf 1777753) (lf 1777753)) (lf 16510730462)) (node (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 118755846742104) (lf 12819226783) (lf 12819226783)) (lf 6510338135) (lf 3506479))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 88255274414891845003001860) (lf 109961363914776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806492703664705601592) (lf 639585922467348488) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 778271)) (node (node (lf 2751668233) (lf 3260777) (lf 2751668233) (lf 2751668233)) (node (lf 24741897609229) (lf 6715371534432717832222) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 82472901722126) (lf 114912455614601) (lf 114912455614601)) (lf 15369543845)) (node (node (lf 1220629) (lf 963857187447791646) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 7084360466799689891884) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 134151559610406) (lf 14295916691) (lf 14295916691)) (lf 16040960233)) (node (node (lf 48932092846101) (lf 13087801408) (lf 48932092846101) (lf 48932092846101)) (node (lf 864792845495992488) (lf 123157516910646) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287348761) (lf 828753599491670054) (lf 53332287348761) (lf 53332287348761)) (lf 70926889394241))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 7895918118056491204636) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940559313576148996) (lf 134149546344456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 123710025179345)) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 95668115193886) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 8560027918612425900046) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040911015)) (node (node (lf 99516071190661) (lf 11275624488) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 116559775957036) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510599237829) (lf 129755526299716) (lf 121510599237829) (lf 121510599237829)) (lf 1108019665060905138)) (node (node (lf 828746454143238280) (lf 15033720928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 138551887888456) (lf 1548467) (lf 1548467)) (lf 1008925627905638600) (lf 3408145))) (node (node (node (lf 10000375941) (lf 3375445) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 8264925057125391384604) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 8560117987306438590472) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1925349)) (node (node (lf 774704907278172292) (lf 10201096216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433769) (lf 116558836432926) (lf 1433769) (lf 1433769)) (node (lf 1062970472298791108) (lf 118757188632596) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 7315742763)) (node (node (lf 47832447000599) (lf 810743601377476654) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 8265042160611307880494) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 13959692368) (lf 65426915254343) (lf 65426915254343)) (lf 1135041812513980628)) (node (node (lf 85837127663780156267462668) (lf 6420178589958019465240) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 11006861348) (lf 8389107765) (lf 8389107765)) (lf 1810643) (lf 3490077))) (node (node (node (lf 4765048839) (lf 3490139) (lf 4765048839) (lf 4765048839)) (node (lf 11342749833) (lf 8265006121918684200988) (lf 11342749833) (lf 11342749833)) (node (lf 48933703852101) (lf 91268860657676) (lf 48933703852101) (lf 48933703852101)) (lf 7852597349)) (node (node (lf 5435940877) (lf 1008895937198424092) (lf 5435940877) (lf 5435940877)) (node (lf 31339638579237) (lf 7379562412976084877352) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879407054862) (lf 114360215797796) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16980484331)) (node (node (lf 118209782210711) (lf 1008905283517022260) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542185) (lf 105565196386356) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 16375611508) (lf 118211661586583) (lf 118211661586583)) (lf 1007731)) (node (node (lf 999886538786652302) (lf 6715398552731947221016) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 16509747227) (lf 4362592303) (lf 4362592303)) (lf 15101305045) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 117657945423896) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441222253865304120) (lf 666607520231620616) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 1827031)) (node (node (lf 110511187370119) (lf 3244397) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068316684945203691532) (lf 92369580261406) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013061) (lf 101164599672846) (lf 119311039013061) (lf 119311039013061)) (lf 7986815079)) (node (node (lf 46732801187861) (lf 13087522846) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 7084369473998944649260) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 108863999754296) (lf 64327403610181) (lf 64327403610181)) (lf 1958097)) (node (node (lf 10330573028832560988168) (lf 13422362691) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845361676440) (lf 109964048269376) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 48933972287513) (lf 1044936277210497080) (lf 48933972287513) (lf 48933972287513)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 6641584557038233780252) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369576645) (lf 6789140484234552836104) (lf 15369576645) (lf 15369576645)) (lf 123709958095064)) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 98966650126366) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027415749) (lf 9002758783581515202574) (lf 14027415749) (lf 14027415749)) (lf 1621353597059760200)) (node (node (lf 117108525670533) (lf 810742495423397932) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 123156845821996) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307415701) (lf 118760544075846) (lf 119311307415701) (lf 119311307415701)) (lf 68727329300565)) (node (node (lf 972878684850667656) (lf 16912769148) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564843) (lf 123159664394326) (lf 1564843) (lf 1564843)) (lf 1008925627771322520) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 7379508363183486566428) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 7969876220142187741192) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1925351)) (node (node (lf 253967) (lf 878288799225069596) (lf 253967) (lf 253967)) (node (lf 1581229) (lf 123155906297886) (lf 1581229) (lf 1581229)) (node (lf 1062970471896088716) (lf 9933160468) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16040943787)) (node (node (lf 100615582834835) (lf 878307492130979886) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 9298113871936450363438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 134154915053656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9298262528114529304756)) (node (node (lf 990878240020267148) (lf 8264852997332330070040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 13153894427) (lf 12953559221) (lf 12953559221)) (lf 1827019) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 15637881001) (lf 109961632350236) (lf 15637881001) (lf 15637881001)) (node (lf 48933166948361) (lf 114358605185036) (lf 48933166948361) (lf 48933166948361)) (lf 7315693605)) (node (node (lf 149538950201356) (lf 13087506460) (lf 149538950201356) (lf 149538950201356)) (node (lf 64324987412517) (lf 109962437656616) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 130852890460196) (lf 6510223433) (lf 6510223433)) (lf 15906676909)) (node (node (lf 7896026205551489900690) (lf 1135006070465912884) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11511025036863824265240) (lf 116560312827956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116066455) (lf 8560036937906308562980) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672121417788)) (node (node (lf 303139) (lf 9297942723055982067736) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 1269888) (lf 4228243487) (lf 4228243487)) (lf 1810645) (lf 3375405)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 6198817663272125448220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 101164197019656) (lf 565315) (lf 565315)) (lf 70925010329689)) (node (node (lf 900803497552822404) (lf 3195253) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218155) (lf 7895981169550786134046) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 118756785979406) (lf 128106595131529) (lf 128106595131529)) (lf 7449927719)) (node (node (lf 99516071190675) (lf 783718705078321192) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 7822284272944942678060) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 130854232637496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 130857723298000)) (node (node (lf 119307280507029) (lf 14228414548) (lf 119307280507029) (lf 119307280507029)) (node (lf 516147) (lf 9298113881832055013440) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 891820486949388356) (lf 123709622509781) (lf 123709622509781)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 9297915703657241051164) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15369674949) (lf 9002749773083725561864) (lf 15369674949) (lf 15369674949)) (lf 843877)) (node (node (lf 24740957888523) (lf 711652308504789016) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745419407) (lf 9297978755151535980574) (lf 11745419407) (lf 11745419407)) (node (lf 15906463885) (lf 8560226076996030562318) (lf 15906463885) (lf 15906463885)) (lf 1621353597059530792)) (node (node (lf 7822122132367603810436) (lf 900814494413422636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 98967723868206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 135253218738246) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13724904574675183108148)) (node (node (lf 1286299) (lf 6715317487938654404632) (lf 1286299) (lf 1286299)) (node (lf 855787295240175770) (lf 10403020812) (lf 855787295240175770) (lf 855787295240175770)) (lf 1007709) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3473751) (lf 1543577607) (lf 1543577607)) (node (lf 11342766245) (lf 9297969746852769595420) (lf 11342766245) (lf 11342766245)) (node (lf 57729259987013) (lf 8560181037701221892104) (lf 57729259987013) (lf 57729259987013)) (lf 1990891)) (node (node (lf 96217938911367) (lf 783715955829489692) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691421747) (lf 94569274638376) (lf 3691421747) (lf 3691421747)) (node (lf 5436399631) (lf 107762206408726) (lf 5436399631) (lf 5436399631)) (lf 68726792478765)) (node (node (lf 118208171548823) (lf 11678277678) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 123156980039726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 134155988795496) (lf 135804250415315) (lf 135804250415315)) (lf 13798700558169410289718)) (node (node (lf 1302559) (lf 7379454317788934766616) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 13288824902) (lf 12685058205) (lf 12685058205)) (lf 999920077649821850) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 3154485291) (lf 9298113862040845713436) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 130851279847436) (lf 57729796874249) (lf 57729796874249)) (lf 16443580645)) (node (node (lf 1543675923) (lf 783715955963707422) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 123156577386536) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 101166210285606) (lf 15101206729) (lf 15101206729)) (lf 16980484269)) (node (node (lf 1253401) (lf 900825483422752832) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 8781478931584518651940) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104597278908)) (node (node (lf 1351843) (lf 9297969744653746339864) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 107760730464324) (lf 12819292335) (lf 12819292335)) (lf 1810589) (lf 3359023)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 6715326497336932417564) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 118756383326216) (lf 1614019) (lf 1614019)) (lf 12987084341976450695256)) (node (node (lf 900812294652502148) (lf 3342711) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12684992653) (lf 6715398556030482104350) (lf 12684992653) (lf 12684992653)) (node (lf 8560262142083443769540) (lf 134149948997646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257863)) (node (node (lf 117110136283283) (lf 864783498371137576) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 9298023798844391161900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 108864805060676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443662547)) (node (node (lf 101715094446217) (lf 14362632278) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 138551351017536) (lf 417835) (lf 417835)) (lf 119311441666201) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3440975) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 94568469331996) (lf 1384489) (lf 1384489)) (node (lf 5839069255) (lf 8560036922513145774088) (lf 5839069255) (lf 5839069255)) (lf 942187)) (node (node (lf 10537246859) (lf 963853888912908312) (lf 10537246859) (lf 10537246859)) (node (lf 131403384938639) (lf 105563719991326) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906513037) (lf 101165002326036) (lf 15906513037) (lf 15906513037)) (lf 15638241449)) (node (node (lf 7822230220957885309060) (lf 963864889196724268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015777091751) (lf 100067235512366) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 129756331606096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104664461525)) (node (node (lf 1286173) (lf 85772107743256) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 9530466318) (lf 4362575901) (lf 4362575901)) (lf 680011) (lf 3375389))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 11342766217) (lf 100066027552796) (lf 11342766217) (lf 11342766217)) (node (lf 44535120453641) (lf 81373255860236) (lf 44535120453641) (lf 44535120453641)) (lf 1990819)) (node (node (lf 95668115988618) (lf 864780749122306076) (lf 95668115988618) (lf 95668115988618)) (node (lf 12282388627) (lf 95668786282536) (lf 12282388627) (lf 12282388627)) (node (lf 7449665551) (lf 91270471270436) (lf 7449665551) (lf 7449665551)) (lf 1639378441399517228)) (node (node (lf 100615985488019) (lf 819754099167117364) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 134156257230956) (lf 135804250415303) (lf 135804250415303)) (lf 16577781943)) (node (node (lf 10551960982613777399822) (lf 7895981166252251250712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091037) (lf 14496522328) (lf 16980091037) (lf 16980091037)) (lf 6510321693) (lf 3309861))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 9298167905236374257692) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 7674674273965792755724) (lf 119310502125765) (lf 119310502125765)) (lf 15906676933)) (node (node (lf 14161191059) (lf 864777994370547742) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 7895990184446622285868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 118758396592166) (lf 1728595) (lf 1728595)) (lf 1958123)) (node (node (lf 48929945346057) (lf 1008913531800387648) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703145) (lf 9298023804341949300790) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348821) (lf 9076870031144286797860) (lf 53332287348821) (lf 53332287348821)) (lf 16510730430)) (node (node (lf 1351717) (lf 7822284261949826400280) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 76974940848136) (lf 1564847) (lf 1564847)) (lf 794719) (lf 3522863))))))
set_option maxRecDepth 524288 in
private def p25551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x318601a803d18c138de45188329c4f01ac04b4e1b882e19a423484268e3f1c7c2eb4e0785e219ac01c820690170dbc3f088a3101537c63a187769bd303ec09b4dc182ae18440f64d058c2610043c14cc587f23702347c68f0c3d2f2e2f7842d09912f0e30787610f0127e60da83ed028607723dec1b507de034c0ef478f87ce38da3c6c73f0e72198a3c5c3c10bba17f437ec6210d1f102c2b3c87510ee20920f4c1b903d11306305848587ea1e0a227c605036a05140ed84498aa20d263ca87ce84d706cc30f8513038509862fa8778827f1ddc3bc871d0cfa198a09cc139002204fa04fc1f700861a14187826b0431027604f800d013908f600f80190c22036a09ec00b0f1e1e32042c0790109038645087bc810b10842b786a9089d01561ff8784800b015c02c805b00aa021404180eb027a34b46498cd919f6014c15b81f9047a1a2c35586a7000a08d41a480e083c719ac10240e181c2078c3c2400580a61a8469880050002095c5e5423d80a61a8469881f9000a000411c823d04ae0d2c6728d370cd61a3c3c5413d80ae016402a8053084204f45e18c8719a60adc35680e1089e382c30883f903d104f621080eb00b20154029813d0892325467e82610d5a390c7054449827a020c042805900aa014c13084491a0a1a946f88e1708fa33e2224c0531c8a1c3c64e426184c2323415d8d0484c30ae415b8c9c827b03ac0418085016a016402a8053000a00041308c9519fa2f6c15b81f90d5a1a8470582391a7a0d0412b868d1a22339c3358e070d6a3484442878f0fb2081c10282e505e20bcc1468cc51a8634fc07d804f0a6604f434184c11bd21d42130c0830102021402c805500a6112424282610d42391464c44859c4e3402130c1f90d5a0adc64c848504c2386c71c44498842159c0418081010a016402a80530dfa39046468df101c233e423e844902ce055c4fc4e4180a61ab47208e459c161ab42108e4381c2059c22746fd8d1a020c042805900aa0a9472187130dfa340a721c2b70d5a014c720ce411c2d386e70d823a9c8311f47038c909c7f0fec3bf4e3d8a6216a2350c1f90d42098411c4ded800e00046f64e3b8bde133271cc421090a1a7c2264e378782102a406ce2b101938d61ec83dd043538ce45188829c3705744eb480f9126203a2b3c05700b2015402983251c36159c6438cd3056e382a70dc32501d6020c042805900b601540298005000234b46498cfb056e07e411e82350d161a8412b8d3117973394335878b8d6a22143c787d9040a0a343898d328acf03ac041808500b2015402984211c6633f45e58c8d0f16038406e81e3015e37c467c847d0892159c25c85d68f1738cc02c805301d633f402a8c8d1c4e34040418085054a0aec6828df11c3611f470b87130d52340c3c58d089be3014c7138d01084238d422786a91be138d60298e271a0215bc6f8cdf11a1138ce19280eb00aa014c7058e33056e3252719c053064a382c356805900aa38cc70d847d1c2d38ce192805303f21ab411d8e0b0106021402a82b9056e098464e8e07193138c620f81f700a200a2717c5030bad38b644886b48f5f22943d748919c5622123c5c6950dfb199436286b511061e2c44886fc906321ac4184e2b914a1f62714c71d0ec5389e242869f1c2d389607e83b6816706f405942b5856a0acc1db4ded8cd21ad46f6842890bb224c42e4e23815e036a710c4210891385e210844a9c23108470b479b8faa18843cd88788f9738443e54e1f89c638763cb87d09be31a3c6f84e1b99220adc67c4e19847a1a9c35587849c2f1ab42254e158d5608ea6d6c5ed1b59384e1ed81d0907720ec708c8b310d904a6097811d0051046608c8129005107462f981d09c1f17bc29b4e0d8842113a6fec1b71bf9382e0fc86ad04793826281853c9c0f1a346f84dfb836e37ea44dc8b310751ec644987b0911f226c4474e058e3a1d1a701c8a510593806356823a9bff21b4428c8b310a121063d5886e8f2f1e5c42047f191561fc242ac8a910dd1e563ca88549be706dc6f94dfd8bee37ee1e881d29bf320c443587de9bef17d42674daf8bee36ba6fac80311421f0a6f9c5f91bd137c600380010cd2109c6f7c6b51bdb20b445288849bd706e40de80da9bd30f7c0e94de7900622844564de58f8e22ba6f1c0c303a537860fd81fd076d1dee1ee86f70ef537163b28dc49b8f0f946e34ddf8f2e1ea407747c1903e1eae45587c08f33209407787990f55377617e881f100322ac4004ddb884610942eb4dd9879617946d54dd78bae12bc29b4dd58a0215426e9c1070e5214e26e8c2d904f20f541db4dcf836617940e14dcd87ae048c2074dcb83a6073c1eb813a9b930abc1cf83389b8f0b5c19c4dc58bca1db26e1c12b036137060dc815503d136fe341843a9b7b1f5c6ddc8a30fc1037e06f801701c1101e20388278f36209a3ffc79b0ffd1fee44a87fa8fef22cc3fb4db981f600a20f5c1b903d536de2818538915322ac4544db5836a0fa420581df1b6720746d8c8b30f951f4e43b87d29b5f06dc0628dad87b6074a3e3c7990f8d36ae0d980bb038a36a60778da78f8222ac3d34da58bfe18820e8c1b7024a0742207c1b703a1103620783910819368e0d985df077e070a6d0c1b50c020fa40ee4625812606c2311c4ab098d16c631285b10c45367e36983b50bad) (q (ReplayFast.packedGroup 6 0x381c6e5cdcb19cd386e2fb81ce9c3314dc35cc5d309911ade2e7862c865b19a419646378d7218dc35b4dbf8a6636fa703c06f1c4137be25680b29bc7322c0738c649b97135c6724dc78c1a07aa01bc0370cd237bc70d4dab857222ce353823880171ec4005444d8d5a1132455c69f089909ae2ef826a8207376c081423b84ba08ea451c4651ce91e2e3c3878a914306dc6e5489d879236aa213c417084d0cb6349832c8abb09242ae489583f23862449c03f1c0d21fe0348e0690fb107c73c4877880639a20f1c1ef03c5070e0d981c283b306d40ec41df836a077a43ac5f71bc51dc63b28770841307bc104420783de081a0e2c1b30389071e0d981c6838306cc0e0442b882e10aa435c35b1b8d07760da81dc83b706d40ed422d83e208b2112c1f10449110620c8440845307c4114422783e2089a3b6c7650ed91dbe3b2876e905311b473b47d590521f523e4c8290f911eb641487ac902f21dc40b486990ee21d2421c87710851e4e43587929073225441c47ed912a1fb23d4c8950f51200e4508802902b22ac40a479191561e4242fc8b310bd2016459880490cf224c44e478991461e22321c87f0c85219643e86428b8721a42e1486390c6170a430c8650b85217e42f85c2902f219c2e1481590c2170a1d1c8170745204e40a83a28f23204c1d1400b8f22002a3c4c78900151e4e3c9800a9d3b06dc74e4e8d80ce3a321aac42106a9086e0fb821a84c707e413142058cde0812630c03918c137060dc8dc09c6b181c3de47e5849e1f9270bc1f71c6936b60db8dac820b06ec082428383f60a0a11cc1f9047108de0fc8236839b06dc0e641cf836e073a0eac1b703a908660fb8218842b07dc10a421783ee085a11ac1f904691136210844c85c707f4171450b884a142a109c1f70425079e0dc81e683db06e40f641e5837207926e2c3cd1b890d2e03b834a9c171aa475946a180e61a825e1c3fb1785206603d8e0a8ef717d43bd4595829a00a22c9c25f013108ae34981f11c2a08aa2a2c8850f5e044a2a1c4831c2d0cce1e2833106660e8c40c882910d2164c2ca85450a86177c2e14ebf80de383273bc03b1ced398e0378e338d4a385a3f0c6910fc238cc7314dd187ee3742419c2e502751f860f884190fc220cc1158441064a15040b8433b86760eda724c25f0129109e01b84269c0f09b404a489f808a125470347b784921eda3dcc89f0f710cb6124832d1c2b392435a4835812a003c06e434b83f20d2c70a413d827a20d275ec1f906861aac11b423b83f208ec11c833b056939962fb8e649d7721bc424c8ab109139de20b86691ced220612e88808f47016435a87a31c013ae63e084049117106444541038e3e175c081850a8853105c2144eb783e208aa75ac3d9076d22060fc88809c0300b40c2808c9117152422048818682380240dc0ab0bad1e8e44587a28fd31fa4321881b1101149629285d69d67108403c856f08990c8e03183229d6317bc29c4eaf8d3e112e210806f089522962c58a0a911b22944464ead8a5a16aa745c6791d153aae30586309d1714bc7454811916620441d14ea9859a031a753c0f702fa144401d81129d4b0f541904ea3854a0b4a750c1a11d3f010404b485b9066228c42d85928a7f07e4700453b8a76171c29f443b883e10ea74ec5f3039d3a6e01f80988f67228c3d9430b86160c0c1db432d83e20cb274cc6c50db93a5e39183b69d2b03dc0a546a1856e1a8241bc2a501b915e62bc88369d27130c25a85d6832b06541c5489f9036227a43dc8a510f6190a748c1f904751a6634f84810cf21b0a196c69906593a3e1ff83b68063105c01884289d17107c7454e4b8f561f32416ce4b10593a2e0278e8a9d1b07c434d822a9d17124c21d4e89834a3a1e136809c9d0b100430981e89d07222435a47b786560bd440587b69d03003400e86830a5a10ea2aec69306561edc724855c9cff0a7c14a83b68af321ac3f3455d8cca1ad22acc55d0ab2175a2bbc5770b9a15e2708c07b1c2139f62cd8e7b8a0615d273cc71d0d06198a73bc5110851390e341852d1c8536fe20f8dbe9ceb398c02d8e73911202343d0c86b0f41381e0cd806b01350d56354806f08990d4e1a983ad06a91f960f78e068f6f07c434980630455111e2108446864707c407b817b065608ac0a587e511261eda18fc323074e0c7a700c07b1c0139c609285f30a711d4627b8750960f39c45b483cb160d39c61e083bb077a2c320b9c5c507f61e020b7c173003205ba734c3671cd139be7378e7119d6093468a4e7184a2094c6704e6f9842305c1278c129813302461382f7182539b60fb8049042539ae1f486010d1d39a64fa836d16cd399e07d81348ea3179c2d0862c8e971d44324874a9ccb007c05f8dca8feb22543fa4e638d221ad2730c277055d086e343821a9cbf029c0634e5d8e3a1d2272dc71d0d061d2272cc3f70699222e40d888a840b07bc01a828d0409395e07d813a9cab029c06e463581ba09ec05382a28c6718d42e28632900f228440341d3836e074a729c5050e4d225e45288969ca307ec13d8028865b0cb41154e4f8036198a726c2d9076d098e13186a700da08e23ecc7d91c9722943cf4e499b76220a723c83311461e72722c517115a212e450884a9c87107c24a8045087539061d1881d116620426fcc1ef1bf2082271cc86f0c3d) (ReplayFast.packedGroup 6 0xea7e0c10d040d3efe0ae81aa97af06ec0de8bd68d030a743404e838d0a3a0a244c67105ee1222494c8d7017624a23ecc7d90fc93ef6296874c85770aec06f4fb78baa06dc2e581bd018e012c26340378d2e11a4122803686830d0411a4deb8cca092c3594bdb9f6e1c4c5ed8bb500d237aa5edcbdb01d62eda7ddc5e5079a1dba7dccdb308113ede3898bdb177a039c5db4ed780f63b5a7dac0d317793ece3c38bee8017002c0894fb1902221b2723c17f0a92391a5ebc64b0c9a00a25e8cbd717a13ebe2418e329f5b091c0c4808c97c33eb41024bd797ae115c5f04fad8fbe1e840024fab8c023dda74ac541064a015c0bc8e949f530fa42044fa79c5622143584fa5828a076a6f8c5f107b237c2729c6ad00f6394a7d1c6e50dda198a7d0c425084215ca33fc67f0cfa14d27cfc80710411b3636685d69f3b17cc05785d69f37177c781416182c205940144f998a06166429b4f97883e108c2634f958dd61b8c331473b8e761d043314f9387f218440b381e89f231944322874c9f1f177c7b84f8d87f205540f24f8b8f2e215a7c4c61102ae07a27c3c6f1099d3e162ef8f711082187a7c1c4f30bfe177c7b888410c413e0606784f303be1f2c2d84f7f8b6203bc3d6c7ad10f13df604580f288871aec221849e9ef7030c0ea4f798ba6173c2ba4f7783be3dd63e5861e9ee7166c7b04f71879202ec0e24f6f87be1dda7b6c5570bad3dae28085830a353cae2fc8f2a9eaf17e47ab4f5b8bf23d6a7b4c1251d393cf61eb8f3c9ecf140442f4f65845e0d4a7b1c7031eb93d1e3b08f469ec3049429b4f219e423c9a7afc15b035d3d761ff87829eb7048c7ab4f598bd63aaa7abc3df081d12fe1ef8df3097e09827aac3f51e993d4e2f587788fe71fcc1474f518d5608da7a7c73305f93c6e2f683d1081e0fd43058f1b08293d361e7838108293d2e03982349e9309dc10f82aa9e53382c226834e915b3ca44564f4782ba0d427a2c80305f53d0e1fa84149e83183c2424f3f816a0a3a79ec12303991a0634082168fff0abc3ff84e681ff03fc285c7210a153cee40887ef05213ce679a82ae842b1a0410a4f37900e204a79ac7d30ff93cce10f82a89e6313ec797c5e91d553cb63fb82ae9e570f7c3bc47f390061fca794c84b0a351e4e1198e588c871e4c3214f27878e1ccc3b64f258b9e1332791c67f08753c8640b88ae9e3f08c41a64f1d8c1618ba78dc1a30c5d379e1e38de70ed93c6640387ce8d4f1a9c11b484f8f92213a150cdf30bf20a843bc4f1782460c7278ac20b06353c4e28185729e23087c19b4f0f8c12167431746b78d6e1332786c12b063920263fd88089e171bcc3bc4f09915e21a430d4f079c3a139a782c6a9088d3c0e08481c29bcf379c17e4f018a0614d20e3c0b5038d3bfe098840e9dfb212c28b45238a46175a77dc5ed1ce9211616b88108fff1ffc4224ef98d0a085277bc04d04253bd63cb84e29de717b46fd4ef18bda074a777c0791c413bb61f8837b08293bae3d487d09c8f0164231869b011a391c2204ee9901a0bcc1b7432986523b926dcc0711b713b9e34d82289d6b1d343a382d91d690016002808c905f1a4c02c882f1d6e0b5c1f58ee58f221fe41574e3380ea38ca295c0730a553b8e34986b49dc3012410b4edf88fe10ea2adc6870ab520ce33988329ca71a1c0288e529dbb214c2a64edb805a060c4514ed985060eda741c265061e08622adc051087515562ad85550bad122624482069b7f1e84741404f809e36fa186c30d043120361798671040d1ec625586d28d870b641a8469f80e218d21b7c80d06dd12263d8811286131a7c24486c284770c2411d86450432085c1808293056a0edc19f823486130a6418482129daf1ab411c4ed585260eda769c06d0135389e0cd8e269da301a40538828807700ec17882069d9f018c1958eb69d9b212c4314ecb8fba2212764c645042d36de0958db69d4f05440824e778cf6085a729ce91047208646e882169c931a1c10c4e078d0e085a700c29b042d216e0be80650a92216a09ec0f7014200cc09e4dcb80d6066404a413d883204f40324d7f8086084a6bec69319a31f943358e2c978f01b472447dd9c56081a246c06f091a02623d8c7b10fb92f160228497013122ce091888b87ae21762fb840e906f19ac35a4833807a10a4103850d106520be349824b0451134602c824b1c01132e26585c909a120a634d80671b7620dc114452b857e22ca292c52b0a49028e0518c8a80cb019444547898c3e1b3e40a886e85c30b84729448b8502198a19ece3711061aba054c6cf01520a0a051c0a300da339c12f8dab09b233ba051cc8b1cee381c051848d19c90cce1fd83b68147028c645432d8f56368a088c6670d5d032e33286ae8147372c66f80a31915029619e81708147381c245832d19d201bc6738d7d0146224c6f140a39c0e06640cf8ceb02ee1144349841700be07c46688bc7178a32f401d88290a2203dc415882f0f1236ec3d8885d014a028c0658ea702220ccc1164d7d9c0e120c6714d7b807e02526bbc85f0f7d0cb66738e0708a2120c037805f09b235f470686a90d4a35fc6bd832d1aed3b1e2008ec58c2607aa6bec4d91c1a1a946be4ec38cd208aa760c18719d13ace08f81049cf31a74361459380da164a73bc4d719cd39d61e8840e9cd30fcc0f24e079916))) (q (ReplayFast.packedGroup 6 0x325c5088209975e160c5d54035977a0a141ea8e7f076e317414b82931936322c362866f006a08243ed888f0db941a60f580ad205940be3a3831c81631be4058903901be323c5ab8a11159e0db48208af704ee0b3459740b18df20fec81780b120923cb65ab8b2f14fa0f9c13b8f2d1ff902c60dc83fb05b20f5c6f083b70dfe0a0c01187011fae1d6c27c85f71f4602c2817c61303720fec16c83d5205e0eda833c11b025a00a235ec6bd20cd195e7ae8acf14fa17ec06786571ff9419e8309066a09f2acc303904ea0cf1a2438183c11eba2e1c56785fb019e077c6d8881d080a0d841638af6a09f2acc82781dea0cb17140ea5063970e0d8c50850618e06341282fc7c10815417621684ca8e0b0c7c703853a8d7b13e47e7875b0ebe1c0c1ff89a713561b4438b86bd076a1c142ab505b9b66077a82cc3e707d22a9282bc4ad2059225644a80731d890ed61d983a9076a122a06ac0d500511c9e08b802885bb0b743935055809a085a829c2db0051098e1318b9a9fff17bc2168fff0a69410671a83ef1e713cb679687be86630aa419881d88caf0aec3df4305879617947fe8de50edd0aee6d881de84c72dcc131835907820c1432b870b05a634141ba904705753bfe1eb8eff1cca40b2809c81f1f6f1eac7fe4d9f87ae17dc6f08ddb0cc60b7439083b70aca175a32bc3c106b21c0c27c8711058e3d746828fcf0b8a183c32b8d9f0d123afe202881f0f563eda6cfc75f0eb61b464d389ab1f45195e1eb88b31dfe074c262838d0b521d7c75f43218e520c822abc75f20250d0e08d8028860b0f045b9826306b20d0c1698375208e101440f87ab1f6e13e41e0835905a60dd48238405103a36c413683830d820c1482985568acb12ac25682828aaf17dc1eb85cb1dfe103c8248e6506060edc14186d10aae183c30990408aaf193c32b87851b3e1d8c2ab856509490c1627c85f71f2e0f5c2e582d30d820f041ac86ff0e0202c41829053880240f2182cde1060a0eda7dbcb2f1ffa29f22e5c5cb0baa3edc266505187fe1d7c3ad848a9c5334f4673824519f910c66468c8b048a32621a1c2c70e060f041ac8f5d1a0a3f3c2e285cf0c1e0d0c344838d080a207c3d584f9098e1c5c2668e070d7602d471487631fa60b7453e83d702460c821a1c3ff0e063d742e885cf0b8a3f3c16c875f06861d6c27c8f97098e1c5c26686790862122c1d483d71cbe0b02245cde109160eda827c0cf15651a261f483e5156502c6054828301621332182c30506020b743448662a09b012473b504b83d20d143c2504981923b1481c504787ce411a34fc7c108190a7610f8c8c84c72e6c131870b053a1c4416282cd1a0a0f041ac80df20721a7c1f183fb080a20746d88ebd19163264128824518024084646504787ca2cf2822c613080207ac8168de1004602b4331904385ba0eda820cacf170e2ebc81fc14903b1192632486450ec53fe67fc832084c7098c16283c106b2341481ecb57206e0f9c815503b911e1f6a75ecadd1c6a2a3234fcebd0efd098e16682c507820d64386869f04c60f8c15dc405103a36c481b42638d3e40e415d903d0ba23b5464c903b1916098c57b8251180140f634f82bb0f023af675e903b99322ef46468ed515ee0914645469f87aa06e430984011daa07a434f81eaa07303440678aa4a06f2d5c71a8acea06b2d5c57b8b8707ce3cca819caf7010e2842818cfb913f140be13d902d83d207ac03880dca05736cc2024ed587aa0c0476a5029803e05c2813c7210cc540960758c2aa04701a47e64ebf894e3afc24f502180da08d280fc42d098d40760568282a037033c30381dea03310b42d2853aa02f184c2008784a02b04c40ea50138eb6198a808c27d0f6136f61038dbd1d6d3d862d28f60a01f18140ef500d8c0e402e0678db48e0b1c143d85009904e102a803c3f9076d38060248e00a00b0344157500387ae3bfa800c1490c0a07727ffc5d3098d3ff62f28f708d1310bc3444ffb86da10327fcc3b305453fde1578ff58fee207212cc3d7081d08ee12c823a9fd73fa47f545798d3615e26f5c6931bd53e760db8f9c9f0317fc7c04fad80b23eb25f0c03517c13b0e2368ec29ccb003c7324dd58bfa37527e2c6711f893d1e1fd8f469ee7140c7b94fa58c0a3e927c3c5f51f0d3c5e1eb8f1685430f741504f03878a3c0a002c02b00093c561ea8f1489a311e426840a5820202923dbc17b0f6d3f4e1e68fd29dcf019c7734f278bc23c9a7f9c3d31e853bfe2f98efe9fe317ac78e4fef87e6371a43ac1b710e93fb61e881d09c0f01447034f5387a63d4a7b7c5f91edd113603d844c8437014410d4feb8c2634147eb8cc50d461d8a7f4c3f31f113f9e09781d49fcb178408583cd038508be1178e588c5717a427d862a9fc70ef42024fe18bc63dc27efc5fd0bbe187a224c44903b93f760ef8eeb01e102861eb81d080170284019800a9fb718140a281dc9fb3161c2d84dd58afe37527ebc61308021e027eac15507f20d327e9c5e503893f462fb81d28def1bdc1304fcf87fe1c0c3bf4fcd880207927e5c3e504ee10141d1832705511a0602182670d013abe017866b114520ce7018e2b1065125e24b8eae9d870924761457980ca15e47674fc9828a051c55a4fc7976e03945de4fc585ee081a7e1ce1504510cae195822a9c9f0074727403b8ce6) (q (ReplayFast.packedGroup 6 0x2f66d8901a8167173c05e80b2a15f0f346e750ad819a0a72855c501089142a604586ef1719429e0678da6a14b115c629502380d6408a190c3cd0641426605a9098980f22c43b84c039806301a851c1e900e207aa850c0951af601040e6403f807e025a84fc6ab00e608e26d3cfd31b4e03b284ed09d049a091c66f509d982a09046094c05980a09241238c20980b34041298c14940b0b3c5024307860e0eda601cc050ed6300a84dc365142120d603488349ae3361c620824d1ae142663e38fd2825b0f54107812d0631425e0398077190d28165028b9aa12b1be43c1509381122e32848c6a71ea21dfa847c06d1d21423622886b49e3f058c78f4a0588062812845c8050f75402680488b0940b0b14502508982ce0d42502ca051765421e0a18338a1071be41574a05859a281280acba50b1e2eaa75fc5f3202928161e080351fea281420283e716ad28165ab88230f5200d41728ebf15ee421c41187a9140a022c8415087974a021c8415085810e2bda576c08701122bb2841c0d11b8142061f2836308110c866e78dc5020e0c824fdc9fb06da0d8c57249fb93f60d844ec507d810e022c50248958c26100444a507786c62e220ffc1ff171137263098d051fae07a40f586f90ea605040648dc8a0df0f043b6506b8ec21e1281ec0df2072328a81ac2d907f240167df83b69feb28441b68af69f7f184c83446e1903a103236fceb9038118e637086390dbd3df637287b09e7f0ddc7df4f3981922272796c0cf1bbd3c96067889c9e2f376c09f4db59c96406a3f6c0cd1b69195e37f901c806b00d45d9838387b20986378826085572cc41558ff51fc50aae5ac8b3104ee40120ffcaf9043e2d6201ac03506ee0e0c1ac83c105ca02c45d28b8715ee022c1f2840510461ea40ff8a7d07ae048c78b82ab20c2195a155cac3207107fe1e08af7170e0f9420288230fda207c3d5881d0fee3ff47e98b2f016a0f5416286f516ae087c12a81ff054609d415590350df2341481c4f17811603b45c0c0b503992b0e200861320e529b61f4901a806b22cc01a46578e063d742e285fb03aa02d432b8689019e406c5c087d11b621ea440e80ef080a13c41b08aec8caf1a245598a8d0cae0d843d488230809195e5618a8d09e23df201aca6d006a41843818b2f159e0fa432b4dd98b8e174c2674dc189e203c25a8cad5146637645764b4783fa414a580cde51fa52b2e2e28f2494db0b1401a45d98bb237322cac27d076d0cc60da8db10fee0cc4408415382a616523fac06901311b4606281cc806b0b9405880350df21b443fa82d91e8e2c0482c903914da2d1c5528b510c0e13c421f81df1c3a13a2536c03505ca02c437c86d10fea2c0406f90390e020b647a3844707f61bfc53681b707ae048c78b83b71bc20c6405482830d0a0754011855702e529b6649870f0e1a2b2c64a8c991c6a117453687cc96030fec309815520e63f340648f2c8feb1b443fa907694db1eac53647f58da200d437c82e50162184c20090730fea03240f68dc1028203445808b47148e2d442788ffd087e180c3df889b10a213842df85531d8b1d4c7eb4dd989e237623fac0350802184c839906b0da300d438086f905ca02c41ea86d105b20fec7a387f5088e416481c80df19263b145a3843f16a13b165de8c93076e2b2c13a8f391c691b4636883c120de40f2368c6d100693af620080c91d8900d675e803507f60b64149829702460f5c18c81ff036e0edc13a829707821e0c59790370b8a1f340ea87f11e7d00d675e907d20720fec16c80df05ca00d464e507d87aa0b643fa4ebd9d7a41f283fc4f11bbf377c3e8507d9a0a41da565cac3087e2b2a838cb011ffa291a827d07116252c86278843f09c529b65368ffd16412e065c08ab320fa2b9275ecd0520720f04682907f103a36c48238ebd209d41fe823906f08093af640e8db11d7941b640287f7043e0d84836507d811613c47ee4ebd81be323c1b082cd1d7941ee39490798b36140c738507581a22d5a837c2cd20dd41962f283cd0d7a070a06ac0d701a93dee0968f7aa0a30b640db83d702463c5c18c868520a2085c02a804920c9403e06683ef201d1fd61fd81b91faa05541db8fcd04f601cc06e46ef81622e6a35ecde51b8902c61318b730d7a02c475f86ef20e91f163fa87c4a0eb41d483bd03907821d945978b57170e2b3c81b81b50fa236c43e987fb103a3f2a83ac2cd20de037c81c8c8e8ddf100430986ef20e634145ab86f901a23cb2839cfb71e7941c67fe8a5ca0df2bdc1b08b86a0db3c441cf82a88da3100430990690da1411610f8af69d7f1af45b9826301623afc81c80df20c6323a75fc6bd16e6098c058904707821bbc82290631d7d41ae37c8f2ca08b2dcc35e86ef1a0a100430987010dfe06e47eb8fb71b3e1c2c387842f09953ede0f580a720591bbe200861320d23414368c7010dfe0f542008613037207ac8169045014e0f543778211054502c605882931f6e0a5c1fd82d9036e0f5c09183b7063209d40ff903907f60f045ab8acf206e2cbc82087cd0df21fc43c18e3f051e17142e7875f0eb613e436880b509993ede058829301be0fec16c83d520722ef41db827516ae2b3c01a90408527184c66240b18162341405883fb05b240e406f8c9d006a38fc3b0829320060a5e81b8b2f14fa3edc3e642938b52) (ReplayFast.packedGroup 6 0x36c432b48139e8a204a77fc0cf1f493bae1fd906a9bd3200c40942ed85da0a3a32bc81d1fc50b7e1e68de8845f0b7c117439987ca3f8a15ec2bd0cad0d467c6815506a23f52158c0b517950ab6158839905593b8627c905c9c9313e4717c3310ba62f2a6f4c7ab1152373c17a8dc49b3f367c4354db5821e3d3a6cfcf9f0809345617b8dc499631c346824c7f878a178c08781c298eb0f942044c43808204d2608c3ed2001301e322874896bb1eac0e14b5180a2392256ec1490c0a0ce478c81dc9427284c5ae836716f5284e1ae836116c928166fa82fc93f7004400c809493d717941e68c071fa525fe85b8d14817b02f440e46db8fc60e3644686da806b0e0c01a437f87023fca14bcc7f1886039465840a59bd20a5a01ac37f014a00d41fe897f13d6367c1bf838d014927ae6cf90b492ff184c381904a8ddf17bc26785d30a790dfe5d980a51b3e0b9485a86ee85570f5c1554263852e010c18c40359766367c052837f05ca00d41bb837504c6284c04e8bc31f9e3c142d683451836307c6088549175d00d66cf80a505ca00d4377c6ef058e02747fa89ea806b367c052837f006a2af4163803505ca0294381897f140a2c6c574905121522d4453342ab82460aac79e437f86fe27ec0528c75071b0b1c1c649cfa02a28423e0c7c11fc50dfe4fd838106fe273c1e7903315b9273e4fd8acf06fe0e0450280cf139d27ee63a8d9f014a0b9437782c713f5369e8318b9a93f727ec04e89eb93d6305a63acd9f006a2af401a80a50e0631d45338dcd0b8a3d7263acb7b140a31d458d4d9f8592029263acdb51ff931061248c40982b09fc05f8dee8cf719ec33b831e96a302ec8534add970e2b3c5088af707da050c05880cf0f9e2b7407080b51efa17dc08381d495bb03b477581d894ff03843e749cf94222cbc53e80bb210a369a355c5990a060cc62168e0e86073d743bf860f0d561d8a180c60f0f090aee78c8334852f0c645c6821682c7140c2cc85ef085a14d20afc16302be00a2058c3ed203501260238049063d029650280b1014a0dcc1ba82d2814b0e0c05283d7139e3f42052c0a5139e281405882d304ba09bc1368265047e0a5c3098401205a008450282e50f061e04385870f0dfe1c0463a8a7f099621f415d80eb1a7e351c3b58d428577304c56e8c2283ff17bc71740a587ea02c41bf83cf139e424482480a5036e074c0e685c506220c0c24283b70e163efc81e80df191a327c64d876b03fd02961fa904901620dfc84883cf0702273c50282e5057606e43098d051fae3efc81690a303d21c2c387870d076e003c04a8085060202942b184a5066229fc5a8907d167b308460a824518250cc66338c7317fe092c63a42bb967a037c15d8c8d07d6087c19849cf9b3e273c50280b105a608fc132826d04de097417280df2072323464c8c0115f2322a6cfc61308023eda576c00d01b9284e509826313d741f457689d8939f02d450280b107020dfc1fa90491b3e3b1c7708c0113d642144e74ee181620e041fa9049016a01fc8498ee09b3f029c6cf80de9dc3224c81190369b3f184c8164c7598ce31cc5ff8c6518de31d4017866b040e11dc71588851bd52b761468b2e93d72b744f54af98d2619ac0178fa7040d284e57c8a12987717e40db8f2b0dce42ca5cec5f707ae3dea5a0c3bd08151afe10e834c86871f3c070818c84b3400c1eb81b70bee22cc43a8e65068609622c7c729020e3daa155cb8d1dc20c62058c0b1187608361eb8260816342ac5a08035140a30ec1eb81b705ca163c30984011a0a3f5c37c86ff0e022e7444a82ab016217dc6cf82d30d7e083413990231ef6025a155d047142641dc1554b9d836e0f5c81a4b8d86321a1418e458fa1562d0461d8bb3006a40e406f900305ca02c45d585af14222e942c78c96968342ac5ce8b41187606dc17286ef01a22e3483f8ac30c26100477f507f8bee0f5c0e98abd168202d483f8e349e3f0fe478f500785b2401a862c081011208aa855cc3b07ae3d0a84ac6050b0642aa1d1c7d3074541c605a8dfc95f3021c57c49cf942627844e789d9079609dc1f78c3f1c6a1e943f787d101da0a3c3fd9070a1273bac07646438bea1dda111c21d069d088611182210c8505ae038816aa10709dc147507580d202527bec365010e062a2a8c6031136214427385bf0aa130ee53e83831efa42541728b5720ea30ec14b8bb304ee02ec7fe86ef1b4e1efc8498d050fee0f9c84142979766281414b5093a126280284aca0505ca00d45ce8b41163617943778b8d01a213c444e508985b24222838c24305512b760438adca09f17bc2634c3f87de36c43fb81df055e17ec84a46bd8d7a3ff261dca05165d301e3e48c0686a3427c1a84b318cfa19dc38b4a7f966202ec53f4c2d987630b41278c3e86632be456a8a33151a1d941e5827706623ff27bec3f517112d6637f8f7c967b2d6459e8aa51b6a41c25c4c3cf08290aee5c4904f15661efc1f7860705750cc619887be980b301460b8cf704963452861c6131bb5430606880ee889318142244db587da36d285cc5e32171426e1f68fdc93f727ec84d8ae8a17f1f6c4478638a17b135468750bb8bc60efc85cc10b038542de1228cf6940b28141ea86f6a16b00d45cd415982b21e4a859cfd71a0a184c3518f169feb3fd45cd50b187e6105284dd09b170d)))) (q (q (ReplayFast.packedGroup 6 0x441c6c885c51f421d1c4cd841f0b1a23240c9850ea20f13b44aa4de59bca3eea28ac7ab115242bc28a8dc4a20b1ca40839064a207182c6ed4e4f97de189c3148dda9b23108c20f8f9709921b54580c0b516023eea4f5c41f1a552556211841f084a17bc29a904f09921ca436a80b513d51cde210841f08ea118c6c8433f9c9e037219dc33f067518fe442888d112e1b7431f87368a9725546a48d3b08ba34ba2a3cc97192a186465145118a2233642a58d368a2315242a38cdc8a1f1444660850f1995144628985111a5125564aa8d3d08c234b24aac47308b634c2316c5e70c59242648480d312a9440601e84288bd717ac87a404d809a3ac287fc24b00b23f0a6bac4871ae937fe6ff861c80b7016c0168183011943f64fd813a861b069404e404d809a0c3287dc8850c6d43e6334847100611ac633286b0a1ef158477750f587a61dda12dc06d0086096c04c41cd87a20732879c6c5051a1b7235cc5ef0d7214f27e1c6931f8543c659e82510496337a877c3e90c021bf2782c0cf09e642aa6b8c60d07e607a2215c673085515e612085788ad715ac782480b90163a3261ccd71048e090461c504d923a247c1ad891a84d309a414d904ca11f0c948474cf799c233dc1218c16a1db0a3461150eba0be368a874c57f1fbd439e61c876b186d39fe1e88e7ea1cb174c2e485349bf317bc29a442b9bf210aa871c3d30ee93aee75d861c9ff3050c1f68c4690ab0f541058ff88c37179430d88551b8943868578e4b03b93c3616c83771e19437e1fe86131d8e07a40a680d4a1630f4c13047b187fe1dfa373c6e70f613c1e0698f06915b3c9c39988aca07f0f140e14fcb904e103261dc3df18753d862f98f609d5f09447574e65836e399258fc3bf163d3f161f6903e845f0df41174f9b87a242c2794c0391f8920be1e28f9a8fc3092c417413d8ffa3f2a033c0670fc10186030813c80f301e479450dd93c6161c59548a58b22229286dc3cb0ed942161e481c4963f0f2458f414f829e0412284c1170a113166066908498ab0fa47ed4017802e00340634c4f9b26313c62a8c58a1b3174c2e48538a00f16c475fc567081910be251841f085e198a538c5dd0bbe29c258fc3cd163d3a9e1eb8ebe85b7141c16d4d9b8372401a6ccc3bf0389364e6c98d9908b2366a62ac45718a9364e23284711b2528867c28a208a13142475350d78bba176c5cb50d59b662d02869c3bf077a28fa817cac70afe2b325a3c3d7168e0c7418d81f720cd3ace0fb81f904e50b6e16d8eb29d4f0b6c7534ba387d2102a4bfd02f0b0e16445d1452992fe338206cc00f001a0362291c5290a453eb680b84011c1607a2416c82d1f5929de2ee85df0bb629da393c0410e4e026a868c3590811429e55f90a7151d3dd61df83bd078229026c2cc8f1a22039c6344d6b9ad6361463780e51839361607380e917fd35d60378043013135be3e581dc9ad7325462e80eb1801311e3008f7503b90cce16c833298672c3c7c28a588657018c1954c2d986635ac623824504a230b26b5cc3304a609246164c47985e092c6b54c339866311c120824d1859311e6c28243188d30ce6ba8d6f048e30ca867c9db0b222bba865d0cb18e1433683b8a0f0afe282a865cd3b01d6307a864c3e7201141f683e8b98a18f16342c88ba0a16f0f5c0db90539bc2414c1db50b58e5240261e0900920dd42ce4e8858d158d42ae30083e9215318843e581dea14f0d8455a433787ca0cda849ca030b1a2e52843cfb903bd42161f78faa86471a5c191507f87ce1e3c5a08a9c9e230fac788507d8afe2e527bbc60107d23dda817ca0f0b0a281a5c6c31d0e3a2e3481750778b0e16345d4506b8bfa1532814c0172051418e63f8e4b1821417632e864b0e99415e70382151cda132a828c5f10f1a1dda825d02b2035195e1ad8657016141267368ef70399201e1f688069ee71a143a44f438be63dca73fc5f303a5367e1e88f42995739f46558662942704041db416ba06a05aa1a3ca1315ca2b841ad8ae8824310040db83df1bc230ea060c0c1024207321a2c345071104061a3810085970f946cf41959fae0f4485884010c2607a41a28ec71a0a06dc08083b7057a0b2c73f819503992bb60078aeca07b003c00680daa073183c3c150378486323281ac01f00320362813cddb204e175a655ce4f00460362652ccab194a091465942e385c60eda56ec3ed06ba0b5c56e4101820240ce39182e2a02b0b5c1f68adca00302ec04390a69feb08045744a7f836606d451441cf8bee04840e7422f829e08ba368c3db0da1062e0c58a7f03b13f9e1b38b9a9f7f17cc1ed80c11fcd3e9e0668fdc94e704245394f7d8c2239ea3f4cef9042a39b410d8ef70ddd073e06181ce844f07c43f482269ef70f043b74f6b8b9e415a7a7c10d1ed5201e3e788071e9d3d7613b83c30f213d3e16b835f210d0e8e16b83a285ab0d7c17e42918fe21e44177829084471f343e887910ff60b5411182a88def0f7437b4dcf86b640aa68acd151b9d367e1ad8d9e940b0f145028c7e9cfb008400d80d88d7f037c640439f873e0b5435f82a88b7b0abc3ff87f90b7a1e42422c3eb108937d63b08e7c9b6b0f1463f8df51b691c96392850905c53c665cd8f19170d0bee16b82fa8ee31b54394877094e704345394a05821e28127a2c6f10ee53c661ad8b728caf) (q (ReplayFast.packedGroup 6 0x1340378cfb19b234cc2a5855d1a61261e25784b500a2125c6968c6d013201a44c3489f895a12bc25a855b16a226cc44f82db132238c24d9c55b095a12bc25a8b51134643dc16d8e31135701d46b549a39a5a31b40758c1a932301bc0348d2d18da261e0738c92809b01bc687809f0099150e037854284af095c729455984ce35d225cc19d091e3ab425c84af0ab122b62f088ac80af00bc02b808c91231a3444886b092b7199448c49538cd624624a5c35b18e90b0e161809886830adc1a04919854e017c7e146c39eba207a32cc4f31b4918a61f483bf0bbe417c0e2445b86d21962212c5030b2e14d2180c3f506010ece1d983a9063110864ed8ae306d22baa011c367081900761fc815506ee1b0a00ac01508b6109400e80230c16246431484211a0a036a495c3e91f0119862ee8660865b0cb44374919884a440c1d88782922b0f04735490f8c161df2480c613090923e61e490b891eb021c7ee48f199ae33d2477cc6d19ca0a3469948e187ea1dfa00ac0151355136622e8477189510864708425084234b464984d91a69238621288e109ae135464e48e1992a109426f8d40884b00544d584fb0e16109246cc21f19a5234e8158c54919f343441748c98ed6303245ec3e9168122e62ff861c8f4f0f9c20546cf9bbe077a330c3c10d1d19762ef90a48cb331546d98fa88ca7161c34744238bbe0efc877441f8d9e1872071c58720823152013c78720dd00563308027003a038c00a8c3b1b260f7c7b785f90c1e107c0b6890f07be3dbc2fc841f1e163dbc30a8f571c7a336c4d181451191107e6e681d120b9005600a85dd1365005600a80e3036e17dc86189911e0a243a17ac5670811038e20f88ef01c60bd220fc8ef002a2644071c0150bea038c309890f07d2406c1df85df0846107c3e687ab038a02d47c340e3803a008c7b18ddb12b606e40718fb5121d0b8e2c6861d108242e211cd0411c690056279801d0046238448080db130e08e44788659003a005401182cf05920a0c47a88f901a2192c17180951172021c600464b8bbe2272171c3f5004e197446789eb036e0f441c0837b05c508e62ff8023003a036c329864b002a0b3c164821704721e9c48c8915019e38d43e687d10f561ea47c780ef20e2234a3d3c2c9059e033c65380f121363f743d287a707de36c43d5892b12963e3c5e188d9117a3e944a948d986f62362653cc8d0486092c673894f8e2a329a49ac24319cd240620086130046418481648e189e6007401182d1058e0b3406e894f126a2384763890091c30344211841f1c6a1f343e887ab0f523e3c07788e1016a17dc26451078de23caa852c61d108220ba820c7cb0c393e9e1b984149f430fbc7d34f0b9192161c4d14de787ba3c2a458c3e70809146e63f884f0a35101e6f388b1072e101a264c4cf0e2613227cbc27701a641026f4cde905f10c761e7831c9c9f10047c4445988b230826f2c4012059364e0db85f91bb50c7616c8373063936461e090809a1b21042d84cd79856090c6854cc18e1e3412629cd4f1a260bcc6744bd1a13a33da4f5cd9f119d23666cf88d8933721bc4548f2693231e1c4d9496981ba3b1a22dc45b09fa18ca17ac2f5136512860678ca288b7116c4c844678bda18ba22dc45b09421c54233842112d211b469849698842107c68f4467883e11542308d2488b7128422d842108aa119c696445b8842107c2508d2108b6347a460c2c701b91cde2e2840e8943230439b84a104e23522460c8c108ae107c69148c1884234ba39bc015003a114404c84a08c37364c231847908de365228ac60f0bad13de22a846118a110ae01e842a8943107c250851508c6115427b84610e2a3142291c46d18ad145625084f70a2a108420f847908de1c546ca45158842107c25084f7189611b438a8c568943108420f8d231a5e116460f42f585ea23ba212c5e91f2d0bd625082f513d6108469c873708aa36446a942f589421144210801d002a107c6298de5084a347c69284651832026420f84250842347c2508c531bca349423082f50b6221bc3d590af08ca306469184511152371428a81a51a1a066c66b87b704be33e228ac01d002a025a17ac969084a107c2108d1f0942314c6f28d2508c2348c2328c19037e1da417285151982042417a88c1034a343228ac027002a068409a42f585ca192c32e841f05ea1d2469444258942109422b8c531bca356a212c4a10842314c6f28d3108da34bc20f8bd10ed2192c211865d084a1ca43a385230bf6186c4d54425894210846298de51a6211b44d585b110de1eac28a8fd3133602d42124de58e2a351a629c4a10e6f108420f8d2b08a634e227bc4f70842107c39b4c4d88e2429239bc7371896116c626473788ce115462944f788de1cda212c423083e10942f7853d099e041c36a8de5215d128625084f7135536467278d4689ef13dc4c844a1894217946d28991083e21bc3d588a91fa63eec05a86d509f2132a27bc4f71b211286250899092ab1f0c42585188943128427688a91f76107c3d589551fa512864378fa1094215f42f289ab0bfe187a250c4a11f4313b46c844a1894226aa6c8c5e91b2125a601a8968894313b420f85ff094221bc3d588a91fa63eec4aac0b50daa132a250c4a109da3e844aa899a9f4343a44d144a18bca187c276841f084212843b4864b0cba) (ReplayFast.packedGroup 6 0xa3427c8ce7099603ac2168c13084e04dc24a8e3d1d8232f2450c0b50026009427c8d3f099603ac2168c23084e04dc24a8e3d1992061c6a5474f83ee02d4009801b012e382c477874f051a308c0758d3f0e2a22823a7c1f7182603ac67387151d661d3c67548a19d6635543a7c4651241109e00980250bee228205cc325033e127446f89190026006c04a80970cb61954326865f03ee008436082c70de2109c05c833f1915109e00d802101ba326205cc451017219ac31b88851c0638ac2138207101a1f94172864d0026009432f895302761d3c66549538036008421680dd192124660cf83590e223acc49348df816a004c00d81f70192039c07288df0daa24d404b809512321c4c67349358e2635aa46fc013003607dc46f809521da304a46fc1f90026006c0fb88df051a337c6098ce700be025c138849b092233ac6748ec319c5237e0fc80130036308c6818d3f012e09c402f849b092235546a58ec31a4d00de0cf83a5006e039c072893503f2004c00d81f711be337c6098ce704e2025c389870f19d61144676895b19dd237e14688de926b02d47e88e5091bf07e4009801b03ee246404b88df04e524660fc84510d8224d46818d551a7e19ac48c870f1ab924d6389870b19fa34f44a98d40806f0fe41fb8e7d07e207e4009801b03ee322c646828d19360b4c49a87130e163acc64c8c95193a025c01b84d51922120c649493587ee39f43888c9a91bf1c44611449d9c620d640cf849d016a0d640fc81fd1faa05dc05c801b03ee00841928ee903a6304c07280db1915074e0fc81fd0bee386c0e98193074a0d3224ec0b51e7a193432f8df31ed21d3c0fc81fd03ee33c41468d5f0bee386c38981d31a860e94075834d0326309a0cfc49d033d236e1f8841387a237820cfcf07033e172c14984128b9708fc0fc8013003607f40fb8c24833f3c1c6c280bb047e02d40fc81f708260ddc1bd82d307ee067c72980eb0b961c5438990f11aaa0a3467545cb83f207dc49a8cfc833f08fc00981fb003607f404c819f09f2236c1db8bdb0b95236e00d81f709f2386c1f088db0de217d410084cd19ce388c6f14413847e004c00d809511be3b9c1f884131d5a021c5da8de09d5b02d46fe8e3c9ca707e40fb8b3d18261c4487648df817602d472983731d963ab446f4f07847e004c00d8c1d11e6361477180951176021c5da8ef112663b2c7734ef187e23bbe2098de09dcf08fc1c74ee386ee0dec496893307d20eec8254c2599ee3f5404a4c1d9f260a4c11f865503f2004c00d81f7012a22ec0438b3d0e2a1c347068c1d184a135460d449d847e07e4009801b03fa07dc1ac909d012a3f5411f8013003607dc0fc909d013202d40108ee3047e004c00d81f703f2427404c80210482093c680849d19fa039c06d8c8c9dc7337c1248ceb093a339c06d8de29b0b08fc05a81f90026006c0fb80210a5233dc04c849d01b63612765c403016a394c7188ead847e006c1eb8f3d1be6428477880351c4230aa729c0b503f207dc03f8087213a33dc1bb8e3d07ae3f42728c9130176234271ec8b5017622ea718c8eb0176250a710c9830f0e26ba70ac35b2029172637185c90f0617142e7877907521b4a2e4c3a5075e1de42e486d29c0b151471f4ddb8eba2d426e9c3bb06ce10123c2c7030f0936de3a18db69b7f03c43d68620989713dc6254db99f7207726d9c6010bbe16448524dad8eca178440a4d938c0613c421f84e88dcf0a043734d75a03613cc7964d718b0a35be27a85b09a6b05142c38c469a67184c6f241d982820762696c6771c09343e3e586589a1b02240c84cfb8f5a03c2672c5870c3d336e364878099870f442f68ef11986103a66cc5fd0e75335e3ae875901e9334e2c38fde8acf159c30f4cc39ae200547f74ca78c160fd43c04c75820e1eac8574c3b9b623682606c0b51b592d46307877c86870fa41a181dc968f1eac45490af1ba61db24f5cf071c6919a62f68f1c8a37178c087851a8653051484a40919d1a0ca4773408f8122023c01440478cd2150c6714015814e011c00a49b383d60e940e949ab80d23a824d1c31f1c0e1bba34fc69f1ee11b2635187790d92047a4c8c0391c0638ac7e0910080af05e402b498780ea3882352c6c90d4a03d244fcd45194203a4614478d8996086c673473b8bb6187a005d0af00163f4a393c5010bfa153a34cc6011ade1872345c3330ec5005600a8db88cc7005486f462d802a2d1a2eac01520a5157600a90b68aaf0054828454b802a419a0afc01502bd054e00a815284b3005412c40d5802a0352245c01509150ed600a83b48a8b00542ab4161802a058208cc0150231142600a8f94896700547d1430f802a1cea094c01502510b6e00a8e50827f00543c6411f802a04fa07ac0150cc500a600a802881371a4c02c866b049a00bc04d8eb7019602341af8ecb1dc5032e3358dbe81371a4c335824d1c29013644f809b0d32013460d84b518da12bc0758d2c8137013425684af096a156c5a8809b023e38c44d184af096a26aa04dc04d0b9e156c257862d096a17542e98b511d620c3c6e189a31ca6301486590cf15ed013600a84ab095a12bc25984b50ba6156c2868b5105ca014434381f7130e013404d80290e4e05dc07a82db0a123ac4777873d18da34cc2a58d311986198c019868b0a8a032a026c06d00d6))) (q (q (ReplayFast.packedGroup 6 0x7dc02f80cf121504de06880cf11ed018e73e805f0e9e07dc09a803103f207f472c8e7d00be034447b405f991e0bcc645403b810604d40fb81f904e61b040fb81f904e61c54163898d0cb61954326865f00420cfc4ab84f101a23252018c135010600dc192819100620fe41fb803a808f004c010885d018d00ee73e83a5047e00ec09b81a10a66018c22881cb012609c402f84f9008e127a02fc1f9002600940fb8cdf1a0233e441990fa808f14cc2868013004a07dc0e9805f008e33ac69288330fc6034411240478caa07dc3498eb71b76220c3598837008d074e6478c97193232443498202839707e40fb81ca80c714cc32681f90026197c0fb802100c609cc0e987150e9235ac80180c680c707e4009801b0042025c0e880628343193432f81a10e8d018e0c980c718c6319c6348c7118d6018c761827118e5074e0fc801303ee008413987150e2235ac79580c683971b0413941a1874a09820cfc4f3192904de1d2864d0026197c01085310e8e04dc06381cb0de21de209bc1f9002600940fb8df3026e068413987151ad500ee73e864d0026197c0fe81f700420c643a48f57018e31946348c5d18be0bc40cf4031832204d4041823f006e19340fc801303f6197c0fe81f700420c941a7834d03a6031c6328c67176e31a475a850d006214c42968c5f18d63184339803b0fae1f7c6dd88311d1a10a463684511c1500c601b8013004206440e980c7176e07ec32f864d064a020c09a81fd03f20d3c1a683b71d6a31a463381f718ca08fc638803118be0bc40c388c502ba18940d88355101631b2018c50d062e14cc7338c6b032600f43398bff08de20b4018422d85e21f940c3836e83a707e409a81fd03a60d3a101cded1d85074e0db864d002607ec00d81fd004215741db83df1cb906460108013026a00dc63c80c707f606420cfc8fb019a251a0c8c0210026006c31681f719e234645f281fb03fa0edc0e48ccb05e225aa09ac083047e00dc32681f9002607ec32f81fd00420c941ba837d026a031c0db8191033e1d2468382031f260fe41db81c9199609bc1368d57184e1a4c02c8eb70fc61f9c70187a109a2353c1168dc7193e16a428681d2845b0b1c45042038106193432f8375033e1d240c88379058e39f464f826d184e03a46a18d6709f6388448441d381d2350c13784bd1aae43e4694419f80260084192803701060dd41be8135018e06dc1ef83fb1bc106460098021064a00dc041837506fa04d406387291ede1ca40098021064a00dc041837506f20df409a80c70bee06dc4628943135e25ac4c183cb0e661cc44cb8191033e26342c88589134e267c28186091d2610920cfc57d085a14d42e685030ea2267c2c389a683230d6411f81f903a611440cf8cff04de3524216853b0322016411541d38026006c0fb8097131a02246048191836e041c0e4819101c2378441083e30809067e2d08599134e267c3c385fd0bba066e2b3840c826b04d46f9864d0cbe1d2463c88c503ee319433881f918ce08fc137826d18e643145ff413583f2319c0fb8c65047e193400980250cbe04d462f80390336074c17b819f18f222d43a6810f04de09b46398bff0d26016475b87e30fce380c3d090f909a231ac2968c7083a707e463381f718ca08fc137826d18e62ffc335869300b236f20cfc1f918ce07dc632823f04060bdc084810d18f2238c137826d18e62ffc3498059030a022475b8c710fc614b44c88c6a833724b445d810911a9020e01b81f90026006c0fb80210106244c0cd8359033e031c6328c67048630745ff88f31dc602520cfc0370106066c1ac8913002607ec00d8021033e307416988f307ee3b8c2ae8ee68337244c0fc801303f6006c0fb80210172031c2fb819b0a5233dc2e5819f0e2a2f1438882d3098e0fdc3868e230581066e0098021018e244c0fc801b03ee42740cf8d7b126622cc1b3892c8107249c04180370026008405c80c7036e236c009802103f2006c0fe81f705a60fdc72c819b19c242746bd80991faa057427c80db0145066e0098021018e17dc0fc801b03ee08040cd909d1af637344b5419b83f2004c0fd801b03ee00842948cf70aba1c546bd819b1a2218cc68e8d130c32259a05cc1f903ee3194633824118d1020e01b81f9002607dc0418c6518ce249c122824318e62ffc24687150e1a31b463784d518ed020e49380130042031c0e983d707be072405c864d0036197c0fb8325091632f40418c13112602640d28ce90e9233c480c8513132d020e0fb81f919be193432f8083049633ac388870d0e9233b467a8cef19e219b43b586970d8a1b6c116448b8026008406381d307ae08044b541d380260084063819f036e1954326865f03fa0b4c1fb848a833f06dc46d40b9806e004c0fd81fd00420a9405c80c7036e3a8c1f883d1076d02e65db8ef105a500de0cf89270172250c05d8037016a0fec24e8de103a6235c1e8894d11423b1c47b80bd87d202f47f141d3806e02e44a180bb03ee22840e980d1016a109c136893483a73b1c1fd80b503f2006c01281fd069e0d34647876101ca03340b68c1703a62332450c01b0042037224ec1b91cfa12723a7c0cd12ad12765e68fc704da2ed205cc2c70171109e645828d193502e60cf8926806f250c1ac819f016a07e4009802503fa07dc24e8037069e0d3405c874f1142) (ReplayFast.packedGroup 6 0x546ac8665199a1a440308d450122346c04f8d650a2618fc08840918d2219945f38beb030e1abc4428883110e22346dd880f0dba18e474c84d70d8e358c650852b1a1209247468371064e0f0404840838d02351434382671c02020c2798ba480c300546ac86910d0e099c7008c7b008a333424887f504b602646508d0900d607c40308cdc812f14b42ad404f81d2328200ac0151942013c61484970e1a34dc26f8d62809f0054650807f01ca31ec25e889e802b005403480731852342402780a719e5005600a8cf3012e029c61440fb81d63512053c26918f603ac0534015802a1a846844015802a029e38a8d44809f025c6148243005e19e4006807100ea337469b8e471aa2124c7458e81087633346b2850d02f203dc244401580ce356404b8c29048600541378d1b009e114422f84751a6e35444558e331d1615842a08d63199a0c8c66e404f80ce356404b8c29002a09bc68d80fb048600bc02c808d0f3e1e74715880d1aca060c666804f090234dc41480a70479060e0338d59002a09bc68d8097185200bc02c824301f602343cf8e2b05e2081c33787111ac103ee0c481831aa23a2c666401580ce356400a848101f634da11ec4d518f6358c5f087071ac103ee0338d5909aa1c346b1401580ce356404b8c29048603ec01780590cf22fa449080eb18f6012c05384c3087600a425a85070bae08f44558d3710521e743eb808d002a3544745852d199a064e7948d6481f719e422f84751a6e0c246a8409780d209c45e2406780ce31ec02580fb185201a404b845108e602646a8826d1c86389c4d587c11a35025e034804b048a1a4c33586b3110a220c7158dbb1da234dc2418099012e09b468d87e51d9e064a07dc06718f613146b082450cd603245f38beb005e11dc6f590ff110a220c1528e2b1b76078c103828b05121f8426a8d3700ea3952033c06701d630a2033c2450d2619ac0348045065634dc22e87dd092a3544288887f1a3615e46688cdd199a03ec03345119aa2091469b845d09da024c3a38d1b033215dc2888d690c66186457947dd808a026404b826d1a361d1c6a88e431c4e3a843e0cd6519ba1edc6664747848a1a4c2bc8cd103250cae0228069048a1a4c3358faf0906358c04c80970e8e09b46b08d1b1e461f046a8847319a20cac0c9cccd032633723e0c4830b36261a3c2cd3709aa351200ac18502fe333400a8cdc8a633d5c7b785311fe11d460db860f0a063a4c7a146758cee19d43b94171802200340b8414b81ee0cbc0bd814a8e9f010c76947478cde081481d90f28e7720bc4208cd282bb183c0ae47318e52229c837417d877e207440f8db10f5636840be81c28e4f094c76d470b87d641b2294c4f30a51036e2f780da8dd315fc39344f78b3636da22dc3bb08b5118e23184f68db7199474c446988d231320aec15d1be91ac634686b0876b0ffc3c243af875e0ed235bc6e92021121e2438e62873f0fac6e4429187860a42110c1f1044104f6412813c872f0e5c1cf430387fe0c0a165c3bb059519c63018b208c5b184c7d6462b8c1e335c3c045898ad2177c2c446258c1e172e1e983f50b43336c2424589a20e28d22b6c3e91ae915a62ee8afa8acf400c0ca42f585ea187a211c3e91b9e3042012d10700490c5e2ff86fc85470efc1f486010846102c073905a804b00941628e31004a0b1437885f51e6242c415182c7062e0f643bc431783ee004c01080c718ca2ee40008317070e02e218bc91f11a2244c48e891b209a0efc2ef83e505ae0c5c1cc42a38026008406381f711ce00d44b38941017631941638201124906462798e28804b06443b481f71cfa009411f82a30de204dc6458c9b084e42fc10242a3804a0a8c73e813718b90a8e00980211d51009601290b105a607ec0fb83dd0de60a8a2aec4f3218114a6068864a8a1f237405d8930898f3d4c38584c0893f1044647449d9a42313469e448d826a03346ef448b879a177487582f7201111be3c383cd0816209443485dd20121ca48758107127e3f7c874836f0afa24ec49b842d0a7510961e6878706c210221b7c5851fbd0d0e2f283bf08160d0c804435587d2234a1a7c1fd03ee3a921a6c5010a350d0e394881f18ea0c7a19fc3e50f823ff218bc1b3103a207c40887ab050e4212112c60b0c55080e3058f6283a718044fc40278bba009a0e5c5f51e8907262c6873a8343158c2d641358c021ef206dc4f9203d020e2f486b680c743c459e8d01048633aa02fc1f903ee33d468582450e2a356a01dc8a90f560f1c16f8d151af100de16b8db4806318140a28342804b004c01086f7018d00060fc8013003607f40fb8021064a00dc041813500621ca401d802507f60d3402f862d063e031c0c98c6518ce025c2288671047e1b0463986370456221400087dc80bf25ac012c03b00621ca409a8083006e004c01281f700420b9402f809301b6031c2fb80630342314c0e483a5008e04ec2168f00839306dc0fc81fd069e0d346f085690ada17dc0db872903923a4c7cc850f132d06860fc8013004a07f42cc813b008e0e941a785630699018e012801b0076020c02f809300c605b41638191803600844b44063826a00c40fb81f903fa0d3472c83f900c5036e63282f318d1017e01d813503f2004c00d81fd0042025c7ea80db026a07f40fc80310076004c00d80971faa)) (q (ReplayFast.packedGroup 6 0x319a012c5dd1e123c9a00dc983004a015c2ee81f707821e1c67a801b059a0b1403388eb00be245c1f39009091643ac394896b020e0d3a02fc057004a1e1c02f806d89e6351a033c7871f660f042ee83db1bc20f8c023401b80ae00943c383c10bba000403382d300da006c03dc3e5008f0184205401b83ee33d40fc801300362474498820111e2257c023809480db00043c381f90026006c0fb802111d6031c63e82a31ca2143c05d88f311e20f9423783fd1f120252033c00103ee015c012878719ea07e468580130042019c47580c718fa143c1f2848b12d601b41ac834280cf0b1c00081f700ae00943c38cf503f2342c5f68fb3078217743b28067128601b41ac807b128e257c1f382770f1e0c9c720407b802607ec00d81fd03ee00841eb85d506360f8c85a406d847e3474136826f18562be46ad4067858e00040fb8057004a1e1c67a85dd00ce0d6c17990c91291019e02b80250f0e1774032c40d00c3209402dc8690cb1015e79889a680a30f54199404f9dde02e2012c025135d01365de8de0808f0f5c09180471e79012e3538f510ef900e63b38756805b1cdc0f44015802a3564016804b1a36014401c823f04a6093c1248c2919e634240228e430e9e1a1c2ad8217043201b414c82c31e1a408201cc0391a6e01440268cdd009e012c68d80151ab2333402b8d650e4e1edc6148d09008a164a02bc051007234dc0258d1b005a00546ac8ccd1c8614b4614855b08ca016c3ec8cf280a300e469b804b1a3600b400a8d59199a114424a808318510136026804f805a00546ac866b0cce33cc04b8d64809b012c68d80151ab2333401c8d37005a1c9c61480451c4d00e60258d1b005a00546ac8ccd17d211fc01c8cf304ae156c684852d1aca1edc87b8cdc807300b423f804b1a3600546ac8ccd0072093c0268c29008a390c6b28e2719ba1edc0bd8d091dd21ab412f908e809b012c68d80151ab20134684806101350136016847f1c21012e00a8d5900961a440488d36809700b45f4804b1a1209740278c29009a33cc028868704763804039809918f50136016804b1a1209740278c29002a3564128804d18f6015c6d58d6300ce019423f848f0f09019e00a8d59005a09740278c2908ee12f46a240658096342412e802d009e30a402b8dab1ac600546ac8251009a31ec2628d610d8a19ac666803903de248c41b88851c5621ec79482070e32359417286831f79015e00a8d5904a23334016807300f601dc6508d3719ba119407480571a8a1e7c2478e2b1d02064a027c045092a0694769404d8096342412e802d199a01346b28e431852013c033805701ca337465090970681013e00a8d59199a013c23b87b51a8a38ac04f404d8096342412e802d002a35646668f290fae1ecc026804f011a30a2027c45104ba119469b88810a7e113474a8cdc809b33347948e2b110a005441b8d58809700546ac8ccd009a33cc122806518520164027800f001a012c63d80a71aca3ca43eb8dbb0452039415280dd1941029e027804b18f6013467980151ab209140538065185200b46668be900ce03ac02b8d4509723372033c01501963562027c04d19e6029c0328c29005a013c63d80671aca1a0c296843b091e03ea033c0151ab2091433580671999013e0268cf300ca013c61440679c5a3ca2027c0151ab212f46a28067009d0196032802c814f0134679802d00c230a4136808c80c300546ac847700c2351204fc20509763582030c4bb1ac2018414684bd18f5018625d8d61002a35641228ccd0072078c3ed888f0e1e1b6c6b1404d805a00546ac8be90d0e09947008c7b00c211442ad8527011a30a42328d37009a15544c3809981ca3282046c4510619018601680151ab20184125808c80c301443438265042e2fa410c8ed51c0231ec7418d65005a00546ac8ccd00c202366148065892a3a22030c66700b200cc35a822b110622241928dbb0f4208a404680e5054a05dc0bc8ca119ba07840b5402d802a35646668be91aa201846148479005a34dc0328d1b0122026467980511d06095c6b28d090cce092c3d14099802a35640168d3700ca346c0488d5100c230a423c8ccd0cd6094404c87a31a11026600a8d5900c230a4128802d1a6e019468d8ccd1aa2061423c888104ba06a44eb8ed708fa0adc44f40918d261a346848d6300f609746d54065805a34dc00a8d591aa201846148479199a094c0328cf3013633441168d090d1a0c946b182b91031019600a8d591aa201846148253005a34dc23c8ccd17d2095c684806509a100b66668d5100c230a400a8d5908f200b468d808384a6016c032c7a1111218da016c0151ab21a446668d5100c230a40c28479005a2fa40328cf300a23a0c6b286670a26228c42d824b19ba342403b823a80cb061475740619aa2018467980911a6e00546ac8691010619ac6668099013e346c19e80151ab21a4402280651b96337204fc24f19a1026611f826d19a2346a048cd5100c233cc04180151ab23334048823f04be09b46848d7d1a3502466a8806119e600546ac808309062bbc1228e111a11020e02280151ab23334228846108e634dc6a2806f0976121c6b080991ac608fc1368d1b11221f92030cd51002a3564030846108e634dc2ac8d4480c335440308d370ab2120c04140618d0235843438267008a08641728217050a) (ReplayFast.packedGroup 6 0x36bc45981cf06e2177420b8419072609343998bcf17ba2f545f186831dbd0e4e20b841d12c239d4083851909e63aea1b8c5dd0eca107420d8787064e0dc43c48879125e0e6c4138b40869324444ce88b31b5e073c4b78945069225d41c9898906b60e6440e840102a61fdc402839f12b90e4e0e785db0bee105c20e8419083639d46fd8107017e146408884f3108e39a444d80c909c50d262ed841908363e3406484f30726138a179c29905e626c2195c41d08320d22179c1b50bfa17dc3b285dd05e60524459841b083a1d942ee881510de0c9c21783d11dda39d44b88107065510be4bc824d12c107961fe80d503c909363b28417083a106c2f0873304990cae20b841d0836176c19541db83b6231a209c419083613841c9c83b0c390cf620e841b0c3e0cf443683950726217a124c5dd07820cf20edc24903b50d3e20b841d08362fdc5fa878886830eec1b4833d883a106c17a839b073a1e22124c141028a3a1448641db8532092419e88ed03b624342b38998867b0a6447681db220e106420e85fd0a9e1e54438833d064e26c219ec5fd082e106447f89890eca17741798bd5179e2f7423f842e864f17743c3861e83c317c40f041db883210742fe854f10b21f5406781da856f25dc85889928493092415b890c863713cc30e41cd8802184c7db81cc856f341437c8fd70ea6107420c841b0c06153442b87971d7a13aa14cc15f13510a2e204898484b70504742424982be107420d81b5064e18140a2824904b621643ca87d503ba0e7443185db11d225f44d683d104c1057e21a831b0a1a057c14c828b056e239419e8f1b0b550cf6145815f0cd22392145c31b02be0a6415b898b069e0adc1a0831b0bc6105c20e828b06790d0621a831b02be042c08788bf1eaa259219ec341056e057c21a84c10df20cf441e84190836139430380c91d8e241a1a0c2b702be10d426389a509821be40d9833d0636107420c841b1b5a20f427042b78532263c18d833d086a160415b433d89da3cba18dc413130a26642f3860b0c6218bc2be815f134213b415bcca70ea6130437c841d0832106c30184e11f16153212cc41d08320d02116c6270bda39d477981b7096214920afc44d0b2e2664226859d0afa057c15b8435216226c20afc8ed0bd2182418d833d086a17a473a8107089a15f420b815f045a1ca42f589b082bf211c44d843502be17a43048631097e24443038258867b10d42f48e75020e057c226859d0afa105c20e85e10a32213441c845d08de0cf4463446f8bc20a6448181b504ad1176304831b89da18c2138c3ef0635095e20e8419083609c40678607073a095a226c4350c661c3c26040838956020a21dd0af0bca35da21ac41313090bce20e841905e510be7638e330c59108e25f8f5888431d447b440a7814e00a421c85368693052460883490a9d104e209860d09f617a431844138532263c27883b1876224321f1c27112210ec61f4827086e3105c20e8f270e6639121a7c581134109c6067827086871d4c2a6434183fa3b7219ec4170832022423d41378bda3aac0db860b1ede3cac6f98f910cfa1b8c38484b7026e243a195cecd0a310c9e302824906923152191c3bf06d23ae4781431b81a609c2187c0b9061b10d47cc42b7856e231a184c2d906ee3d1a0fdc42d03f61ca47ff90e50daa2c045e542f383fa214c2a742c38e521dbc36a8ffe856f179420b841d021625547f2429989fa3cba145c8490a310a2630685ed0c6109c620c841b0c0e387c0ef42698c46020a12dc605036a107420d85831b5a096a133c1b5083a106c2e187d503b9097e1e08fa884b7214c12442598832106c06784e284af3bd4430424d9dfa218a124c41d083205142a7423d8c223c4a11dc3cf1c9908b628e85b30a4108ae3548542845317fc40e8825113621a427385b50c39086606a81ec842f363c62d82471b15081e2f980970a79081643b842083fb106c20e881480bf10b42d285ef024a3d8402f8e190a0e141404d80bf011e1aec25341fb8bde41946e28107115e426470c41f98b1a3c9c45688af0b7621a40e441f783ee0d7c1b18b6683ef27d41ad8a0283e32dcc5d587331765006e3c3801a80030fd41e985f5000107be0f78c45048635ca0f7c241048e30c20f1cd6d049a360a000c0010b41078600085ca832700043124189800218aa0c2c0011c09023e000808e8307000435241798002335a0b0c0010d91057e0008cc282a70004331413f800210ba09bc001204d04a60008556823f00042a541198002057a088c00102a503ee000825881ab000406a40f580021512065c0011e2d02e60008160814f000408c409f8002142204dc00109650266000830e812f00040944095800221f2048c001027d0236000811e8107000407a4029800200a2033c12b0b4a017e06d85d30661015e1dd8422809f0ec42e88782809b30e46c38d7904863122010c4f30df9006e30087ec8027177432c400180360b3c164865b0caa19340fc80130cbe008402f8cab00ce000402680c700ae013c28790ad1251013e5db804f082202e202bc00103f223cc47b88cd00ae23f2026c01b00be197c326865b05921954655806707a204dc0fc81f7191a322c0268241093d019e168892680bf006c168892700360b3c1f981b90026008402f80c71c62013a02fc3f30372104a02bc0bb043e))))) (q (q (q (ReplayFast.packedGroup 6 0x70c3df87ab10be207c1ce824908162612124c5f10252105c87a853317ed044e2f880ab077e0f144c2896d0e8643d2004c299000626842c388c70afa180405585df0366107420d8009016a07143df87ab1b62217c40f8c11073a044c4b940098532000c4d08585131e15f4300824910f20022124c299000626842c2898f0b0e231c2be86010156177c0d9841d08361f544138c1112e60024436885f073a044e0ee8141035604a41ac837b0515002609480ab0532177c31084ed1c5d000e00180ab0532177c0948349072a18041ce81db0d1e2612001c0ab0532177c0948349072a180430f886f0f56070c1ce884910da21443b48641083a18f420c89a11a6a0cac835875511321ebc44b800318fe2662001c0ab0532177c32084170012000c20e863b02261cd428b41db8be204a420b90f517ee14b45fe41659fd22432094c271216226c413883f50252076c37c86ff0e0606244ac81650491076e14c876503b617fc13880ab0bbe06cc24288e10c1e1d4c1cc82591341076e14c85ff04e202ac2ef81b303b61bfc24288e10c1e1d4c12d89b10eca268412c861904ad096e13884850c1e34144888249853217fc3b289a104b624320edc12904e20fd40c482990bfe02ac2ef81b3083a106c0ed861904921d942e189a10faa096c12c890d0ea638d47e7895884930a640ed84ef025209c41fa81890bfe100c20b89a5056e10b412486f90e0625740b2891117a6096a0b2c2990bfe106420d8164849304a413883f50312269414c81db0c3217fc682818512220cac4ba41db853217fc09482710156177c0d9841d0832106c1fa818913621d9443085c313421e5c3ea825b09c2243437c8c11030a25ca094c6470c8a09c412483d3025226641c980ab0532177c394809912da076c4278c7e84930a6412486190c2e15f4323864504e202ac2ef81b3083a106420d89b10eca0c3443081070f2e138437c848511c217342e2860f073214dc04a8538849302ac14c85df0366107420d83b1049217fc4d88765083d0926323864504e20f4c1c9812901322664124896c876313cc14c43938dd6438a138c98508420a6405585df0366107420c841b0f0e26c42ff83930c320ec437c87010e061bfc2708959107a09c440a890d08260624375842f1f12101a217c5f101221dca209cfd70dfe1c0414c861908320e6418785f101222fe4384877287630a641c986191a0a0ec21c9c299084217fc05585df085e104c37c87830efe183c3a98393134110be14c84210f0e26c4055841d09de263c13081cb0de20ea41ec872916b225b428d899901b602442e787010f05108614c83a5130a1e1c13089b0872702ac14c85df083a10646ff906a84b702ac0d982990bbe07f44298fd70ea6107420c825a861f383404280751f99059671a80d302c9092614c80ab18fe043c3e1884b04910c3605581b3083a106c21d425b84b6154a065c3bf029218146dc404f8f06013c1d280cb0bae1b2c3bc425f8dfe1722126d0170a06184c7e6824d0ae9079e3b083b483b702ac20b841d021e147a055c15f015626a20b4c3690179059670e84ea818707841cc40ab91da02ac4d881db1be63cac26284171a56186425f8d20817302fc0618028812f17cc0b280b9012e0c32055c1db0726101c05588c70be615f42c88587131e26144d0825f0a06183c4868e851d8e079c7ce830e8157101c2f985dd0eca06dc2be841d083637ec73a88c70b22161c4c789a10a06079c30785d7121a02ac0da8601012e205422287cd1e2627e40b48972880f231c2c6899884bf1e1c2ee8765083a106c0da860107d2217c133881d0302097a1f1c8b70b0e241a1cfc7870782177420380268727076c1cf8999073e0e4c3c385dd0eca107420d83991c9e22cc486896d036a180479043938732393c1c9860112190e4e4c28e4f133217743b28417083a106c48681b50bee22cc42f8e7512da211c1c9439f9fda3da41cf875112f6161402f8976873f07441dc81250bba1d942be841d08361e1c1cf81b50c020fa4133885f0282207486881aa873f10842ff8787024a17742be839f03a20e947b481cf017e10b41f189070c2604440f443e38b0a263a1cfc765082e107420d8bcf0a76217c3984399934215fc4cc405f89f2017a1c9c1070e66147a0f3c6110a06047409781e71f3a02e401484450479079e30885030be606dc0f389b3103602e2124c417083a176c28c41db83b623b4124910713610dc67958f6f0dc602441a0c7011bb507b63078503080202e480b81ed1efa09362bd85991c6509264d08299049218043b285dd036a07f412642498492183c4c2890d07ea428c1a080fb12d90d06172819484930a642ee8787121a393c463824912da17fc1a0424984920d641b1897308021d8484442498f0e17fc1244349883a106c0da86010f110c6e4ca89790003183c00042f38bfe138a0edc1db11d90936437831a83b7076c88382990bfa09341798349036a106c20e85dd0eca20544378fed064e187427684f500be25da1a4c2f303ae09347f6829913120fa427983e285e709341a482f312210d261268fed053217f417988ff07820dc2179c1cf07263da2126c2990bfa0bcc1a485f7049a241445981cf12c60f1c1b889791bf60e4e05f81111d090dc62ee8765083a106c3c3878907361a3a126c2990bfa0bcc1a485fd0bee) (q (ReplayFast.packedGroup 6 0xc363c383c1061a102a151cf831621099e5d78b990532099c1514349880241ca133c7870782184c662834907ce099a060c3db01810a8e1e0878705460d221c9c825072321a4009434f87821e1c1a4c40b104a21a43c38012867b02e46fe432b86560b245cc43398a16175a197c6590f9602c2195cb9906722ebc3b28299065e0e041bd82cf16a62b345958b71170a06d41f7832a865f0b3c5a9832f1b3e29e2197cacd065e2caa19cc339175d07860f08b5286732d4c19c82cf03c10ce600a8a78865f0c5c09a432b826a0f2c13b83a2863b1704772431b9a1e04d218bce4b1f1d094e1298c40861f124c38b428185021b4a186c81d1b620b7e56683e920362b3215bc867056d0b0e1f48acc801702246e040018002002a113c001044d08860008220856f000443242a387d20f9c55142999e620582138cda91fa505860b08bae818b1bd40628ee082c3283c5d8816109e609c2145cfb71dc109c61388787002621e4413840d06da0b1c57a42718f0e0f042ee8b5307ce0c5a133c3e5167505860b08b9884b7035460a425987ce09dc7fb8fe284af004c124c86f10f20b7c7e5422d85ae3c420b0c161175d07f63a58d4e82c305848308bb102c2283c00a81fc845710b42d690d883fb184c24286f903fa29e45a985dd03c22dc42ff84f301a220bc85287bf219a25fc44d842d0dea13e427384a9209d07f67eb8613090a1c041f981b9079e07b41678613090a0af476341eda0861a2a0f0c5291655076e27681fa839b07ec4bf4161975e2ec4566819d02c106b61b19030833b17743c38f0482c305845cc419385861db200dc3c10035060e151862882c32ebc16482cf02c227344f489df07de14a46ba90711375058606f82cf07ea05841e8841505a2060c0ce8b53026a03341f782770fa21ea43fd82af0df212142e28dfb016a15720c1caa3151613cc0688087192a300427c8e8682c30b3c0c1819305a206740b08a4520022b6a0b0c601026a1f343d58f8f02c228c20cec60115fe0584569419394f62d542948b2c8307289c5518529152d05963e687ab1f1e29e20b0c4f302bf03341f788f4829710040dc83d312023fac15e8e971fad044e7a5823500ee39a207fcefb1de617b40db860b194e3aac33484b1045a03fc2eb40ab900e27e2027c5a91aa500567638613080206e416784851f36065483082bd06160732003c3e921aa38d2001c7291d6100060008fd7053200540278407118e17fc0898003130a15f400080ab0bbe06cc20e841b0ea61d844b983e502960d8c003823d103a0504402885f07420ce2027c04f0225052e08980010ade3a12089c01505320e644d08585131e10b408941298d520c3a089c0010252105c20c8d051fae365c380830e802b000c4c282990bfe0052061c17903d9013e7278000802b02ac1df81290532177c0d9841d08361e241ce868e800f02ac1df812921010006000890c80070004486800700060a643098fe9002a030c4d84015800e26c40018e8502523fcc0ce8d52800f04a405582990bbe06cc20e841b0eca001c2ff8788800f000c0008165134215f4055876502520a642ef81b3083a106c2fe857f0b0a0c342e181fd020e1f244378fd30c4202d427689991c5e263a001c003136204a405582990bbe06cc3b285ff03fa21bc0094003825202ac14c85df0366107420d8003000e076c0f085fb0f11001e14c85ff000604a405582990bbe06cc0af841d0832106c3c4834f17fa2fec23f85ae800709242f88001053207840c9861307c5000600080ab0532177c0948003000e0d22001c2990c0204a405585df0366107420d8003002a1d941e685c3102e07f43ea87c9115e21bc0e28dc50ede188405a826b0daa13b45658f631c6a254200ac0011361000e0008003000f1d944d84003800204a405581b30836107414c85df0c02205c457800700061ca46e289b0800f0a643008001020e0c344d8400381560a642ef8601083610740d985c30faa15f4000853b00060e441df83c5079a099c4c4896f02820c744ba89f91822232c4d283810a06183c73d81ad045615ca001c57d0a7602ac0d9841b083a0a642ef8601102e22bc000812900061b547dd842d1d62264c28185851349000e05582990bbe180420d841d0366170c3e481c5016a15f486c812903fa21bc31084ed1c75000605582990bbe04a4027834917be000c000804f01560a642ef8129069217c40c983950c02187c43787ab0386041c1ce8c470a82105c20c8bd317b2157c00a8007067a2612027c0030002140c2f8857d0c1e00e433f80090eee1ce40898b511bb6013a089c161030615c2004c60f001100e630785030be21dcc3bc873f00130e941d581890d9a1e0a003c0070c7a0cbc0a587b90071000614c81290156177c0008bf10691000609484191a7204a420b8d2b0532180409480ab0bbe06cc08981fd10de188420d841d0b861f54000848300120e440ef80e9185509262038298801302ac14c85df0c02106c20e81b30226170c3e481c50002120c14c8601025202ac2ef81b3022607f443790250c41000605582990bbe180420d841d0366044c2e1882700061bdc00483c90492150414c80010b160c6a000c00112ed09260948ba280130a6449e858b1271000e14c800300120e62089c12917e1002614c8601025202ac2ef81b3083a106c0898009020e) (ReplayFast.packedGroup 6 0xf9437e4187858e2baa0c0c3f71c9905f61df818702fa3ea43df81811875061e6d183bf02fa061c7d444af87d63d22253c9e30b1a2c9a1d9cac50b222742196c3cd078e287215fc2bf13d90c4e86388a5140d05ee0bd832c825b0f5409640cb87da032a0bec5df02f90b561e282d4860f0c4c183435f86be0eca24fc57f19b10a663b48298840b100c102423b87e208ea1d8c0030761125e0348d7a827b0ef409e449587d236e2212c3e50849038e30280e28927177c30e449187ce0fa4553448f8bba123a16ec25f05b9123e1e082f485bb0f6424480990b8e1dd4375809f02f20b72245c5df077e0bd2244c3d901321dda243c36907761012153c2a719f9120e1f38b4088f329a42948b1c889b0f643a087748837042c5b143539a2242f468b42458c1e3bac3b08244805700ac28a424d82ce1d84126433787e23e9a16dd03305b5062637f8188852f0a5c1238cac857f16445a4429d81a2033c553418987ea0622129c7790eea17c47c8424f88b22bba122c2bf06a507be2c68b82808b183c7754003859e000a020c045008214da0f1c5dd0bbe2a0206cc0d903de078a10bc21704a631241258d868483339c122824f04823622122cd8d048a360211cc1bb1c4904ee300823881b307bc61e404ba06a036409d402b8e4a0eda001c60f1ec62f0c0018b4301a200ac06f8f6316fa0b34025829d15d500ae24186f70c1e3d8c0018b4317862d9c27985ff01a236bc01580df157e2ef421a844d0f9a36c43d5886d173e29a42ee90af18fe18740838b950afa140c2f78dd6805736bc37b800316ce2f0c3078f63066e10745be8a69172a0b5c0158a04866f06e4073c60f0a0617bc23c402b86ba106a001c0030dee2f0c3078f630f0e2d6c5c58daf15020efc0158ad100c20b341b08afa8057000c37b87870c1e3d8c5ad8bc3171600ac0738b7680570f9c1dd835b05ae01842028ad1103a208c6828fd7113620143d486f90ea621ac19b84f30bfe03442ae84e904521c2c078802b1c8d1206801909285ab0b5c08482d485c7177c171406187d240ac09a400380c2000c16284808007000c241c2c50c22039e37a83d501ce3b1c20081890422428c31a448181be10ac651447f8be213da21ac0df192a10ae06780d1154110663078f6284fb04ac35540e784fa2d62030c2c50006018407385ef0a06143417282850c1e2fbc20c85d7095e34ac2158cf504221c3c0bc8b5081cf11fc00180df0a06143417282850c1e2fbc6a38ca301ce31f414d8e930869105e3a2841688ff17bc28181b90c220b1423cc5d7095a379221eca4903062a9a21acd2b05e710ac67a4061858a10d41798183077e10f417985df00c110f63d38aa6886b0b1417983bf0bbe196443c88271f26102c1cac3e507ce2cfa179c00307aa36bc162826114ee196443c882714921e3c540400380060e5417984350bbe196443787ab090240fa1cac2f3072a10d42ef865910de1eac23c44359b5e0e5453442f3872a2d9a11ec0c905e608f21cac4f3000636bc1ca84350bbe10f423f865910de1eac6d18481820e1aaa23fc5df0306196443787ab18fe2b1a21ec183155d10d621a83bb0bfe402c5154435943a3c142ee86f714ad0bce21e82f2880f058c88286aa800713cc2038daf000610d423f8a6883cf183c0f3447f8c02177c310886d1b622e3c5b380b11b662df40ae8a02886b000c21a8abe800736bc00181830c0211d452a40038dee101c2818daf086a28ac00185b110de1eac6d18aaf0212274423ec59b1aa5000e2ef857d0cb221bc3d588a91b46041c568800320dd101e27986f7080d11ee2ed8a7488f331fc5ca44758776402a203c74b080e10746b344079b5e10d453b8f0508ea2b442038dc5115e21a46d24475944a288c5168a1d0b1607aa203c40715a111ce2ee85df14d511c62ef85db14c510d6727843488df0e240fb8d1c88b311bc238845708b111c66988471183511be68f8d2508ca306201bc35b006d09e613c8e8e888b18048544435978611140fbc43503ee2df222ec9ed0b1a2d321d6c3ad1719113609a80b1167110d60fb8434888b2f0c1c48d1c8877033c554443593fa0da45af442197160d8c50a441f89e6401a1abc52b06ad10765b38b9f0e662e5220dc2cd15d50d5e16c835684a7094c10b421987fa08620fcc10d03f103ce2d887ad01e5106636686b6882f10dc6fc44138776252a0a8c15b02a10cd610f833486031a9c7a88300880f2b1c3998aae82a3054401443f382a204540d5408f8b3e023a16dc2db076d023e014808f1ebd0f8e3998a0a87670d744ed43b1859e05921d5c6010f3604d21d1c153216205921d0c0f51f9d006600c800d02750b7e02090fc81fb007c07e8ed882cb3cc40b241e186d2042436f4165975e054c37b910703c20e8416f816516550e865328b191576177c2798f2483c3418488386f703c229e21ccd0cd009d0e566608d4685db1fc41dd83e704ee0bb47ae434f9f9a305408c432b810e0dac0c7412d83720dd410582d906660ecc78f812d04f6046c014430d9cce32fa161c0df193d07ae2ff802481670ff413c83db018200b40f280d5022202cc0f5402d829a045401642a3878a07120a9c1531761099e36a8dd882a73cc40a984030655054e5d7815317320b0c186415384ce2e643c3829902a6184c66282c5039e0d3c1f282a314f1))) (q (q (ReplayFast.packedGroup 6 0x13cc068849310da1bd444d885100ce2e3c04cc43f1b2619c437c85bf027d00761ea801d0c2610048398e4f02ca41f423880990bfa2df45348b95173e13cc06881b30a021d9430e886d0fee214442f82cd15d6087c15686f909b604fe1a1901681bb014409f80ad88023d3200ec1b905b20ddc0aa801d06663f547e680ad213e08c406e413f80420144309840120e611e207dc5ef0f5622a48578fd31b8a3eec08380b50e521b5426680f58ba603d2057cfd31f7602d41334051815e014207ac5ef045614f2063c4f301a2139a057c6131d8e100481680af1d0a06e4190823b205207fc1e7904315da34147eb84150d4602142b1854f0dfe3304658813f062613cc69d40499fae341437f81790dda1a8c30984010372020c6608048814b0fac2aa400f9a0a1bfc1e781b905b20dcc168823b057a02a41418cc11f9a03d400740838bde07fc2818745086e1594185853c809307fc3ac8179095a020c3a28049018d003e00780a480a30084309840103723a1481680510802184c8518b1d0a5203ec5344051800601422abcb95173e3f94534455584ee17fc06884f31cc21ffc3fe85b50aa721a41ba4551810e14fa2a7c87f1d8d137626e86e88a972e642c28b8e8a8b10fc33885bf20d5150e2bf8a748a7f13cc0688cfb06e9149e2ee85db20062e5a0e3c5ef01b610b477085d3038e14f2212c8a90f560f347e990af0ede02d408386d513450e6627c81fa839b15f40e640c3887210dc06143498afe2dba08cca510b0a293a07ac5111fad00860108b37004204643c38b5b013203d208cc021023202645818f8314923d6c19a411980420462096ca4b1f062c1208cc1d716b6004c43788790f56209c1cc83b10c260464524812d069227b2096c3631ff604b459f41199152009c39484d70daa1eac2ee81191b46366459f8107016a109442a8ade87332c0c7c78a491166149a010c0210732048452a85290dee2c2a1ccc021073211ee3c38b768733008423d8879104e0e6223dc02100262dda110c5dd0bbe295a010c22101320082110c02101eb0f6412f80f481f3177c23d404781f20882010c0471586011c1f381b900421e1c2958d051fae10042ef86f90e0213cc2ff80d10a522ccc1d8800307aa1bd40f68275055e1ff443488430c3a364c2bf8ba700ce2eb2010c3e70a7e0ec429985fd07ce2a042ef83bf004114fe1f38f750816207c41287ab10d2004c29dcb331f1e2a02023c527008d14ce279878a8a4f400c7328d3284f72ccc5d683bd09e617fc2ed86fc808f0f9c0dc80470a5609ec293452b8f0e2a02293cf750c2a102c41288690a4e058427980131fb22852293c1b90c221004763902d015e07fc53b86588a4b18544bf85218b5a354a023c1b9008e09ee00184010c2609ec7424047808e1e1c28fc5291665011e1df85df07ce011a28ec869093d146e1ba883b1b2514662ed831886eb13cc45c43638bfa0f941e087870bba0d8c1ba45178b2235ba284c1b9080234147eb8ec70a123a12289c5e5064514463af875b0136020a287c2d707d637a2053c5ef014d132e67382150f190aee0a482bb1f89020e2658e3b086e020a082c3a702090036008800d02e9142615e8a1285232a641488aac8a0f0b5c226442f82a23de219ac17307b2341416e870106690bf6378825f04c210bc1d287010efe1a7438b42f996620612176c25f1fae3414351842e8123097c10580908297052c763428787ca0ef4202881f0366042416b828685230804546428d8f5642140e085b705d90a1e40087ab0386070417c82fd0b6e0a341438290897b3cd4730448988060b845b9444d86d2377424343f9834e158c0d8408d84be3f3c7b185c501190d461008ae486830fe41a840f585ba0d02048c25f085e024437580f5013d0d060dc8ec708023f5c682901d09790b761a082dc82e7097c24481730ebe1132155c2d905550b867f38af683eb045c093802881eb03d417041f383e607d440844fd81a2033c4e344f7936a05244db41c7820e071a278c6031ecd13ae1e68b468943037c250413d9c6a034c3e9813c89cb0f9c1ad82d70d860eda258cc4f0c36312a233c9b913fe043c4f840ff93ba087c4ea40f7994e182c0db85ed1de603fc2338eab09623db2000c0f7000109e60db83db04f10cd619a8fd689c713cc09d44e189e61972257c809095d137e30e855110d912d625a887089af17747bd448984be1224105c645041511363ad80f5013e1132105c7010309046616c811907aa082a0c7d08b031d0ede1de88b0866b1d8c68286ff20c23f5c20081b90e3a1c8c3bd83b70506407419a44d18b0e1972263cdb11dfd13160fb838919a9130e10f8cde896b038425a44c18bfa339225fc2c715f50e663c78b7686af0af41418335a0523f32190c613080241a213dd02d00a309ec0289028842318541cc418d820e04bc08e818d02820862107c3eb066902663bd825f1fae34143518098841722a43d583208233082c1ea8d9b04f60fec16c81b90b2a084410780f50232405c1ab8fcc897b1a8c0f644bb84fe060225ccebf1fb10dd62c382f486cb0da4206431985b20dd410583190b1e3c52096c1b71ba22a9c0968ade809f37c4027433586ca0cd225ac147031d12ce1f78d34847b08f47e6417d87d206b20bdc3bf0bbe18041f4817d0c3e0bd40bd8c46831f021c1b2818e87ef) (ReplayFast.packedGroup 6 0xb2401840c38a0606e42f785150956030a03ec27f1bdd011e7c18b26806300cc118800f0062011c1fa83cf0a820b4406f807d059e10541b9816f212203446438c8d09ee14a407f407d80fa3a9c4e880b507de35d203ec541219a01f40b989d101c6177427140e3941a13cc2ed813a80fb150486686150b5205bc4e8807d01c507362ee85df138105260a4827d09da17f42a0861f142a07344df427d8bfa18840a4c5dd1429011e01883cf066e00cc118800f0062011c2a0816f028a037c0668c8681c7037c0668c88808f011c2a0816f07ea0b448488fc9156a2364547404f945a2b2447c8a9c808f0dcc1f88b88806300c4023804f0f0e0e0c50a404f801e08c40198031008e274400d804f1be22852027c5410421011e5018031806608c40078047009e00c48018383057e14ac2ef813080630f9c1c182e31fb61f343d580310f0e14ac85d8bac80630f9c1718fdb0f9a21243c383830b0e0f5c445810700620db42108bad15f614641f38fdb0f9e1e540a2878716662eb42ed86e901c613547cb404f829209f42c383ef028a400c7ed87cd11521eac2fe826907de0e0c239869909da29a41e690e11fa6041c05a813d009e2e3a13ec14907de0e0c1348b950b0e051486b86991fb61f3c3ca87cd036a17f428086e909a636b2134c383173d05261718047870609f41f3826909663f6c2ee8db1103a120c7fd85690292400c166804682930b340a44269870609f41f385870bfa0a5c80182bd098221e44138ffb04d219841668a90852f0e0c13e83e70b0e17f413884c110de21e43d58849104e3fec1348daf052e1984564429787aa42ec5168a1706c60c6450f4269870609a413ecabf0966149c2394189a1aa31520a4c3ef1fb636c4436881d0966127c2ee90d709062ca203ec14913f900ce019807d2162054a041c07f052d01f603e8f55006501f604180330462003c001861501be09f41fa8bc30c1e0b442428781060201f40c4427d8006183c24286f907de18043de80cd0fa236c43fd879710da398425380c70b6a0dd2041c231001e020c00188b3153614a4515423b84fa2a72041c083006504ce2be90b304760eca041c231001e037c00190b10c2a0fd45e1860f0f0240e40c482d1060201f413890b313a21544547407d879e140c2f78745086e105c0b18e090abe068404e813300fa2f5c041841484fb3e0c516426b879a18047d58c470c3e210400040b78bfe0bd2019c165055a08c401980b707060ec423c87870a3e14aa0e2c2771e6504f627a813a816f0f5c1c1860f07622f0c8018e351b62207405b878716660edc7cb835908421be40918783075a1df205bc5f70706435c2718dcd2125011e4f2817b148100ce11882ad00660b740238309016e0ec409e81c50afa09ac28185ef025609f429c872901a638d485587cd1b6213bc454881d20de120c592426b9c6a3dd430087cd1b621eac454881d10da120c5998027147e09ac593413d836a16dc2ee85df14c204f452041c59eea39aa05bc8b3008f0b741d880b70a0617bc80181e3008e38d42be87cd1b6220742418a3f02f613ac4f240b7816e011c00384a6816f17742ed8bac808f034c7bb4033855a08c416e8033200611cc2f7850318b215f471a87cd173e13ac534403385ba0ec486b83ef0c02034c71a8fab0f9a1f446d890930f5622a43fd886d061222cc5348b1f038607145cf8dc504d62de458b88a91b8a3eec336876500660fbc0da8277016e1e4436b82a90e36011a156c00f055a0b8e1c182bf957e1e1c56842ad8462003c1568acc857b17742ef8a2c855b0b7455f800320fe2094434801315a10a0e2ef85db144909c62ee85db159109a61f38b41153508c600e8b3683a7162c27a861c82c30f042ee857f1cd5007600e81d302c2003c55382cf160608c452480bb019e13cc13842318702367a0e9c1610ed2099c0078aa7168601762ee8f048003017400081c282c30e0c5ad401d803a2cda098c587015a3bfa027c42d1dc21dc435c401d801e013c4f690b1154e18045ad85dd09e6033c0b087cd1b621eac436861d057e007422e82310d560ec4098813e82c342c430a81d31f4a2cfc5e18160815b1f2c1ba404f801e09a40568003050a36bc37a804f0a1a14942168ee11a560a6c179404f809e09a405683b1003a17f400186150b5229dc30f886d01be36c464b842b154e315427e404f84d202b41d8801d0c2a000c02742698706099e5a1878716b502b61c1826704d2400c27985b110de21e43d58827015a3dd4248840a84d3099c30a84f31aa616bc27c8d4684cf15f415f801d09f2059422e823b8bde10b428181630886105c39e809b04d102b657e8b451ffa290a010c5dd122900762c389ec801f008400e800f166e02b45a142318b0e2d4a0f6c7ab027f29247c78b02809321047c7400f803a04fc59b89ed079e0cd430984850e023f5c20081b9009207b4167800e845712d41ba4049802a000c024823114962c145a785ff045508c652482311699003e30984850dfe0054007835684570f241154231879a17fc115c4f305c504fe00e8021168503763288c06803b04fc00e822b003a008406e413f859e04fa115ca550a522c2a09fc01d00422d9a06ec01516cd007606e82cf00390146437849e803b00840288e4f02ca0374309840120e6007409f854b0dea019a09fc5fd14d2)) (q (ReplayFast.packedGroup 6 0x1b66e290db14310046008804d9166013a008cf75201a0042021c81d1b6229b2008c0110806418402782bd008600a6201802902c1010e2be804f205e04ac568817914562a6c1ac86bd0e521c12008c92b080641840088153009e107c014c309214d009e27a8ac4802317f44958403001a418415e861f10de21e44548827081a0d64853823b09ae009c36a872909e6013c16c815900fe03cc6df80b5019201f40fa831f0086381c0148dd9029d0036036804f001a0e041bb8011009a11fc0658b7d07da3d6c23880768197013c008804d08fe3d6c07c8f0500db013c008804d08fe3d6c006838106b241841418160809b013c459804d0afa013c006837707020d640368601019604ac0d48141024e11cc0c08197865e3e0c52c4181865e2c3a093cf750929032e036804f001a0ddc1c08a7702ea29dc782406d809e00341c0835920c205e2026c011009e11f4026804f001a0ddc1c0835900d90136008804f019622cc02640cb88fa013a026c04f001a0e0483083590bfe0132008c04f001a0ddc1c0835920c205940088f5b024e05e46f8857f0a8641f40658b8282f328ac2ef8160824f013c7ad838102ca0ddc1ac8df1022f17f4026811708e2187c4368db118222df208bc5fd07d2045c206848b104a147452d404d8506187c43c8827081a049a008c04f001a0e041bb835920c20134008900303c605847828175865e2df20b0ca2b157e04ce34f8a9a824f288454a4117982236c4370407789e6033c222406d80ee180430f886d1b6201b403cc0b116f901b6300819a8023054c008857f205e41f40ce8bac802317f4036801100ef24ac86b40118bfa01b430f886d10f236c44138c1100222df2036c2710c3e21e44138011157d01362b48a8f1e0a2baa006c3830019008616c8159004207d2006c2c900f2013c00681b10246049c08b8dc3035e418420c815302ea01dc026806c80f3013c00681b10246370c0d783ff20c20b640ac830903ea054c0de827f060e1c0c03681cd17a101b60998a8f15e205845754021837a12ea008c021081900362be9061009e0e0c0368197038601e400685a5034e43dc008867b1cf23f3a006c04f20c2070c459800d1eaa06b473b8fcf1a5a0c7a03cd06107fe013c1c1806d032e070c2ff8f5502821c0c2be82d9055607ec0bc85a5034e01e422c8a710c3e21b46d881811cde30141a583b50b9a17142e8853d062a0ad20bcc5ff028215f453b861f03de05e20fdc7030cf61c447b183a10b9e0a020f7cc05039b0d2c71f40118022093a0e1c60f07f20ed20d6ca77028217fc008861f02f321b46d88178802339bc602807702ea3a440088ec8834f14b413e418195123684573417995d63684547406d8afa013c7aa81a702f2060438a806c8303013c091812b0c2a060420c85a6830329dc083857d0bfe187c43787ab030239bc09990af146906062cf870320aa19243d84179809e048c0958a77020e418416c81591cb217fc0fa82b30c3e06f40c0886f07721eac0e18a691cd628aa010d0a706c200845c5411b8b0a046a099ca371f062b6208dc57f174103fe30983b480ab3e3c51a404f809e0b941628030809f013c17280310266046c2be804f01fe0e0c801805512fe13e450a81fb137d015607f811b0afa0b940188503082e1c0c30780550eb21d740bc83af16b1046e02782e50062046c099c3830592047e50187871429046e02782e501fe14341c1811b01c6400c0e68a03142a230c4df83e904d5046e027811a81ff013c07f8383023e27440718a031416283c0b08a14823f0b9420c8030823703fc4e8404f85ca00c40278587070610640a9404f809e0e0c17280310236047c1f4878708323d8c7e78bb10b9e1d4c0a28c55065211243e68bad0b661eac80186990a5613b42778d9905622e9a08fc1332006046c1c182e50062038c86b811e8267046c1c182e50062038c239811f883204c45cc411b809e0e0c07f82e500620b2415f404f81fe04cc801811b009e161c1728031023e4334253860107d20ef40d681e703dd04ce08d804f21a603fc2c382e50062047c300817b07d206b4106411f82662b3208dc04f01c61204071804f0b0e16342c88a69172a2e645c78df1080e2e7a027c04f02360084027811b02f60b9401882272006222c08f85db038f0e0c5d6411f82f6089c1eb8ff91eee032460a811f0c02187c43c882707d2311c0a081c705b21e4c1ac831105ea190c1de8b32844f0e0c540420d94be079c53c41c7917a2c5208dc04f0c0206d407182e50062071c3b285dd1ff2187c4368db110a2046c8018b7d03ce2e545cc81451f4a1374278411b809e18040e385dd0c3e21bc3d58ff901c60b940188615041a30cc0f38a6902362c72106c7690aad071e0718268823722a41e5876f0daa436c39487ab038e1482027c2e500621c0c30a80ff01c62afc106888b0236400c5ce83d7036e013c2ee82a515362b1c2ff861f10de21e4454882721b6135c6c8872f0e561b5c55a81e7066616a413f80290466353467f8ffb0d2e089a106c0ff14563e0c54d404f81fe013c1068ad0809f03fc0278df115a1013e07f82830706013c3d585ff1c7104ce1d984f902650ab62d9844e852f0ae418140498092124a13ece070a5e0c7a10bcb5d10dd05ce62784b10c36118c29140ff85ca4184018404d842e39dc02640e385ca) (ReplayFast.packedGroup 6 0x16e02d8f26804b008c2ed858b09ea032c081813d0c0204fc012815585922d6a09fc2c90461040e00080cb09ea162c00e8102820b1c3c7a0410395a207ac55740cba162008a036c5db021e180410b861e80bf0f0c10080ca80ab02d42b6402380462c7401180550002017c883806d029a04fa036c055220e017c011810502c9017e0118055003a0004436886f1b6222a4883805f00da040c0a6c60f220e06dc2cd90791e8607fc21c8e5b095a10ba081c6010f7a000486b841d21b602c45a281e716fd01b65558ac107863c9c2ee876d20f62ae202fc16510da36c40818c110002008c43788a900aa441c428889b029a017c0368b6713022e7c5c783c30bba1dbc3b680cf087e364c33886d90dae1cb42df906b0d2a0adc3aa414d80460154883800110de22a486b841d21b62e7a09fd0d70cb104162798659002616c486b858500be2e42081c01d157e008e00e8023153600a41dd900c8047041401140279336127a011c055003a0004081814d158e017c013801d0206053c00e810300020ef45578ad10bfe004c37e88790922209c011813e829f1774568414d8bb6196443788a9155e3c9c5684103a20e0152065c35d05f5015606580550205052e00e8ac6827f0b1c54741118e060ffc088411780023e0c549411184c2072c04883a90e720a5c160410394d2032e06581831f06040a065c0010196180408284751471041602188bc8207007454d40cb94560076065801d0bde100430981b920c23dac2eb85051fd5032e00e86130802032c7b480471f6d032e830800102060f840658fd68207029c00e40f39bb2383a065ce85080206e40809004814f1bc417640a18bde175c25680a6803b007403ece85029a10043098e4f037217dc0238f6b0bae142c7eb4047839e011c0a6825b0221011e1fe81e503d2045401685cd0209007600e8047003a29d202acf831639007600e85db00aa31fc032c7ab02b101560008f83161500a60008b0a803b00747f48a690052003c2ed8659077621bc43c87ab104e0152014c5db003a3b1c0ab807d00ca0d64122802880fb000451c84f3077a17fc32c86fd10f20f944138a4d081a0d64122401d8002007403e85fd0afe127c7c2886f0f5631fc585407d82ca052c0a9401d8802184c00e814b03d2054c0a0849f10da21447628dd4803b29a4000840302ca17f42bf849f10de1eac00e8c7f1f0a2c2a00ec40302ca127c43c882710de1eac00e800f077601563d3813e803b100c0b2849f10f2209c43788a90a02176c00e8f27147e104c3d5840302ca17f40118b4107360e7440a84a90c2606e452f853b00aa0554117807d0bea0ce203ec37d1ec900a61ad8a5e803b000452a400d88023a1430981b90bea41840e58f6b02050006014801d0196000401482e5001a00cc00780a100fa28aa03cc0790d1d01f62fe807c81430b940798001819602840f18000814300a400ec0a1009d001e599801b16390006172800d006605e4065801d0002001c1e585fd024e045a003c007173d045e3f68a6880030b940068033022e1614065801d07de013c014812b0a1a17f40bb814f0001045e02780290142045a0bcc0cb00520b94027800d02f20072000cb33147e0f340008dc482f33fb40f1831a829f2c8c3949018822f032c0f1814e819737c4014c2e5009e003400780cb005222cc515402985ca013c08b8179019600340198029029d05e62ec8a76805315044598028829f0b94006814e822f0b94006800f022e032c0278f5b1455045e06582e5001a007402781171eb605e42ed8471000e28f20bcc2e5001a00cc2a080cb009e3d6c014814f98b2007208bc37f009d032e172800d006617f42a0800f0196045a093c317201d032e172800d003a00cc2ef80cb0bbe06fc0bc8c58822f40bc7c282e501e700340078a9a819715040108c58801b0b1c006407d9f0a01e62be858515a20e645624001914e22bc6d887c703ba36c43b281b503be07cc000404d8b0a29ba008cf83145500360088df1009e00447ad82c9001900a62a18a7880430584595400d8052013c006801107b2008403c80f9030100a60269061009e40bc141802900f9013602780111eb6013203cca3f03062c72026c04d05ba0042026c04f001a00441ec802120c2013430080791f0a0b240b2811714be28d41b08a6880f30134027800d00220f6401082c902ca01e44368db118222c5203ccfdf093e28f2010c2d906ee0082026d06101e60b240b285fd029d00460269003002101b67f6805f0a950046027804d025601e42be801100da032c09383810e0a1ca40cb81a79f062a020cbc5dd21b6016e02d88ae824f013c095857d024e3cfc2398196824f013c2a58b9f14d20c1436a806680db00440368b1d024e05d20cec5dd0bbe29020bac1e302e901b6026801120c2013c15e8a9514322a741c0806d02b321bc32c404d809a05620cdc5dd065d05661648158830301dc7c183ed14bd05e67c1854282eb0cbc58a41618afe2c9a093c04f024e00320acc0cb14ee01e4008817520fa0c24027414f9f0a28aa079d061153501b6454806d0e52109203cc01105922e7c06586010bba187c4368db1009e0034079814f002201e20a7c12307ae0b641bb8262824f0e041e7812681e7032c3008011059203ca093c2d90043008413140f3963a3e1453440cb8022418403ec2c9157d)))) (q (q (ReplayFast.packedGroup 6 0x2340c283df09da11c430e886f0f5607147c78a688127002c5e18061000a024483e809308e22afc2718b428127441c002400b80160184002809302ca0ec420c8afd15422ce405887cd0f563e3c8838a42812701840058b43157e3f3c3a98b7d15ba061a030c061000a024c0488bc30019024e00280610242024c0b28d051fae1a8c3ac809f1d8e0ec48308aed1cbe097c20081cb012a3dac6fb409380c234147eb86a3000a15043b1871d039501860308165076210645e1849101262cfc5818657154d024e03081650832037c00280d109e609841d28c950e1e40e2030c00504be0b9430a854100c200ec0488093015a3f3c3818f6302aa0e8404681850b8a173c375867507be1dcc04a8685058e13e46fb84470236169c00b8e9b02e6352460f8ce904a22bba056caa709222d3480d85db0afe02b2049c00500c202442a08615054a034406f84f3192a13e408d85a7192d018600282e5001613cc0308ab5167e033c0aa8b150c96441c52f406189e6150400282e5220e072c37b80611f9e1d4c324871d1c2a1d3454d8a2b0222177c79c406180ae2a9a005c0050ed20a9406880df09e61bdc64a871505a6326411f8060800b0b94002811f001641847eb8d0504ce1a8c37c84f301a205340ee87650bba0f1c094829907622f0c58e8b7d04ee0b5c1f580928253034427987530a82161c0d3812906ea051c436886f16fa226c424875b018e065c04d81df8952036a0eec005023e002c83082671a0a1be45cf814d81a213cc3c3836907ce09642438b330452161c1d8400b800a047c15f814d057e180413387bd0fa21ea406680df09e6002c64a84f9030105367e784190ea6054c09880cf027b161c156413b81a209dc049c31d0b7901863878713193a326c37d86b10cca0e344424005800a41847eb8d0504ce1d4c37c80d100c2393c0948293012504a60a981810a9610fc6c9883f0f2e1e54439906b0b660dd2049c00500c204ec04986c120c2099c5be83eb1a0a1be4094813d0afa13e4252413d8aaa0b3458e413b96fa418444a826709e60b941c38aeb043e0d746608d8080c3001483082671a0a1be47eb87530f0e01841498b8a826f161428d406187ce0eec06885ff09e60d6c165840504b220741148b3311360ec42a484e8800b001416382bf000a018420c80cf09e6180409b81810a962e7c2ee8aeb0c3a022c67d4137857e001403084191ec617347e780cf09e6180417281370bba2bac1628b1d113a080407e813b0c3a21cc3d480ef016a13e4265413b8afa41f47388e5b1ec104de15f8005173e01863c383e914da36c440e8dd3097d001615f860105ca099c06f87bd1b6221b40ee800500c2060409b8b950276000c58e8529029a03f209dc1810c021ef43e88797019e04f40a94061857e099c06f81dd03be001630087bd0fa21e5c06784f302ee1e1c1dd848d00c23e841ad8b8b1786054c00281810b0a19c42da813a800b08fc27984510d8200143d088890c6e13e465b41dd857e180413387bd1b6220743e88797019e07740f2815303be060409ec13d0b6a19c20f2c00305a5077e27984f9086907763c381cd15f5074e1ae822c839b0eec1b388b0838b28ec63f8b168387080413b876507d60b5c1ae8f3b0ed6204a0dec57f0699052e0da89fd13da0b5c1f68a1513c61d947ae40d394aa297c51a8a2b1492034c0a541b188ce06c420d41bb809e27d430a85a9219a04e4505810f198d06c6084810d14c506be23d8b66835b0f9c191418587f6097c3c182f9030a17143758772834f17f426f412982523f5a09ec1810a9604f20cbcb67083a435c7a78b9483032e3c3c38ba682f30da41f3848e82eb28ac22d8a6882bb0b9430a874b219a16a41f18d9c82b3024410840318062003c4e4415787da0fa45be415587ba1bcc129808c8297087c16b835d07da0aea09bc5db03a5031e2ff80c6825b0fa4202410388060b8207ec52b14d103ce30389ea81970fac0e240afa0ee082202dc313139d00ee327820a806708c459a403185ca00c2012c2e50065008e0dd80fc803b14c409b4011819602bc2ef80250bde0044000801d085a1694011886f0f5622a4014805b161900a62d2842d207e0a8c08380b50052406433e80f28047177c32c401d803a0044591401d804a008c7f6801d002200ec0658153153605740ba403b815e0dbc43788a90f5621b4428889b1b62177c01280231fda0074008800101962a6c6088103079a3f4c857876f0eda02d408386d50e521bbc10d8b0b162a0dec01d41038b0a17f480780cf087e04b43388fcf0b7e0d0a057c011004600947f68a3e80233e0c00840298b4a406419885050e910046012801109f200a41e585a50bba05640c9405b815e13aa008cf83004600947f68a6f005217740088023004a3fb427a83ab05922922014c023004a3fb40658a808023008c0128fed002100960128b27004a032c2ed802900b62cca036c3c500d90096011801d004a0b2425040258296008c00e8001004a032c081815502ae05e456884190941055e1e885db155e17dc2078115011e0dec1978b5e82ab05540ab81799e4e05661c888ae82af032c0d3415580023e0c52a41038196008c00e800102a6040c013857f0bb62abc62c813e820715fc2ed8ad118b20552047c1cf1bfa02fc0474011803a0042012c001004a032c2ed8b6b174e) (q (ReplayFast.packedGroup 6 0x344013886d026e29d444d8a6f03be031a030d061001e001c4df8587000a341437c8fd703c628fc5408a4909e6034405280271efe01ac52f8a75016a29bc27c8510809f41840078d050df200142ef804f0762024c02fc065105d013e2ef80050c2a150439d89ed142a057432c80d1026e21bc50384f901f501261648025800a037c14e8ca2800f00141678010800b00941c18005000e028455740258142001c02f82be800f001c37b8007070613cc003910700c2030402f8025083205943008005009e0d240244061800a2952027c0251f9e001c0e5871d0de2098488380c11ec6173c2e284190e06075c02f80050122044406d873f0606032481e8e5f058e13243258e17070e28bc3fa852d02320362012c0070706001411881350f9a1eac00380c11f1e441c52a4007800e0b140038005046213cc02f81350c0200946d780fc804b36c443683b1000a017c0d7804f0bbe124c030857f0302000c02f86f500ce071c3c3907c800f001402f81af009e001c7b185c509e6033c0128dcd00be192c07e4025963a1e1c599400789e6017c0028231035e013c00380fd02460f5c5c0848c800f017c0028231035e0094093800680bf020c858805e81073d54071405f81a602840028aaf010600144fa80cf011a08c47e784190ea6017c0a9408d89e6020c00289f50c02057c1688ae281070a1404183d101420fd40028d9f00162abc1c282c920922b8c848823101be09dc0668c3f0862322c64687a50e22090c21380ec810742c404182cf009e030404180a1009e00140568a548107028400280b105a20e0416482cf004a08c404680df026a03341f787d11b621ea443684f31aea03c405a8083033a01841ba857d02c22c8c0958e48810702d409a87d10ff60fbc06680bb04ee28d4154821d048e092c0418715196502c60028a550162034e16780c1800a2c2a058c005014202b65578f8f0f7e36c409a813e8143001404dd061001d01ae04485910a7d018e7368ef703a901862fe84f50b0a1872016c1b907b6428c060802d05b501363b2802b85ae0fac09d4021826a03341f784bc803f01ac0b6400b86f6367a002c00b000a0b9400f83d3059e142200fc005059e0014168800b20c2001400a801f14922c0c27980bb0c260fd47db8cc118dd007e026800b1a0a1be47eb8753000a0054015801f0a52278c58a882f0f7e20140e98ad6803f177c0058d050df23f5c3a9861320c206e400283f51fd23fac390902d1d0a3b1c851801f02820324010402b947e28d40158a5e8043054c29484f3034e15f40508020809b002c8308005002a0a4c5e181530bfa0134524806113d901360028bc302a6002c1498d050df2005402689bf146a161c27980d1010e14fc07885b50f4a226c063404d9786054c2fe800b052614a44f190dd09c100ae25781d280170014858800505920014015800b059e2f0c0a982e5011a018c02685df0262024e4f1852913d90136167808d178617fc0a98a49137e0134279813102be0de42c44063800a00ac00582cf011a2f0c0a982e506f6013427980cf00c6192c581404d859e02345e185ff02a600ec5248a3f09e6033c3de83ef04ee12343e88db11f2e3e8405a87fb10da1be403f82a9090a238410e85c50b9e1d6c04d8acb099e13e410d804d06ea0b4438a8c2d0b1102365158aa70a522a6a005c0050592002a030c4f309a1002e00282d100c200140158093059e023406680df09e63254082800a81270014164800505a2001406f80610056024c05681531e82034c046cb3f011a02c2069c6f90c021ef41f780cd0fa236c43fd886d1cc206741ba857d0e1e151a056c2e501a6018c59f8c11011b07b43e640638bbe180417287bd024e1f346d887ab10da0dd40b0858500522c8a030c005005628ac1648aa70a520b3c54d402b800a0b24015405f827a04c2015c00501be024c02f802b05a22f0c0a985ff00c601844f68587028a023419584c70f7501863de87cf01c201842fb87bd0fa21fec06683ef000a0f4417289e313b6080413b84f30d9e3e8415480b5049607542658ef7129d018e4e88a8f0b0e021c553814f0a7d00ae00282d1000a0fd4031860f0f021d4c02f85f71e821be404980df07a206dc172838b21221c3c3869057015a18040158b3f01560d7c27e8ca513b500ae30087bd07de03343e887fb055e09d401584f3095203ca056ca8f09e60902031c05f01260014168800b82de054c00283f52122002c0318c11026a2cfa031c7cd0f9e052c07080618b0e051419585690261002e005806080bf024c00280df07a20fd41728d9f1fda0e141bd90492122017c7a0870f0e1a018c067819e80c70644547405f85ca1d2c06f81530bfe018c0568b3f15be30443e68b4d16062d6c400873300bd02b60da87bd07de03343e68bbf193e322c17b82ef19023d740d18021192d018e30a8a9b151e40bc10084f319d2339c2d3849b0932018a049c2cf000902362c4813080c3271c5428aa9153e161c2ee822a8017037c005858700c22adc54385dd0aa101862c382d707d6051c0308a910ad22a0c3b283c701a20dd413b8bbb1f6101860c7820e8017037c27e89d31386272c4e283c7043e2f040e14005800a0184005808d02423b1c1d880c909e62c743258a68811b029c2a0800c8017002c5e18061000a024483e85ff00760b94049870302aa) (ReplayFast.packedGroup 6 0x2d8427c82fd00262da2008c029000a0b140084029800608c400280110dee00e40248aaf0037006c0144049800a36bc0084039800a0044001800700920c6c555402d8006001c09a8aaa805700144fb8ab102f6295a014c0050306295a013c00700062d9a010c0d11435000e0108027014e0084001804d004e001c01481650de200e2014c0050e7605d2013c00302ee01341728005027203e40138369005a013c0868cce804f0b94026800302ee04e4003800514d206c466740038042000c053800305ca001c002802701f200a4016801113c626fc34f8e850056059c0fb402d8dee0082015c1bb137d00a60028a0314d22e540088c7f07621eac02840278052000e0028003004e00ac03080210be2379a015c021000617c4003800500be280a013c021000a00ac6d7801113a201546f94003800e00140268027005a000c030c01113a2060c4df402d800e013401380210bea00140b2802d137e017e6f38010805b00140dd80110ef61ca40de8183158d009e0028a03004e00b2026d107004100b60028a69157e2e5483e806c8057001c0028a0305420042014c1210041009e001801080430b940108027005a0f1c00281f900be013403085dd00ca03fc0f3802900f62e0a014c00500ca0b941e381f900c20da430985dd036e05dc30a850303fe12b4014857d0b3206847e680d700561ca43b68553115d019617283c7000a07e403081b701ce2d341c9878e80c3184c2ee80050bee06dc0bb8007172a140c12681ff03ee12b400980c310de21c445480e10eda1ca40b18e090a6a2e3c083857d1a19013602f8005004200b40fc83c70bba009c172800702ca1304436886f10e221e444d885111520384413876f0eda1b543948365000e05dc0b285870c262e5402680ff0ea601840c6811d025e07dc06a834e80c3001c0b285fd0bee06dc30a80f50bae13fc06d854d087e2e3a026c007168605942c385fd0802184c026828b171d017e010802d078e00140fc806100ca0da42ee806703ce17fc02f8ab509e60fda033c5dd000a1244204881f11521db439480b702ee16440338163169a006c85940679692006c56240658bba00140038abf00ee055c1f781e7168501860028021005a07e41e3806106d217fc03285dd000a05dc26083270c422b342be897f09da3ea440f88a903262ea2032c0051d7d01862ee8007173204c455f402d800a00840038b9f07760da40168ad100c201945ad80ff03ce1d4c5c5800307ca104c2ff84f3103a209444d886904f60b2c37e85b1028216d42be823c80cb001c5cf83bb00420da400283e708122094434802d15a201840018b3304f6196412685b70b7213945c54061800e2e7c0028bb109e612e2016c021000e2e7c1b483bb000a180422d817d1f522ec45c5881d03ce36c471a8b5a8057140c0618206805306e430781ff018643940308e0e804f00ac3078021004e00a41b4800503f21774001802d03721004742804f0bde140c0ff84ad1ed6030c07f85630a6e37e4030c1070e520e7a027cb270d3e29d2016c02b00060084013802906d217740168a3f02d228aa016c00502f604ca015c021004e00a42ee8005000e05942fe85870e7605d426081791d0a21c4524814101c20cac1638a34805300140fc800714d22e5439d8b99080e2e3c2c884ef119d009e0158021804200b4014804f078e1774172800500060ec42fe8027141601843098fbf000e280c368811d00ca27b407f827902020862032c00507ce1a3c062897e80c3001c50185dd000a3c144e8402d8052013c0108007000a000c1d889bf140606ec124814880530084162802105ca01843098401005a00a402780070042000c0b280651492001412b406587ce14ca030c029000a013c00380210006059401380611c262d3400d8ac680c300a402780070042000c0b28491000a009c1e38065003601845634065800a10f2030c5fd0bba001400d8079145500a6002804f000e00840018165004e2e545a180291c2629a2014c04f0042000c003800502ca009c5ca85fd0bba018455f82e5002621b4437889b10a21eac0148b8f0a960132030c5dd000a31641d5857d03b6152a027c021142a0014003800302ca0b94027806100ca2d6c05980ff03c62a043a9865910da21bc44d88510f5631fc5d680291d8e2e9c06485850a8901961dd80050f4e2094434849f1ae22eb45d38e13000a0eec3d3881f0f560b940f18029150100b6662802d1fad0186027800515a2060c540805f0bb6384c5d6405f800a3c12027c007173d013606880988093435c709847280430084002801105ca001c50189e3009227b40098879104e10341638204809300140038a030726120a015ca81000a177c02f4021800a004450a4007a1620b3c164804901060654003823116ee177455780050635001e0038049010606541fa804d17863d0430786f90f021d4c02780610eca0f1c2ff8021167e02ac55340218bfe008455a8a9b09e600aa010c02101562c52030c0830092065403080d1087501860248083032a037c0028ca2809f001402789c713de066c4f3404f93c63e5c4e8404d81be001414e84f3197213e400286150b5a25fc65d4049a16201240039061001e341437c804f00c2054c1d88bc3147e2a045248a5f078613cc0264061800e41840078d050df200144df80610dea078c5408a490982))) (q (q (ReplayFast.packedGroup 6 0xb9407d4007854a001a041c3bb0899015604f8083016e026c02a86070189033e6108d3d01d23262044c089007103161f68143020502ce043802c816300841c340a78946041401c4093804201c61678070811b0b9416780f880e303e401640399e6200e2028c05100f6024c08780b280a3036c0468050809b02e410f804c80d73a140388ec6801b01ac0068078805f00bc04183bf00a100be1dd83c500a90036002802f001a17d4858802101aa09840e58de7070e0ee477c8ce10092011c061904a80b329b402e402f800a00bc006c261074a3e24053800c805f0b1c00290b101be028411f806b018e323c137826504da097464c8c8b180232343498059005e11dc64a8451000a42c406380df014201ac13083a5047e323c137826504da09743878c991916300464687830efe1a4c02c856b005e119464940a581be323c050c0cf004d00be0178e73106d01b604f808300aa418c058406b800a048c062806b054201b2035c0050246031401086f7003a01ac05080a5017201dc05d81010183418406040a1806a01ac1b48287005101ae01080b700d6015404183c3017604240e087c310060b5439481ca80db3dbc394812100da027c05280c3077a3d5c01081070a0e0282062c0c5024742c400240c5818a00c208dc177037e042418640c5828605dc08d80c503ae0084262838902d6047e0678c8e823705dc0eb841902de0084262411983660eec05d828c822f007403c836b0059042e166821a811b042c04640ad8066013463f80ac822308b47cf81cc820b041424e846909b1041624e810508d6114c62b410598a2117c6ca410382124382080c3bf03c103f6168802c81f700c41ae801c81f300a4100801c81ef0b2400d40f59dda0dec1d3834081e70fbc06684bd201d02be057807881e316a405780ed81ae07f2071c0e100f1031e07080790042031a06cc7ab077e06cc05d8ffd051a01f2063c0c7001e002401a80d9058e006c1df80d101c6039e166802881c71fbc3df87a5017609dc7fe8fe1051e070407782f109da023417e807c818f031c5e18165001e0364163801b1b62403c1498026818f008406340e1801e0da401240018002416206dc00114e50366000848881af00040f840d580020d1a069c00114fd031e0008f18818b00046d340c380021a22060c001208d02fe00089e0817b000455240b98002297205bc00116f502ce0008a08816300045c940ad80022d2a055c001145102960008ab281430004556409f80022af204dc001140102660008b08812700044f9408d80022db2041c00116c901f60008b7480f700044de40798002284203bc001162501b60008a9880d7000458d406780022762032c00115e501860008ae080bf000456a405d80022a3202bc00115d101560008a6680a30004529404f800228ca026c001148d01168308aec806b000453e400b806a0026027800b034a0664004802b074601141368386808b01143b087010099002e01583a3001604942cd81cf0352386c05f8150801300ac1d1800b0be6140c0e88f4308660022005c02b0746002c727860f1ec600040f8874b0025013e01583a3009e04947b4859b07e606ac0ad80b8809f000400581f10e9600ac1d18bc31e323462005cdf300560e8c30783710015013622585768093000458d8ff516c9011e0008290807300045d240358bda00ac78783a28027006c0098026806300045c3402b916600ac1018006805700045b9802b0592001a016c00115ed00ae000800f000e011c16282c7159e2cbc08180bc80530004597400b8bf206dc7b78f2b1f2212dc005402780022b3a003cf31000e009600e8021800200d200ec00116e5001e003861308023edc7b4807c80171c7c04f40079e6200045678001000e002c82c8403078e1da43b282e5036a007409280df16ae033c013900f06b23c643e683fb1c262cbc13b8f5d04460bac17382e90eb6320c7b98c84803b00043b482e503e21d2c5d580010c0a06d482c8403078e1d94172850116ae0334013900f06b2040c78c87cd0fa20fec6d687fb01be0b3459782771cc23d7411184db072e021465a400b801603dc55f800b003a168c334401d9686001c3b482e5083a1d2c009c0cd0585002e0078001159e00047f682e5000e1da43a581f1059e002c067800116ae00041e882e507ea037c1689049212232a465790450002004a00dc00116ad001e0038b5b003a00045ab8007804a2b440038021004a0f9c00d402787ce40ac807402580420076172801c804300048838bb28037181480780570fa21fec06685ed1716182c1fd87830c621be42768e610d9e3034599401386a22c4a008c0011755003e0008b9a800f003c8588006801f2e7c00084231735001e07b800580022eca001c087185d00060018005000e00040078005000e00041628024801f0b1400740078006026c0018aaf004e006c00980110006001c002860107d200840b283b103ce2c1c0fb80cf210d00860018005058a01741f48b0d031227da00dc013000e0044002841902b211ba009c003000e001411880290042006c58387a7103a20946d88869026a004c558401b8042000c118802907ce004400283b10bfa36bc015822100360cb432980308043000c11880050dee441c06f8ca3019a045c01040298022000c0038005155627c401686011b6221b40e4851716c6) (ReplayFast.packedGroup 6 0x30c00840078002008403c80c7000e0e240078e8502e2002401a811b0049002600580070002003c74290291d8e000401080070712002446086c109f2408c03a807304e6042c053400f801600040108007071201e406380051d8e3a140078035004a011408d400f8c22140c7ce80968017000403c8089000e00841c480c7000a305c0358012800300840078015001600d40008007001a031c017801d000e03042024001802a002c0178035018e000400680c3080a007640f87ab059a00ca00ac02d001e031c00a800720c200c47eb801b003a1d4c08840158056002c0638015009500ae0058015005500ce7fe80288057002c01a80c7005600cc003800d00520cfc0184033818e00bc00287e919c2011c1f4904a8057031c00280490fd2338200fc01f028a3352009ce9f007e32fc74e8032800f001c0008009058e3b1c00780c9000a000480181210036031c149807900120f9c01e881d0fee341437c8e6101cd004601a8513004900160088013000a1da40a98007007200ac01a8001004200dc010806d016d00e60028769002602bc2d4802101d900560008386800b003400290b1220e0002009c01317860032009c021000e2f0c0098079001600e401a401380221da406b874b01c205dc68c838903ce004a008c0111f26004401080070002048401d80f100f10046010803b00f20054006876901ae004400e810d20c200c41ca82d7010500ee0108007001600d4000800d0073003c01bc031002200dc00e4015800e003a004c039004236bc00a80390012031c1c782d31d0a330407f8703010a0d4a004c015001100e627d82888067013401a4001809e031c01a800f077e00e4019881f080a0a4c0004033806a003c01080c7007200ec02184ed006600a43d58021001e00d408c8ffd015a02440024033813200cc06883b704b2207c37c818501b1010e01a800f0042031c0218099006602ec0688799076d010e0638035001e0efc021840507ce006a021c00f103a207c4118db10f5229b4014800f006a02ec08c80ef1d7a02f201dc039009e0a4c02780c7006a003c1df800101be02842028bbd191e20741be80431b62300402c808b09f232546b5829f05360a5419d9037002d00e6063800f006a418401c82c500a100e638181e701221b9c0c281cb00763d8c7e783a109f215ac33b80950b4e00e2028c3bf000a009c1f4802920261012027c021005e013c5e1906102ca003c071807906aa009a027c0e30042013c02980050122014409c8fd71d0a0d1465f4053804a00d4010804f00f2042400280910272028435f404f80f200d42f28025001e06b400d404d82120092025c2c5014900f62438405078201f2011c0231d6d00ae01583a2804736ec441908c8033305c689817f19a9005e60980e91915001e7988003859e03dc00182770051000e07e802300060094172812301ee42c416782c905a2005c1bd8019009a00f42fb80071fda39d408a83a3004e023c3a580d7067a03340458ca900d230da01ec2cf00520b4416482cf0246009417280fd0006005c00c804d00460f1c07b805f0156033406f8c8a802f03f401180030246009417290b1059e0b24168803d0096005c026d0571afe08541098ef909f22bb404580a11805005e16882cf216203dc0918025004603f416482e5009a408411a8073046e005c6f180dd099613e4389808b21ce30d2026c3c7009a017c01a404d898601da025c0f700960f1c3b285f71fda39d46fe8107016a013404d850f05fe1fcc03b404d85ca035a025c2e501a617dc1e88fed00c61d2c06b8bf2807b03f416482d1002a044c01e81b3009a2f2201ec0fd024600941e3876501ee0b3c01e80771d8a0fac16b8f3703a500f600a80fd0046048c01283c70eca03dc164803d009a02e41f582d706ba21147ae87eb0fde1fe412a908301ca032a01ec02502460f1c07b8765004602ec14787ef108a00c2011c2d10125006616482d101e9000e02785f71cea01e401290b1007a000c172805b01ae1d2c2d78d4e8007013c00a802505ca0b2401e804b00320b4416f82cf07a217dc03180f700a6000c2088dfd10ea0cf472b802709f203346008c87004608e40bf86e50152325c187862280a7009417282d1022d000e00180cd191d000e02e8047000500f60278107025e047403382d1004a0b940278117085a143416783d10bee018c00a80f7059239fc19e802700a60fbc066807b00fe125c5e3806f031632446458c8d19260514339803d01f61a6c4158e3701f101ee059807a80cf0b44033809d009e005407b82c9004e033403dc0df180101c604e8067182d013e168802d009e0234012404f824600941e382e501ee0b3c16482d100e2415c673804f182627ec04e8c43197a014435588350145017e05d80b0809f03ac03d804f0162017a03dc087017e01ec058d0830f8a3ff2038c02505ca048c16782d109f21c4c04e806718261fa477c8ef700a2303c4648c0a80cf022c044806680cb01941aa805c8087010c0d28224807300e46988d49018a349201cc07101b600e468f40719a5e0354691404380e20ddc1bd8199005a003c00e8e85004e0fa40218dd280e302c41c082cf1afe01c4018802d059203dc81084c280e30e0403840fb88a210a207cc451088100e623680388117022c01c40db88c200e206ac4570071031622a80388137)) (q (ReplayFast.packedGroup 3 0x400380c7001a003c6474001800e0014063800100f200242f9800b00420e3c038802713f6004400f81648023140c2cc804120ea047a005c001000e008403c80c7000a002c1c78071182e13e40438d1100c2015c02e80e907760fa40968065103a16646d881d90031002e0058007001f0b1c06f400b801600040108079018e020404484f90d82033c16382cd0036003c00880e91a22350412e82a6802308fc6478c95193a0e2412e8265002e1a341928c8d0cd6008a007c0010042001c00d80c70df20034647838900522f0c12c816501e6027a006c0070141002e00380a1180100260038001004201e4027800d00aa) (ReplayFast.packedGroup 0 0x1e62000c005800104da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25551 : (runProg 6 (evenMask 217) (s25551,get4 s25551 0) p25551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h72 h80 h88 h102 h103 h120 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25551 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,Z5007,Z894,Z894⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6733 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u45 Z2386 45)⟩,⟨⟨(R u8 Z146 8),Z3774,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u93 Z1083 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,(R (R Z7038 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z446 65),Z4212,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z5426,Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z575,(R (R Z4541 u60 60) u124 124),Z575,Z575⟩,⟨Z1451,Z5667,Z1451,Z1451⟩,⟨Z2244,Z7580,Z2244,Z2244⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z953,Z5062,Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6787 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2459 u16 16)⟩,⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1137 88),Z5224,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1866,(R (R Z7080 u16 16) u80 80),Z1866,Z1866⟩,(R u113 Z2605 113)⟩,⟨⟨Z496,Z4274,Z496,Z496⟩,⟨Z1358,Z5468,Z1358,Z1358⟩,⟨Z2162,(R (R Z7445 u16 16) u80 80),Z2162,Z2162⟩,(R u113 Z2933 113)⟩,⟨⟨Z606,(R (R Z4683 u60 60) u124 124),Z606,Z606⟩,⟨(R u29 Z1479 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1479 29),(R u29 Z1479 29)⟩,Z2279,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,Z5100,Z991,Z991⟩,⟨Z1789,(R Z6817 u128 128),Z1789,Z1789⟩,(R u49 Z2502 49)⟩,⟨⟨Z290,Z4104,Z290,Z290⟩,⟨Z1200,Z5266,Z1200,Z1200⟩,⟨(R u102 Z1967 102),(R (R Z7192 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u120 Z2673 120)⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨Z1394,Z5537,Z1394,Z1394⟩,⟨Z2189,(R (R Z7464 u16 16) u80 80),Z2189,Z2189⟩,Z2990⟩,⟨⟨(R Z692 u16 16),Z4919,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1504 29),Z6117,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2310 45),Z3452⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1022 88),Z5136,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1826,Z6907,Z1826,Z1826⟩,(R u113 Z2520 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4148,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z5347,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1998 39),(R (R Z7400 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R (R Z2760 u38 38) u56 56)⟩,⟨⟨Z551,Z4427,Z551,Z551⟩,⟨Z1418,Z5598,Z1418,Z1418⟩,⟨Z2224,(R (R Z7481 u16 16) u80 80),Z2224,Z2224⟩,(R u127 Z3044 127)⟩,⟨⟨Z767,Z4961,Z767,Z767⟩,⟨Z1552,(R (R Z6326 u16 16) u80 80),Z1552,Z1552⟩,(R u45 Z2335 45),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z5037,Z908,Z908⟩,⟨(R Z1629 u16 16),(R (R Z6749 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u109 Z2409 109)⟩,⟨⟨(R u8 Z159 8),Z3799,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1102,Z5198,Z1102,Z1102⟩,⟨Z1852,Z7061,Z1852,Z1852⟩,Z2574⟩,⟨⟨Z471,Z4234,Z471,Z471⟩,⟨Z1344,Z5438,Z1344,Z1344⟩,⟨(R u109 Z2122 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u120 Z2869 120)⟩,⟨⟨Z585,Z4547,Z585,Z585⟩,⟨(R Z1462 u124 124),Z5700,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2251,Z7606,Z2251,Z2251⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z959,Z5068,Z959,Z959⟩,⟨Z1736,(R (R Z6791 u16 16) u80 80),Z1736,Z1736⟩,Z2472⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),Z5233,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1871,Z7092,Z1871,Z1871⟩,(R u113 Z2615 113)⟩,⟨⟨Z500,Z4314,Z500,Z500⟩,⟨Z1365,Z5492,Z1365,Z1365⟩,⟨Z2174,(R (R Z7450 u16 16) u80 80),Z2174,Z2174⟩,Z2946⟩,⟨⟨(R Z613 u80 80),(R (R Z4699 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2291 u124 124),Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R (R Z5112 u60 60) u124 124),Z998,Z998⟩,⟨(R Z1813 u103 103),(R Z6838 u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2508 113)⟩,⟨⟨Z300,(R (R Z4112 u60 60) u124 124),Z300,Z300⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5296,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u102 Z1972 102),(R (R Z7197 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u113 Z2708 113)⟩,⟨⟨Z531,Z4374,Z531,Z531⟩,⟨Z1403,(R (R Z5548 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2198,(R (R Z7468 u16 16) u80 80),Z2198,Z2198⟩,(R Z2994 u124 124)⟩,⟨⟨Z714,Z4924,Z714,Z714⟩,⟨(R u29 Z1508 29),(R (R Z6297 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2315 109),Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1028 88),(R (R Z5145 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1830,(R (R Z6935 u16 16) u80 80),Z1830,Z1830⟩,(R u49 Z2525 49)⟩,⟨⟨(R u8 Z360 8),Z4171,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1310,Z5368,Z1310,Z1310⟩,⟨(R u39 Z2002 39),(R (R Z7404 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u102 Z2770 102)⟩,⟨⟨Z558,Z4452,Z558,Z558⟩,⟨Z1425,Z5606,Z1425,Z1425⟩,⟨Z2231,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2231,Z2231⟩,Z3158⟩,⟨⟨(R Z773 u80 80),Z4973,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 (R u102 Z2357 102) 109),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z5048 u60 60) u124 124),Z927,Z927⟩,⟨(R u88 Z1637 88),(R (R Z6764 u16 16) u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u109 Z2421 109)⟩,⟨⟨Z182,Z3818,Z182,Z182⟩,⟨(R Z1117 u24 24),Z5206,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1857,(R (R Z7072 u16 16) u80 80),Z1857,Z1857⟩,(R u49 Z2578 49)⟩,⟨⟨Z481,Z4247,Z481,Z481⟩,⟨Z1349,Z5448,Z1349,Z1349⟩,⟨Z2151,(R (R Z7436 u16 16) u80 80),Z2151,Z2151⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨(R Z591 u16 16),(R (R Z4580 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1468 29),Z5715,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2260,Z7733,Z2260,Z2260⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,Z5082,Z970,Z970⟩,⟨(R u102 Z1751 102),Z6799,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1173 u24 24),Z5245,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 Z1954 102),Z7120,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z504,Z4322,Z504,Z504⟩,⟨Z1374,Z5501,Z1374,Z1374⟩,⟨Z2178,(R (R Z7455 u16 16) u80 80),Z2178,Z2178⟩,Z2964⟩,⟨⟨(R Z617 u80 80),(R (R Z4723 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2297 45),Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,Z5121,Z1005,Z1005⟩,⟨Z1818,Z6842,Z1818,Z1818⟩,(R u113 Z2512 113)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4126,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z5310 u60 60) u124 124),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u102 Z1976 102),(R (R Z7293 u16 16) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u113 Z2726 113)⟩,⟨⟨Z542,Z4395,Z542,Z542⟩,⟨Z1409,Z5572,Z1409,Z1409⟩,⟨Z2212,(R (R Z7472 u16 16) u80 80),Z2212,Z2212⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z4934 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2321 109),Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1034 88),Z5155,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1834,(R (R Z6939 u16 16) u80 80),Z1834,Z1834⟩,(R u49 Z2531 49)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4192,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1321,(R (R Z5400 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z7408 u16 16) u80 80),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R u120 (R u102 Z2774 102) 120)⟩,⟨⟨Z562,Z4487,Z562,Z562⟩,⟨(R Z1439 u60 60),(R (R Z5640 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2236,(R Z7500 u128 128),Z2236,Z2236⟩,Z3183⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u109 Z2361 109),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z5058,Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6783 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2452⟩,⟨⟨(R Z190 u72 72),Z3852,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1132 88),Z5217,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1861,(R (R Z7076 u16 16) u80 80),Z1861,Z1861⟩,(R u49 Z2590 49)⟩,⟨⟨Z489,Z4260,Z489,Z489⟩,⟨Z1354,Z5458,Z1354,Z1354⟩,⟨Z2158,(R (R Z7441 u16 16) u80 80),Z2158,Z2158⟩,Z2893⟩,⟨⟨Z599,(R (R Z4663 u60 60) u124 124),Z599,Z599⟩,⟨(R u29 Z1474 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2270,Z7748,Z2270,Z2270⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z5089,Z985,Z985⟩,⟨(R u102 Z1756 102),(R Z6805 u128 128),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u49 Z2491 49)⟩,⟨⟨(R u8 Z259 8),Z4056,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u88 Z1181 88),Z5261,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u102 Z1961 102),(R Z7151 u128 128),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨Z508,Z4331,Z508,Z508⟩,⟨Z1383,Z5521,Z1383,Z1383⟩,⟨Z2185,(R (R (R Z7460 u16 16) u80 80) u128 128),Z2185,Z2185⟩,Z2978⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4910,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R (R Z6043 u16 16) u80 80),Z1500,Z1500⟩,(R u45 Z2301 45),Z3430⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,Z5127,Z1017,Z1017⟩,⟨Z1822,Z6863,Z1822,Z1822⟩,(R u113 Z2516 113)⟩,⟨⟨(R Z347 u72 72),Z4136,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1281 93),Z5325,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1987 39),(R (R Z7298 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2752⟩,⟨⟨Z546,(R (R Z4411 u60 60) u124 124),Z546,Z546⟩,⟨Z1413,Z5579,Z1413,Z1413⟩,⟨Z2219,(R (R Z7477 u16 16) u80 80),Z2219,Z2219⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z745 u16 16),Z4947,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z6315 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2329,Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,(R (R Z6943 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2551 113)⟩,⟨⟨(R u1 Z414 1),Z4200,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1328,Z5410,Z1328,Z1328⟩,⟨(R u120 (R u102 Z2068 102) 120),(R (R Z7413 u16 16) u80 80),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,Z2787⟩,⟨⟨Z567,Z4527,Z567,Z567⟩,⟨Z1444,Z5656,Z1444,Z1444⟩,⟨Z2240,(R Z7521 u128 128),Z2240,Z2240⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z6571,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u109 Z2365 109),Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z901,(R (R Z5009 u60 60) u124 124),Z901,Z901⟩,⟨Z1606,Z6743,Z1606,Z1606⟩,(R u45 (R u39 Z2393 39) 45)⟩,⟨⟨(R u8 Z147 8),Z3793,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1091,Z5193,Z1091,Z1091⟩,⟨Z1848,Z7039,Z1848,Z1848⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z447 65),Z4215,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,(R (R Z5428 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u109 Z2110 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨Z579,(R (R Z4542 u60 60) u124 124),Z579,Z579⟩,⟨Z1453,(R (R Z5690 u60 60) u124 124),Z1453,Z1453⟩,⟨Z2246,Z7581,Z2246,Z2246⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z954,Z5063,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6788 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2460 u16 16)⟩,⟨⟨(R u1 Z206 1),Z3866,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1146,Z5229,Z1146,Z1146⟩,⟨Z1867,(R (R (R Z7081 u16 16) u80 80) u128 128),Z1867,Z1867⟩,(R u113 Z2612 113)⟩,⟨⟨Z497,Z4275,Z497,Z497⟩,⟨Z1359,(R (R Z5470 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2165,(R (R Z7446 u16 16) u80 80),Z2165,Z2165⟩,(R u113 Z2934 113)⟩,⟨⟨Z607,(R (R Z4684 u60 60) u124 124),Z607,Z607⟩,⟨(R u29 Z1483 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2281,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z5104,Z992,Z992⟩,⟨Z1799,Z6831,Z1799,Z1799⟩,(R u49 Z2505 49)⟩,⟨⟨(R u102 Z291 102),(R (R Z4109 u60 60) u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 Z1228 88),Z5272,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u102 Z1968 102),(R (R Z7193 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2678 u124 124)⟩,⟨⟨Z518,(R (R Z4358 u60 60) u124 124),Z518,Z518⟩,⟨Z1395,(R (R Z5539 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2193,(R (R Z7465 u16 16) u80 80),Z2193,Z2193⟩,Z2991⟩,⟨⟨(R Z694 u16 16),Z4921,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2312 45),Z3454⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1023,Z5141,Z1023,Z1023⟩,⟨Z1827,(R (R Z6917 u16 16) u80 80),Z1827,Z1827⟩,(R u113 Z2521 113)⟩,⟨⟨(R Z352 u103 103),Z4162,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1304,(R (R Z5349 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u39 Z1999 39),(R (R Z7401 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u120 Z2762 120)⟩,⟨⟨Z555,Z4443,Z555,Z555⟩,⟨Z1419,Z5601,Z1419,Z1419⟩,⟨Z2225,(R (R Z7484 u16 16) u80 80),Z2225,Z2225⟩,(R Z3049 u124 124)⟩,⟨⟨Z768,(R (R Z4963 u60 60) u124 124),Z768,Z768⟩,⟨Z1553,(R (R Z6337 u16 16) u80 80),Z1553,Z1553⟩,(R u45 Z2336 45),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,(R (R Z5039 u60 60) u124 124),Z920,Z920⟩,⟨(R (R Z1630 u16 16) u24 24),Z6759,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨(R u8 Z160 8),Z3800,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1113,Z5202,Z1113,Z1113⟩,⟨Z1853,(R (R Z7068 u16 16) u80 80),Z1853,Z1853⟩,Z2575⟩,⟨⟨Z472,(R (R Z4242 u60 60) u124 124),Z472,Z472⟩,⟨Z1345,(R (R Z5440 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2133,(R (R (R Z7422 u16 16) u80 80) u128 128),Z2133,Z2133⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨(R Z586 u16 16),Z4567,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1463 u124 124),(R (R Z5705 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2253,(R Z7622 u128 128),Z2253,Z2253⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R (R Z5070 u60 60) u124 124),Z960,Z960⟩,⟨(R Z1737 u38 38),(R (R (R Z6792 u16 16) u80 80) u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2482 u128 128)⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1170 u24 24),Z5236,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z7096,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u113 Z2616 113)⟩,⟨⟨Z501,Z4316,Z501,Z501⟩,⟨Z1368,(R (R Z5496 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2175,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2175,Z2175⟩,Z2952⟩,⟨⟨(R Z614 u80 80),(R (R Z4700 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2292 u124 124),Z3397⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z5113,Z999,Z999⟩,⟨(R Z1814 u103 103),Z6839,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2509 113)⟩,⟨⟨(R u8 Z303 8),Z4115,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u88 Z1238 88),Z5298,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u102 Z1973 102),(R (R Z7199 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u113 Z2713 113)⟩,⟨⟨Z536,Z4376,Z536,Z536⟩,⟨Z1406,Z5567,Z1406,Z1406⟩,⟨Z2199,(R (R Z7469 u16 16) u80 80),Z2199,Z2199⟩,(R Z2995 u124 124)⟩,⟨⟨Z715,Z4925,Z715,Z715⟩,⟨(R u29 Z1509 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2317 109),Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,Z5146,Z1029,Z1029⟩,⟨Z1831,(R (R Z6936 u16 16) u80 80),Z1831,Z1831⟩,(R u49 Z2526 49)⟩,⟨⟨(R u8 Z366 8),(R (R Z4178 u60 60) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1311,(R (R Z5370 u60 60) u124 124),Z1311,Z1311⟩,⟨(R u39 Z2003 39),(R (R Z7405 u16 16) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u120 Z2771 120)⟩,⟨⟨Z559,(R (R Z4458 u60 60) u124 124),Z559,Z559⟩,⟨Z1427,(R (R Z5614 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2232,Z7490,Z2232,Z2232⟩,Z3169⟩,⟨⟨(R Z774 u80 80),Z4974,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z6343 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2358 109),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,Z5049,Z930,Z930⟩,⟨(R u88 Z1643 88),(R (R Z6779 u16 16) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨(R u88 Z1122 88),Z5209,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1858,(R (R Z7073 u16 16) u80 80),Z1858,Z1858⟩,(R u49 Z2579 49)⟩,⟨⟨Z483,Z4254,Z483,Z483⟩,⟨Z1350,Z5449,Z1350,Z1350⟩,⟨Z2152,(R (R Z7437 u16 16) u80 80),Z2152,Z2152⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z593,Z4583,Z593,Z593⟩,⟨(R u29 Z1471 29),Z5733,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2266 u60 60),Z7734,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,Z5083,Z979,Z979⟩,⟨Z1752,Z6800,Z1752,Z1752⟩,(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨(R u88 Z1175 88),Z5253,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u102 Z1956 102),Z7122,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z2651 u56 56)⟩,⟨⟨Z505,Z4326,Z505,Z505⟩,⟨Z1377,(R (R Z5506 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2182,(R (R Z7456 u16 16) u80 80),Z2182,Z2182⟩,Z2965⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4724 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2298 45),Z3422⟩⟩,⟨⟨⟨Z88,Z3718,Z88,Z88⟩,⟨Z1009,Z5122,Z1009,Z1009⟩,⟨Z1819,Z6848,Z1819,Z1819⟩,(R u113 Z2513 113)⟩,⟨⟨(R u39 Z320 39),Z4128,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5321,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u39 Z1978 39),(R (R Z7294 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R Z2731 u125 125)⟩,⟨⟨Z543,Z4400,Z543,Z543⟩,⟨Z1410,(R (R Z5574 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2215,(R (R (R Z7473 u16 16) u80 80) u128 128),Z2215,Z2215⟩,Z2999⟩,⟨⟨(R Z721 u80 80),Z4935,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z6311 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2322 109),Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,Z5173,Z1039,Z1039⟩,⟨Z1835,(R (R Z6940 u16 16) u80 80),Z1835,Z1835⟩,(R u49 Z2532 49)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4194,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1322,Z5403,Z1322,Z1322⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z7409 u16 16) u80 80),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R u120 Z2775 120)⟩,⟨⟨Z563,(R (R Z4503 u60 60) u124 124),Z563,Z563⟩,⟨Z1440,(R (R Z5644 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2237,Z7515,Z2237,Z2237⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4986,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z6389,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u109 Z2362 109),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,Z5059,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6784 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2456⟩,⟨⟨Z191,Z3854,Z191,Z191⟩,⟨(R u88 Z1133 88),(R (R Z5219 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1862,(R (R Z7077 u16 16) u80 80),Z1862,Z1862⟩,(R u49 Z2591 49)⟩,⟨⟨Z491,Z4262,Z491,Z491⟩,⟨Z1355,Z5459,Z1355,Z1355⟩,⟨Z2159,(R (R Z7442 u16 16) u80 80),Z2159,Z2159⟩,(R u49 Z2902 49)⟩,⟨⟨Z600,(R (R Z4664 u60 60) u124 124),Z600,Z600⟩,⟨(R u29 Z1475 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2272,Z7776,Z2272,Z2272⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,Z5091,Z986,Z986⟩,⟨Z1762,Z6807,Z1762,Z1762⟩,(R u49 Z2493 49)⟩,⟨⟨(R u8 Z261 8),Z4062,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u88 Z1184 88),Z5262,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u102 Z1962 102),(R Z7157 u128 128),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u120 Z2660 120)⟩,⟨⟨Z509,Z4342,Z509,Z509⟩,⟨Z1388,Z5526,Z1388,Z1388⟩,⟨Z2186,(R (R Z7461 u16 16) u80 80),Z2186,Z2186⟩,Z2979⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4915,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z6105,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2302 45),Z3432⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z5131,Z1018,Z1018⟩,⟨Z1823,(R Z6873 u128 128),Z1823,Z1823⟩,(R u113 Z2517 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4138,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z5334,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1989 39),(R (R Z7300 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R (R Z2755 u38 38) u56 56)⟩,⟨⟨Z547,(R (R Z4412 u60 60) u124 124),Z547,Z547⟩,⟨Z1414,(R (R Z5584 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2220,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2220,Z2220⟩,(R u127 Z3038 127)⟩,⟨⟨(R Z746 u16 16),(R (R Z4949 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2330 45),Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z5181,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1840,(R (R Z6944 u16 16) u80 80),Z1840,Z1840⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z434 65),Z4202,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R (R Z5415 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u120 (R u102 Z2070 102) 120),(R (R Z7414 u16 16) u80 80),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,(R u39 Z2803 39)⟩,⟨⟨Z568,Z4531,Z568,Z568⟩,⟨Z1445,Z5658,Z1445,Z1445⟩,⟨Z2241,Z7527,Z2241,Z2241⟩,(R Z3209 u125 125)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4997,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6599 u128 128),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2382,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z906,Z5016,Z906,Z906⟩,⟨(R (R Z1627 u16 16) u24 24),Z6745,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u45 Z2395 45)⟩,⟨⟨(R u8 Z148 8),Z3794,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1095,Z5194,Z1095,Z1095⟩,⟨Z1850,Z7050,Z1850,Z1850⟩,(R u113 Z2557 113)⟩,⟨⟨Z455,Z4227,Z455,Z455⟩,⟨Z1337,Z5429,Z1337,Z1337⟩,⟨(R u109 Z2115 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z2828 127)⟩,⟨⟨Z580,(R (R Z4543 u60 60) u124 124),Z580,Z580⟩,⟨Z1456,(R (R Z5695 u60 60) u124 124),Z1456,Z1456⟩,⟨Z2247,Z7582,Z2247,Z2247⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z957,Z5066,Z957,Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6789 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2461 u16 16)⟩,⟨⟨(R u1 Z207 1),Z3868,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1148,Z5230,Z1148,Z1148⟩,⟨Z1869,Z7084,Z1869,Z1869⟩,(R u113 Z2613 113)⟩,⟨⟨Z498,Z4294,Z498,Z498⟩,⟨Z1360,Z5471,Z1360,Z1360⟩,⟨Z2166,(R (R Z7447 u16 16) u80 80),Z2166,Z2166⟩,(R u113 Z2939 113)⟩,⟨⟨Z611,Z4687,Z611,Z611⟩,⟨(R u93 Z1484 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2283,Z3392⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,Z5109,Z993,Z993⟩,⟨Z1800,Z6832,Z1800,Z1800⟩,(R u113 Z2506 113)⟩,⟨⟨(R u102 Z293 102),(R (R Z4110 u60 60) u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z5274 u60 60) u124 124),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u102 Z1969 102),(R (R Z7194 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u49 Z2682 49)⟩,⟨⟨Z519,Z4363,Z519,Z519⟩,⟨Z1396,Z5540,Z1396,Z1396⟩,⟨Z2196,(R (R Z7466 u16 16) u80 80),Z2196,Z2196⟩,Z2992⟩,⟨⟨(R Z695 u16 16),Z4922,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z6293 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2313 109),Z3455⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3738,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1026 88),Z5142,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1828,(R (R Z6932 u16 16) u80 80),Z1828,Z1828⟩,(R u49 Z2523 49)⟩,⟨⟨(R u8 Z354 8),Z4167,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1307,Z5358,Z1307,Z1307⟩,⟨(R u39 Z2000 39),(R (R Z7402 u16 16) u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u120 (R u102 Z2763 102) 120)⟩,⟨⟨Z556,Z4447,Z556,Z556⟩,⟨Z1421,Z5603,Z1421,Z1421⟩,⟨Z2229,(R (R Z7486 u16 16) u80 80),Z2229,Z2229⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z771 u80 80),Z4964,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 Z2339 45),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,Z5040,Z924,Z924⟩,⟨(R (R Z1631 u16 16) u24 24),Z6761,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u109 Z2412 109)⟩,⟨⟨Z165,Z3811,Z165,Z165⟩,⟨Z1114,Z5203,Z1114,Z1114⟩,⟨Z1854,(R (R Z7069 u16 16) u80 80),Z1854,Z1854⟩,(R u49 Z2576 49)⟩,⟨⟨Z475,(R (R Z4243 u60 60) u124 124),Z475,Z475⟩,⟨Z1347,Z5441,Z1347,Z1347⟩,⟨Z2136,(R (R Z7434 u16 16) u80 80),Z2136,Z2136⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨(R Z588 u16 16),(R (R Z4578 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1464 u124 124),Z5712,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2255,Z7706,Z2255,Z2255⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z962,Z5071,Z962,Z962⟩,⟨(R u102 Z1749 102),Z6793,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R Z2483 u80 80)⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1171 u24 24),Z5242,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z7099,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u113 Z2617 113)⟩,⟨⟨Z502,Z4318,Z502,Z502⟩,⟨Z1369,Z5497,Z1369,Z1369⟩,⟨Z2176,(R (R Z7453 u16 16) u80 80),Z2176,Z2176⟩,Z2953⟩,⟨⟨Z615,Z4703,Z615,Z615⟩,⟨(R u93 Z1489 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2293 u124 124),Z3399⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z5115,Z1003,Z1003⟩,⟨Z1815,Z6840,Z1815,Z1815⟩,(R u113 Z2510 113)⟩,⟨⟨(R u8 Z308 8),Z4122,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z5300 u60 60) u124 124),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u102 Z1974 102),(R (R Z7200 u16 16) u80 80),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u113 Z2719 113)⟩,⟨⟨Z539,Z4378,Z539,Z539⟩,⟨Z1407,(R (R Z5569 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2210,(R (R Z7470 u16 16) u80 80),Z2210,Z2210⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z718 u80 80),Z4931,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2318 109),Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1032 88),Z5152,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1832,(R (R Z6937 u16 16) u80 80),Z1832,Z1832⟩,(R u49 Z2527 49)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z4179 u60 60) u124 124),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1315,Z5377,Z1315,Z1315⟩,⟨Z2030,(R (R Z7406 u16 16) u80 80),Z2030,Z2030⟩,(R u120 (R u102 Z2772 102) 120)⟩,⟨⟨Z560,(R (R Z4459 u60 60) u124 124),Z560,Z560⟩,⟨Z1430,Z5633,Z1430,Z1430⟩,⟨Z2234,Z7494,Z2234,Z2234⟩,Z3181⟩,⟨⟨Z776,(R (R Z4976 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1565 29),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2359 109),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,(R (R Z5054 u60 60) u124 124),Z931,Z931⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6780 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2435⟩,⟨⟨(R Z188 u72 72),Z3830,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1124 88),Z5211,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1859,(R (R Z7074 u16 16) u80 80),Z1859,Z1859⟩,(R u49 Z2586 49)⟩,⟨⟨Z486,Z4256,Z486,Z486⟩,⟨Z1351,(R (R Z5451 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2156,(R (R Z7438 u16 16) u80 80),Z2156,Z2156⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z594,Z4651,Z594,Z594⟩,⟨(R u29 Z1472 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2268 u60 60),Z7735,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R (R Z5085 u60 60) u124 124),Z983,Z983⟩,⟨Z1753,Z6801,Z1753,Z1753⟩,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z247,Z4050,Z247,Z247⟩,⟨(R u88 Z1179 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u102 Z1957 102),Z7142,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2652 u60 60)⟩,⟨⟨Z506,Z4328,Z506,Z506⟩,⟨Z1381,Z5516,Z1381,Z1381⟩,⟨Z2183,(R (R Z7457 u16 16) u80 80),Z2183,Z2183⟩,(R Z2968 u60 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4904,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2299 45),Z3424⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1010 u24 24),(R (R Z5124 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1820,Z6849,Z1820,Z1820⟩,(R u113 Z2514 113)⟩,⟨⟨Z340,Z4130,Z340,Z340⟩,⟨Z1254,Z5322,Z1254,Z1254⟩,⟨(R u39 Z1983 39),(R (R Z7296 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2734⟩,⟨⟨Z544,Z4402,Z544,Z544⟩,⟨Z1411,Z5575,Z1411,Z1411⟩,⟨Z2217,(R (R Z7474 u16 16) u80 80),Z2217,Z2217⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z722,Z4937,Z722,Z722⟩,⟨(R u93 Z1531 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2326 109),Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R (R Z5175 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1836,(R (R Z6941 u16 16) u80 80),Z1836,Z1836⟩,(R u113 Z2549 113)⟩,⟨⟨Z406,Z4196,Z406,Z406⟩,⟨Z1323,(R (R Z5405 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u8 Z2048 8),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u120 (R u102 Z2776 102) 120)⟩,⟨⟨Z564,Z4507,Z564,Z564⟩,⟨Z1441,Z5645,Z1441,Z1441⟩,⟨Z2238,Z7516,Z2238,Z2238⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4988 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6565 u128 128),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u109 (R u102 Z2363 102) 109),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z5060,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6785 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2457 u16 16)⟩,⟨⟨(R Z192 u72 72),Z3855,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1134 88),Z5220,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1863,(R (R Z7078 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2603 113)⟩,⟨⟨Z492,Z4266,Z492,Z492⟩,⟨Z1356,(R (R Z5461 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2160,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2160,Z2160⟩,(R u113 Z2921 113)⟩,⟨⟨Z601,Z4667,Z601,Z601⟩,⟨(R u29 Z1476 29),Z5745,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2275,(R Z7831 u128 128),Z2275,Z2275⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,Z5095,Z988,Z988⟩,⟨Z1765,Z6811,Z1765,Z1765⟩,(R u49 Z2497 49)⟩,⟨⟨Z281,Z4068,Z281,Z281⟩,⟨Z1190,Z5263,Z1190,Z1190⟩,⟨(R u102 Z1963 102),(R (R Z7188 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u120 Z2666 120)⟩,⟨⟨Z510,Z4343,Z510,Z510⟩,⟨Z1389,Z5527,Z1389,Z1389⟩,⟨Z2187,(R (R Z7462 u16 16) u80 80),Z2187,Z2187⟩,Z2982⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4916,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2305 45),Z3434⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3729,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1020 88),Z5133,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1824,(R (R Z6886 u16 16) u80 80),Z1824,Z1824⟩,(R u113 Z2518 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4142,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z5335,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1990 39),(R (R Z7305 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R (R Z2757 u38 38) u56 56)⟩,⟨⟨Z548,Z4415,Z548,Z548⟩,⟨Z1415,Z5593,Z1415,Z1415⟩,⟨Z2222,(R (R Z7479 u16 16) u80 80),Z2222,Z2222⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z747 u16 16),Z4954,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u45 Z2332 45),Z3493⟩⟩,⟨⟨⟨Z139,Z3771,Z139,Z139⟩,⟨(R u93 Z1077 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,(R (R (R Z6945 u16 16) u80 80) u128 128),Z1845,Z1845⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z440 65),Z4206,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,Z5420,Z1330,Z1330⟩,⟨(R u120 Z2073 120),(R (R Z7415 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z569,Z4535,Z569,Z569⟩,⟨Z1447,(R (R Z5660 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2242,Z7553,Z2242,Z2242⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4999 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R Z6651 u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u45 Z2383 45),Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z907,(R (R Z5018 u60 60) u124 124),Z907,Z907⟩,⟨(R Z1628 u24 24),(R Z6747 u128 128),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u45 (R u39 Z2397 39) 45)⟩,⟨⟨(R u8 Z158 8),Z3797,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1101,Z5196,Z1101,Z1101⟩,⟨Z1851,(R (R Z7053 u16 16) u80 80),Z1851,Z1851⟩,(R u113 Z2558 113)⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨Z1341,Z5432,Z1341,Z1341⟩,⟨(R u109 Z2116 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u120 Z2867 120)⟩,⟨⟨Z581,(R (R Z4544 u60 60) u124 124),Z581,Z581⟩,⟨(R Z1461 u124 124),(R (R Z5699 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2249,(R Z7587 u128 128),Z2249,Z2249⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5067,Z958,Z958⟩,⟨(R Z1735 u38 38),(R (R Z6790 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2466⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z5232 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1870,Z7089,Z1870,Z1870⟩,(R u113 Z2614 113)⟩,⟨⟨Z499,(R (R Z4302 u60 60) u124 124),Z499,Z499⟩,⟨Z1362,(R (R Z5491 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2173,(R (R Z7448 u16 16) u80 80),Z2173,Z2173⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z612 u80 80),(R (R Z4698 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2289 u124 124),Z3393⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,Z5110,Z997,Z997⟩,⟨(R Z1812 u103 103),Z6833,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2507 113)⟩,⟨⟨(R Z294 u72 72),(R (R Z4111 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z5295 u60 60) u124 124),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u102 Z1971 102),(R (R Z7195 u16 16) u80 80),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u49 Z2688 49)⟩,⟨⟨Z522,Z4370,Z522,Z522⟩,⟨Z1402,Z5546,Z1402,Z1402⟩,⟨Z2197,(R (R (R Z7467 u16 16) u80 80) u128 128),Z2197,Z2197⟩,(R Z2993 u124 124)⟩,⟨⟨Z696,Z4923,Z696,Z696⟩,⟨(R u29 Z1507 29),(R (R Z6295 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2314 109),Z3456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1027 88),Z5143,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1829,(R (R Z6933 u16 16) u80 80),Z1829,Z1829⟩,(R u49 Z2524 49)⟩,⟨⟨(R u8 Z357 8),Z4170,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1309,Z5363,Z1309,Z1309⟩,⟨(R u39 Z2001 39),(R (R Z7403 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u102 Z2768 102)⟩,⟨⟨Z557,Z4450,Z557,Z557⟩,⟨Z1424,(R (R Z5605 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2230,(R (R (R Z7487 u16 16) u80 80) u128 128),Z2230,Z2230⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z772 u80 80),Z4967,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2356 109),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5044 u60 60) u124 124),Z926,Z926⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z6763 u128 128),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨Z176,Z3813,Z176,Z176⟩,⟨(R Z1116 u24 24),(R (R Z5205 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1855,(R (R Z7071 u16 16) u80 80),Z1855,Z1855⟩,(R u49 Z2577 49)⟩,⟨⟨Z478,(R (R Z4244 u60 60) u124 124),Z478,Z478⟩,⟨Z1348,Z5443,Z1348,Z1348⟩,⟨Z2150,(R (R Z7435 u16 16) u80 80),Z2150,Z2150⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨(R Z590 u16 16),(R (R Z4579 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z5714 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2257,(R Z7722 u128 128),Z2257,Z2257⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,Z5075,Z967,Z967⟩,⟨(R u102 Z1750 102),Z6795,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R Z2484 u80 80) u128 128)⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),(R (R Z5244 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1951 102),Z7104,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z503,Z4319,Z503,Z503⟩,⟨Z1370,(R (R Z5500 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2177,(R (R Z7454 u16 16) u80 80),Z2177,Z2177⟩,Z2963⟩,⟨⟨(R Z616 u80 80),(R (R Z4722 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2294 u124 124),Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,Z5117,Z1004,Z1004⟩,⟨(R Z1817 u103 103),Z6841,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4124,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5304 u60 60) u124 124),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u102 Z1975 102),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u113 Z2720 113)⟩,⟨⟨Z541,Z4380,Z541,Z541⟩,⟨Z1408,Z5570,Z1408,Z1408⟩,⟨Z2211,(R (R Z7471 u16 16) u80 80),Z2211,Z2211⟩,Z2997⟩,⟨⟨(R Z719 u80 80),Z4932,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2319 109),Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1033 88),(R (R Z5154 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1833,(R (R Z6938 u16 16) u80 80),Z1833,Z1833⟩,(R u49 Z2529 49)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z4180 u60 60) u124 124),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1316,(R (R Z5379 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u39 Z2035 39),(R (R Z7407 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u120 Z2773 120)⟩,⟨⟨Z561,Z4463,Z561,Z561⟩,⟨(R Z1437 u60 60),(R (R Z5635 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2235,Z7495,Z2235,Z2235⟩,Z3182⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4977,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 (R u102 Z2360 102) 109),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,Z5057,Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6782 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2441⟩,⟨⟨(R Z189 u72 72),Z3843,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1125 88),Z5216,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1860,(R (R Z7075 u16 16) u80 80),Z1860,Z1860⟩,(R u49 Z2588 49)⟩,⟨⟨Z488,Z4258,Z488,Z488⟩,⟨Z1352,Z5457,Z1352,Z1352⟩,⟨Z2157,(R (R Z7440 u16 16) u80 80),Z2157,Z2157⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z595,(R (R Z4662 u60 60) u124 124),Z595,Z595⟩,⟨(R u29 Z1473 29),Z5736,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,(R Z7740 u128 128),Z2269,Z2269⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,Z5086,Z984,Z984⟩,⟨(R u102 Z1755 102),Z6803,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u49 Z2490 49)⟩,⟨⟨Z255,Z4055,Z255,Z255⟩,⟨(R u88 Z1180 88),Z5256,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u102 Z1960 102),Z7146,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨Z507,Z4330,Z507,Z507⟩,⟨Z1382,(R (R Z5518 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2184,(R (R Z7459 u16 16) u80 80),Z2184,Z2184⟩,(R Z2970 u60 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4909,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6042 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u45 Z2300 45),Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3721,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1016 88),Z5125,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1821,Z6850,Z1821,Z1821⟩,(R u113 Z2515 113)⟩,⟨⟨Z343,Z4134,Z343,Z343⟩,⟨(R u29 Z1255 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1984 39),(R (R Z7297 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2743⟩,⟨⟨Z545,(R (R Z4410 u60 60) u124 124),Z545,Z545⟩,⟨Z1412,(R (R Z5578 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2218,(R (R Z7476 u16 16) u80 80),Z2218,Z2218⟩,(R Z3025 u63 63)⟩,⟨⟨Z724,Z4942,Z724,Z724⟩,⟨(R u93 Z1532 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R u109 Z2328 109) u125 125),Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),Z5176,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R (R Z6942 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2550 113)⟩,⟨⟨(R u1 Z408 1),Z4198,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z5409 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u102 Z2067 102),(R (R Z7412 u16 16) u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u102 Z2780 102)⟩,⟨⟨Z565,Z4515,Z565,Z565⟩,⟨Z1442,(R (R Z5650 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2239,Z7518,Z2239,Z2239⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4989,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z6567 u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u109 (R u102 Z2364 102) 109),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,Z5061,Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6786 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2458 u16 16)⟩,⟨⟨(R Z193 u72 72),Z3857,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1135 88),Z5223,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1865,(R (R Z7079 u16 16) u80 80),Z1865,Z1865⟩,(R u113 Z2604 113)⟩,⟨⟨Z495,Z4270,Z495,Z495⟩,⟨Z1357,Z5462,Z1357,Z1357⟩,⟨Z2161,(R (R Z7444 u16 16) u80 80),Z2161,Z2161⟩,(R u113 Z2927 113)⟩,⟨⟨Z605,(R (R Z4682 u60 60) u124 124),Z605,Z605⟩,⟨(R u29 Z1477 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2277,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R (R Z5099 u60 60) u124 124),Z989,Z989⟩,⟨(R u39 Z1770 39),Z6812,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2499 49)⟩,⟨⟨(R u102 Z282 102),Z4099,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1193,(R (R Z5265 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u102 Z1966 102),(R (R Z7191 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u120 Z2667 120)⟩,⟨⟨Z511,Z4346,Z511,Z511⟩,⟨Z1391,(R (R Z5529 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2188,(R (R Z7463 u16 16) u80 80),Z2188,Z2188⟩,Z2989⟩,⟨⟨Z671,(R (R Z4918 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1503 29),(R (R Z6111 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2306 45),Z3451⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1021 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1825,(R (R Z6902 u16 16) u80 80),Z1825,Z1825⟩,(R u113 Z2519 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4146,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1996 39),(R (R Z7398 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z2758 u38 38) u56 56)⟩,⟨⟨Z550,Z4422,Z550,Z550⟩,⟨Z1416,(R (R Z5595 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2223,(R (R Z7480 u16 16) u80 80),Z2223,Z2223⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z748 u16 16),Z4960,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z6323 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u45 Z2333 45),Z3495⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨(R u93 Z1082 93),Z5185,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,Z6984,Z1846,Z1846⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z441 65),Z4211,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1333,Z5425,Z1333,Z1333⟩,⟨Z2083,(R (R Z7416 u16 16) u80 80),Z2083,Z2083⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z574,Z4536,Z574,Z574⟩,⟨Z1450,Z5661,Z1450,Z1450⟩,⟨Z2243,Z7562,Z2243,Z2243⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z883,Z5005,Z883,Z883⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6716 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u45 (R u39 Z2384 39) 45),Z3543⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25551 ok25551)
