import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 138548935098396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 954862082686779444) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478797) (lf 8560036922513145774088) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1188989886728839174) (lf 3342711) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 1130537656016338952) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320629) (lf 7231799298206673846292) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46731190509573) (lf 954852741669879836) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098981675319459988) (lf 9298077833243826683932) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956932425629850) (lf 1062934734277804054) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300009) (lf 9002893904764476096550) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10551816850382935736334) (lf 1144013272338382900) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 864783492264230952) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1062957274601717828) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 1153052362329145452) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 94569274638376) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 1116998268757803072) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 1153035862943596552) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 24740957888523) (lf 3539327) (lf 24740957888523) (lf 24740957888523)) (node (lf 855780147877691534) (lf 14227767368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 1044920335097200652) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618382004) (lf 9076861015148939018260) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136348821) (lf 1116979577060089886) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 7084333437505344225310) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 1130517866685792292) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366077) (lf 1107993268392067128) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15101075613) (lf 918839882200670272) (lf 15101075613) (lf 15101075613)) (node (lf 4362592303) (lf 9298113868637915480104) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 1130534362313244752) (lf 15638241445) (lf 15638241445)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 127554691563656) (lf 105564659515436) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976913) (lf 8707601870102859120652) (lf 7449976913) (lf 7449976913))) (node (node (lf 918828891447050372) (lf 12886237248) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369129474180087848) (lf 139652204838996) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6510272597) (lf 936833944174329870) (lf 6510272597) (lf 6510272597)) (node (lf 140204444672215) (lf 7231871364596804927524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14429708439) (lf 963864884029186092) (lf 14429708439) (lf 14429708439)) (node (lf 66524816023593) (lf 7896071241543333707806) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 936839992360697894) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 8707800059272789360708) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414891845003001860) (lf 963886874261880899) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 9150395803058917769260) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 1130534364192292972) (lf 16577798375) (lf 16577798375)) (lf 3293463))) (node (node (node (lf 2617368583) (lf 3424615) (lf 2617368583) (lf 2617368583)) (node (lf 3020251149) (lf 123156980039726) (lf 3020251149) (lf 3020251149)) (node (lf 16040730767) (lf 1130493675550572552) (lf 16040730767) (lf 16040730767)) (node (lf 9224480056519836713138) (lf 1153055654421626892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 15033172035) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 7527046286976412385308) (lf 64325255864357) (lf 64325255864357)) (node (lf 761931) (lf 1044920335634071572) (lf 761931) (lf 761931)) (node (lf 9372063017957162926262) (lf 9002947946860493013028) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1286299) (lf 963865983540813870) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 9150359772062875484200) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 138002668585016) (lf 843877) (lf 843877)) (node (lf 141304358969537) (lf 9003074071839315427408) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 56628540153895) (lf 1144050653250650179) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681079912863791333380) (lf 7822230230848925761582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093924) (lf 7674476113383164837896) (lf 136355080093924) (lf 136355080093924)) (lf 3260709)))) (node (node (node (node (lf 90119) (lf 3391803) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 95668115193886) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 9298077846437966217268) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 1044909887320424456) (lf 7315497005) (lf 7315497005))) (node (node (lf 92368171745412) (lf 3219847) (lf 92368171745412) (lf 92368171745412)) (node (lf 3154436111) (lf 136351656640566) (lf 3154436111) (lf 3154436111)) (node (lf 1089988771796639890) (lf 140746616168456) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104933028069) (lf 8707601874500905631764) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925139) (lf 783715955963707422) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508519) (lf 7527028273677414498334) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389402717) (lf 1130537656955863062) (lf 8389402717) (lf 8389402717)) (node (lf 136905708437736) (lf 9002947947960004640806) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551960982613777367054) (lf 918834384642531382) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559213) (lf 963862685005971496) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 1098986071620747332) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 9076897093423981297774) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 105564391079976) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162573) (lf 9150539929242110165056) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 9076861008551869251592) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 10603749406) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176664227982) (lf 16912449608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098995421161226388) (lf 1071941932861472780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 1153011674626949142) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 819747502097350696) (lf 30238650327059) (lf 30238650327059)) (node (lf 1107986125593821334) (lf 9297942726354516951070) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832738461) (lf 1130533259848810532) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050138345532) (lf 1071971067906097208) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 319523) (lf 1135012667535679552) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 9372062974519473537064) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 140751448268880) (lf 16443547845) (lf 16443547845)) (lf 3326221))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 3154468875) (lf 117659287601196) (lf 3154468875) (lf 3154468875)) (node (lf 121509793800333) (lf 9372062999808240975958) (lf 121509793800333) (lf 121509793800333)) (node (lf 909393) (lf 882782497342423052) (lf 909393) (lf 909393))) (node (node (lf 1171471) (lf 589891) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (node (lf 8120967255) (lf 1130533258372415502) (lf 8120967255) (lf 8120967255)) (node (lf 136905775308983) (lf 1153012775078117412) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782145171) (lf 1135001672419401772) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 9298113863140357341214) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 1062940781927301158) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 9003056050843736145988) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692598437) (lf 1144030864524427348) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592313) (lf 7822284272944942678060) (lf 4362592313) (lf 4362592313)) (node (lf 1958119) (lf 140754334613612) (lf 1958119) (lf 1958119)) (lf 3440925))) (node (node (node (lf 1122439) (lf 3309929) (lf 1122439) (lf 1122439)) (node (lf 3020201997) (lf 100067638165556) (lf 3020201997) (lf 3020201997)) (node (lf 1958111) (lf 137997836550152) (lf 1958111) (lf 1958111)) (node (lf 68727597867061) (lf 1153011674090078222) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422740499) (lf 16912449603) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 7527055294175667142684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810635) (lf 1098963531162615828) (lf 1810635) (lf 1810635)) (node (lf 8121147509) (lf 8781695104366632828964) (lf 8121147509) (lf 8121147509))) (node (node (lf 1286173) (lf 1144009973803499566) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 6715425583125804515368) (lf 1400987) (lf 1400987)) (node (lf 942183) (lf 138004547862584) (lf 942183) (lf 942183)) (node (lf 141304224555201) (lf 1153052360450097232) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88859811120685952419553314) (lf 92369446043676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747289221) (lf 7527091332868290822190) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080093864) (lf 8707529810309797806088) (lf 136355080093864) (lf 136355080093864)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 10603790366) (lf 2751782921) (lf 2751782921)) (node (lf 7047028745) (lf 963870381587365942) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639725) (lf 8560172030501967134728) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 3441021) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 112163071557696) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704818709) (lf 666609718919331852) (lf 5704818709) (lf 5704818709)) (node (lf 136905641205941) (lf 140747420925972) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537312389) (lf 89620801454110) (lf 10537312389) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 9371702681051725103134) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820701) (lf 747687708499165220) (lf 6241820701) (lf 6241820701)) (node (lf 1024123) (lf 9076861025044543668262) (lf 1024123) (lf 1024123))) (node (node (lf 12819095695) (lf 1116992774085738550) (lf 12819095695) (lf 12819095695)) (node (lf 12685058205) (lf 1144006672785145896) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 140750642962500) (lf 7852630117) (lf 7852630117)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 117659019165736) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 9371954901322555981888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 1153056753664835592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112710479093899) (lf 11678277678) (lf 112710479093899) (lf 112710479093899)) (node (lf 385069) (lf 123158993305676) (lf 385069) (lf 385069)) (node (lf 5839151127) (lf 698139315632504846) (lf 5839151127) (lf 5839151127)) (node (lf 69826975031351) (lf 1153035863883120662) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 92363809120296) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 7822230222052832739358) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523620447) (lf 1098968477287219236) (lf 8523620447) (lf 8523620447)) (node (lf 141304224653533) (lf 1108013059601662008) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 136347495497795) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 7084333445201925619756) (lf 8523341855) (lf 8523341855)) (node (lf 7449944167) (lf 1071984265065775208) (lf 7449944167) (lf 7449944167)) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 139649520484396) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 698134917183275016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 860241) (lf 7674728317161321299980) (lf 860241) (lf 860241))) (node (node (lf 1215997189164187654) (lf 14227767331) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16308920467) (lf 138555109113976) (lf 16308920467) (lf 16308920467)) (node (lf 8120868937) (lf 140747891392526) (lf 8120868937) (lf 8120868937)) (node (lf 140204310323415) (lf 1107975676205924388) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1237141) (lf 810743594935025710) (lf 1237141) (lf 1237141)) (node (lf 1564861) (lf 9298167906335885885470) (lf 1564861) (lf 1564861)) (node (lf 141302345490641) (lf 1098969578946330662) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445881521099734106302) (lf 1153052359644790852) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229502117) (lf 1135024762163740739) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 1116987273641525292) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892519) (lf 1130538762373087342) (lf 1892519) (lf 1892519)) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 116560312827956) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 1130517864806744072) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389332) (lf 1153029266276384782) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 734173611149213724) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 9297969746852769595420) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 8121147449) (lf 1153052357497307172) (lf 8121147449) (lf 8121147449))) (node (node (lf 85837127663780156267462668) (lf 98966985834548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 9150395800859894513704) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 135247849521179) (lf 1892581) (lf 1892581)) (node (lf 9482770506747171569856) (lf 8781713156148537688168) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 100617059377319) (lf 100066027552796) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561924366468) (lf 864786790799114286) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040960235) (lf 1153003977105915912) (lf 16040960235) (lf 16040960235)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 123155906297886) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 918839882200711232) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 8560226073697495678984) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 136352327729216) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 747682759690207244) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 9002947938064399990804) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295408773) (lf 954852741804097566) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418983) (lf 7527046288075924013086) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305045) (lf 882795697320525860) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 1153055656166457382) (lf 2056435) (lf 2056435))) (node (node (lf 1843359) (lf 105557948629027) (lf 1843359) (lf 1843359)) (node (lf 16980091037) (lf 9298077839840896450600) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 1130531063778312272) (lf 6778560549) (lf 6778560549)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3178841) (lf 2483200005) (lf 2483200005)) (node (lf 127554691580068) (lf 139649252048936) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871749) (lf 963886874261880904) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 1153002877862707212) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835717) (lf 12080144436) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362444841) (lf 117661971955796) (lf 4362444841) (lf 4362444841)) (node (lf 14430134423) (lf 747682759824424974) (lf 14430134423) (lf 14430134423)) (node (lf 140204444672243) (lf 1153051257046138902) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12282159251) (lf 94568939323436) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 9150404802561591132190) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523603999) (lf 91269867438118) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131228) (lf 140753461166136) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29140078370853) (lf 963882476215304259) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 9150368781461153497132) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 140753058881640) (lf 7449927719) (lf 7449927719)) (lf 3162391))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 11677532206) (lf 15771984011) (lf 15771984011)) (node (lf 1712331) (lf 1130484879457419272) (lf 1712331) (lf 1712331)) (node (lf 16443662515) (lf 9002947933666353479692) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671480971) (lf 14362632278) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864371) (lf 6420178592157042720796) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549304248956272724) (lf 137998641856532) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9372063017957968363734) (lf 1153029267752779812) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10067542152) (lf 95668450951214) (lf 10067542152) (lf 10067542152)) (node (lf 2056381) (lf 774711499716657192) (lf 2056381) (lf 2056381)) (node (lf 15101305041) (lf 140754334040102) (lf 15101305041) (lf 15101305041)) (node (lf 141304359002361) (lf 8781695128555888640080) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8412526040113556504708) (lf 1144037461594194016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 140753863925876) (lf 7047028777) (lf 7047028777)) (lf 3522847))) (node (node (node (lf 1188972292462395396) (lf 3162487) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 846771849111306380) (lf 138550545711156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223433) (lf 1130533257969762312) (lf 6510223433) (lf 6510223433)) (node (lf 112434676543674628493180980) (lf 1153051256509267982) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1220629) (lf 819744752848519196) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574692) (lf 954848888547246108) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056403) (lf 1130511268676403222) (lf 2056403) (lf 2056403)) (node (lf 8121032761) (lf 1044926379994841126) (lf 8121032761) (lf 8121032761))) (node (node (lf 8117414155484147122316) (lf 1008905283517022260) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 7822239234749645635624) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 936856485035114564) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 9076897090125446414440) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 116558702215196) (lf 127005875314855) (lf 127005875314855)) (node (lf 1761415) (lf 819754093060210740) (lf 1761415) (lf 1761415)) (node (lf 16040943787) (lf 8707601867903835865096) (lf 16040943787) (lf 16040943787)) (lf 3391797))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 139648446742556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1116991671688036404) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501029) (lf 8707610875103090622472) (lf 8389501029) (lf 8389501029))) (node (node (lf 1188989886728839172) (lf 3424633) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1062952877763625100) (lf 116560447045686) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 1107970729612066824) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 7674521155976508391444) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801187861) (lf 1144003926019784732) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 9298113862040845713436) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1130533258909286422) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 1153029267886997542) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10551960965571011592206) (lf 1144013269854871604) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 7822284270745919422504) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 1130533261996294212) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 9076897092324469669996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 57728185999397) (lf 95668786282536) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 1135012667535720512) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 8707908112678497615880) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 24740957888517) (lf 10940022812) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176664260774) (lf 14362001480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364932) (lf 1130531059214909452) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150688575524852891828) (lf 1153055654958497812) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117110136283269) (lf 1134996726899245086) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 7527055295275178770462) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353237) (lf 1044925283906158628) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 140750642249784) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1843393) (lf 954868685058244672) (lf 1843393) (lf 1843393)) (node (lf 4362592287) (lf 9150548923247225389096) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1098992668690514000) (lf 16443613413) (lf 16443613413)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 11543314476) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 9150548947436481200212) (lf 130306960662733) (lf 130306960662733)) (node (lf 909421) (lf 1153011673955860492) (lf 909421) (lf 909421))) (node (node (lf 918828892453707914) (lf 12885450816) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 5839167561) (lf 1044920335231418382) (lf 5839167561) (lf 5839167561)) (node (lf 140204444672183) (lf 7674593222366639472676) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 12282159239) (lf 12282159239)) (node (lf 11511308765289750364200) (lf 9371810767442782191646) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 17114587351) (lf 1130517866820010022) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 9002947964452679057476) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044026257412) (lf 1117009266760155220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 9297969755648862617644) (lf 17114325167) (lf 17114325167)) (node (lf 1908967) (lf 1130537662727225452) (lf 1908967) (lf 1908967)) (lf 3326231))) (node (node (node (lf 2617434119) (lf 3178857) (lf 2617434119) (lf 2617434119)) (node (lf 7315234859) (lf 136351119769646) (lf 7315234859) (lf 7315234859)) (node (lf 1958091) (lf 747682759421771784) (lf 1958091) (lf 1958091)) (node (lf 2007157) (lf 1153003977508569102) (lf 2007157) (lf 2007157))) (node (node (lf 11745353871) (lf 16644333688) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864341) (lf 7822194192156302082076) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608356753915930) (lf 1130531059751780372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372058511608756486326) (lf 9076734923155465437220) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 1008901984982138926) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 9297933724652820332584) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 127553751547960) (lf 942181) (lf 942181)) (node (lf 141304358772929) (lf 9076861048134287851600) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 30239724199943) (lf 1144052854756982908) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115941660810297348) (lf 9150395804158429397038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020816129425576) (lf 8707493781512778776584) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309861)))) (node (node (node (node (lf 548871) (lf 3506491) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 98966650126366) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047094345) (lf 9150539922645040398388) (lf 7047094345) (lf 7047094345)) (node (lf 68726792233005) (lf 1062924286098341896) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 140754333794312) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 7231871355800711905300) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408787) (lf 810737553727979550) (lf 14295408787) (lf 14295408787)) (node (lf 65424767508503) (lf 7822176178857304195102) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321693) (lf 1130538756467507222) (lf 6510321693) (lf 6510321693)) (node (lf 140754200477928) (lf 1153035864956862502) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 86441664369572064459407374) (lf 954863187500105782) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 1008898681950765096) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 1130537660042870852) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 1153055660998295662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 11274879016) (lf 7046766601) (lf 7046766601)) (node (lf 59928551661581) (lf 9371900858127027437632) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735147) (lf 1153051256106614792) (lf 8523735147) (lf 8523735147))) (node (node (lf 9887797121271134789642) (lf 11275624488) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8781505959233624260750) (lf 17046683720) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 1098963530625744908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511255) (lf 882787994900561942) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836371475) (lf 819747495654899752) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974220062870) (lf 9371729702649489375262) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353181) (lf 1071946881670430756) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 1098992666072973368) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 352291) (lf 1144019869408149568) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 9372080988917983051816) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 140754334384208) (lf 16443547813) (lf 16443547813)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 7181033515) (lf 123156845821996) (lf 7181033515) (lf 7181033515)) (node (lf 130305886822541) (lf 9372081019704308629600) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 936825693676175372) (lf 7315726417) (lf 7315726417))) (node (node (lf 25840603750411) (lf 13690830883) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308936883) (lf 136354475212896) (lf 16308936883) (lf 16308936883)) (node (lf 8120885321) (lf 1071941932995690510) (lf 8120885321) (lf 8120885321)) (node (lf 140204310421719) (lf 882795691481956388) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782210711) (lf 1144008874291871788) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 9371900839435329765406) (lf 499763) (lf 499763)) (node (lf 17114587295) (lf 1130533259983028262) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 1153049061109858372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517145063557) (lf 1144030862041055299) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 8265006130714777223212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 1099009161364930670) (lf 16040911015) (lf 16040911015)) (lf 3473693))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 105565196386356) (lf 7315234853) (lf 7315234853)) (node (lf 1826959) (lf 882790748243132424) (lf 1826959) (lf 1826959)) (node (lf 66528305913909) (lf 1153012773601722382) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570224147) (lf 17046683683) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025196665124454420) (lf 7822203199355556839452) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056413) (lf 1130537656821645332) (lf 2056413) (lf 2056413)) (node (lf 66528440393785) (lf 1153049058962374692) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10478164980977407000588) (lf 819754099167117364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056363) (lf 810740296735686696) (lf 2056363) (lf 2056363)) (node (lf 843843) (lf 130852286480440) (lf 843843) (lf 843843)) (node (lf 141303956119745) (lf 9076897076931306881104) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88859811084653856798556166) (lf 94568469331996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311429) (lf 7822239238048180518958) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080077480) (lf 1153002877594271752) (lf 136355080077480) (lf 136355080077480)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 112160789856286) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1116992771199664182) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 8707745983091911983112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 116561118134336) (lf 61026049810447) (lf 61026049810447)) (node (lf 7852433429) (lf 698140415009931276) (lf 7852433429) (lf 7852433429)) (node (lf 136905641074869) (lf 7674728321559367811092) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12147990677) (lf 86866250981406) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 6420241643651337650206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 1130494776941264932) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 1153051258119880742) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140077751713934) (lf 1135007172595253302) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 7822338313941447966760) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 140750642700356) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 123156577386536) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114897932) (lf 9372081002112122585152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 1152999579327774732) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835723) (lf 11677491246) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362461225) (lf 136353133035596) (lf 4362461225) (lf 4362461225)) (node (lf 7986667543) (lf 698140415144149006) (lf 7986667543) (lf 7986667543)) (node (lf 113039213253971786519461942) (lf 8707908120375079010326) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10256777044238822162438) (lf 783720904101576748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136309) (lf 7896017198347805163550) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338079) (lf 1130537657895387172) (lf 6510338079) (lf 6510338079)) (node (lf 141304224653501) (lf 140753058463800) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1400995) (lf 138546787188803) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 783720897994670124) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 1130534363923857512) (lf 7986815079) (lf 7986815079)) (lf 3195157))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 1130480481410842632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986913395) (lf 1153029266142167052) (lf 7986913395) (lf 7986913395))) (node (node (lf 1215997190170861574) (lf 14228414548) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8929043885775664726162) (lf 139654620758136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967241) (lf 140754333843470) (lf 8120967241) (lf 8120967241)) (node (lf 140204310323383) (lf 140748494667812) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10134659209) (lf 819750800632234030) (lf 10134659209) (lf 10134659209)) (node (lf 1548467) (lf 9298275992726942973982) (lf 1548467) (lf 1548467)) (node (lf 15101321425) (lf 1130537658029604902) (lf 15101321425) (lf 15101321425)) (node (lf 9445881521099733975230) (lf 1153055658179723332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526040113757855906) (lf 1144031961552699459) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 1135001672419442732) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 140753461534830) (lf 1908841) (lf 1908841)) (lf 3408159))) (node (node (node (lf 1237127) (lf 3195253) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 117659824472116) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 1044920334828765192) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434676557187077582389300) (lf 1153035863346249742) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 9150404801462079504412) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 1130494776001740822) (lf 2056415) (lf 2056415)) (node (lf 8121131113) (lf 1153055656032239652) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537312397) (lf 918833285130903604) (lf 10537312397) (lf 10537312397)) (node (lf 4362575925) (lf 7084369471799921393704) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 138005219033144) (lf 1925349) (lf 1925349)) (node (lf 1157564759124213952) (lf 9003074085033454960744) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 96218610196615) (lf 105563585773596) (lf 96218610196615) (lf 96218610196615)) (node (lf 125358017388676) (lf 7527136368864564609070) (lf 125358017388676) (lf 125358017388676)) (node (lf 15906726091) (lf 738665109437841416) (lf 15906726091) (lf 15906726091)) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 136350046027806) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 954868679756546112) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 8707800026287440527368) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 138551351017536) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 85221546852364) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 1153035863748902932) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14295670933) (lf 963859941058854942) (lf 14295670933) (lf 14295670933)) (node (lf 135801968418967) (lf 9150359766565317345310) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305037) (lf 1130511269615927332) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 936856480001851448) (lf 2056427) (lf 2056427))) (node (node (lf 15101075615) (lf 105564055601216) (lf 15101075615) (lf 15101075615)) (node (lf 9298023808193998979228) (lf 9371864816135868874792) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906709733) (lf 1062963871671484496) (lf 15906709733) (lf 15906709733)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3211609) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 95669054717996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 1117010363385823304) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 1153003977374351372) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552966797) (lf 12215148598) (lf 112711552966797) (lf 112711552966797)) (node (lf 368681) (lf 123159530176596) (lf 368681) (lf 368681)) (node (lf 16577716439) (lf 85221681070094) (lf 16577716439) (lf 16577716439)) (node (lf 136905775538391) (lf 1153052356557783062) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14429642899) (lf 918828892922937388) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 864777994706092062) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321431) (lf 137999849816102) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131196) (lf 1108019656671526968) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88253503491431971867082756) (lf 1135019264605519939) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 810742495758942252) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 140754334580840) (lf 7986798631) (lf 7986798631)) (lf 3211543))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 112161863598126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1827025) (lf 698140414741495816) (lf 1827025) (lf 1827025)) (node (lf 16577880275) (lf 8707908114877520871436) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 14362001475) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 9150296715071022415900) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549304248285167688) (lf 882790749048438804) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957968363702) (lf 8560226089090658467876) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269787) (lf 95662344003630) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 7527046293573482151976) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 107762541953080) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002337) (lf 9003056057440805912656) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368103) (lf 1135043456478969976) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9371900847131911159852) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751456828358694338600) (lf 140754334679156) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178789))) (node (node (node (lf 1188989884648439812) (lf 3211639) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062952877763674276) (lf 139650057355316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206733) (lf 1071941932593037320) (lf 15101206733) (lf 15101206733)) (node (lf 112434676557187076642734132) (lf 1153052356020912142) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29139004465171) (lf 864780749122306076) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098981675319574676) (lf 1116978477548503068) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728667) (lf 936833944711200790) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164280) (lf 140748628885542) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1302559) (lf 1116991674574110772) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 7896026211044618059816) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 1130517868833275972) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1153055660595642472) (lf 3187075) (lf 3187075))) (node (node (lf 100617059360903) (lf 117658213859356) (lf 100617059360903) (lf 100617059360903)) (node (lf 1892487) (lf 9297978767246163886132) (lf 1892487) (lf 1892487)) (node (lf 9224444023324234301610) (lf 1153011673687425032) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1135006070465953844) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 1153012773199069192) (lf 8389501005) (lf 8389501005))) (node (node (lf 11342520455) (lf 3449251) (lf 11342520455) (lf 11342520455)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1130538755527983112) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 7231862348601457147924) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981059645083369476) (lf 756694358199435294) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772796951) (lf 6420223629252828135454) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510321749) (lf 1071941933532561430) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315284712) (lf 8560226090190170095654) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10551960982613777399830) (lf 100066497462326) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 918826688061177896) (lf 8389107741) (lf 8389107741)) (node (lf 1089999768121016482) (lf 1071964473856475204) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3285391) (lf 1153055660864077932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 98967321215016) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 1144019866924679232) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 1153049057083326472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143932933) (lf 10469531676) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071952929991475342) (lf 15033172040) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990909030104334484) (lf 1062934733606715404) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298262528114529304756) (lf 7231862349700968775702) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230220957683957892) (lf 1144003926154002462) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161190) (lf 7822203200455068467230) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803997) (lf 1130531060825522212) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050675347516) (lf 1044949469739221048) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 123158188507292) (lf 963875879145463872) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523358271) (lf 9298122875837170237480) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 1130537660848177232) (lf 15906676933) (lf 15906676933)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3490139) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 112161729380396) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 9371909876321398472788) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 7674593209172499939340) (lf 7449944145) (lf 7449944145))) (node (node (lf 7527046286980775231620) (lf 589859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 136353804124246) (lf 3691421747) (lf 3691421747)) (node (lf 8120885333) (lf 1130531059349127182) (lf 8120885333) (lf 8120885333)) (node (lf 136905775440087) (lf 8560036937906308562980) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14429642887) (lf 1116987276527599660) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404392) (lf 1116979577060130846) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 14967038111) (lf 1044926383417786406) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529118) (lf 9076734940747651481668) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 99517413531813) (lf 1135023665269669972) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 7822239236948668891180) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 1108015261108060268) (lf 15638257831) (lf 15638257831)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 138550143057966) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663119) (lf 1130494775062216712) (lf 1663119) (lf 1663119)) (node (lf 68727329415221) (lf 7231862345302922264590) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 783713206178758790) (lf 16643981379) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 6715398554930970476572) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 1062934734143586324) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 1153035864822644772) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 1116988376039227438) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 6715398561528040243240) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 138004279394360) (lf 827459) (lf 827459)) (node (lf 141304224751841) (lf 1153051260938453072) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 56628540203047) (lf 1144052852273938499) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 7084369475098456277038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542568) (lf 1152998479547695112) (lf 128108541542568) (lf 128108541542568)) (lf 3326245)))) (node (node (node (node (lf 548875) (lf 3522875) (lf 548875) (lf 548875)) (node (lf 57727112241189) (lf 100066161770526) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416009) (lf 864791188845625398) (lf 5436416009) (lf 5436416009)) (node (lf 110016824868412175078228012) (lf 140746615619592) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 7449468943) (lf 139650191573046) (lf 7449468943) (lf 7449468943)) (node (lf 6241820693) (lf 698136016963354636) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028021) (lf 7674593213570546450452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626131) (lf 819744752982736926) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258007) (lf 9150341752166807830558) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241820749) (lf 140747891458070) (lf 6241820749) (lf 6241820749)) (node (lf 140754200461544) (lf 8707908129171172032550) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10671546511) (lf 963870381587324982) (lf 10671546511) (lf 10671546511)) (node (lf 16980123837) (lf 1116985074618269736) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 1107993270875504708) (lf 7047258181) (lf 7047258181)) (node (lf 3375365) (lf 1153056760509939822) (lf 3375365) (lf 3375365)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 112161460944936) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947140) (lf 9150548936441364922432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 1153052355618258952) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797121271134789636) (lf 11544059948) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3154485289) (lf 116561923440716) (lf 3154485289) (lf 3154485289)) (node (lf 1098999269653250196) (lf 140747891376140) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69827109511223) (lf 140747555143702) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30238650327047) (lf 92363808899107) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 810734799177547806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976408625308) (lf 1130534359360454692) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719085) (lf 140751447654456) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 417827) (lf 1144019866924638272) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 6641611587432091074604) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 1062977065811017832) (lf 15369543845) (lf 15369543845)) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 136350985551916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 137999715434523) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893033) (lf 1062926485121597452) (lf 893033) (lf 893033))) (node (node (lf 25840603750407) (lf 13691543628) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282388627) (lf 138553498501216) (lf 12282388627) (lf 12282388627)) (node (lf 6510256201) (lf 1130534357884059662) (lf 6510256201) (lf 6510256201)) (node (lf 140204310421687) (lf 936838887815708708) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145159) (lf 1144008871808360492) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 9150548917749667250206) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 1071947981182058534) (lf 1843297) (lf 1843297)) (node (lf 141304358953199) (lf 9076861041537218084932) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229469349) (lf 1117010366271782998) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559295) (lf 918828887084433452) (lf 17248559295) (lf 17248559295)) (node (lf 2023655) (lf 1130537662861443182) (lf 2023655) (lf 2023655)) (lf 3490077))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 12080185396) (lf 7315234829) (lf 7315234829)) (node (lf 1958031) (lf 1130511267736879112) (lf 1958031) (lf 1958031)) (node (lf 68727329300533) (lf 882783596854050830) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013707411) (lf 17046986878) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 9297942725255005323292) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810587) (lf 140754333892628) (lf 1810587) (lf 1810587)) (node (lf 8121147497) (lf 9076861023945032040484) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478164998020038606868) (lf 819754092724666420) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056347) (lf 7527082322370501181480) (lf 2056347) (lf 2056347)) (node (lf 942147) (lf 138004682096696) (lf 942147) (lf 942147)) (node (lf 1157564759124410592) (lf 1153055658985029712) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88859811120682653817520134) (lf 95667980976156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 7896026214343152943150) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 7674521149379438624776) (lf 1925227) (lf 1925227)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 116558836432926) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328511995280900106) (lf 9150539923744552026166) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127590605) (lf 9002893888271801679880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 117660629778496) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 738675560435449868) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 8560226080294565445652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295474325) (lf 918823944785068062) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 6715389548831227346974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 90170355810340) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 1153052357631524902) (lf 2072827) (lf 2072827))) (node (node (lf 1302685) (lf 1135007169977540662) (lf 1302685) (lf 1302685)) (node (lf 12684992669) (lf 7896125290236420390952) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 140754334285892) (lf 7852564549) (lf 7852564549)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 3490125) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 136350717116456) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 954875276826345544) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 6051198665889813790732) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293049477) (lf 12080021539) (lf 95118293049477) (lf 95118293049477)) (node (lf 385065) (lf 138552156323916) (lf 385065) (lf 385065)) (node (lf 12618104422856248672278) (lf 1130485979371716622) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113038991888536552793096246) (lf 1153049058022850582) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10256777044239291965446) (lf 810742501865848876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953558569) (lf 9150395795362336374814) (lf 35737953558569) (lf 35737953558569)) (node (lf 8523604055) (lf 140748495478820) (lf 8523604055) (lf 8523604055)) (node (lf 139104664527069) (lf 1108015258624950328) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1466531) (lf 139646433034307) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 7527055302971760164908) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 1130537662458789992) (lf 7047274535) (lf 7047274535)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 698136016694919176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 8560226075896518934540) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961448981879698046982) (lf 14227767363) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (node (lf 12691900407449786155080) (lf 738675560972320788) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140204310192311) (lf 7674728330355460833316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237129) (lf 819750794189783086) (lf 1237129) (lf 1237129)) (node (lf 1548459) (lf 9372062969021915398174) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 1130538757541249062) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099197104318) (lf 1153056757691367492) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412490009117514285188) (lf 1117015863829921888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 7822338316140471222316) (lf 614467) (lf 614467)) (node (lf 8121032777) (lf 140754334629998) (lf 8121032777) (lf 8121032777)) (lf 3440927))) (node (node (node (lf 1368199) (lf 3277173) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 123157382692916) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448841) (lf 1130531058946473992) (lf 5436448841) (lf 5436448841)) (node (lf 112434676557187077582258228) (lf 8707908115977032499214) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161436819) (lf 783715955829489692) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 864776895194464284) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 137998776074262) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 882796790993584166) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386137229) (lf 954862087988478004) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 819747495990444072) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 17181139000) (lf 1990885) (lf 1990885)) (node (lf 1157564758855778496) (lf 9076861061328427384936) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 127005338443943) (lf 10469572636) (lf 127005338443943) (lf 127005338443943)) (node (lf 125358554259588) (lf 7822284274044454305838) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906726059) (lf 7674584199774221926408) (lf 15906726059) (lf 15906726059)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 138549069316126) (lf 2751766537) (lf 2751766537)) (node (lf 1925323) (lf 963875879145504832) (lf 1925323) (lf 1925323)) (node (lf 1135037413930598604) (lf 9002947931467330224136) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 139650862661696) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510330671253) (lf 882790748511567884) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 8707908119275567382548) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99516339626117) (lf 1008895937332641822) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 9297933719155262193694) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980386013) (lf 936838892849070116) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1062957271447273528) (lf 2072701) (lf 2072701))) (node (node (lf 1581213) (lf 105557948653632) (lf 1581213) (lf 1581213)) (node (lf 1564735) (lf 7896161319033439420456) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 1130533262801600592) (lf 16443580645) (lf 16443580645)) (lf 3260681))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 98967589650476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301381) (lf 1135043453861691464) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 7231862344203410636812) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 774704907278172292) (lf 12214362166) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 532525) (lf 136353669906516) (lf 532525) (lf 532525)) (node (lf 16577650839) (lf 137998239203342) (lf 16577650839) (lf 16577650839)) (node (lf 136905775538359) (lf 1153055655092715542) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10671546503) (lf 954857689941966892) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023605) (lf 7527136360068471586846) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 882796796832153638) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 140753863868472) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044227608610) (lf 1144026466477916236) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292319) (lf 7527082324569524437036) (lf 12819292319) (lf 12819292319)) (node (lf 13208400242012188368934) (lf 1071986461069115419) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3227927))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 116559910174766) (lf 1417261) (lf 1417261)) (node (lf 1958097) (lf 1130485978969063432) (lf 1958097) (lf 1958097)) (node (lf 16577880243) (lf 1153049057351761932) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911367) (lf 15033172003) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412501) (lf 6346436651858344083484) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248956272712) (lf 1130511268542185492) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9372063017957968232630) (lf 8707800041680603316260) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 237595) (lf 918829992434565166) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 7822194198753371848744) (lf 1564843) (lf 1564843)) (node (lf 17248821457) (lf 138001863180344) (lf 17248821457) (lf 17248821457)) (node (lf 141304359002305) (lf 1153049061915164752) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 30239724216359) (lf 1135043453861691459) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904130) (lf 9371909854331165917228) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 136904835915945) (lf 140753998405750) (lf 136904835915945) (lf 136904835915945)) (lf 3195173))) (node (node (node (lf 9740205152082650513412) (lf 3252619) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062944631225090188) (lf 105565330604086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15034097868) (lf 1130534357481406472) (lf 15034097868) (lf 15034097868)) (node (lf 139104933028083) (lf 1153055654555844622) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190509587) (lf 85766739353628) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098977826827436180) (lf 1134992876326420508) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 1130517865746268182) (lf 2056395) (lf 2056395)) (node (lf 141303956300021) (lf 7674728331454972461094) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 34636696838159) (lf 1135006073083625524) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074909) (lf 9150404808059149271080) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 1044942876092203076) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 1153056760107286632) (lf 3195139) (lf 3195139))) (node (node (lf 127005875364007) (lf 123155772080156) (lf 127005875364007) (lf 127005875364007)) (node (lf 15436791942) (lf 864790089333997620) (lf 15436791942) (lf 15436791942)) (node (lf 1941613) (lf 747672308692598792) (lf 1941613) (lf 1941613)) (lf 3424567))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 94568603549726) (lf 2751782949) (lf 2751782949)) (node (lf 4899512329) (lf 1144013269854912564) (lf 4899512329) (lf 4899512329)) (node (lf 8389500973) (lf 936823494652919816) (lf 8389500973) (lf 8389500973))) (node (node (lf 11342520453) (lf 3187075) (lf 11342520453) (lf 11342520453)) (node (lf 3154468879) (lf 123157516910646) (lf 3154468879) (lf 3154468879)) (node (lf 14430134419) (lf 140747891343368) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 7674584206371291693076) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10537312403) (lf 774708756708950046) (lf 10537312403) (lf 10537312403)) (node (lf 31339772698647) (lf 756691603649003550) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 1130534358420930582) (lf 6510321741) (lf 6510321741)) (node (lf 140754200477940) (lf 8707800042780114944038) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10551960982613777399822) (lf 918834390481076278) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 954855485617012776) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 1130534361507938372) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 1153056760375722092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 729663413244969092) (lf 3342661) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3825541129) (lf 100066832859176) (lf 3825541129) (lf 3825541129)) (node (lf 44535388872717) (lf 7896161332227578953792) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 9003074032256896827400) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 42334217805837) (lf 10940039198) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 16643981384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364884) (lf 1130533258238197772) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040562678857908) (lf 7674584207470803320854) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237015) (lf 774711505823563816) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 7895990176750040891422) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353229) (lf 1062939682415673380) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 1062963868517138488) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 303139) (lf 1116998268757762112) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 9298167911833444024360) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 1130538760359821392) (lf 15906676901) (lf 15906676901)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3539291) (lf 13221568645) (lf 13221568645)) (node (lf 7181017131) (lf 116559775957036) (lf 7181017131) (lf 7181017131)) (node (lf 130306960629957) (lf 9372062998708729348180) (lf 130306960629957) (lf 130306960629957)) (node (lf 909417) (lf 1153012773467504652) (lf 909417) (lf 909417))) (node (node (lf 918828892453707908) (lf 1335368) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 138552827412566) (lf 12282405043) (lf 12282405043)) (node (lf 6510272585) (lf 1062934733740933134) (lf 6510272585) (lf 6510272585)) (node (lf 136905775440055) (lf 8707610890496253411364) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14429905047) (lf 1135001675037114412) (lf 14429905047) (lf 14429905047)) (node (lf 11511308769138242388008) (lf 9150539910550412492830) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 2089183) (lf 1130531060959739942) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 1153035866970128452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 95119098552453) (lf 1135023662652096579) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 864785691287486508) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 1130538762238869612) (lf 16577847527) (lf 16577847527)) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 139649654702126) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040681615) (lf 85221278416904) (lf 16040681615) (lf 16040681615)) (node (lf 68727597867093) (lf 7674584203072756809742) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 7084333436405832597532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810643) (lf 1071941933398343700) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 8707908128071660404772) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269899) (lf 1135002774548742190) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 783718698971414568) (lf 2056371) (lf 2056371)) (node (lf 827427) (lf 129752774836280) (lf 827427) (lf 827427)) (node (lf 141304224751809) (lf 9003083079038570184784) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88858040197222780681601030) (lf 86871887822876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 819750794525327406) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117020816129425576) (lf 1152999579059339272) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 105563719991326) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874249) (lf 7822284278442500816950) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639757) (lf 7674728314962298044424) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 12885491776) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433477) (lf 698139315498287116) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205973) (lf 882786895388934164) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670547) (lf 864780749256523806) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 9297915704756752678942) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369941) (lf 140754333909014) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 1153049059096592422) (lf 2056315) (lf 2056315))) (node (node (lf 14966579351) (lf 1008906383028650038) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 1134999473396187176) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 1130538759554515012) (lf 7047258149) (lf 7047258149)) (node (lf 3449251) (lf 1153056760912593012) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827885064449117683724) (lf 9298167925027583557696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 1153055654153191432) (lf 17114718443) (lf 17114718443))) (node (node (lf 95118293049483) (lf 11543273516) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362461229) (lf 117661435084876) (lf 4362461229) (lf 4362461229)) (node (lf 1761367) (lf 140754333827084) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 1153029266813255702) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47830836371463) (lf 92369916067880) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558581) (lf 7527082316872943042590) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338135) (lf 1098968479434702884) (lf 6510338135) (lf 6510338135)) (node (lf 141304224719069) (lf 1099005860212703288) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351843) (lf 112155286896707) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 6715398563727063498796) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455)) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 138550008840236) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 17181139067) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893009) (lf 140746884055052) (lf 893009) (lf 893009))) (node (node (lf 9961448981879698046982) (lf 13690830915) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 139653010145376) (lf 16308953267) (lf 16308953267)) (node (lf 8120967253) (lf 1107970730014720014) (lf 8120967253) (lf 8120967253)) (node (lf 135805995245751) (lf 1044925280483213348) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 810743601377476654) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 9371909846634584522782) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348688) (lf 1130534359494672422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099734106334) (lf 1153051260133146692) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413499013) (lf 1117010363385823299) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559293) (lf 954857684640268332) (lf 17248559293) (lf 17248559293)) (node (lf 16577781927) (lf 1108016360619688046) (lf 16577781927) (lf 16577781927)) (lf 3522845))) (node (node (node (lf 1171591) (lf 3285391) (lf 1171591) (lf 1171591)) (node (lf 59926403915789) (lf 112162266251316) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978771065159822) (lf 936833943771676680) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727329169461) (lf 140747018272782) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 17046683715) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 9371729701549977747484) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 66528440295481) (lf 1153051257985663012) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164998020038606860) (lf 864790088998453300) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150015983770) (lf 7822230227550390878248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 138005084799032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124410560) (lf 1153056758496673872) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 88859811120685952352403462) (lf 98966515908636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125358554316997) (lf 8264961095818015064110) (lf 125358554316997) (lf 125358554316997)) (node (lf 7449976939) (lf 8707538817509052563464) (lf 7449976939) (lf 7449976939)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 117658348077086) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679563) (lf 9298167919530025418806) (lf 1679563) (lf 1679563)) (node (lf 139104127590573) (lf 1153029265873731592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 123158187999296) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 1130493675819008012) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 8707800032884510294036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925125) (lf 918821190502998046) (lf 12147925125) (lf 12147925125)) (node (lf 100617327796375) (lf 7084324430306089467934) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 137999715598372) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 9076897053841562697766) (lf 2089211) (lf 2089211))) (node (node (lf 1581215) (lf 1144014371850010678) (lf 1581215) (lf 1581215)) (node (lf 16980091053) (lf 8265060171711282511912) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 1044949473161969744) (lf 7852564517) (lf 7852564517)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 92919873962120) (lf 138549740404776) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306155323595) (lf 1117004865827602504) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 7674512144379207122956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093893) (lf 12080930868) (lf 112710479093893) (lf 112710479093893)) (node (lf 532527) (lf 139651667968076) (lf 532527) (lf 532527)) (node (lf 16577650899) (lf 738675560569667598) (lf 16577650899) (lf 16577650899)) (node (lf 113039213253971785714155574) (lf 9076861016248450646038) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10671546515) (lf 819749701120606252) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023607) (lf 9297969747952281223198) (lf 66524816023607) (lf 66524816023607)) (node (lf 6376054815) (lf 140754334023716) (lf 6376054815) (lf 6376054815)) (node (lf 139104664527037) (lf 140753326932024) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1351717) (lf 954875282128011340) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 7822203208151649861676) (lf 12953575583) (lf 12953575583)) (node (lf 7986864231) (lf 1130538761970434152) (lf 7986864231) (lf 7986864231)) (lf 3326229))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 105564793733166) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898083468) (lf 698139315229851656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 8707800028486463782924) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911371) (lf 14362001443) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579221) (lf 6346391615862070296604) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549291054145634376) (lf 1130493676355878932) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 135805189939383) (lf 8781532974780047196196) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1220745) (lf 95662343831587) (lf 1220745) (lf 1220745)) (node (lf 1548443) (lf 6641602578033813061672) (lf 1548443) (lf 1548443)) (node (lf 141302345474257) (lf 140748629696550) (lf 141302345474257) (lf 141302345474257)) (node (lf 9408965512754617893054) (lf 8707908152260916215888) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526037914533249156) (lf 1135030262339436640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 9298077842039919706156) (lf 680003) (lf 680003)) (node (lf 8121032745) (lf 140753864188020) (lf 8121032745) (lf 8121032745)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3342709) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 136351522422836) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 1062934733338279944) (lf 6510223437) (lf 6510223437)) (node (lf 112434528969722038816768052) (lf 9076861011850404134926) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7748434236364146507923) (lf 810737553593761820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 7822284264148849655836) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728715) (lf 882790749182656534) (lf 1728715) (lf 1728715)) (node (lf 8121131065) (lf 936839987327336486) (lf 8121131065) (lf 8121131065))) (node (node (lf 121506572181645) (lf 963869282075697204) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 7527091329569755938856) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 17181925432) (lf 1876131) (lf 1876131)) (node (lf 1157563659344150720) (lf 1153051262549065832) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 100616656707719) (lf 112160655638556) (lf 100616656707719) (lf 100616656707719)) (node (lf 1892567) (lf 954858784151896110) (lf 1892567) (lf 1892567)) (node (lf 16040943819) (lf 8560027915313891016712) (lf 16040943819) (lf 16040943819)) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 139648580960286) (lf 7046766629) (lf 7046766629)) (node (lf 1663115) (lf 1008911876090298432) (lf 1663115) (lf 1663115)) (node (lf 1135037413930598572) (lf 9076734907762302648328) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 13690830920) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206549) (lf 936833944040112140) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513076) (lf 1153049057888632852) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117108525670533) (lf 1116982328389730334) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 6715398556030482104350) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 936838890701586468) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366109) (lf 1071964470836232248) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1843357) (lf 918839888039215168) (lf 1843357) (lf 1843357)) (node (lf 4362592311) (lf 9150539916047970631720) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 1071971070926241872) (lf 15638241477) (lf 15638241477)) (lf 3293449))) (node (node (node (lf 78582687194285503361908741) (lf 3342681) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 127554691580040) (lf 100067101294636) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306155323589) (lf 1144050653250650184) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 7674584201973245181964) (lf 7449976937) (lf 7449976937))) (node (node (lf 918820095354028164) (lf 12885426211) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 532521) (lf 138552693194836) (lf 532521) (lf 532521)) (node (lf 1108007568553951382) (lf 882790748645785614) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672231) (lf 747687701855387684) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12282224791) (lf 963864889196724268) (lf 12282224791) (lf 12282224791)) (node (lf 66524279119913) (lf 7822284265248361283614) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114603743) (lf 1130511269750145062) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513899808129212) (lf 8560226106682844512324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274378863047984037892) (lf 1144026463994478659) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325175) (lf 7822230229749414133804) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 1071986464089030764) (lf 16040927463) (lf 16040927463)) (lf 3277079))) (node (node (node (lf 1543626759) (lf 3342691) (lf 1543626759) (lf 1543626759)) (node (lf 3020251173) (lf 117659421818926) (lf 3020251173) (lf 3020251173)) (node (lf 1712271) (lf 738675560167014408) (lf 1712271) (lf 1712271)) (node (lf 16309182643) (lf 9076861010750892507148) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671480967) (lf 15033720928) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 756690504137375772) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248956256328) (lf 936833944576983060) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9150697582724241866934) (lf 8781587017975575740452) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 253979) (lf 954858789453594670) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 7895981175048344272936) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942032) (lf 114359611818040) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358969569) (lf 8781713142954398154832) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 56628003282983) (lf 1144050655733727352) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 7084360467899201519662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835899561) (lf 140754334695542) (lf 136904835899561) (lf 136904835899561)) (lf 3227941))) (node (node (node (lf 9740205152082650513412) (lf 3277175) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877763674252) (lf 12214403126) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 1098963530357309448) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320661) (lf 1153056754067488782) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29139004465157) (lf 918820090991370268) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 9150503880653881835548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 1130531059885998102) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 8560172046994641551398) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52228882882575) (lf 1135006070465912884) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107765) (lf 9371765736944066543656) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 1130531062973005892) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 9076870070726705397868) (lf 3219847) (lf 3219847))) (node (node (lf 8486285992611741450374) (lf 136349911810076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 918833285130944564) (lf 5436416069) (lf 5436416069)) (node (lf 8389501035) (lf 7674593206973476683784) (lf 8389501035) (lf 8389501035)) (lf 3178809))))))
set_option maxRecDepth 524288 in
private def p36713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123c1f150ff80a2056282fc531074a416a373c15700ea17441fe8ee11d0e05542a084af008e3b8c7538ecd0dce3b6c2cf83f5107b11fc25f46e78b661b9c32982e306161ad443c88870ffe0d0c1028088907301a42e883fd095e06c410285d30df243fc26d883b107a20e4444886f110e21cc43387b90c8e3b7c23686331cce055c743905f1d4e017c073813306163b8c8808ee10b160b8c33b85690bb5440632a85a90b0943fe043848b07ea16a4770849321fb055c74350fb89220f8a87cc04902e642ea87bc02f005638fa87ac8490f3d43ce2e6832b80d20ff2194c32906b60caa866c041219941f60d3907c8fd71fac3d7c87d0f5d43c62da806303d943be0d480e7060e07b409990ed8fda1efe43787be8603072c09182fd86020d4c17e50eb82be1c4c29883b10e8e3e6c0c24fef80ea3fba874c1410a8a12fa826c1150a4a129a7fec3c31ff91a9e2cf85e08d431b0c82646278d4e15d435046238c4e15cc31150e78b5a0762872c4990a01438e04980bca1bf0eec19150db8b06009a869d0d321b6437a870c5710ae618f286fd0d31e4943762d2844b0c4d436e37b8f5aa1b33c94794863f1e4d435e407886aa1ab16947ed41bf834e00d413781bea1a71be43798f2aa1a3048417d50cf81260392866c09301811b8638b87150ee11b7636e857b0dc142361a7908d1115432e0d890c98b9e080a863c3b520054316450880d869e206c40650c3862a430644e87fd910a1ff285fc5c70e9a1b6a85ec27b0506094405f50bb812602fa85cc16702c202fa85bc4810cc142d64448872a16706cc1288026a1631d3431e50af861207b2856c051094d3cee37986f91e7519e62cb81c30cf242ae3f0887590de21d2854c2c706dd429e0d885cb0b0942960f690a390321e5a850c06520e9427e84f8a790cce29c284fc6690cd62afa84ec07d0fbb1f7444487988fef21f43fb509b9032218a84cc24f0541425e6b782df19d5425602383f4a127161438c865b0a01424602883f4a11f00443ed88870ef1423644c8806a117069c7f581c291070ddc1e5478f8f1e220a391c5090e450f861e983e0a11313b427f844ea10f0c245ba5085834e06fa392c7110e491c8e3888722a0ff1c6483f508387a6163420083e0a1031e9c3ef507f8cae140283ec2df0b1e00e40e0507b8b1a10142ed50798352018c18381eb20ef0d0c3f388870ffd41d6127809901c941ce34c873ca0e305042a28192818f152c1e287548187030c00a80c6a0df1c5c2a186d50ea541ae34a86830b09182e1c1860b0e511cfe38b83b90a7e1d8c3a985c7071a147439f84e18be24182219c53f20d510be21784e1086541b638a85230d161d02835c7170ec641a61dc8754a0cf0574249816ca0cb149c39f5063883a1c6c2a3862f0eaa0d742fd50618e2a1cf439f86550b4616123bfc05107e11df6008877f0ef9417e0aa8240a0bb1c5c35c875309de198282dc54f0e92416644b884aa0af0f0c3ab50558b3e0fba829c5a104621792828c08309b6407c3ce504f8b1e06fa826c3bf0ea1412e24b849b0a0141260b488038a9a06923c2c099052e03923bdc7ff10061dec3c2887910ce411e35a85630bb54116167836ea087148422950418d261c2281fc5c307f940f61638324a0774094400501d82c240723abc7170ead40e64378802a06f06bc0298026a06b11fc28050338b4a111c1f750318a4214023d9c8890f6540be1c381a4a05b116422d84b90a0140ae6668ccb0a0140a62d6805307e520964248824a04f20ec812c8890fb91f96076836e8f171e2c3f25023884611f204ec16701394086433901f90de20f2605c2e318154076280835902f1406e28d841708f6113a177c2ef0b5619643525019838e009a805c45f20251f4680587d0a02f18a415347958fa21e5480ac84b0a9d404e22e82a6a023173c100500f8362080a806c0e3054d402e44c884aa013047c0878026a00f042c08c8026a00b038c801c24f054d400629084a49fff3fb42a74ffd8e2e151c31d87549ff706c42e882028f4f21f43d347b590de1ed2436c87d10d93fe632a869c9fef1d7430d8bca9feb14741c98ff38e2a1cfa7f8c889103d3fbe2e88200906f226441b4fed911a21327f5c82510921f8a7f4c52708a93f9e1c48fc89fcb207c444883a8f931fec44287c89fc7093c7dd47518e2e1d427f0c81f111221927efc2b714b13f76334837f0e4d3f6e2f8861e9fb3093c1514fd78b8217827eac24f0c32072413d45eb8b3a1a7c2bd85e08bd317a42b885ea9fa71e444494fd1813e17f47e44fb587023ed27e7c89711153f061be8fc09f9b0d8c1554fcb836606d41b74fc9849e09fa7e3c7e7110e20727e2c41b0a013f0e38a83970c361d027d4c7111f513f0638885170cd21c9a7dfcfab07953ef640987c7911e1f1a3f9c77b0fe609327ddc1c5071e09e23fcc813111e1fe27dcc8c7004d3ede07c8663094d3ed628b86070e513ece1638fb1849e0e3c1b74faf82ba145c0b64fad857a290a7d5c88d10253ea628b87269f4f16a41fa4fa58fb6206644387e68f271e4c40c48578ef6215c2b74fa388fe129a7d0c1cb04792236447888c9f3f20447cec8990fa13e6e44f87d790a61f5a44bc899112d3e661c7827a9f2f225c44c88108f231e443e64f95949a029c5594f9382ba142c1bb816c9f23057c29983a30309) (ReplayFast.packedGroup 6 0x1f9c44386018f2e01e224fc46b0a010a5e03991248407180433842019d9a0804761820f04023b0c3738ee30b760a5c3728ecd1db6170c101806907fa414425781a91dca1c0c77086530d6a21fc43787ed093d1ede03190ee8f57148425346e7a2fe0a5a256c1470651127e0f681e900c20a2c89642979d9a0a5c77086f71db6080c8c0859f09590a5e88f8eda840708047618ecd093e3b6c6fa805d042a0a5c00980731d4e0c1c3738ee30b7612cc203820321de3b547708e870b3e12841fa46e79db6444c8b942979bea08047618ecd1db6170c24f8d211a3a0ff425790510a820a5c77082031dc612f425b84071daa167c0ac844980a20fd41f9849d22f90a5e76d912f22e5080e10a805d0b761bac89b42019d9a3b6c2e181b100ea0ff489886e5040608cc10086c91dc60a5c770865302ae3a1c17186e71d0e3b8476a917b10ee051c4078ea70f6e45a214bd12f1db5080e89886e51db6170c24f807507fa12bc0d88ecd1a3e37d422484071daa167c8c28ee12122461c7718653052e18a423684631cce089c02c80790f321e843cf87971112203c424888710e620fc44088050f56136443c80d1050a080c18186b50d661584284867090f33b6c2e1807507fa15040d88d211a3a022c04691828d671acc82f83448b6f14c482d4297a30e3b8c6fa91851db6127c2038ed50b3e44c437285c300ea0ff42a08ecd0b6e0c2c75384b9215a3b6c76691310dca37d48c291870b6e0c0c2e1849f00ea0ff4771830b1d4e12e42a081b10406415c76f8707080e3b546908d1d08ca0a5c06d8501229621e4819916e90f338fc7708ecd093a148c29285190a423a1c17e877305c60f3c53789ef04f2029c51e45b79dc63b7c2db8ee10ca63b6c24f84071daa167c03a85c307fa12bc35a8881101e1f0c43c847f09720fd4753805100b6453a43ccee31dbe16dc76d85c300ea0ff42578ee10ca61ad443c88870ffe150425f822706860b8c88651879db6444c89851859db644bc8985183a29638fa898cedb0b863b348b991310466179c2ce8ee10dee12b60ab84aca2e73b6c24f8df5080e45ca856c46f09d2105c1f990ad20a9460635b8edaa2ff444c76d517d882e14028bdc595092a19da83bc215061241dc857517981a245de44387aaa2eb43bc87e516f8c863b72403c899100e0d3a24fd16f093d45ce8b68ed4a2df01d40378e6700d237d4039805722dd45c62ef8584a2df3b0c76682151d4e0c1c8b5516d8b861a9a8b5c1a90512020485181e6a2d3039c248803b0209445e0d48211222d459e29e855ea2c3195436c4c0b8b36020a256ced51d0e12447668ee105fa12a4605449f893e37d476d85c307fa12b48b08ecd028e45947619051041e2dd28b2c1b11fdd12b68b084ad0b86055c1fe8ecd22ca3b0c890905114fd45961fe8e870a8206c47f786c9097e11fc0448aa1008e124476a51619d9a12b42e183fd04663b0c828815522c1458e3f580d0a2c308cc8908a7ea26f42bc32986b5226e1fc2890c6c9065112b68908ecc895312a427384aca2bf0e2413c515d8266039c87e515b86c60a828acc59d0bcd455e1aa82a0a26317141199130a2ab221c3dc45678ace15848a9c30703d9454620b846ea15f06a48574449889243da828c309060e4144771514f9d0e453607381328893170c6908d1d005200c40168ed51d0e167c1f983f5089210ec1fe84992275452e2cf804d07e60fd422480272293120c28051478afa009a8a2c59b2287013422583f2a283016c03f513f889210ec280513d896e140289dc5410a0144e60b98049017d44ae2e285e2863f1ae42c2431986320c7c1b7449fa256127a89bc80f1101216644488590add44d60d88200a267221c43c51318b3e179a895c2271d9900160028132a23b0084062449f9db6127c04087a1101e20fc89586e50b86166c1fe84af223a136a897c7031dc942462459090a25b3b7c2368e66a15f16ec85740838be21882040c0810002020a895c5c30b361782884d1090e5a093c7dd8626a25309743105127a20a1872891c6550e5a1a7224fcedb093e3b0c766805d0b8602043cf88490fde4484891830706123a9c7719125897a0ff2891c1a903da16ec8898ee2a2432a9c37286f71dc2447e2ce86b6a0a312f475346b78b86178224fcecd03623b742e1849f1fde3fec35b8aa70bbe0ff42579051000200a401880811daa1e841fa880f091620fc26d5051a0a244762458ee50e063b84848c48f09263b548488e86a2371f1c3e950bf84ae0dba35bc5c31a421b9437886f71dca3b8c770859d0caa42fc2c28257083a17ea24fc5c3093e1adc753814707f944660ba81248d6f0c0c02d80810f421e7c3cb880f1092221c41f8881100a1ee41a28aa722323b8c25984db09ba04d428285330746446c77246b38d6e15a4359511b9a3e1c0c77086530d6a1acc2db905aa233170c36483fca22b00c4881449f860606c42e186e50de21bdc7718ee10642167432a8ea70b0a016c0408797110e1ee47718ee10caa167477285c31a42347488c84af096e12ec09980e71d0e127c28085f72229127e24f872f0d39446636c874d222942960d48307214a020288bc28903d544563218edea2271c0477251118b8e1d3485f910f8afe18f22c4c5890bb544360a88e86a2170a2c0f551098e5a441e30f91058afe1a72881c3d30b2a)) (q (ReplayFast.packedGroup 6 0x43be2c586f50bb53b1601b8ec4a1db16541f147ad8f5a0342873c549077a064a85bc28903d541f683e80d0a14b011c3f5c59f07e5034e3f580d291130a24444509ba2c6079a848c46f082e025c05f47b38f661eea41dc2331075221e4438ecf04263afa841c56107c141f63d78780a0ef109c54f5073882e113a838c491154141be1838a7ea0a7413c8295069811a1df2833c5a520a141962508fa6a0a701a48568ee90401413e034903ea02316fc2f24ffb8a96064a7fbc41b013922f60d488bd0f3e1e1c3f74fef884e0f827eec59b0bc93ed603082890b6a07aa774c6510c923ba23f5c7eb03cd3b1621390829ccf1c3432a870a913316941f9488f87760c92444c0d10fd607aa443c229041e3b12442c5cb03fd21fe3da801090fb17441fe48718b464422437c50b20cd2186108916a90bf08548524679834e19e242ec75b1fed216e02e907690a70164848485180ba445a2b3c0630acd21260d3904e8c171c4430548478e2a41ca39fc73f086505b60ae816c8303057c0c0418782be061a395c7110e5506f60d381bc8387069c0e141bb834e06ea0e0c1a7038105be0ae816e82e305740b8416b82ba05aa1eec3d307b90f7e1e983de87cb0f4c1f2418b82be062a0c2c15f0309060e0af818283df06a40f741e78352079a0f5c1a903d507a60d481e88e971c4c3a547478e261d1a3a2c7130e8921163888fb490871c447ee47278e221c9a394c7110e511d2638987489037101473344dd8dfa13723ecc81b0fb11f3e40d87ce9017214c405483590a62142407c85310691e2640787888f53203c3d447a1901e1e823c3c8490f0d1f0642487c08f6321243d8483390e220ca2dec8850b791fee44287fa9013223c4044783911e1e0a418c88f106120a644c8828908321bc43f47f590fa1fd2126c88904991e9644487a48f1b221c3c64779910e1de22dec8610b7915be42f856e905b21742b7482b90b615ba271c84709c520a642084e29017211427148099086138a20ac82d08291fd641584148f1b20a420a434f90160d3a3c1c809069d09363fa824c807f1e3401f40118f0600423c0c78100211de63bc80108f0f1e1c00847898f1200427f0c72d0b46441a7e1c57f0c3d3ea60d790e69dcb1c6485b41bf8b2606fa771c16320e13b8638a90649dbf088c83e4edd8e2e41a276ac5c520a51e16036878481ef059407b46618e32198212dc1b304b51d3e38b874e8ea71c5c3a947558e2e1d520ffc1b103fd05e60b0817883b306bc0ec41d7835e075a0e9c1af03a507560d781d48bf71c6c2fd473d8e2a1cf239dc7150e751ce638a873885a706d4169419382c6064a3a0c7150e813b361c28fa89d8701c47f748798a8e21e214bc5cd052d3a9e1df906e818f1c5c0634d2180ea3fea68ec5271f8520fe22083f290730d8c1ae8324900b04dc0134345880a3f82141c7750d161dca100c13502aa08020f6c5b5035240440f642019d4e08041a2805f221909f613e835505051f0e274846e868b04d487e8d21026a34741a287c30ba2019c1fe85410402101476a886b1dc220e40238ecd0df212bc753914d05c61f044248805107e08141a1486b808e16a484a83f30936125c8be483f826a20ee033808890730d143e185d1026a019c1fe85410402101476a8ecd1d4e0c2c77184b7026a011c68e82011a4219343238edd1dbe1694231909520620fca40fc4e3069e426c42247f180c606a48a690ed21e11f0e09a8ea71d86018c10085b51d9a085c8ba87c302690d16753813504023b3437c83451d8606a42da8217060e43c43f8880f107e21ac83d85db1daa161c84a848b09b61f0e25784b321e63b8a1a2c5d11d4e3b3410086f9026a01a411483fd095e43bc40f8ee306160d1440787c322b9207e2e8813500d20ff425782011d9a1b248b28ffb10723b5476682010df204d477286fd1dc2123c26d883b1112207c73390fca1df080437c8aa69ccf00ec73350e58be21872864c5a522853ece1dd8fb28f9b1f341a7909b90a6202a82dc80f0fe11dee10b877aa0a3105c22950478b8e17c42c24fe1807641ec7f08e66a023426c2ed4fef83620c848084e6787a6163487d4df582f60692079d07f0a0203cc2444d1f81de14025d4c49d21c90d162d983448f7306a414a81ea87c70f4c1f1479f835207b23bdc1a90b6a454a359c07103620c8486444dd8b46448a1e4c00300f90d164358881208d04d66fa8e67095e0804208822b0ba6347c7668241026a3a9c25e8ee307924594761805d20a242bc3f8880f06890f267668135028e3a9a1a2c6f90b661dec41f888109b6137432385050d6504d610084110456016c8778201082208ac0d88fef01020c0c02d82010df212bc208822b1a3e1e843cf8797101e2124443883f110220143dc84db09ba191c1a281350a0a0f2429986b320b63b8c36486d51751444e06d8026a21b191c896510ba2f21e5a743c22b0101399e6fa8ecd0402174c120841104562e248858ea700e605441fe8e870ba200b4761805d1ccd442e1008411045612cc02d8ee30b9a0ff403a90ef9d8616d485250d78352442a733c201045601fc3cf88490fde191c7338edf215b17241fe4e67840201d40378ec31cce42462da9116a0bf025c28050338be6140276dc5f10e5a187271fd0d70f4121e631d905690e712ec89e47e78fe215bc407885e8dcf) (q (ReplayFast.packedGroup 6 0x20644294e5f8f4202026e3c8bd1e2211ac71482151e69127624e8e5f1f063dd48d68f6322f2371a7c1c46b1c5210446e3d1d1117a3c442358e291cee1e5c40c8dc710a63dd26e3c49d1cbe3a840288f7f1b8e37142cf83f307ea10ec2348ba8893b3a8402888bd1e2239dc2358e29093a3dd410c85b520ca3e0c2c584110de6472c71f85da893b167c750805107e6105c750859f00a20fd424e83f31efe027c22e84529f0f00b4203916e9ddb012c0ea4ea19d4211ac7148f35117a3c4410a802d1cee016403c8797103242dc73b846b1c52016445e8f111d4200b479a821523be3d8c03c87991fe2158420691db1dda3dd42cf88bd23ba3dfc7d4812700e642b40a081a314222a948758f8715561d843bd4fa99e6a3c4475b832920dd3bb62358e291d4200b445e8f111e6a085473b805900f21e7481c8799204a478c8ee83c71dbe3bb40298fa905aa1be41a351e384ba47741e38ea108d638a479a88bd1e2208540168e7700b201e43cd87f705120b028eecea108d638a479a88bd1e2208540168e7700b247742b080790f2e206485b51e185be06ea8eed1dd1ec6477e22e8f7ea3bb11ac7148ea1005a22f47888f35042a39dc02c80790f2e20643cc8ff11efe47747ba85bf0512079c206916f1e9a167c2f28a8f046e0cbc7d681c514d947768ee8ea0a38f16b48e351dd917a3c442358e29043200b473b80590dce3ed28edd16f1e99475e10e859705ca01e43ee81c0917b22f47ba8e771efe172c79a91d71daa3bb28ecc46b080e38a232cc65905a5475e2358e29044e00bc02c80790f3240948df8f8323923e1a8eac79d20720d0a88cc0492231474e02683f0a3a311ac0408e28a39f163c01a45f984d2288212dc5f904b547360a883268ae715fc2b986a2a39700ac02c807ca38f014c1fa517fa2fe07028ccc42307c13dfe7bf9198a38b16648b751ad8b3e442a8c9c05120c9442e026883e9eff442c7bf845f238d45e6235840d1c51127e118919288cb119424f50d78b72435a885ce771e6a11ac71491ad1efe442c72f91c50052000c01780311dda3d342d091790f2e0204206883f1ec545e62358e29051a01648bc51c588d638a47bf8059235a47143cc8797204a20648e58f110b8a3b547c38eed239246fc7c151cb8b7221428dfc2e1237d47262ce87030bc1471e3248f62a21711ac7148f7f051a01648d6802b011a442c8e2c46b00f238a28e1c423238316641f051bf8b2e07027f7c5991fdd46f608d82faa37710642fd51b9858e0c9a81dd03b068545fe8bf8104a36f12448ce51b580fa428c0f551b3811a0a5406851b180e2464a8d7c5d103fd46b679a846b044e38a28d5c7790f4602a28d4c471084e11445ad51a580c2469201ac03504d2421201dc03b05be07028d3c063060e1e7a8d2c08d1111468e2d581d6a3430b1c1dd8326a33f139425f519b871e3f228cbc5c30bc9465608d8fa2a31704ec07b518388fe44ea8c0c03d0b3245bc16f9175904e1e2c0e0516f89220f8a235c15508d5452681d8346917b1944323918b1ec511ae75b88bd1cbe01042358e7700be01a48a48f75107640fc0448f11095e08141448f35060e079c3f687bf229a460a8a4d1490b623dfc22e9196a29345242578069215a46528a4ceb722923c4410981571d421edc79a514980d222f472f804110fa022411785411e6a3bb425f847f230208bc776858f1e6a1be410280412292176c7a6840b07e211047b15149840a41ec37c8f3488d722f472f804100ca11ac044511f859a0c9a235c8bd1cbe3cd423586e50df21bdc7ba911f1f051dee2df85e088d7010475b846b040a1dec40087ff204a20648b791491eea08cc788806303ce0a2c8ba5149a2923bb28b7c06506060c1c788883b22de46668ca8f748ef73bb4102877b060646641838f7504663c428ccc0650ba608e48b79194a303219481291499dbe460a3bdc34305be460a235c205012601946e38dc5045e08d479a8f111eea018c2da877b0df22064431907b1e9a16b481b909508ca11ac8148521229122f675b88bd1cee466c8cc822f046a3cd478883291eea41bc2059180a333466c102809f1dda09f401a8269148646647a68f35008e055c7768ea101ce0b7c51e81bb05fa1f842d487b507ea122c082519d8b3242147f583e2a337019404f8089008e01147a68eed04fa09a48cc8b5904363cd28ccc3ff2301465e3288f62a32b191c7bf51938b8a16848c8d13503fe075c7d981d4a31f16b40eb48bd917a460a847c35d04fd1e063d38780917b00cc75b80e7011a017c79a908f1dda01148c28f351d6e081411782351e220ca47ba83070b6a22f2847c033013e06dc0d3821b04d20b7c13e88af211e06ea8c6c5ad03a9462e22e8f7ea31300ec1e980e710fe45a28c3c54122a146160348088a307055c750518188be3d8a8bfc7b50fc145ee023808896f70ca41838b7aa2eb11b47bf44578b6a08640f5445188a213a422b51238076448a8b9cac51596130455e516f853e172c8074885853e22128b5c3bd064d457633e8584a2a70ecc1e8514f858e0bda8a5c2cf1dc9450e12b8584a27b13bc27b846ea26f12cc35a51318af21872897c33b14ed44b62a48192a24b16fc2cd85e2a24712441ef51178e063f82886c417089944261df836ea20f147439c50fd90521f1287dc519094943c62c686f903d9) (ReplayFast.packedGroup 6 0xd5c1b2822709390b0613681bf25520d5c1b4827f09fe0594276836502ce4b241138461058240dc02785a103a6115424ec2fb16b622f42158d90858316fc0ff8285226a1274113826d06ae0d9465b8cef1a6a02343cd8eb70f3a1fdc17c8b6105820cf45ab4461a59206fc2df826d255200a427684fb0462118465b92cd011a4b2c3cc87a50152108c2158d1900a2167c3539055214e19fc253446188c2193c10052cda59206fc2df826d255200a465b808d25961e643d280a908563464353879d0c66403a965c22700523a823cec6e5044e09b4014830319de1e643ce87a5207202a42158d1900a233541a182e31a6a1c0c69752c99daa3452963c49505ca2efa960d2c100a6011c62f52c198d6011468c41bf86d20d7c0df82a70c86193c955c45f1b3d06fe954835706d209fc9608643037d33be014807900b633bc0a3887c837f4a9c27f84ed195234ac0df92c718f6011c22a8d8508562d6c10f820725554b1e0df821d14412c662158b5a837f164c6548029040a06fc3ef87e30f4e43d44128b19008e31ec9638d9f08524b22963c20509fe13d427684fb1d424b1a964c0a9001201e258ccca9005213fc276816308aa36142158bb516320f84964808718f54b2627f84f509da13ec20180a91b3e032c963c45f20554b06954835706d209fc27f816502c213b427d8167206e011402784550c8636146548c7b19ce10ac1368ae12582072c5de92c3820612945ea52c196b6084411592ab9a9a36c42e281fea5534afc95452a7a5824a9c65252a9a5560d5c1b4827f02ca0d7c0b3802703620a8c95692b525524b049618ca4a58309a41368d26a56b4ad414682891a994ad627f84f509da13ec65c828b20554ab60b3816301c94aae95f835f06ae0da413f92ab256a0a84956816502ce4b0c9608026a58b34f41448cbea58732646468c95051209ac95452c186ae0da413f92ad04da22b295fc16502ce4ae295ad2ad06ae0da413f84ff09da1184229846102ca059c95f826d256a4acc013857707e54afe23092bd8c9e327a95dd0a300f94ae60d78026a56f0e8c1e552b582ca059c49d8026a5674acc214842519394ace64f842b1af14ac69588207043a318a958cd110422317a957d2af043e084c68852af9a46081c6a252ad86ae0da413f816502ce009c65281af1a4e09a445652ab82ca059c0d88026a55305940b38933004d4a9e1358c94908f148c1c98846a54b029c0b752a383e208fa950c4cd099e2a9a94fca5d099a296294ec5a50b46128a94dc5091f7e1ca294cc5450d92052c25f52978e3617de2fb8500a52b14c4389815d0a162022949c255054d4a4634286970b094a3e2bd85710d4547a61d591e8a51b16a48c983f5251702dc0bc44f189ee13c425f4b438a6214cc5a152898806100471252879e8e385c2078f4aa45b1c44916528587321cf2927c52b249d4a0e08982fc9d8f37e477382191d8d4a062d581d8a4ff07cc11b527d83ee08da93dc63b054949e61e182a98d82150c3a942a585520d7415252778a8204ec25f52758d8221e2939c06f07f949860f88328a45b48b43944c138daa49825fccc1318060cdc5fc4c13867a0cbc6095271822a1292937c1f124db20e4151526b8a7e1d7c934c3c30ea9496e28e925aa4cf121c07b526589ce12fa931c62d24bd49860a38326a4bf0ec429c8748a4bb107c04e520d81f2483292dc7691fe5443e2bd910ea4b3144c39452578e261ab416290c50e8d495632d8488a4a7032480b5251858a0ccc17351e98a6247a2927c3991fe5182e289860a869b0d3412f82e6a49b189c79e524b8eca4926346873ca48f168c041482d83f6437a3c3c7871059485629a9214a48b0e943a35243912a47da920c37f0cde1c9a91fc51d072e14fc3ad83bf1fe61d4c3aa8611243548f612783c3054d48ee24e8328a473071417b52378c5a1d2291ac1c5046d48ce16382faa4631a2c913522f8b4a0fd2916c80b112548ae29c91eaa453129c27b8452a44f0e5c3b292258a3a1cf2407c80f0859488e08d84a6a443076c189521f8ffa1f5290ec5a907e547ce356874723e61bea90dc5c720c1486644b8748a42f120c07b52158d561d1a909c11305f54846396827aa183071417c41dd8d5a0b140ee874721820c4a907c3f70b09483633182faa41701b4013520987621d1c903cf9b030d48160db8278a407027c2fe827ea403226c4468842a3ff0d8c13d51fd88fe128a8fdc35d04f505c604f8170a3f3143c3338726a3ef199c76651f59f9e1c9a8f9c78f113947c6405889e8f97029c3e551ef876a0a9a8f6c6b10e8d47ae1d591e98d5a1d1a8f3c2db100d479616288068f970f6c8f187cb085d478e1bd850d014e477e08181708f9720cc3e5480f901e224a8eec27923b7094c30e51d9894e128c8e8c051113145e62d1869f21db15fc30e50eb824e1aa4193506f83e20a820e9c5a103a541962cc8034a077086c73b4fa98b423dfe02281d49e9b086c01a4f358b3e1792788d1bf05c240ea75bc59d11793a8602c80789cef00f48df8feb220511262cf844888d711ac2368f7e9c5303b416948bd8b7e1c0c2f148858a7e1d4a430c49521d91276036888488d73cd424e846b1c5239dc02c88bd1e223a8475b830710c13a860a88ea0893b12748ec8f4c9f0702340f38f75819e371e094877c893b371c24e4f638f2e)))) (q (q (ReplayFast.packedGroup 6 0xc9495a8bb3175a2ec45f98bdf17ea1f2c5734bad857a2ed45d78bad176e0cbc1ed8d5a97672ecc15e8bf08d4f0d5c33c8009037e059c0b2859b0c421604013862309da1cf42bc845d06d20d7c2f285e1046e1c0422f82a70d4d21c610e82271a291a9e1af83651906403c8e680548cf30024311872d02ce05942cd86210b02009c0148579037e11741b4835f06ca17942f082050dfe19e4641805508be0a9c8e6900e8cf300240df867908ba0da41af816702c60a8c07288711b9e353466585bb0d4d21c66ab85b919a21a9e02c88510d4e1fbc04690f5193a101c03e46a780b222220dfc59b09da13ec21f91d107de18843118579037e1a9a33cc45d18f631441b4835f0cf2318c15185b9255a315404680610582222233cc45d0012166c62886790c46187c2bc816702ca16040138be118d63d342f2816702ca00242cd861f0b02009c2bf823100aa321c381887102461a7a7a6c423006e07fc956823118aa317c633808d04d216647a6908101512f8663d836906be2f8422f8c55054e0a3463f835706ca07fc1188c5f18ce0be413482e117592f866358c7f0b2a31ec1b4835706be13b41b284fb18c60a8c14592ad18aa01845f0804f18ae12ac17d849518cd2f866318c5f256200d47d290d68cf331ac63d859b06d20d7c33c8c830546166c6418c630516321c3968c67035e31ac27684fb18fe074c5e0804f0396315c2558495892a0b8c5f04bc182ca059c01341d386ae0d940e98bc1257d320e1ab83650b8a08c42f181d3257e1a345e0c04f05f51e7610d8c668cf3317c3ce82690e3a00dc1ab836518ce321c3968bc118fe0be4170867907b62eea5e0cc6718be0d5c1b2872d18fe0be432982e119061c0437b8bc08f3b16643ce8269006e1f7c3d388bd08be315276dc21d20c93a1e2368cc29ac7089c6b14dcb838e1792160c20f18cd020e6e5845d01060b042058c6e8583059c0b280831bba40dc6e5822b081e327c87b82c1040137766ee8409081e35e26eecc6f080231aa6e5c08308221372667c6471b09214e2bf862489bb191c63d4345843e473a041c3450106191c8a38c7a8107020c32386511b0a118622e8d78810700241b4816506ae059c81b82790106191c3288ca908ba327a041c46102ce059481b85a50c8e19446958201087e020a230c22b239e191c3f190f50ca211821a2c009068a1be4633822b00120d1474386ed0de61e647f8864709ba16d4018858d07c6122c1f084231db637747628caa89bb191c018858d0f323fc41f1848b09ba194442944dd9b9e374c26e8dca90a717242f886470f2e20643cc8ff10b1a3b6c429805d03d60a14236863d19a21d346674345868a08ac8db879921ea3fc443491a920f546de743834488c346dc64f8d9f239611828dbc45d08be32a48e58cca868b319c2c6816502c208a48db85db068a21944348ff1204a43d40408c5118ae00dc83283e32206317c2458c7f009e0bd409251b7845216c49538799236e02048a3c651228d4a9e7f891a8a36f020463d51a98b6a16cc2d8858d0ca23b6c63d914788ba31ba76dc031222a0f841f18423091637746e5845d1b4537762d191471b9e3b6c6ee51478b46195426e8dd31aae436e2f890a69fc316946744eb78b661bb42ed4d8d8e5a0da41ab8fe10c4e073c13c4cef82ca059c86d4ce9887e0fca03fc21500fd2f3e0b28167228d2d862488b92893b0c245b441bf8d16129a004c00906ae0da413f92a9037e360424e8c77008a4a9c27684ff08aa32945b0845d1b362f362138b6387fe2f325b0c0092552127463b80451a4e0d5c1b4827f037e36046528b6120ca1f7c3d38029254e010c6728dbf236e0d7c27684fb16c6366c22f900b198e0a3445e84a507b62eda5b1c08723512d8610d8d6695f3191c6df449d80120d5c1b4827f255206fc6c08029194a1274693804f1b022d842038af896c3089c6b34af98fee1e647f88ce51b02058427684fb094a448c2488bcf014e2be224ec21d20ca1f8c87a80811d42100c24e41bf8052014c0238051254e349c63b8ce5043a06fc3fb4b1980b601e23fbc0811d42103424eccc708be366a0dfc21d0f3240948f08d6680134aa41ab836904fe06fc00487f709da011c27f8455093a011c136845d256629123fbc009037e11743fb48bd811a02a23fbc64f18dd1e767a68c66893b3144023804500864a9c3268ca1093a16fc8e48cac893b323c64a8c9d06ae13b41b284fb19560bfc25592c6801306fc004845d257900260df845d00110b068e787e321ea11b47508cc080130024327864d1b2d00260df92a90582127410e8593006a1f8c87a87df0f4e09b4014807900120164054842908c1127622e81be88c311b466042c184da4aa4014835706d209fc27f816509da13ec0b382c108c2081424e9037009e16840e584550f3a1fdc2158d5b1a7a017403c8797103242bc6c686550dfe129435147f782c22b845de84ed09f64b0c66d840717991e7627684ff08aa0d5c0b084fb0e8212ac3ce8bbd15c22f5c5ea866f020633a23cec42b1ab6362466d82e30c0a2f0a24ec077046d1186160826d00ee06fc1ab836904fe1184958849d0b3a22f469a449d8b7e13fc1ab84ed0e822d8c3028b5b1e6a1152230c1bf25520d5c1b4827f09fe05942768167206e013c2d081d308aa11841368d391ab6084458c446184da) (ReplayFast.packedGroup 6 0x9c02282791a4609a45b14939837e100400489390ca2056c6504939810606fc1198bb28803100449c8d9f0c8e365a49cc083037e06c40b2816715ce020c0df8401127213fc27681b11906113c1b4835704f22ecc5e68bb51b0924e65d6885d176609a47744401810606fc004859b04661714200913490bb327c13482008f632ec464e440186be0d9482785e7068b051c3648326837f21441ab8369175e09e40df808300120d7c1508bb708024ad43d88bdf04d22fc41a287e3104a217476292c490bb169402383f3008e2f3c64185a510ba24e25f8ccc30512351242ec5f10c3e18f432882b708f221746dc4bdf9a220a2465b47b18be20d5c276859b181616fc844861f0c7a42545f8916c88032edc1af836905420d5c5d782790106002427f816109ea13b420085770afa160449988f504d2029c0508d11196e25740309089212a11bc06887b10fde2fcc68892af1f6a348a200c1bf176e0d7c1b482a106ae2ebc13c8083001213fc2768c83089e2f7c5fa8a3b04d234642008d2297eb13fc27a8bf4990705940b38047004d2f7e5db836906ae2ebc13c84ff02c213b42278bde97eb302c2374bb786d20d5c5d78279037e020c00484ff02ca13d4276816708de2fd40138047089e2eda5fac35f06d20a8464c8c8d051222c25f9d16d0c3e18f45f8c68b17c31d6439e4bdf953e27d40538a42976f302c5d9c65119412ec61348d18975f020c5d6c16502ce2d860d78ae7808a009a0dfc1bf10a30da41af816702c6039423682a28f0305940b38927004d0b0613c8620837f350464f808306d205941ab835f02ce0a8466082891162009c0228279040209a451d412385c22d5a07ec2370bc9020e0df80830246365c07e86491b6103f60df8083024631cc6cb8ca109fe13b407e844f1afa100c83b40fd801217c404181231942059c0b282c10362009c1b483570b4a40dc13c8d23034e09a4310805119c231cc650802902c2108c1f4846d1986291c4f588af00b2023445e80fd0f01048e16081bf00120da41ab836509f6166c09185f1214e056c11882790c42187c844916d10fa1aec33e866082b7166c2f890a70ba213fc276836509f6459479a91250d7a113c330867d0c39048e0ad81bf0246098463783ff18d50986203840d1af1048e0df81231b5219246e94123975e13fc0df84ed02b6113c0b38165058206c40138029001213ec1308c9b193a089c04087991fe2440c65587030e5a36348bc8123094909865d7815b0012166c0b38165058206c401380290ba206fc1308d791abe089c04087991fe240948818edb1b46080438182310bc509865d7815b02ce059416081b1004e09843248d8484c3109c01486491ad6089c04087991fe23fbc8918d2b009e339a0c4c5392411056e0b38165058206c401381bf09fe0da41ab84f5206e014413c846f175a2b9c0ad829702b1056e4388a2b06ae0d9417b887d09ea0d7c27d8757097e049c42881630192056c0b081f1142227d45218a6d155629fc1be82c50e260ec429c81890fa61e0c12f826119292b9e0df82c106ae0da40b38165206e09e45d68ae7081a327a573c16702ca06c40138051206e0d5c1b2840d0402337c13482f71abe0b7c51e4851828e34823e5c14702b10b0616081bf15ce31bc62887cb0012166c27f816509da13ec0b38bb10be221440d79037004e113c635804f0c42109c62b81c7094a2d82428c0090f962ec42f881bf0b3613fc1b4835709da09e4428844f0c412ec65738baf837e2eb6637864918f50b0657382c118c52b9e35381bf0f96170c004859b09fe0da40b2835709da059c5738c9900ba2ebc5d6844f03a6327403e87990f2e3fc440c90d7195217c4310861d04f206bc88180270b0a32ac0e3867d22492ebe57381bf193e100c5d68c9c95cf2b9c3e585c3175a00ac0df84ff09da113c5d78bb10dce2eca5dac6491af12ece6a084031a791b9e02e86e721ad2ec66cf84031b092ebe004859b06d205941ab81670be218842f28279038e4ae2573c1bf0f96170c004859b09fe0da40b2835709da0d9427d8167175a113c57385f10c42187413c81af004e16140e391250cfa1984380873c95cf00ac0b28167175e06bc013804f15ce017403e87990f2e3fc440c90d71b3e3614673842722452ebe0158baf1a8234f468890651fd63fba5d7c02b00ba01f43cc8797204a206486b8d2b20ca36125d6c7cb02ca059c81b885095cf35043248d4c90a3170c11b8f348f9706fc041836902ca0d5c0b38ca118e6365c6a282110f9635f481b82791a4608ec2fc47cb8c9236c402e82110056109c201807d0f321e5c7f8881907c215844288e868f37117c66141bf810606fc639836908ba0d7c22f82a70f963284661808d1b620a3402c802b01a21ebc3cd8ea08f97081410891af1a8906fe2e1836906ae06fc13c80090b3606bc0b281671b96009a0e9c02b006232720dfc45d06d20d7c0df845f054d06fe22e8009037e074c2cd835706be13b427d92ad0cf21f2c95a85c307a211ec8e48a6109464a7a3e5c35706be0d942e2900f0bc20f443808327028e40fa353c211044e34e233cc679056e0ac4520467994760af452b41d38012188c27683570cf21cf40b381650b3618842c080270af206fc22e84710bfa0da40b0835f06ca13ec3538c83009e074c0e582a309561784380876708be)) (q (ReplayFast.packedGroup 6 0x2d8c02486511092337c323845d19cd21263ce8b63081e012c328800901021e647f89025176e218462d85f108ba08046d188490b4644a262dcb63009601dc1b4835f18a20a9c12087b098a303245fac64709fe13d427684fb255640aa5f9ce5f104d2fc668c823f10b92ede2118bb717bf11142258d78979b09dc0624bc19ec601f25dacbc1176a41825e0c4f506be0d9427d86610e5a1d4a5dbc58d07c12ed62f890b0881f020c03a8077047e103a5b3cd450c8e353257cd0f5163121c67ff8728907f10fc814440f810601bc03a879d107e2fc451592b5081e11746a08289198120fe1af808300de0da403a82a114451e76004879d0d4e20fc102815b18e6217410f8c5e8f3b1a9c1158d628d4f20fc102879d10ba056c76a86a690bb012c42e479d907e21c43ce8c5e90bb169c13b81d4907f08148c2881f8026010404147f7888a42e20bfc16502ce21720bec16502ce160401340cf82fa05fc40f40098012033c5e644bd8b2e0b948bf40cf80122f045da8d810012004c25e8d9b019e2be463b802f0056349c65285ad107d033e5f98009010a12f46cd8bb51b022d9c652808d17e608145ef8d490012015c63b87f70f2e2edc0674601811a0a24067860097e72fcc57c8c76976f0a545db4bf381922f7c6a4836906be0a84108828914452f7e03a8008979b01bc6634bc180e634025dbc45d1b7d2ed600480751a922ed4004836906be01bc66382a1051229625dacaf9080e31da5d9c21105120c1c75090a303cd2be60348009801236b425e8d9b08ba2be25d7cfa521092d9e026844121712d961b4835702c2059c05f80c3009609ea004c00916ce31dc5b28bac96cf00245d78bb31a92084425e8d9b235a36041b4835f08be11746638dbf05560a542038b6697672ebc25e8d9b06d20d7c2e2900b03fd2ebe25e8d9b001246b46c08031040a2ebc6728b5b1a4e16646b3803b0fc643d4750845f198d2ec60d7804b004d2ebe1b4816506ae059c0248baf257209ea5d7c16102ce02f25d6c04101112d961b4835702c2059c11a808304f6010405e4b6382ca059c0d88075004d2d862cc803d0ad7427484244bd8ad612f4652847106d20d5c573c27b15bb13fc0b084ed02ce030c05e804d089915ae25e8ca508e213fc0b284ed02ce012c2b5807300de2b745738d01198e35241b4835f06ca0a846b3832305120c1c5f34add95ba103463b4add80d22b725adc04b257d2b9e03a8add897a32940b3804b08e213b427f81650ad740dc22690b8897b12f4663809f00de002225ec4bd18ee027c0348008897b027c25e8075010512f66a48211013e12f423884ff09da114c20784031b5a36042cf83f30026002225ec08d00b2352425e8d010056472c3cb8289019d12f66a480590ad610348e5879715ba20643cf830309792b762dd82971b8912f602c816502c601cc0a784bd08d642bc6b3456b84223522067c1a922ee20640f581e7019e15ac094877892730a2452d48bd8a72061a444cd9f21ae350243fc517070a1ca23efcf9f07951ec603a91ae8f4f3e544ff479b82c2058c0d245f9878e06920adc08302b601bc62a415b810601d4039835f01920da41508c630512056c62d8c6306be0d946338323041e0c1c5b2440190fe04120adc205010601d4631807318a2023402b8c670512316c183909a81070024041815b095610041ab83690f3609e40e38bcf039206bc67785f90c2616123cdc08302ca059c5b080090106056c255840102ca059c3cd87b1115a2d8a3cdc889006e020c0ad80090956100410285f912722b74211906504d21f7c3d388bd0f352b76102845f196e10140468d23046611746888d2b0b721e0249cc16509f6059c7dc8a4300861ec4134900120e233523cdc08302b60024255840108be32fc04381570012020c0ad84ab09f617e48008405127212443cd80090106056c255840104660da40b2835f02ce117422f802705464ad44af493988be32c2444c5f90012020c0ad84ab08020d5c0b084f506be13ec0b18c9d192a22242028ca10b36170c82785e108f606940aa83d10e0212fa444cc9d040a055c64d9181191d17e60ad8009010617e42558087080117e60b281670bf221762bb80268bf305940b385f9004d1e0603088888bf300241b48357035e160416044ab8b4a011c6744401880212ac0d781b1255e22aa255c78106ae0da40418bc1008a09e4255885d008624e42fc8c8e927313ec2768043094a011449c87b1080a12445c3493986ae05841b28b5d15ba040c17b8b5690bb010c022807709da13ec9608cd5094a1244517478181062f0402284ab0452087c68a44ab81061e0464184aa8f031004650836906ae06bc00c81b104f2348c95782690f0112ae2008d7d0956020c1b4816506ae13b427d816702ae129467084910576009c523804504f112ae2008ca101060da40b2835702ce009c02282790bf2348a200c009037f166c8cb415b810600240df8401127212ac6cb823302b512ae04181bf036205940b38ae7127206fc2008bad010606c46418d79001217c427f84ed089e0da41ab84fb04f22174100821f0f022d6c0218b5907b618845ae85a309552eb604181bf036205940b38b629273020c0df81b102ca059c49c8b63810e009a49cc651001206fc27f84ed010606c4641844f0802056c49c836902ca0d5c0b38d7d084e) (q (ReplayFast.packedGroup 6 0x1c4c2a785b7109618a47ce90c70192061a5e6d0590e8d2f061dd906e976f152c1e28752976b13942778bb18d26488a5b3c13f077a0c8a5b0c68d0e75256e1b18353038a09ea4abc2a3054e024c9054939871e47fc17c4889871e07148ff90c090c30de48fc485f8a2e05ba428c6350d7e1d3a424c41708f6114a40fc16f0f9e225439447f78d821c1a26ec4dd08dd1e760288ba9245d1e5630d8ee08dcf18bc2c245618f2a061a26ec06f219d0c7e35f831e888f0f147fd44398872111c2804175809205d488e911881db03b432c4495a09e15042cf9095214a148423f917c88c3167c1f9807507ea40fc22bc521082e460a14fc21721e109862d1912683a70b940e0415b860e07b207ec68b0e7901f621f861c8077002427f836902ca13d41af8167007609840ad807d18aa03f463781d3228a31ac1ff829f18c60a84144845712b2009c49c846e88af13fc27a884908dd0a7e01d826101fa31bc0e9815b0012451463583ff0f3a2d8c5da804918be315c8c08c6683a7098401d81d301fb01f41b4835f202601f401d826102b6002407e829f0b8a2ed422b84610fed115e0ad8c5518f60a346438c67235a31ac2e2835709da0d9427d8b630092472462b84a505ee125463f429f80760984639845d09b903f614f803b04c2002422e8c7b0c8e31cc0b281670b36170c22b8027035e03f214fc2610076056c00480130fed01f6037885108be0a7c130803b18f6056c3ce800909da13ec6378b6300520134024804b18d6315c2528c5f07fe12442cc919d00fa097463f864718e6445c643426184c20f7e034808284c3207c1308069179d0986004881f17820984034808916c608e2130c81f217200240b38161017a184c30c87f70bc2207c41d84ff06d213d41af84fb00d20ff442882a108de18f436081eb82aa12fa0e9cc6f026b1944639407d90c20b948ba4057807a1664842403b807604d400484ff06d213d41af8b6300fa020c03782a1127211bc01d8b630012015c7f081d3080e34f20e9c79d026a015c01d8b6300fa020c037800906be0da415089391fc22edc20386e71b0901f601d8b6300fa01bc428407d80ae0024864807d08ba098203ec4ff09ea11bc004803b0fed015e01d80090f3a0da40b2835f02ce074c5db8b6308be0a8422e92b512b2009c02b80730fee0d7c1b482a1256a255c4ad836500fa1e643cb881922ee07ac86b8c99197233c45d8832317cd07ae27f84f509da13ec6548d4d20563e0c68241d38076059c0b281d3004e00ec5b18135001206bc2e1859b00ee03f20e9c1d3026a00248a2803b16c61e741b4816106be059c02b807300de0a8449c92b5111209dc062842310be00c403e87990f2e3fc440c83df07c22d842458561222e07ac6ab485f99ee34f46c28d5b0b72217a5b0c03107c215842ca81eb1aa124e600f85c30b3617c431e858516ce1782444c9390c9235e44448031257524e60b081671a5636140178b6100fa09743cc80c51fe2470a0e9c79d0076020c5ef8bcd00ae002409a859b06d20d7c5b1807300de0fcc15081d300fa1e6449c8c99192632345d98c9a92730d941af832302c624e469e8cf119720f4c213808d1196284c6e38a8092732fd45f88cf7127232ca5facd5b197624e6213893897e30d7c1b2830717660c8c65f842715012f7e02b8c9f16c601cc037802b1a8233ec6608bb31abd2f368448083003e00ec00481350b360da41af85c316c601bc1508a59256a17c431e858516ce45b25e0c16102ce09dc05e4bb7805e00c40b081671fc2074c68c844517992ed6118885c853f059c0b1829f00da03925d8c08d1ee92d9e27a835f06ca13ec35c875323921982424c5c30026020c1b4835f08c211b4150403b826a01dc004803b03b6115a230c0190b360d5c27685f10b0a18f45da840f8c3a02e430f403b826a004c041804b081e0134014879d08c202043cc8ff1204a00ec6ad91c51a2900ee0098083009a0124025835706ca0bdc27d84ed094a00a4004803b1a3221848918d2f084634d4381872d22f100ee3ce8009007647848df825d1b12445c6c8403b8b3200ea230c40f0026020c025804919aa013466d859900521e740b080810f323fc481291c1210a108c12e80c288af170c0098083009608dc7ee440f880e004c041804d1a7a004c041804b009a34640248cdb026a170c01480090b361e741b4835f04c2117c8058d5b0bc232fc69082df0dca3a8418191d4826b01dc004840f026a432422b84091bba11746674457826a103c00490c9080e35f209ac1351092351402e840f08ae35f4018879d001205840b38b67002601bc2308cc300fa348c3cc879704ee3fc440c80c5216e108c8414b67826a103c0b2816716ce2ec46914b67881e212409a8d450f3a017422b8d7d006201f43cc8ff10b321184024916f19c1212609a840f08ae35f43ce8b630092012c6708d230b3202043cc8ff11f0d118622b8d7d0b3200c43ce816102ce01f45b0879904ba3fc48cc80c488af43240044135881e01dc004816102ce194422b8029006200bc5b18bdf17e203145b382770269115e328840f1092115c5db8b63009a118222bc40f1092115c5b1804d199d2d9e2d2910a909321243288b67176f11746a0805d0f3a11742368bc119812d9e42484578ca21e7462892b517ea016403e87971032115c5b34849881e) (ReplayFast.packedGroup 6 0x1e1a974c04d21c54b9e867801321c54b967d58ecca5c7148422652e18b9a1b6a96fc2c718254a9e3e792a6a5bb05743e652db89f213ac25252d9838a4a0a945c5bf25154b5e7de83caa58718bc96152d586ee4512969d0cf002642ea968c4930df54b3e0328067054120b60a1882ca4372edc90d80c6a3f747ec1e852cd871e073c8f952cb871e073c91452c98b9618f2963c75d07a14b162a387550ea618bc6cd52c38c6a4a42960c38f0d2e185c39d51298d52049c89452bf844e08ac1088ef8a57b18a492f52bb870a3eba95cc4850d761a047ba52b59e6a1612959c7030ed9439e1c790e6a24f0ec429c912724bd4ac6712821f1bf54abe31d88790b9e397a7cdc3b11f3543de1c290f6a5570b1c19152a9a0ea0dba40fc3850a2e207a953c8950e554a96445889718fd4a7e0aa8236a5373ee4896528d98d208a463a528b8b821d5a942d075219e09fa8ebd1d71c0935262928d48a4fb170436d5243870a3ebc3e79242a4ef0194044801501c949c62448500a4b701dc0ac525989261002929c54710a21b9c3aa52418a6e0ec463f8131224d48ee1d79214a46f3bec70282211d9143c61c290f0a453010413c4f9b849e0a847ec80c90c523e6c45e522383fa0a8a909c067226948360ab82f6a417090411c806721953e6e7cd925e9d8b0f0c76252098d862eda901c48f1e4547ce05a8278a3db1b240a583269b4714946d1432d8d52049c19651e18a2610a439451d79bf6083471251c3858e43047d98719238547562909228a39f42ac33b51cd86f21c9a8e5c6d50ead47160a882f0a3870b1c7d983bb0e3634e28e0c693236f046c17e4d2f871e34bc17b4ec58c6e18c476251b18d22073417e51af882e471c22a51a984ae3cd28cec41d0c5e17ea5a8c19516a1466602680bca31b21e472f85cf054545fe0e582f6a2eb072c17e516f8d5221e28b5c1f116cd451e08b82f6a28b14440b751439b02228262bc35b06c6315a894cc95224f3e6c0c250eb992a43ac0c2512389ce13dc22a511d82aa111c0d25119836a3ba285bc3a5216d445e92f9253117944560a082f0a22710ac78d50f7911a1f1c28b885f0e52027c2fe919a9e7718ec79d50f1911a1f1c1c785171926217c39483632405439e0898e86a1a31c6c129836ea1830e3c0e8869105f142de4458895216331ac6c04805827a2012743c0bb1d0d428e0e8869105f93ee606f8fb8a13b071411c509b8cc6413623f904ca113027c82150858a2e1ca26c4cd8918a1420e0709112a10305941648fb0a0cf145c1c2906702d93e0e06e8f82a0ef073c08b82fca0e33c2c75883071e5941be08e928aa0cf3f4c76641ff80e207fa832c69d05f50436086811d004d411e1b182a2a05704fc178501385fa32ec2544fff872243427cfcf9f030d3fee2f8827a9fdf0e3c1b182ed04f13ee606c80269f6b151c3a94fa986c60d541b48dce9f0f0d8c1aa82f89f07035c0134f75859619827b1c2f905f6013c0ea4f4d85961a0482e4f3b8786401279ac41d0bf53ba616480269db7152c09e81929d8b0e3c7d88fcb05961612743c52902f10bfe42e82fe9b371b4c6cd4e5f8546372c1534ddd84aa0aaa56ec4ed09fe2b742294dd387861c5c36986cd1b9f3f2c8a1836e9b9701b489a4dc785960dba6e2c5750ae21b7a6dfcd2f05fd196e32d85849b63152c1e287569b5b143c30387289b4704840bc4d9f8c6e16126cdc6cd0b09363612991ba9b131b0c43c4d85873e3efa6c0c793079535f629b81869af30e8c0c34d6b872a02ec13f4d678c6246ea6b1c39501763f226afc3bd06dd35460988d4d8a6e06126a4c38f024202ec0bc4d458c0a49626a0c11b095134f6163813f064d34e62c286c703fa0c92697c363050134ae17682808d8f1af436385849a4f0b1c8b54d23838a090268cc54108dd3456127827a9a230eac8f94d058072475a069c06101a516de38985b6976701745d94d0186f24a6a03fc05d00fd0d361bd834c99f708c48d8429f880a0a7a64dc693193531ce2d48c7299ef0ebc91b4c5f8a4a317a62dc41718b511865b1846083a7165c0e94c13877e304a678c48724ed33be042927c963311fc938402d805a2c62674c3912425339e1c790c099cb00f48ce4ce180c242da3f9c1ab0fe509360d5824c8feb0f543fa441587aa10523c6c3d50f19337e1c08ca0992b14e464a4c7f875631fa63bc53d18ed2fc629e8bf096c30e4c5b0485f870a217a428c54710a1212628d884899b701a45d64cd5807a4702667c50f2481332e2e18f34998f101c88a4cbf84263ed2633c6ed1e750bc62a48c6681db0bc40764cbb80a6463265cc38d24b532de2959284996708d47d4487d80ea21f2658c3b91dba411c3a94cab87623e7444b8539192a06143548127097d32a61e1863703ea3f62652c50708ee153a650c5152549327e81490c904f132762ae847c823f047c0bc4c9b858e434264cc28d24bd32561d8874699270e1428b87c7111a05b49068ecc991f0e4c08d869905f532360f890de98ff14d48f64c7b8a7e0efc3a94c77882e11ec2374c7387de14a49464c6b8a723e7444b818506161d1a633c3c101c6064a631c5cd096e0ff262fc1210d26129a62dd067089d315e164895698ab49d4628c7771ff92fd60a590e697e3146c23d855e97bf152c1e28757027e48ec2234401811a00cc2004bcf8a66))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c446885f210a027c9d653eba7d63ff49f88a60a77319ac9dc53f187724ebc1588a4aa7df33dc7e78d44a7d74fac5678a75150e065c9f78acd071a0f441da819d14c2286429c815f150e0eac4fe837d27e22b2c3569257050e06229f8c37d14c2057c54382c507561c4c07e8abb266a1f147ce8807050e22f29f7c197143214e41bf9241158615049f783d106be0d841da8a6119ee226c4468d45199e2ac422b8abaa7df28641c5838913fa292c9c088451576222c23f8caaa7d7454c1a9838d07160e249f553ed9f9e1ca29f5c3b3159e2b344fe8a4b108a222c875819714314fa60a181fb06514f9e08a8178a3e7166c7ed4b198a4a2c6218dc1c723e503c618d80f0a7cb008400e80e48cb7196c28053e38c2e1a2439d4edb8bc208e26e5c3c5226a372c76d40f181e24f8632e82d2a7bf0b1418ac3a90629477e1be851123bd4f762d186a4853704e414d53db8d2646f2743c3951d0d4f6627893c0823f14941ca80b5023d4f5e1be92208e970eac3a5534b87764d2a9eacc5b0c3d4f4e1c683b326ed4f461c680fca79f03249e053cd8a8232aa3f3c1a90fce07a29e5c3790e514f262428500a78f121c07b83670a01424e2e69092a78b09141bd87828e570dfc39553c38ae2169c8ba53c188fa3462894c3bb03e20ec429c8c8d22520c923cac3970f294e9e0e393a6a77f0e5c33e873ca6730e5c1b74fafa6723eba9dec2790be24eee2d3861ca7730df41749334a76f008c00f80e4a76b0efc2a393ab0c5e1d5a9d9c6110c2e366a90dc3c50e2e058c7e5921b1fe54ec6360883ca75f0e241e8521b8c22486a9d6c5fd04f947961d391e4a757151c2c28d9b0c6a1d5a9d4c6d510794e9e05c8278a74b0ee43b083d0a747197c24382d2a7430cbc998539f872e186c8d18d1ca6930ed41c49348a73b1ab433a539b859e0c929ccc1f107763e6a9cbc2c505cd1f0e27287c2a72b07c49c9c3bb1fb14c2e1d2930aa72336043a4538f85a61974384538d8e320b441b7538b8042005c05f5389882614029c3c22f02b1445e7ce8897222d4e161b9936c8e9714d43a553838d1634729c0d3351fa6333a9bfc13f225936061c28d80a6fb071c04382409b03226c450921f1b014dee0d781b104714de6364870a81fb148c07e53778ece0f42174c10305d14dd60e380b904f94dce02080bea6e315c431e536f91161f141be8faf05ba3b329b6c3a526d70cf41e553699022225c90a52218d5a48829b0cf9d112e22f492f80c926c14d9e18f91cb8a4e472a9b2c049008205629b1c68b0e0d4d8631482aaa6bf04fc223522187560ccc162815f0a7232540c49257113a032412187fd24420a829aec6550db5472e30a86890e7145761df91ca9dc3149c770873d0c1e18548ae535b8b861612904c68b0e7132863ac92088f9b0b143e68ca0853307c45e082a506c60a62936c3bb03e24d6c3eb889f192a497c354862924d94d6e1d88539117a06149acc0c9024e4d5e9ab8bc0a08f060c0939261191a1d34823535786c6323290fc385243d0a6e1668c8c84b70a6c12d535584be201a9a9c7611ff9430e1d586b1218631fa5efc6c317bd4d460fd82a0a69f09ec02585a103ad4d36064923d8c7648f29a5cf9d112e43ac1b19116a693093c7e8889b0fa6445a9a3c1470f6244829a2c5a104f94d0e0a3854110794d06347867f1b3d4cfe2ce86a4a67b152441e533b9f5e3b4c99cc2e51d994cde347870ca66b0df4288810302d94cce4099331873e0f2a7e8c3850a2e1f1c4468fd0a65f0ed499751178762445a997c24f265d35461d48d50a65f4abc31d8fd89fa3217c7e88728a403145c900922aa5f70f0497d532d8b821b8a8c7c053231d487e3e3888d1f5e0b8c7664315826214dc18a921f03094cae2ce869e8f930ed41e842e98f920ba2994c68f0b094a9e28b8385254e217a8d1c27f04f6012c8d14787843e0874704467b8096012417b46758f0e20422b1c67b0ac619d26cfc6311b3d315e97f8c56a64f0bec02782f89ddb05cc77653258eba3ff28a3c1cb228d4c8e1d58c6b0f894c8629c83b103094c7e1c986990a461d0298ec3b118d522f61d888bca637075402282f69bbb171c6ee8026a633085c702531785e20a5c43c53158c5203241525313a2ca0a92988c57f0af21b7a987c5a30c3d4c362e786dea617450c3a442998e9a0a62984c25524b94c1e0d981b105454a4e8419292a60b10748c153038a861d5a980c3911b4604847765207a4be0ec429c920683ab0bdc97781d48e971ac43a54d39858e1a443408d38a17f1c6c85f429985320c9297fc6330c72161297ec5790c3d4af644b92bd0e260ea40af8f9d112e22f418680c9100e090c15352fb81c60bc497b8071054145ae163916aa5270a9494981fb004d0c361d58539192a0c340c24dc78e32371a97cc04900960bf297bc2a70542172c89a4be187261a345f050358a4240d212dc09904b54bd63468759196d41be294839120dd45fe2438500823b0e4408e917ea5e706bc0da82f8a41f11bc20e920ea3db0ef48f64fff8d263ffa976c6930a4a4bb2776d2ef1dda0bda978c88b0e5143ae29c83b11f3a225c87552ef85ee16ac17d418f831e03ca6afc2c71abd4bb60908fa2a5d7144c302872a869f1f5c1a74f6385f2169c7b1517584720904033900e8f0f225c64a41e5822e45d20f1c1e503c6) (ReplayFast.packedGroup 6 0x3cdc7068f2d1e463b4c266847d007a108c1f28cdb08ba20847278f3910da09bc2f7860c96bf52bc5af82bb17a54166299854f20b232527f5cfeb1c2d52c6a588dfb04123832a58c87d246d520627b84e909455186277855e97432e847c24b99a9062eb25aec7010b42166c5848b9916b947ee01e820923f63c643f1848f104a0f928a4c2e502ae3a425ccc70117321bfc2d0859b0b3e2d7c8a451fb838608241708f18a293181c0d18a430c0e292c26384cd22912f362988bcca293291ca588a48a11714842514feb9db208847914b998b3e16842c386ff0e022e643038605034611f45588ba5173708047a38f6d173600f42478baba1160f925d2c479153d2e6e1008f6d05c23cb25ccc7010b42166c5ae8b08972f3cdc77782091e252d7679b821b1ddd2c3e43e86c922c92c262ef859f0b36168437f8701161e2c245f88b5c972b101c7914b5d8e021bfc2d0859b0b3e177c5878b0914662d742668a2a96bb1b941e38b6d0c0e28cc5ae8b5f871247ea5aecb5916ba131c29091fd16bd2e4e7f583e49613068c5848605078e1b945b6cf851e6e3bbc7a782e1007a45248df4b0996da52bc5c28b971726518423c84c7172a065c360847f16222c24a408b9a96db2e643378ba516da2e9e1c3946d07a12e963028ba1891e3d3a5cccb990c0a3e125cccb85099a2e5a587c6ff0b361c042ef859f2966068ca578b8f173211d45d39461098e13345d28ba1032e1b0423f8b0f17562c44a40c4a309ca52022b1d0ab0ac552ce2ef86ff0b361c04a578b8f0b3e52d4a598ba6a96b1c045f854b3898e13345d28ba1296314848fe54af871a1ceaa56c7690e7952ae28c8fa29b7f0e3c0e28dbea0674a7430e871b2065446e95d911b030946f616391bc98af0b2c62b54a78d1a51c2a2fc2b713d94d9e3ac9209176e183c9b3545b8a1652ac4f9945f28b652b468e94a6a7e71d649f954ad8a1627d428289f928be1a2c26989fea957142c28289f928be4f444ff84d313e952a64f994a7857a27aa9e8c76727a152961e18750a947183c8dd54a18c2a1a543a0521587624852a4fc37326d543163898245218a33daa4ec37d02d940161e09004a7c70e5c9f14d6784ae359a64dc3911935074e01c81d2a613036c98451a98c6646a2a4dc369007617f41ab827ea93300bc1004bcf87622f3a067c15f019d255e9838956a45b0de491652578756495a5bdc12716f521c6284887097cb0eac5f252d786ee4b5a9c6c1652719525e17c919305ed52561c18726a9270e040b74b118a6214cc588549186a20c9aa47c1cf05ed4b5e96b816ea31704248c554558b3e51525a7c5310a6614bc5a7548d8a6214cc50f548b9fa6182a441c3a311055226a1985e6a90f13cc27e846ea90b01cc1fe54838036004c05e5481995640523e8c7d10a9d51fe2e88584a56b06d495a547d894e129434d947b809a0fca95ac36305964ad2a3cc2590bf551de2b883fca8eb13dc27484a6a8e70e040b6547187261d02a08d411113d2f365e6854ea8df14c4922537f877a4dfaa36c35b06a20be2a35c021002e0302a34c207043a37faa28c1af28a1519e2958740855b22b415688b0a8cb0e942db5463a05212a2a30c5090a0e2e62a2fc5090a162802a2ec363058e397a6d1c3911b45516e285850713ed3b961658ee49abf058c6af5459809a12a2a2bc27725054a36946822704563592a2ac04d07e9514e1bb816ea8a306cc13d544f8bfa00ea8c5c487231551364f582af13d9512e2838505155951160a392aa9caf09ac1348e56a84f509c5155105a0520fbc3bf85a905f918962d191050c494afe2ce85a105f13826a228aa69893167c1fa4c4794a2299c1578a9c988b311c26484cf1889311e62484c1188d37866f08e1b0856383a700c39325221d026fed2bf1c02084c1148dfc9c034afc700820f1c1149c6164927090a715d4429527186ce0b2c93854498a521132a23d447140d50ce0d79432a88f279c66f8a12a88b11cc559405583960152a21c3f300321612616cc1d09a630b2a20c5770b0218927bfc5a71efd462e164918aa87f3b0c152543d8d360be2580c5090a16141c5804ee58d0e3b92a1dc5090a0e2ad2a1cc01500260392a1bca2b151e0acc52c54358a12142c2828b02a227444c7935433836208daa18c7c719bd50be2d283eea85b0efc366939aa85701a402280888fa31f440c24f9f87463e7a884c717058e4422a14c18d02b1509608b9424a84f11cc516542582123ee2a03d407141d508e0e8859d127150861fe857b0911507e0848117210550762d382fca83712dc232406b80d601b4955541994b60abc52254178a124732a0acd5114f9504e22c91829dd33f2c774836ea82320d42a7540fa5422af42698aa0a81b15ec2b8869ca81701ac0328158a813282450782b31409218643083791f7d501e50382af1411501629983a30ac15006a008c29099a3082a01c39f06252c165828335163d2c6e58a83371635500626984cf18354ffe51884c91469419617d865525de41929fec37506f2293a9fdc39727c61c54363861104a61cec7f986ff09da0c6411f53f9a66a446c6a853f7803a004c09253298cfe4ca29fac46f0a02120497f52098a4648229f9c8510a8e4fcc3079062a7e73b849b383510ea5491e65b9247249d077619881dca7e3148c835873ca75b0e341e85085870a)) (q (ReplayFast.packedGroup 6 0x32bc7308cad1c7638cc24a805f1bca10d47238ed508c2390c0288d051c7110d68d68701005a0a5c71d8cad0dfe398465781e1040a1b940ed8307006a00a40298f111c8500d622d8297019e1bfc2e0870107ea0fcc7f0843d086a2ea47d1903f003e117401a41e1819e06f62e085e482ef0b7c1708ea280ef01dc70b83ff1c4101de2068057880e3d1a01ac5210f563e8c27784f90902196c8dd836306ba0c8c3aa86e2805b033c2e085e500ae00d437f87011e7a033c102807700a2014c0238e911da638340e987e321ea0a5c0168eac80ef08146bb80771c1a1034796910b08be0a5c2308e4f1cde3ab477d802b00b2180203bcd751aee125202bc7011aee00d46ba8057092a383202bc7011aee00d403b82971d5a43fc2308efb0fd6108c02d80cf00ae3cb48858fe108be393c79b8e6f0056023403d87990f4a09b405440578e02033c01a829700ee43fc3f5847124b60fd46ba8d7700ae112c21d8f37175211a43208f3880af00d4067870100ee0a5c75690ff07ea17043f5925b0932148402d8d751aee393c828802b087201ec25d879707fa45dc03784691cde46cc79c40358e023c8c37f8f3d006a383466388270f4200c402b807b00b60a5c756403580ae1bfc3808f3d1e4616545af80cf0b8205dc79681bd1c9e109c1ee88270f1617941028235006a3b4a0dec70100ae1bfc79e8f230b2a2d7c06786e5037a3cdc0f08ed3007a440c40e8823104e206443a878b0c1a08141198ce51df6097438f8f3921ae018c14b86728e3f20647ed871d0ce211b42b48ce11cdd183679e81e11da600f488188270f16208c3da85950c1a07041038efb1d86055c75691691d21183679e81e122923b4a0f0c23510b906f638081770c9e3cb20bbc0cf0b82179402b87010dfe2d7c7918205046a3b4c672825d04d609a479b8e4f088a188c65b80c280af1bfc3808f3d1e4616545af8d751aee033c2e0840707fe3834796845f052e413c7378ead08ba12dc25d805f08b23ce428085e5040a08d41198ed31df600f486b87e91fe240941f2803500ae074c2118e4f04ba3a440bb80c2819f033c2cf859b0b421bfc380860d100240940de8f371dde3d3c0f08f84837b1c0437f85870b42167c0ba80cf0c1a2004812871f037a3b6238fc3ff10ad06f67918f5305c209ac0de460d81d2033c0ba85df0b3e168437f85c10e02413c364921313320ffc30688770f161c7a4ccc2970dca1de67918f531db23abc3bc8f028c1b033c0ba85a10e020ffc30687db0e3f1c7c42bc1b9040211743c6c6431de11c7e067859f0b36168437f87010dca3bbc5b682bd00ad19ce75e8ead03c23aa2306c17507fe206433985c10bbe03a482786c92426033c30687010e3d1de618382e106851c7e14b86430ef21c7c75d845d1d611de6785845d1e291c7e14b80630e3e0c1c838872188ba3ce238fcb73056e079a339c8190b82177c074904f0d92484c14b80cf0b3e166c2d085870dfe1c043728f371dde2e847898f851d720b842b1c6770ad2469a0f0c03d237d06e6135805681d3033c0ba85df0b3e166c2d085870dfe1c0437280e9037207847178dfb1c1a0cc601e848f05c2158c8df41e18e021bfc2c385a10b3e177c0ba80cf0b3603a470b81b9880e3b647a98f230dca00bc17081c11e221f6c3f08303103221d43398569052e459478191a71d5d03ae85581c081d303a471584071e9d03a637280e9080e3c8c7a98ed9052e00bc7578f1106060c1c8b28f0281d3181c3028dfb1c5e385c247805701ab00f45c940cf82ea177c2cf85a10b821c0406780d51fd6101ca588dfb0d92082491b807522690356067859f0b421c0406a821b1db103560dc80d50c0e181406781750bbe167c2d085870dfe170438083ff1736413c364921323f63b2414b8cdb08be11740f08e431cd23aa40318ef1006e0c1c14a85b907ca3f1c0f740d58bbe166c2d085c10e022e5c03391350d92413a067c1b902ea167c3808f23080e38340ba87010dfe166c2cf8f2307fe0f4c38885df0b42161c5af8f2d1da63cdc79e845f052e413c66d81a7007a18142ff86070e421c7c7378ead08ba1b2472783e500be023479c9165103a1de477d91770f1a03ac074829501aa1fcc06741b9857e06e43068a9a83c33b642478ef2837305d4306859b0dfe1c0490493e30e72147415f82bb179213345e541758c1a177c2cd85a10dfe1c040f0833118462e049278b6124124f8c39d91cb15ea2ff460d8bc71832040c0dc80a70c123a240ba8e40866307842ef859f0b361bfc38082bf171e48249f191cb170e2d645c286091741078638085c10dfe16842cd859f0bbe18345e981e1057e28aa0f0c5750b0e1aa45fe81e10d8630941988b3b192a226c3e3888d199e306c254811501f24aec57a4331827e0bc4a1b41e1933a2e045fe89990d52303419882c51e463cf479b8ed316be199430285ff1836306466a8521103a128c42b847f03c21b8c60e8efb1b960c5459d4bd397a6470460d8ba10c0e24e45e34bd3857a0afc49c8b58972b3abc1838f0296bf480c79e4b5da2864912584c53128224912436c35106a60a5c43e83228c1b21b438086ff0b0e16842cd859f0bbe2c245ae8b5f295e068c5668479172a1832436c7010dfe16842cd8b0916ba2d7ca57886d03462b32436c4cd098e2afc56391c10d9229e41988a8a8c1b) (q (ReplayFast.packedGroup 6 0x17be3238da08b6712ac6e14591846a08bc6a384db040a05542c88d471aca33fc2d9846d1b6616e40ab8ce30f6e12bc25990f31b6d16ce6a38d6519fe0c1c1b3836106460dac15085b31b66521c0ab8ce30bde16e43db84af21e517be27984f91b7615745f784bf098e2fb22d9c71b0e3213ac0d785c908ba1bbc2c28d991afe169c8868daf084a2fa22c8c28b0b21136e11a822f09b608142f788191aca351c2d9815519fd16ce031830721ae079c2c8c7971b65136e2f78819045e081433b88651fe2055426d85b5197e164403191a721ae32f42368d6c8b2333d465a85b31a161c6c27e836d09e613ac0d785cd21261bbc2d385ab19f2340c684859108be33f22d9c30903d20a2c2368d0689b705541178cf31a760d9c1b08323040a17bc33b8867203e44cc27984f909b617346aa84bf09660c2c60844db8b661c6c38c81af0dde161469f85ab1aa61bd426d8d550616194c89b44db8e321c5c37184af09b516ce38d87190e2e06bc2d785b30dde16146aa8d3f0b561b8c36d8d53095e1b9426dc48f09b517be431881d045e081433b85ee8ddf1c6c38c81af0b5a16122c8c591091e10941ee45ef846a08bc6a3871b06d613f41b684f306c213ac27c81af0ef235fc2f78db72126161c2d581c9094636d4247910307ba00dc2118ca3219a0a84662828917ed17be11a822f0ef235fc1e98d471aca081438d871906c20d9c0d786a90b760c2419286ef0b0a161c2d385ab1b5e36d437586530bde36cc3c58797851211b4662478b9a8e0c242dd8069040a07a43f688410d6a12bc85645ef851617bc3f346ef9a8e0c241b583610b921bba3bccd471aca1c6c1b584fd0e320db4279836109d60d9c0d785ad212616146db83250b920c24377c2a31b660a2c5f34677808a1c6c38c81af0b1a16b42c285c90c9a191c3288dc11fc236822c6c71b06d60d8438b858d0c8e35b432885c90c7a402c6b0458d8e3613f438c836d09e613ac0d78677212616142d785c90b1a191c6c3458d8b1a191c2ed86ef1ba11c7e3238dc08cef169c2d586770b6a19346a546778c9a43bc6e146739ad212ac6b0465b871a52b2306c067008a08bc04446018b5252aa2f6c1031541166623b860510e116563048607156915be24785950ced15ae2da85da8ad3504c43e45678c5a16da25dc3830c0e21c2224c7171d8906f6299887082eb17a40ba81bc88870e4c28e924a886b1f1c446886f1d99078619b933083b3105c81841c38b322eaa03bc0390b2e070a01ac26b043a15aa002c02d0dfe1c0437281e1040a00d400281d900ee08d41198f0b1e063c647648595091e00f48df904f0fc21f8c257901f104a13641f2854d204501de0f094330e021bfc016803503b201dc21a8205019e1704372845b080e38142b38c8b1c5e321c43e80751bf6123c22c84af0d761b2425b90cb007a46fc2c2850123521f84221901f09b2153423e4435840a3d4c7818e171daa117c76c8e7107bf00bc75087dd237d076637287010dfe00b40f0803503b200147a3820508be39c4030828907be385c14b8eaf060e2ecc0f3800322c50f7e7a982351db20b8410282971d5e117483c85b91ea1076614b86e50e0200b40f08035080e08140678435091e0f7c0d7823500ee37c422f856305aa0b8c6f5804f03b2117403183071bce16541e981db1c5a0a942dc82050512079c82d81a914aa1b1c9fd85ed0ade199453244358dca1c0437f802d03c200d4002840703b63db475e8e2f08be0c1c8278e7d08ba1b2414482a514a90f7e37287010dfe00b40f08035000a123c2ca8407040a0f7c01e82e1237e158c3ed87e11d62206443a845f0cee398c2b48ce087bf1b9438086ff005a078401a800503b634dc7548d35040237ec183845f08b6413c734845d0d9212dc1448459054a2fac28084570a324f02002c20508e201dc11a8233209e0a5c25783df07fe3d4c76c87791d5e1ffc183806322aa001478843df87fe3c0a01ac1e1005a1bfc380803507be10d422482970975159e11a82311c0912ee25d82331aae125225dc40d1c0a43fc2304449840a3db478582331daa3884a4c8201052e46fc3068af90fc510d61ef803503c21bfc380865b086a11246d48d35081a08d464344498e021bfc01a83df0cb610d414b860d03c2081401680cf0b821b942b3840d040206bc8e390290916158c1718e9b093212ec1fe806f089211a47398f69176616e400187808acf0f7c24a87010dfe00d432d8435052e18340f08205005a1b947108dfb238e122c2b182e31bd612642b344bb8d7612ec30085848acf125422484690c9238b22b1c30706861ffc2b188190acd196e7b68dd7081a12547174435805a1c0401a83df052e183418381e1040a033c37282e10b2e10d41fa848b0686158e40087ff216a20642b1460d9d62343420684951be1180620c8ba8886b00a478843df806a00b406786ff0b821c041ac87190e36376c6d58585081a06bc0d892f3191634dc6ac904f052e0b843648d0f060e25aa01ac0cf0b821c048d6845f086a00d41b083590e320dac38d8cd308ba1614a218dd5035e06c421f82811a6e35641558dc904de0a544994035886a117c14b91ad005a1c0401a8d0d19a210f42308d570c020f7c643460180562eca21ec0510877011c0ac40358876118401a443b892a0a5c87f443588be0a5c8d686ff0e02) (ReplayFast.packedGroup 6 0x2a9c38685a315e92dee0188d371aee086c1ac871506ce08cc067859d257e2e3c5c68ddb0cd22daa494c1b110ea161c0188d371aee086c14b8ddf0de224a4119859d0e0e2e32494cd771bbe00c469b821b1b763adc43290251dbe0544676429f82aa343c0318d77060e0d841b381db06461c6c38c8b7b103a173414f8005019e26142c2429f83b600c469b8d7704361c6c6dd82390e1a0a7c49491011b292dee68781db006234dc6bb821b09e613e46ef84bf096640fc11c8b7a9bab15c436c4dd186c20d9c3548325210d372e13f827b01264062035c3bb049e0b1c7d9908102ce526c33d802700d64d426d9c3b92605369e1b1835505ed03a62f485c101d217926d0c6230b4a113a6c7cb5b010535eea168d9e9aeb044c91c4d738d1a4a0a6abc37703c1355629f874e8f170ddc3c54d4f8ece1e526a5c3b32371350e2988cf68acf0ebc2b34cb5877232d26a0cf8905163c5a69fc75d1db934f63b38b60910f475c10582251e1d087e443821b043e081c77c4d3b875e431269ad1172029342e7af86471ead341e0188d1b091e34ca682cdd50c86372266ac36b19a9340ea34820099fb0e9490c4cf986b20dac018827899e70e1c8a94ce584d6390a670d3ed24bd336e1dc93ae99ab00c413d4cd3a5124a1a0b5c0f9013e05aa668c393249133361c0826d02dd32fe018836b06b209ea65ac38d258d2e961bc8d44909f11dc5d248339066213a657d431109932b61cb8ff298fb0f141544c719f3a3542612d29f0645308e356846a983b00c48c84c1b8d1a1d9c65b4c19877a34f2608c1151d0d30367d592b697db0e945f64bfd873205e25fbc38724652fce3468bef87260bea5f6c37326d24db25f5c2c506661abc18a4be99f7a05b25f3c2c707660c8a5e9c1c505f92f2e1c383b907a12f260e2808897671a4c6a04bab8ece4eb20ebc23503ad2e8628e853f0eb6157a5c9c6a50e192df61da909896e70ed47ec4299877e0a620e1c03d03851f4629983a90fa11bd637a92ba93330b1c1c7923890cf522c66f486387124e923f0c1ab035a1e0a3eec38f0cf11e6628b880f10fd1e2e1d283ca8deb3f4c43f46ef8cc603e4833465b8bfa164e04f881e806b164c01a45ef8be217d4153456f8ae215e431040eb8b2e00f4075856e8b5f1a648de45518706181c284872889bf129490e84a689371bd478843c9887e168c1f7849b092e1cb4819861d0c4615442fa854705060e2464f43478be24dc430e407d8a3a196a01bc5cd220100c60d787190e3600c401b85ad231e0b541e487dd0fc2358403e848b0f3236641a390a70bdd0d1e38d84fd06da13cc2758d43212a424c638885b1b4d01f63ee83c900fa1e646cc407d8fba0f2401b86ef00fa17246d0407d87921f746b080310fc200dc37785af231e0b542d6878b0e2a1c5c314822900fa219c81c901f068e137c1e3854d0ee636aa3f0c3c90fba00dc3778d610de21be46d385c11b311f7601887dd006d1c7e6bb86f91b7516361c28fbf10fd113610982291a750f2601b86510fc100de1e4864f006d0f261e487991b5e194401b43c9806e11c42268b72806f00dc1e48799133231d21e4c799006e2df43c5803106d60d842c68b930792351a2c6c79904222e846a34037806e2df22c4c6f30df235ba01bc64d0f1600c438d8719035e1e642c68d7f1b5e21742d38ca310ea161401b8d470b5e17246d9828b0b12084402e91b48b1b1174018836b06c216345c98031042608aca158c648b1b1e2c0d788630e3e169c43a858c90c7218c40c81af0c8e37042d388751a9e32fc22f8ccc974300c45cdc36b06c22e4e80587b096fb1c6c38a844d17261e645be4b978c9e36ba5c9d3bb1b392df63268d9896e71c6c38a93ba96db055c6714b5f8e2a1c5c3b64af9971e2e1c3378b6a95eb19346e4444d806213f4275844f10ba113241fc307144d1e2e3c5883f133300c4a15478b8f161e642088d7f0fc31e6401887e11975215e1848b7c907f1e2c63686ef0b9231f43cc8c750c8a31c401887dd997616b41b58359107e442c13f478b880a00c43cc84070b1350ac63a44db87fe3662018c4db0fba08c401885d10dde1624202840718e9162663684111afd00c610287dd0462162442b81af10ea169c2d580310f151fb622e8dcc806300c46cc864d1b3900c6018864d0fd900c60188db517e6440a3c5c9990fba08c40d78d7f10ea169c3c549998fba06bc2d688758e361c64a3f48578c9e19443ee82310e3236bc32485a721b636ca2c4c7dd0462136c38d8719035e31d42e885850b4e193463c407d8e361c542c486510c8e368403e8dc090831c6438b88278b9e1b6240ec7190e2e4b823ffc40b18e11fb622e871e8fcf11746c343c980ba117422f8db3198a16e486b87ef0f0243d41e447e18dde17246d987e1194609dc3218dae8fc31bbc2e48db306d60d6404f827f107e19246cc47dd89b608fc3ccc1af0f311ede38b876d0f4b068c3b747998b421e5e38d871926b519de2e1823e8b231ac46b98d55060e342a26dc71b09fa0db427984eb035e136c2c886770b9a424c37785a7080a1e2e3268d828cef08bc0aa859109b6011410284f309f206bc03484bf215a19dc20585ee8ef310142058d7a8cef01a427984f9097e0ff42b885af06d613f41b3845f02ae03dc013809d221610146c78cf91a7e357466e84b30f6d)))) (q (q (ReplayFast.packedGroup 6 0xd842088c6105c203dc14b832318ba0c1c5b4407f80f2174c018815b047a11341ac84eb0e2a1c5c1b384f9125a24c45c78b9103362e3414f82f90b161c245b586a90e3e0dfc03f8af90cca19bc251815316b2100c17081ed1a2614d4298856b2042135a201c0311a2e09ac3288d691ac2091e21f91d083db00c438782e105b231346308d130b6a01742b5864703da21943a283ab10b22284123880c80ff162c22680311ade32046998d53005e15ac71f807e853f01e42e9803102b608f438b844d17220d9c1b0803503362e3437e832516ea0eac3318715053e1dcc5c0840302a60af45ac44038e2a2e3c1bc8717172200d427e855d080642dc0cc8b0688073b34975872515be2e142fe9448853f1c5c5c88715171e01e401a83590ed62e2c284829f0aa21c8c5ac85fd19a90a7e298888b1126225c41a87490c8a153a0cdc0790ba600c40ad823d0e2e11345c88715171e00d437286ed0b12198c3b7876d0342066c56f8b071d9a3f3c64a415b80f2056c01885d304720886023918482b70d841b3803500f2055419180310ba608e422682210806056c14f44038dfa207214fc71717220d841b3832316ea13cc27c84bf0b222e22110c36106ce01e40aa83230062174c11c844d06b213ac38a84f905f2128c1108b7515f235bc6a983071a11088603c815b8ef2117425541238816367207bcc8500623184634836106ce31941928209093901e603c80f70e2a1c6401a829f080600c438d836b06b2163c11087ff0b3e166c13d84f909d6128c01887150f6e048c26d815b1a66346c2038af889b713e427584a30e2a35bc26d8af882b7056c1358d831b86101c81d415b96b22d5c17084071b15048e3db803118d231840ad812319011ede01887b718d2086c63047ff8e321c6c11087970afa17923dbc031043a089c68b4221a86608822c7c7150f6e00d226dcd5d080e31a214fc0310e361c641ac836705f24afc381829f0b0a171411b85e8853f15f4a4440f780f200d4279836106ce13e40aa8157053e010441d832301ee12fc82744038e064caa14fc03106ce0d6417b80350e360dac27e84eb0e2a1c5c27c827909b603ac14f8403214a12942c7859d0e3e2eec5df83db1b16124c66e471f80621c7a2c7c7150e36136c2c7471f8e3e345c69982e319ad163e38a871900620d9c1ac82f709f213ac25286a50b1e341c38f8bbb17860f6c3028d828e3f425c17082e519b1163e49e879689b7166c30f440389d613e427984fd203a0dac1ac803104f20d9c17b80350e2a1c5c075829f214a2f5c5de8ae1094a4e045ea429f88aa114c2cf804707ea157495984a6844317748b840f78e020a7a03cc03500620d641b3807904424dec11c80670806136c17b80311a4a0dac1ac836709f205540438cff01ee009c2c78ca304f209a451e458f8116338c0188d25034e024c662805f231235fc0a990c91b5e09ac51e44db82ae01e2201c0790062349426d8d64844301e40188d251aca086c110840309b62daa201c40300f1088603c80311a4a3594201822109b70b7c5b6440380620d641b3920c844300c46928d6504361c641b0871706ce163c6bf822108060a5c2e683230db61bf46bf84eb09f236d4251848f16dd100e6a38d6506c20d9c6db8325093908865cd84da80f300c46928d6504360d641b38c75048200bc03c82f91b6a0b848df8b6b0fb62064110858f1afe100c5cd8d988b1f00c4692815316ae09ac134858e844331d40188d251aca086c6a3805d215e08846db40798062090463a8d251aca086c03c8d99081a1c7c6a382211ba236da38fc92f10ea168c5cb40798062090463a836106ce01e45cd8221064901e6018824118ea45941108d471b6e31d402e80311a4a359410d90af0fde43d401780788443351c0188d25005e3594110871906c21c5c1b382970b9a33fc19183070db61b9437e8f111b69163e65190c91b5d12ae323864d1b8210142558d868b1700c42c7858b1a65126e20887fe82b700c4630826b18f103ae018815b01d634a20adc26b04d2329a0a9c03106d60d6413c90c919a903ae1368c9680b716a443a4035806234dc6bb81531916088401a849b01d636ec2c7871f103a0a5c687841100b6056c6ac8241161d1c7e0758ddf0e1603ac01a815300621c7c12091648e3f126c6bb80311a6e322c1108d59047a215a075c035093635dc0188d3702a6322c110835906ce1c7c6ef89291bb60be438382e10ca625ec42d80eb1ab236542cf8874925316743cb871f1bbe054c6458d77006a126c0188d3703623564184885b130a0b7c2038ced2326365238fc0351aee00c469b871b0e320d641b385c1053e033c37f80050b0a376c17c82e112e1126e6bb86e50e3e0a7c3788dde806b054c6458af51b7624a40d88875006234dc6bb802f04420c0c24d8ddb0b52365420485a31b9221f40a38d0f00b600d257ac929036221d46bb80311a6e054c6458221005e16742cf8ddb1b2a46fc3f18825198d24a61b08367064a0a5c191415380d2054a14fc7190e2e49f20a9c29f1ab224a45bd8af51aee377c37884f910fa13cc25f81b110ea00c469b821b06b20d9c119859d257e054c383817716e12dee14f8d5912522dec11980050bd12dee14f8d5912522bd66dd840b080a36ac6ca845d09563412494c1b110ea21f427984f9125212fc5bd8dbb0e3e) (q (ReplayFast.packedGroup 6 0x6c40d7823d0aa61bfc9134437865e22ea160c2c1086e22da2a9c7650a3a16042bb81b1035e08f437f873917e2188221bc1a3036206d40d788c1065e0cec45d8c2511550b0645b802500321d941a880fd024a14748b3876506a203f42c18025104a122428e8ff306be1c542c08577003206cc0d780230aa6140421b80bf058120963b2851d06a203f40d8853b0abe068c42b885b0f8a3e74412485b90b60cbc47c93351315216e47d9335134520960d8885703460e742bb8019104a22ec19788fb1356268c29c8103030a0c1c5f883f51d16267c1ed899a90af051c89048258d82117427048238eca14748b347ff8a864ec23f6c1610e2a0e647e547e7924a3e444ec47df8eea3fca3dbc9450f3f24d433489468f0f1c042f147798daa21e23a7c32f27bd1d1636884e08e47021c0e382368b2b1a648ca42ed83e240f213bcacb159e1ab454341738b2a29143028a4e809309dca4d83b5049e0e1c1b2804902e60bda13bc035076a093c1c38fcb1f620bb413b8722881f0e14299859884ef0ed41c383d100920bb413b82fd0e5a093c6e385a3006a3ec4392840f2102255c05c92cb0c3a15e4a2e91c91a45103e049827705fa168c396824f0be2103ca058ee88e4b0a9c86d82a08e473e640e8804b18ad0bb601a8fb3076a3ec412783871f7609e40e782ed2232036c97b470f8c361db2176c387049e09e41da80352336169c6e38fcb25fe431c0368b728093093c01a8387076a01247f7949b06dd01261da824f00923e641c3803505da0dbc0b9cb5b00de01d41504049806a17f401d8fb3076a05cc12780490ae2186487c82a10e1e1be489a470f8092166c0ab8d2284531c3c3918229044e37da391c70f1d9e08ac6f9470f84361e1a024c3b5006a17f401d8fb1070e3f2c0248c568df3006c00980be8dcf1f7c0c246df976640a48e046738c3635aa2edc2572945171e295810702f116d62ce8ff88b6718ec86345b188021d4a2c8c6d10d9616122c7c52729421c540b1854903b2120420b846f0b1e0f8424b87408b1f105c23783e125c5162e20b83990c36347405d8c731fd1162630d8d628ad71b0433e849f09c113f612780af01b64972279c37717d21e2a270c5430e9d091e28e853b0abe482434594ab048e47f226dc7c7111a4aec7db872689ab1d6c1c9873c895714fc28e875308021d5224fc6350dcd0176017820b00ba2ebc3cf427584e209d41b7449d8b8219742c2449ba37e194c3ed91330d69113639e84e509da1d4c7e5831e88070e5c9df93e31fe618442c244018b8e13847f943e38d8631ea1f0c5f10b9216121e4c89b113e1f1c3eb818705c34aec200885e833714e40cd429f8f8a222c0f641d78a2e4b5c0eb858c83db217c43f81d7813e17f4424419b87623e7444b88bd0e9203243148c7682b70d9c38a835900620bdc35241538a8e1074317846e82471b7c88486d881ef16a43a040eb808e01a41fe909508ae0fca03fc04f093d01e602281d680b7011c1f8403580b600d403f80790ba60814946806722f5016e01a807f036221d42d4805b00f21624018836706b20be42e980eb0e12300c38f84f910fa13cc0a884be81d701e401a807f036221d42d4858900620d9c1ac82f90b4a21f402d84f30e2a1c5c27c829701d630146018c070d9234841788d15165a2eec65583831116182c5ff83e71b5a3002075c297036221d42d485a501d603dc43490f5024634241708cf482471c7c091815305c2055c64041538e3e055c6344123805e450207bc1b110ea161c2ed85b103360b843268d6881d700c43268d28806b01e401880350c8e1944696845d040100d603f80790e361c5c01a80eb0c8e4b246b640eb86d60d8480586511ac100d603f887d0ba2016c0d880790ba600c438d84f306c21c5438b84f90df2088c01a824122ca1ec45c78b91171a4a643648b070e1232ac69c932911162dac6678b86806b01e411186f900fe06c443a858710fa016c01a803106d60d6438a8717024603dc01e815b03821f8c812882510ca0f8483d84230b62066c2d1815304f61a445e8876f0eda03ac0d080c283373734328845d1b49056e03c822300b601fc0d888750df2048c07b918110fa00d416a815302ae33aa0a9c03d0df212bc2c387150e2e054c313848b07c6208c80f84d50a9a1db20a9c6fd09f213cc0f540f780620dac1ac8d8b0b46066c135827b17a21a445dd82df01ed048e018835909d60d9c27c866305c239dc17c84a31802124c07bc15719b9016e03c805b0ef211742088405095631b202dc07900fe06c443a85a500b619346e0845d0245016e0d888750b4a21f42e880f700b6198c2c4803106ce0d6417c85d306d60d8431f8d2902460b8422f8b9b201633248ba828d068a2f8a07bc05b0cc616242e9803106d60d841b38d1703da102c20285d110fa35846ae815308ba117c5cd900b0ce609ac6b68cbd22ea0a341a28bb880b7104402d81b10816101407b863f02b621d40cdc5a90b46360a0adcda50b66362a07bc405081606c443a80f70b521fb46d240f78fce1de202dc1b11902101402d8c6c80ff01e42e9803500620dac1b6835906ce11340ad823d00fe126c0cd81ed01ee10446308c81080a31b42d491930792442c17b8c5918f2314c14082df04de2d5a0f6c41118d1066e2088c6481ef00c41b383590cc60be42e9823d089a) (ReplayFast.packedGroup 6 0x92192c3770a2a05b2148c1b5035e0e3c17b42678362215c0d881b504ce1b0c1df832484cf23dc45188b7017a0ddc2a98d8104ce249414883cb243e1f4c21b4291969e142c1bb81af1022204c40b8f9d0f8e223441a87e71f263ebc2a7812701f211c44324267916e228c47b85531b022d3c388837702ba06c40d981b5035e51bc3a486a9120a20444098f9d0f8e223490f8f9310be3ebca0b887f05ba027c4038267064a0ca443a8ebf06a2049c13c82911f222c4a482cd810e92142c1bb83cb243e2134324854e92070f14480c6c11dc623e62368db091ef06c40da8b668b07198c2c148f5a4ca157a479c51109e502f605e857d0aee06c40d78edb0bc6087c45548f18ebe0aa211ec38f11e102f645188e7047a23c41c780bc91e306d40d788e385f21bbc17b48d390223e7444b87b6918f0de46c28726915b204c0f0485b8a12210e1bc833d181a210a3e6d2e507951ede45e931524bd1e7e0cd88108d3f14ec2af458381f252aa1e7c5310e910ab63ad8cb6851700d422b425f8a562ff20dec6750f1505de01280c5918202f615e88ac80fb0e0c2cc4025836a06bc05e8351004a0bdc03e80bd076a0ab4455407d82ae50ca012c0bd076a0ecc01283cf126d009603e871d004a02f41da83b3077216042be85770b0618f40bb86db0d3e03142c085770e3a187c0de893312ca181c61141bd8362350435682b1128905de0bb815f00fa009405e83b507660ee41ce823d037a14e412f82b1126a250c1bf8cf70a1247d212fc0bd076a24cc4b1895903bb0e0c303847910e106f64ec8981037a252a0bbc0bd076e229a03ec0bd076e229c05e83b5077201f4062c79f129501f605e853902be0ecc1dc857d0b0606bc03e86db116e22ec471825f115901f603e80bd0766067445b88bb017a0e7447388ad27a205dc469407d817a0ed44584025804a239c05e83b911da02f41da88b100fa077405e83b5076e06c4062925f276e09b6146828b1cd5031603e88b70e2202f41d988bb1136057c05e839d058a4f14456407d80fa009405e83b507660ee41db890b124a24342988909124a241c2c0857d0aee187c31e80c50c5a181c6de41dd879a02f20dec3830e22265c4b482c50aa2091484640c5858a0e0c69d407d80fa08f446f40258cc601f43b38cb70032008c05e83510e7a149c062802527a204941da83b307720edc1ce88ad037a26044cb892512d226f448189c906f60b140af824523c6029c08187c51922201a0dec0250032049445b871306f606f448a8919121a242447891e3058a091496e41bd86f61c4c0af81bd1202257c4c589b7048a1f320dec15f06f61c4c0d781bd12a6261c47c824523c6029c08187c523ce38d20dec15f06f61c4c0d782c502ee23d44ae93350206029c3e293551c6905de162815f06f61c4c12288070f8a4cd4451407d8cc602f41da83b307720e742be8577036206bc0de807d02ee252c49a8945126e24cc4a1853103ba3b6c4934177837a160c05e83b9076615f436d83b502ee0ac44b24177876e0ee41d983b50cc601f40bb826d0f3f0ac44b4426d84da0f3e158895284db14c40d786ad04da0ccc6b8825e84db0ac44a7425f8d5a0dec199925704be3b420bbc9d9123a263c4b1817712f106f605e83b507660ee41db87b704da51040de826d0bfa0ee41d983b5076e0e0c3cf885b079e19a44c0853923d6226c446872910fe142447b81a1121d0f3e3cf815f10b60e0c463897b079e277a136c58307720ecc2be86db076a0edc47983830f3e216c303815f08d609b44bd89df12ca0b1429c8d3a91e70ac44b3485b932219a44b5479f923e19a448543cf92ca0914388839d06c20d7c33482c5101a228463f8457139909b633489810d5a25aa0dec9e313b625f4491899312ce05de1bd815f0a72091492b40bd806a06cc0da80bd071a241205ec1bd0bfa246c13689470c0a24ec4a3838b11e6145c1c3893506ae06bc1e780bd02ee251411e89432702216c49e884d0a42414422b8471127e14bc2a74177928e0e1c2bb85830dca1e7c34f8387126a0e2c47981af079e419c79e8ef301f205da136c91b079e0e2c0de80bd035e09b467240bd8032008c05e491b836606d4482c91b06dd231e46389db12fa19ac4e248c7918e25d4333897a837b00ec0de8fca918f19a433789c2837b0e2c1c383710aee160c1e788c7037a1a7a463c8a3037a239c0d788ad120a4a9c1348ef2837b239c11e819711be231c45384790379246e00c801f0046058405e8082922306cc0da838928a2513c1b7490f93aa25e433489d6920b238c4738669116d236630d839728a1223e1f984a490eb06c40da888e886f0e8c0d881b5116e0cbc45d885711b214dc0c2812706460ca41df86a9192a23b211ec1a3047a239c4608875116e0dfc0d881b5035e067c45182bd057e0adc45688ab11624214a19881302aa4adc86f843691f70cbc842933290eb066445348698f8e22340f64865a0a6056242dc88d0f8e0dfc90f933a904b00d40ec455387460e94492423d833e1d940cc823d116e16042be8577003200942c188a317e22334a2188c70aa60494469810307b63a3a2a9c5810aee03f490483970c410b061cb8278847b22dc3b281b1058208f41a880fd1232068c487832f121a215c48d84c3122108f60d1890f065e0cec4868905036a06c4192832302aa))) (q (ReplayFast.packedGroup 6 0x21cc2c8892b06ae3f524a8c95512c24b7c4a84b918d3234725c7c04d1f4d2e365b78b8b896632525c4c4170a36058c29e82f101c631dc31c948509722e1e01a850096b71d943ca48ff833223940cf88ff11522d5c1d1815f0a3611ec5f88b590eca23bc47485390a2e2d6a47fc8ff085a245a5c2c3f311a52e061f883ef002651da5bdc3ef285e16a439c47b38f6604ca47fc19f11fd2dd61e983d516e92dae4e9897717c2273a47fc80f084610b2407c199115110b640788cf085a2d5a459c811270910b647488b311de1c4c29c842c91671d6c459482f86be0d5c00f442d8a2a057c1eb83d5101620a444f882f085a497c47748fd8786007a407cb6b06f20f4c1ea879911fa23fc6a2860508ea203a3ccc7990c0a233a3ccc8c9119e0f4c1ea84750f312dd61bc85130c0a203c6a24b71866e2182216c3d307aa190c324842c9283337c4a04b6f82be0f5c1ea84e30fb206125b6c379256d22ce7fe82b711652dae28b851311fd2da6302887e96b71c441eb83d5101648b444f86430e912d6629f875f0abd2d5e0cf88a4969f0e1c85440eb8b9a03aa5a5c2c725de1b1c8dc419392a6064a17fd31f0d320bfa10acf331c4a08547874b0f877607c4151836322512c1e7ce8897086d2be61638bee95eb0714905401987ee14940b083f9006a460c20e841f003120261ea83d7101121c61c2887095bf183c25e49e39876133462149df80de40fa4edc51d0e81276610490ae927317740e28f990fda24e412986810979275e21f942e93ab0eec93749cd874a0de428483cb0de21bdc8fa946e9393153c298853316aa133c5a5426d87720e34293826c938b34743b949c386b63f324ded4650c8621c24dbc75f1aa90a26321946483cf0a2403081e683830b940e049ab8ca61ba489b41c1a39e07024d1c5c10e0217821f6c5a30be612f200cc01907d9248e00c892284db006413644ab803212aa2a9c0190aa515de00c85768afb00642be458f8032163a1f0c01907c1127e00c849e8b2300642c8440180321002201c019080515ae00c856a803f006400f406b803201aa4cfc0191b95266e00c8d7a806f006401b49978032315a4c9c01926cd1e5e00c879693230064700498f803250924c5c019283d261e00c93f0821b0064086498580324fca4c0c01927e925f600c932892f70064849497980324eca402c0191009219600c886492eb00649da497180323b8245dc019117522ae00c88aa92d7006497f49698032367a4b3c0192681259600c92c2914f006445349638032494a4afc019253516c600c85b092bb0064841495980323ee24a9c0191f05253e00c91c2929700646cd49478032418218fc019063d1b1e00c86c6928b006465849438032320a49fc019200d24f600c92909277006491f49378032440239fc01920d5161600c873e897b00642c240278032009a24dc6eb0935089624980390979082e76382251e1a082c7114225844a0834701493587261a8a27ac35f09ea1d52204d28719a63d742048e20926718142c6493184123c3a497cf331df60834769492d9bca09bc7154887910e475c76482191dd524a61c79108924f0f0405e4925839234521f6d329124905fe5d483ed02fd249629290091f45248e3b3838d1dc10c76293874080cf019c02285ab18390c5e18e831706dd247e02f808d20f92476396826092370b3493349198b86115ca42491588ae21f225ec0e709791af635e82cf064d244624081d8921f033c99b490d82c2150c23f913f1631242e38380050e1924261cc9466920f0e942989390920b150c360875907861d4a47dc10309e5237e2a188de91cf212c44588e691ef42dc8e648ed8fa63e74446884b11cf4f2c327854e91630eec458415b8e32056a13ac03104e901fe018807e91bf051c9d4469f806233ea24ec5190d3d06d60da849c91b30ecc81e48d38a3247f22d7c3930b5d233629394a080ef0b9403b458186ba16021f1c75f07c501e62d080789183184c6c641e38352078a45dc5cf1bb922de1c88eec91634c1c94948ab877634e2453c541241d228e1e192ae90eb0d949384865877e4eaa40bc59b27851fb62cd94228fcf0e5c90d45b1877e4b122c0c36b1f5115f62a190570bb616422bbc5430b221d4a2a9c54309570e341dc826c85530b3c330426d8eba16c469f423d8eb203f20d9d34b102106c63458399022a41b425490c904bd06be2848a3683230ee43b082a882ef470465d8bb2803f1d6c255401982ee16042be81b1036606d400c8191071251442fe803b047a06bc05e863d079a22c400f826784da39ec1448f14835f06740d7423d836606d438b83b906dd06be47381b3035e0e2413c809f28a217f440f88a28323006446082b7116102f638a9338803300644608177006a064200cc01902ed008e1e1836e80330afc01183c70032239c05e88a30afa15dc0d881af047a22dc14888ab11be22ec1338eda85230ddc47d4023836606bc1ca82790176154c1b98023116e44e41484553836606bc1ca8279017651442c08577036218743f688cd033e06541ce83bb0786237c45388bb11da14c42a98ca518d6212a2a9c8d3256d10de64c88bc8583145496b4191876a244200fc01f0046064407240c58a22040c19e84f2804b213465240198032008c01280c511b202fa012c1b3035e009416080c4804b06cc0d7838d04f2) (q (ReplayFast.packedGroup 6 0x238428585331012009203dc12111c2142c29983d507ae057427187cf02de027ca3a8809109a153c238880b1126001c821807b10fe32944dd407b82422384285853307aa0f5c0ae84e30f9e05bc404884d0a9e10a4467400b800e2384299800d0242142c0ae83d707aa2794388838512aa138c405880901f21f3c449884d02de3b34394854f013e4784331886f0bfa11c44df91d51395001e03d83d308fe148c003800b0a86003c94e84ef0e7a1a0c1f084e10e8a13d2277c54306a20d5c3aa92970aed003e2a1847f0a461c5439c8ff30d2a0d441ab85770bee1d52005c00711c20034007800b13c1003e00683d327a203f44d683971299001e00385648017134c4da40078ada0e8c03d83d309de19040038f9d10224dac0f088df0015001e47085330242142c32080070a9e11c403d854307460f4c23f85231f22061c09380c9107a1d3436586d50ce2003c9b5467188fe148c09088e10a16002c6ab800f90261f1c0b680f9094e1a54453400b8a4616544b6400787460f4c245807b095e0484470850b001e002c003884b109a21547ce87c70f263e440b6936b03c21ecc08246418eb223922b6c00d17c615b44d3875d13c115b603d83d30a46238426985650aa626722b2c00d11dd13be291800d02420ddc1be84ef0eba16544c144ef8a4616544b7424d849a1eb2216c5a907dd0f4e03d817b024205a421681a507a6064463243d3801a23844e584cd136903463468af880f72384600807b01a223844e784c7136101ee4708533001a0484285815d07ae0f5403d84e30f9e0a4c4e984c713690a4e3458523024223842858759047a48241a8837102da03e425484a70b4a13bc3a987550be20c7a03dc0d111c20a4c263800d136a1a2c24587150e3a15b41e9800b000e15943ac823d2412364c6278dd906a60d442d2867120ba21dc1f087a10ea201ec0758c8885271a2c00683d313a61d6411e92091b260d4c1a885a520ba258a068cc0d11c1003609088e10a160574007800d00160f5c1ea87130a624a54630889b0fa6230c32088b91226248492f8b8d076222f49908c95024e1aa44a489cf23d2263409983b30b5e0c9c3de897705861ebc1be880d052603424a4c3d707aa238409092951136248464a86a90fa64c84093925f0a62142c426854f117a03243148c049243230c0cb88a89227230c49081971225248632088e10a62048428583d707aa4a54426854f08e21c4c0ae880b11261f4c44d925f117a4c8464a86290192049c35489af171a301c4a489ce92271904470892109a6244a4a4c6e91d99245e92f88bd264232543148c688c83190445cc8b911c1190646188e10a62048428583d707aa4a54426854f08e21c4c0ae880b112631843e793d1129205b40b780f9013e23a4766872923c2198c2fe94750c82410c48b4641824205741ea83d711c2142c29887131016224c4a488c327a223a43949295109a153c44d864124bd252646193d1024223841eb83d50a624a5444d834906fa0e141c0874712fe252435491c1176641040e28cca98d3032409386a9135d230e46188e10a62048428583d707aa4a54426854f11360e94324874898cb238446a84cf11c9318609088e10a1605741eb83d50e2614c42714941824225044dc4c5d8d8a1aec25e4c5988fe4f324aac12102ba0f5c1ea895498af0ddc09885370dcd25ee231897a928f12147ba44f58e2e1d5427a8351128e14042f98ff298a70b1419993b8989b185c3a04c4382821ffa61dc3e707d2309624f895f052e36c2611c6e90e4d23fe29088fe824304844704c1d810e0a6c042802691f31b04452c8f9088d048609088a4980b11c44d7c4f11a31239e0cb87728243048445cc8d5099a23222e3c39904be171c08880268ad7051405b815104bd02de05880b7004d03be2ce859b121103062a3852b0e2a05843ac8985196e493c42884030cfa1a241f6856b0a021224010801701de030412f412191ce04840d888e88243239c09088b393ba134c4d9412191ca239c60e81210e2a30140b084d3033a0654454815f1166115c4d748b38a621c4c1eb83d50a0e20a446188b3117130166028c1d91ca303626488da980f274426489dc980b2c6482685a9022a301c26989dd180a2782603cb19209a16a408a89b3136a301612f890d28f52ef63e98d5091cf06745de88c30a661c44284815f07aa0f5c41488e6971b0f5c1ea815f23e20ec45c64c0191b6130446a490d8e2a243408a825e97fb0cdc19e899525be25fa090c52b08fe1a6409084a697df14ac5cd4be993a206444d44b7588ee2dd24a6c2bd12992f8e3b3875913592f461bc81e097870f147714bbd832a22a2470c42d11c12ee60ec848312b12ebe29184aa84db151c1364b9b8a8e12aa5cbc047245d2d5e3ad8ffc885b068c21688c292ab4aec28b90fc922f065c48b480fa5161782216c42d1191160e44687c72576160c766442d885a203a4a8c53b107924ae163912891ff105c8c1847f02ce05941fc88af927e009c1f484a48f33066c14f442d96ae05a42168799115e11ec28d88ff11aa23a45d088ef0336132c40888db270a165445c48af89a223fa3ccc8af17e21e62457c3a30a2e0af438e871111fe00d40af86e5078e0f5c1ea855b0ede1e640eb829f066e0cf41a088290a6e0adc4a888af082e18ec43c8c771182173403783fd0ef2) (ReplayFast.packedGroup 6 0x159454a426d87aa27ec524807b0b0a2b0c299837104da2aba1eaca4907aa10ce15e8a9487ab27ec5248ac700f60f545248ac710ce2abc03d85331586146c219847b0c5e181c40f809f27aa21221eac2b114be0e2c56187631ff90e2e1eb84ba86f714ac30d8d1d082e162c05d8e87094211521a4c007070a145c95d816f1a8a0c36073803323550a4e1d8871302be3e7444b830d100d09361c3810f858e324c005407b80f6297c126807b14be043c090c2b71529043e0908a7300f6297c5648b0710961f1429c83b102be043c56392630c5a226c44f91270fae049c45e828701220e245648713266a0df455c878327a20b0c1628a850766454c19383230ed2173c36c8ac30caa329468e8aae821f0484539807b14be2b24583888b07621c4c0af8ccf06fe2ae415a92630c5a3514518889b113e449c55787d7024e22f406482870f060b0c162936f150a27ec1d9811f01763a1c191810f03ee009c859925c824301ec52f8121049b0ac4524412180f6297c5648b07109614e409082b5056e28c454a81c5049a2b140d18ac3194a133c149424d8d1a1d9c5d3412180f6297c5648ac7056a498c15b8a3111362a540e29085012306744fd407b959202440908a7300f629241bd82bd05762a541ea8a3080f70484539824d0ada138403d4121849a048425a8a48824309340248a95057e0484518409195920934563809114920e0c1a48a73057a0aec54a8a3107160ed49368a8524424af4562888b0f9215443b58ac2896b0af40ce8a948693093429c819d152a0ae45188349158a15dc4958a848693067454a8391070624ac54290b70c16067c0898aaf158646c4294906f282e05e4331899719d102465638ac9049a0d24539837f096a2a5427a8091065e2a1225ac24f076a445c4458d45155e12d40d08509158513d612783b107764e6488b8a3110220cec1e543498a72012454a8349158a15dc542939909e915de1bc91eb1f2e07821a4c049152a0de4126824f259a0e540b0894f150a42dc0cf81131586428c28494170e52198c2fe8ce9132e3f22126c349152a15941268a73069215b654a8091057e0cbc5189399150909361a48a95049a159615e8a48849b0d2454a89fb049a13d615f8a3087ab0ed49368bab07a90d264fd8349158e0e341da83d10ed21d9c56183d387a62b12271c5170f8a222c666887e869311349a48a49050a235c1a444e1876a14e41278673222e2abc4258ca4896b0ed41278d6b222e17f4978444d83462b0a1ebc47915450f56562922115090f4e2698aa286e332bc6524349800e142c1c085510c0e222c449881f1f3a1e440519321117a05b4073891e85272abc5c88ab8849b0e3c1279399038a3eec5428d15013e17f440f8ac70c362abc0e880491529074628a83b105824c8ca294091850a0e8c15f82bd146229249cc824f150a024453981c51f76027c0e8838f1a2a27ec2fe82c10b1a2abc30d8ac683a30af452482bf14620a149cc8a85012229cc090c395038a345412792cd1f76044c17e82f706b60b2416585a31f36436c4ab40918a721c4c1d1815f06e60b1498592b70dce18ac408812d1f3a201c45e8091049901ee0d08ac2801b001c334805f1f82419c44980e701fe1e44099885f20d21eea005c7d31136325499086a9024e352a003c8e1000e134c464400791ca003447780071206002c60088e08017001c621812103a223a403d800700161d6411e8ca11326211c1b8898913424e844b941d191c2074429788da83a3074442687c7052623a20e8cca511c1048609088e10a1605741eb83d50e220e140e88349119e236c29788290f8a212c445885f23c2153a1a4c007001623841a4852f134a4c5c15b8960869304841c2871111c2142c0ae83d707aa20a44aa87c51096222c07c885f0a9e3b34394809f08e2198c2fe91d483a3310c003407b90261f1c4088837000e23841eb807b06920f4c3ac80c7176e1aa40e8852f096a049c236844683a3001c3ac8c7d018e0f1438b86e50016003447081211382269499a8f9312ee2dac07c868d16c20e4c29382fd0be211340e8894087a7001c1e288e1138e130448089d08693204400383c502422384285815d07ae0f5438888290a5e240446d407b902622343e38811000e152c1e2871702c6002c09088e10a1605741eb83d518860a4c47487111d9a4aec414866301f214bc25489a516ea26e40ec83e707d224442418c248017065c003c8a911c214cc090850b02ba0f5c1ea800b000e1c441c284e310161f3c4498ecd10de2352005c00b0e22001e00388e88017002c00388e10a660484285815d07ae0f54271880b0fb2224c1a4807b0cc63b341e984af1aa2301c4ca86c30d1e19fc4ba43d3824205741ea83d711c2142c299880b11260d2403d86631d9a138c3c987d90016001c4e883d306ee0e8c1e58f9117fa049c3ff89dc87a7001c090815d07aa0f5c470850b0a66202c449834900f6198c766800b17d222ca1a4c12102ba2384299850b07aa0f5c27187cf000e03e44aa949d023625fa03dc12111c2142c29983d507ae057427187d900161c5c00384a900f60d241bb837d070a2dbc4d4897f024e2fdc4ca8d5113a2150c41e8159236e01a44a185ad01d501ee090815d07aa0f5c470850b0a66202c449800700f617f443f83d313761eac4d9847f098e27421e9c12102ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29aa4bfc4e7233d25de568866f14ed25ce2fd84bc92df106ca0788e191c22c624b6ca15099e286a4b2c3631a55106e20d8e870176044408383f9123d184e30c86130979247e48f8026889f14242828abe88370dec74380bb0a5205842a6806f12ca04440838773004e106c01a88730e0e464c22f844e92cb3044a07422d845a08524b1c68d1a391e76227879d08a5258604e84f1084231721d7c3a5075e2f924abc959090e11924aac6bb0dfa24020c9c3c10325253624284be929319643844913a67a244c83649418d761daa490d2971181247e8598ff69227185c3088c5c8637093c18d49018ed62422477c4850cc10c6e1ca831a91d33e7444b91650f6d233e1278fbb11ca4b3446748e7828e4682472c1c5010a49fa471cb191822238608f921d209921de1b993a0828b051443b48db8a8214c42a69465280a153c4258629019232ac27b93c08f6702bc3d948d78c2e1a8a2e3ccf109fa1ecc2e348d5859a02f2467c0af004d23263ba8cb69187093c13c48b9865e19bc46348b388fe14845d848a98cde199c59a48778276009a438c27904fa166c8ed486f872a35d23bec0e7026603fc3be48599b4e484417e4837838a3eec13e872d1f0d03b629580ec906707c49cd482ba5d24432414c6c70e0d20260fe8dce8fff0e5c07e47e7803a0ff23ecd3e3063d10be419842e8f7b0c7ca5240f38a8e0f140b1871501e6076405c80b3090620144af47b3816a009a3d6c95d054d1a8629581130d1a529ca2b825e81db1ebc1e1839902c21c5497a87590f5a32dc927867d0d1215bc4b48dcf0d4203b4169946b04bd1eb61cc8759196e472c4b8867d0f591ebe3ac93e308064efc3d6c9690d7e52923c4c1330efb1efc008430d8eb20c3226ec49f09b91ae635c89688ed7185c30884bc8ceb19d46ab4769921e0c7a32ec3190cba4c32395c37d02dd1ca62ba8fc282eb1c1c48581750e191b661f484a88cff30749514673827e2f7c36192608ce312a432bc7170a9607642418911078a30ea320c15112bd18ae38b841710f2151c92a85008c1714242a78fed0c1517de1c78163058e04fc1de937f21a2263c5a5422d845a4c622d6c49f1b61162e38c90448b0b07147cc4007800e247a1e4c00707910b8600382e083c7001c0f1456d800e4962008c00700211596003878889eb001c41544b5800e2162255c0070ef91286424922f20351156287866f0e551136424901b287248ba219c75f1ff9048e6e3812287af0dfc2cc43d5858e324a14cc1f105310f4e167827485330a6406490468717027c12f42eb872e007a141c547050506863ac93e3050503ce2938d1d082e186c28086572246412c2d4809187ea005c244407b80f6285c079809103422a52141c7530d72258a0d0c2bd05d503ce079807b142e2b2429881a083db0e3c0e282c711c506860cc8ac281e703cc561807b0332285a090c79505063472079c0f300f6065450b40f382420684079875d152a01ec50b81ed05d7292479d83d683db04840d080f30eba10ca079cac928b627ec03d8a1701e62abc1b88ca508ee0bac52440f380f6285c2a481210e2a06842a681630a4e105c0f68a491a3a024454a828301e60bc41eb41ed812210ca090c1ed0716292403d8a171e76297c09081ed03421d841e941ed8342153403d88e7142d06864fd807b142e058c0d081ed158e0e5c3ca8aaf07aa2b241e280c70fce2edc2918ab9194a21343e3933514e64b044b2849f0e76197413a82f887ab06840f68ac70f2a2abca2d807b142e329423b82eb9096225c67b8a5f049e0f040718197152a405ca3241ed83da2b2422a8091024107b64fd838503da166455741ed93f60684a2d807b142e07b452f8091152a0e942a480e3051211c48a88629120e1d2453990f711350a26144887083db27ec6a1889b112e223420b887f0bfa12d20d0c3d5012301ec0cb8a1680f7113456181a100f602440f684a10eba2a541758a5f0b122abc2838477269a5012226c19f03d90bae04881ed00f614ac2a384ab024107b60f68a95034202441cb807b05d623f41ebc2b714bd0c36428840285d737d40f6c1a100f60ee4048875d275d02460488533158607b40cf89fa83db02442998ac3158e068403d82eb152a07b415b881314be0afc7fe863b14621d7c9ca8ac51aae2a12175c0910a6611320f6c38503d9024656380911586067c0d0807b13f6068c54a83a3056e297c1eb83850fa63e743e3888d10224aec42f8ecd10fe0f2c171809f0bfa466c53941ed8f8e22346a281ed155d024656381a100f61c5c0488a5f0786093c18689fb02c20e541b782c3033a2a541bc8599155e02ec74390e701f204545398ab9199e19bc44887fb240a0baa186c1a1158e024452f807b0a120c3454a83a311da0f5e9a68186861b024452f850903420e247e883d681230484186809089c3017c0658348861b0e141d685090342097446b8599155e0c3420b85fd096a3e740c38185019a032c1a483d7909a0f5c2a743498f8e22341a444a180f611540d084a100f512d61c285090f8a212c445885f0a9e3b3404f847110de410c55c430d800e0eb440f887f1116224c7ce8791030e061495d805f01960c32250c2b719b62a520d0c1a107a911567fe8a5e84db204444583cb0dee505a0d0c26d00f62fbc13681a1158614cc524838b87162b1a136c26d07ab) (ReplayFast.packedGroup 6 0x3c12106cf25041a3bda498c9311dd52e4e0e38238971b4e3425e4b75832e00da5b7c57122612dae4d785c302aa17942d08d02938b23fc8c390e1221e01a484a83e1138a02225a5d0e120212d1e117813b02b12c1e1278bc116fa0ed402480350ece0e2459a8b470bbe3b545838d14968f4df485c80bf06de008432c938e966b0ed412783891fce28c4583c5ef0c392be66858ac98c8619347ac4ac784fa09e4309836311dd1ace0cb943927ca0e246918241047e0494036878502b2363c1e686b306dd1f960b287e4958b477413e4ac3838a3e1c7dd49498afe0b4c1e690d0911f055c0aa888f0d921bf4a31920a911f11fc384897f0d1e223a359c1470d66252255cce6717252abe2d58c5c9547094c01384210f652a56518827f068e18742bf88a694e71c1c385859d14e5083e1078e04950b0fe486741bba04a06ea539c70b14bf0fdc2f24a3184fe169c13c49e1a0fe4cfa4eec4f927460dba3d9c0270f6602724e8c4852746434425e4317829242cc18b49a5953227cc53e8a9318a629aa4afc411080a383a3a2c6350e8910d61c2843492b311dc2b340eb87ee03aa0c9c5450282064a21ac4351135165629185948837255c4ae414d829a052447140eb8ed62d8206cc691019e1c3201bc0eb0a9a106c06c8037281e153420d80d9034a03ac8c592b907f226944ac46db946a133c51740eb8a9a106c0d2911512be03642a6841b034a03ac36d841b0a9a03640d280eb0e2e27744e8877688e729fc2398a8092bf503c2a6841b034a44544af498f856e299a4afc54d0836257ca2d89ba92bf240c0d249218e9a28c23d5c073107900de290847f034a058c2a2892108fe046c8749001006e1eaa36dc775108e257c427854d0eea11fc87485cd08fa278436d40eb82c611fc1c7811b176605049ed90e9214605641b380ea92bf2fd44c7838f058e0ef40a59267291e257a524c527132128c64608590942f25a42be49fb8daa0ca24e7c0b911c5271605c845091af0e5c27384850e7a235c7f949a98b421782493c24f124d25de54c84d3151d244e9c08c3c90d7012c85d46e1a13e25da2f5c9c51581036620d886b12261b8423f85410a9a00d43cd83f707f2036429189d30a0103662a6803511fe06944ee83f907ee11fc874911508fa213c58089cf13c226a406c846d127e3da42f58f5d080a104431f8f471c423d944f2c047113117ae8b685eb095127862ba857f221e178430e8f691eba18fc7b249dd818e11b45e146e18a9a1dd43bb86e113a206924e9c523083a107c39f893f094d27461cb852308fe15040b18bc30a0210742338db10d961b443b5873f0e81244e4358913083615340d2803507ee11fc20d854d02c631f422b884f08fa43a488a89cb139e140c2018b00939f213c1f549cb800a3d7420284111e8e388448780ea92271534435841b1006310c0a08773072e244a4bbc9771579271e4ff8abd14ee4e04568486b90d6503a4e2ca0314f64e0456a49c186f20ddc500486b883615340d2886b0836516c63e911513821e544dd49c1883626fc23c841b137e44544358c7d28b626d2435c54d083621ac0d249bf93ea2a8453688f9a7022aa2435c1410a9a106c435911528b623e44ddc84f13730fac4dac4cd13632b042b38a5c87d729642b38aaa850302e420b83970c3634742938fe9235e0fac14086a306d241fa4d4cbc317ea1b6a4d2c0b907ee184c4d489a4935b471c13e495992b2238a4d2c9a51dc526a630980b908be11b422888c107d612f24d2c351211d255e0b2917e90d70fdc2a089a5097e121430984fb12fe33c420b83f9006a21ac471895d08be255c867845290d721ac0d249a58d821bf44e2486b8172105c2a0816311f21dcc30d8d1d1fd221ac87f4689872e1a2462649a1a272056248fc9e7141628549c08a1c91c7247c05980268837238c20d4983856e28223cec25304fd008e38b824f0045113e1d1949e82230e5401387b3022205e220dd40f08361b040ca85430a9a49d4060844f13061e7495c811321ce428c427849f0eae229c1ad839d019221bc2b09408930733c423e80bb1d0e04441fc845f123d1e7620d85430e2e260c3ce8e869307106c0608195134e213c227899d134214cc2a7884d111a260c30293ca8ac314cc2b0479d82c214a405d84170f3926563b5827c92df18442b98908915322a45a348c78cc6231a20dc9ad0835238656984d31555106e20d89a891730acc533441b8836006445c841b0a561c540b0854d1192460c20e88db87ee1cfa20dc8e108360654a25899d109e236a4aac52b0d8a255420148e188362a4428385310a9a065450783b1194a11dc82c884b0b6e1aa47ce8629117a4c84064812727b122e620d88b9155623842668ac0917326544b7841b13620654470943b134e0e5445c86c9028e215c4bf807519e21ecc0bc81112166009c92e80c9133a213ca0248b9917226844d283790a6242dc4d9854f08e62a846678a6c93670e9442590b110a926c64ca8531083650ec5488a8f08e6153c426888d130626b600c896e932b25bc976899513532b042668aaa932b25bc97689a712de106c97689950a620de42cc89a0934f2afc2668aa8934b2a0c2668a7e93432ab42668a9e933b28442668a14932b25bc9768993952626362668a8e9173285450688b91415262650a8ccf1415260e5498a9b199e)) (q (ReplayFast.packedGroup 6 0x304a0a6c9bf123e11e42b040e580de03940328035006e0e241e68155032e4f9483a90cf29363eec60640e597d2348401b8767032200d403780c9000a08dc0e2819d28b6065c47f89bf0bd6247c23c83b10ac101be00280370a9a01bc072891b07120ecc0fc814d03921b24603870f26ea06746028bf483932fbc05c81c704824724563414d871206445f140e59a4201be002806f123608dc11f81c9038e268c0a68328813728749318ad480e71aa4072406f87ee153401b800507120f34039806f038a01140e484170a8200d410c809b032e067447f808502aa055c4718d8f097e4f1c354852701cb516c4df85eb123e0ec423c8bcc81370e241e6807300de071403c81c90a8224846d9862f02aa31a2037c23907ee0e248e48d1d01361db43808ac701720214037409ba3920e240c88bc30bc202e430c91ff13b901ce1fb823f046e07244d181c5038e150410c84bf00e601be67888e2800b2dd40728037071200141d9854d006a01bc0fc806d0f0a4a1486788c11b1e28c42c5831921b61dac11782311b661db49a1819d0d6501be0728037071200141d98b750a9a01bc03290a102aa12b48678a3122421b5c36a809b0ed903960728037071200141d9854d064207e4117823303ee0d1c25293c1083e13fc18b8ac4894b228c96443478aea43849e0841f09fe09f430b83ed0eda1b2438441f781ca0c840028541006e06443ae915d0daa08cc11781f7109e153423e803707120ecc2318147064e352c1b182cd187a09ec13c87b30bfa45e404f9343134e434c40f89fe864300142a680e5028e4484252940e862f09e413e836317fa1cb43b5832111dd03962a6847d000a01bc0fc803707120ecc07291c9062e15ec4d185e10ece051c5c98347135d15ee2ef859b21c21db43e18740862f0e241d981910daa17842cd81471725039601a884f0a9a11f4002806f03ee07e401b838907662dd41208d230392071c6c7831717fa16cc1b78319097a229c4ba82cd0c525234551945b0a9e4d0c425884d1362225c3e380e524be29ec99a8a0281cb282c99a89e680df001411b823f039201ba04dc09b0d9e12f43b5879c81374e6c41c8c5c80df268c256400596ea00dc1c4800527ca01bc0368785250a433c460900f1b1e3eec2bd82d3079a09d2037c06f006e00145ba90a100ca433c7dd8389250a205c072809b006e0e244608d8f250a4f941fb8a8512921872037c06f046d2a160188541250a363c3b58731279101be0e281c916ea001401b8be90ece2a14a4d93e5071201bc94283cd171900166908004911f40a464f827a85a303bc2f04005806e0f342a0884f0a9a11f45d88b7507120fe41fb819d02aa055c043945b18d652341f5854f109600143b6885905a22edc25f42d1a2224d743e182d10e8100161e6819d02aa31ac043854107121d9c4478235000a42f45f289ae911f021c11c888f213a072448f85eb043232aa635c0870a820e240c8815318d208d42f08817217931a611c909d039208642c884be976300dc2a68d21079a00d42a08389046e08fc0e481c7038a40a44d18be90ece1c0c2ee821907f212fc0a884a919e206740a290b317624972632c477156d2e366328274845708ac10e8eea93bb05540ab808524ce238a3f8c54d08fa213c7858eb11eba41c43f88e9a838710ac0e145f18be216fc31e48c1a0ea433c13c48a384a63fea2d9c3b30b1508362a6847d109e17a4106446796e62304127854108ce4e7c3b6915d1145119e1278fd5274e07d45c6895c88371504233841a83e7431c5be85cb155e012412785410b66105c47f876d0502149c9cf895703e6238a4bfc76b0632468c4bf874088cb0e24024824f076a27742324c65a1da0b4a612c1fd184921ae127838910d52d962fe8b64969319ac5a44c618e2a148c8c14c418a0e14146204c5d8ed609fa627c59b268931362a1915c9887065c93b4c3d838e48a2606c9dd181930ee3b58c258dae0ca2609c61317bd0b3e94290cf0c361db42a0915d182618bc1b182cf1462219260ec1c51b4e3eea606c541097e0fe49f092a8894b11fc46f808702ae1db429184a5094e1a541f94043808e010c2524c0791be1db438a88fe9237051c043891a97df05345f74c05806a30125f1cc1317c60d8c9d34c05882e15040a3815918021db4293861b12ae4dd44718125038a33ba600c54108ba45725fec36304a60c9c36784bc855312141544bef86522fbc1934bf58eda3474293861b1f4e44325f1c54322ba304c5f18bef859a07dc4714859838a21625f4cd210ced2e4e1948327046247fa48dc085172505260a4891a8cef19dc4d44b9382ae246c47142a98d9e0aa227fc19d26e50b462a0846f083e13fc40b85e1114e08e45c9827505a2009a5f2c8170be218743ae863c935308fc4d4823697c708fc11b85a10ef52f7e859899e97870e2413e82790c320d8c49088ef093e36ca5dbc4fb090e42cc4ee4bb18a5a02fc85c905e90d73f9c435827a92834f8c20184e9128219f439a8972974f4d3c13f4af58e162bd4385870d157216ac9054aaf8e32184c65f49418e762504383422d845a29ca4e8cc5d12fa1c1a498c70b155e1c32497c92f091e12440ab8e98925f3d0c0ab84931d2508b636280cf0bc9086627d89d0842f24bc498821704463b2210ac215045a383410c8efa841b080410682230412) (q (ReplayFast.packedGroup 6 0x24923cac6390ba21e1622f82a48ef7093c1dd88d48e97354403d42e181ce0b8239fc669067a08fa398c161072a008a380c75f24f10c6e168831b12b91b9e36089b68db34c840fb88bc8b2f049c4a841c18b2e0702359c6830d2a219233bcfcf0aa1195e12a80268c7b1f5c44f874a821b005400980b5021918ce0e28a048c5f185c396861112f2452c43245f18ec2454a2e5c25508c916d61b1835505f516ce5208cdf13e50a4e63f8b3884c7138c1bc90b70526098c43f457b929e0db4035426d86f20e944e6826d1026225c4468c2328dd15ae3b38cd0801b3f044458f9d2642003445e45618a464a7400744ff86ea0dcc51e44ad86f21662252c3f712f9128e2d285a9295d119e8d484bc88cb0eec85444578c52488a0ffc5cb03fd10863468706883719f425e440fa1c21dea1f5c47f11ad0f860b293c687a70ea462b42ff87260bfa01bd10f006d0f363278ac8876f1d643ec434782c6195a198c38f12c90c861dd88328633046436c41a18a8e068209dc13b0ad508be1d98b4e80cf08bc03343178e322442123c765048d0bb6002807a85a3093c5e042cf8dfe16d2140c3bb05d908fe1bb87cc845b0e8c373406b871e01aa10cc6f70661084e1d083a507462caa108c3a1074a299a107c0051489083644d87d3122d07de073800683e72adc3168a5a829b1084a3c410d821a097a02bd28b05a100de87083e0800b00dc1c48005076a015c1e840f18d5a27c202bc037000a03c40a38c2500ae2abc024824f0a9a15043bc88ff029a1db40f98527273e0a0420d9394829b015c01b800501e2051c6128aaf11fe1de40ce945b0092065c3b381f680af03c401b8005076a0e2412780730b1605340a38c25033a15342a080570eda1dac4358005049e2f0401b8b7d0e2a051c6128049076a0e242c5897e80af053401b800501e206740a38049032e1d9c364883d00ad0536002877901e305340788037000a012412783890a9a150420b820d0eda1c3c0f987150a4e4e7c0708957133d083601b814d033a516c07880050092065c3b3803511fe07de2f5891f137e11e45e7414d806e03c400283890a9a05343b681f7218e18e4319940f08fe148c39f84a3094e47443a041f78e2a067443585fd0e6200ec232414d8a8200dc0ce80f1000a01240cb83b5049e0e243b3805708fe0fdc0a6886b0bfa07dc01d836f09d640ca0fbc0e101b624fc435804903ee4e2c85d865928b107de02483b5049e0e2451882790c3a15fc31982d316e62d1c72f414d8ece0ed41278b350df22c1c97b4057a91a0ed412785eb123e015c65289f726922ad2078c03703220014024854d01e207cc0c883b5071218ec23340f1806e00140ce8049049e0e2491e863b10f24cbc4358b730d9617f401d802305a638a4078938b270e09e2039c03b16ca526a02bc84b109a445c44689891439001600287b1029a015c00281f700e600d447f821083ef053401b820f00ae0674a2d800507ee29cc48789d10e3623fc2a6884f08fa36a44e583ea829b00143d880570a9a083c0a6876d0e2a23fc03980050bd207dc106414d80ae0fdc01b876700e615340cb8541041e00141c4803511fe0534427847d0e022d2c7ee87ab250a2daa039c20f006e0674a2d800500e508462a685e9109e11f47ae82131e15083e01b819100ae150c5d780050f621c5c2f4814d806e06740cb88ff029a087c0fbd42b1bf9053650289e9145a103c51b4057800a1ec402b940e812f025c77d82111c19025e113820e80af001401b819d012e086402b945b006a26ec0a6823f03ed0536002822d0429015e0a6879500ad086601b81c98322503a04bc005012e34849a3940e812f025ca074057944628dc02b8a38812f00dc0c88767033a516c00280971376072410c823f88e226e210cc03503ee37f43f68a5e83ef064462189c48393516c4df8479136905365118a2d147203962838958812f06bc039ca2b144628e4036c4790acd015e51789e9086a350a002c0570192001401b8197033a4ebca2d835f06c20e741dc806d00e6503a03cc479142101ce01b8005033a065c9d783b9073a0d841af835d28b6015c064838900f201cc036c457109e158403640798f2a4b4c13f82790c2224c42ee85f1128101ce01b8005033a065c9d783b9073a516c02b80c90712454c57a85dd137601cc95c8613127101cea2d814c80df1c6c9824057806e0e24002915300ae01bc1e8835b06ba4e9c4ee8be880df001402b803707120f441ad835d274e277401b8005033a0e241e8835d274e0edc1af8795032200d48a9845707f23484471923500e633c202bc037071200148a98205095e153402b806f010e0214690815502ae0f441ad835d0772499c013925d012e0fdc9e090e10bc21fc2037c057006e0e24002915317d1015e2a68037071200148a98205095e06441e8835b06ba015c61e80851a4205540ab83f724ce009c92e8097278218f445181c500f21fc202bc84f006e0644002838907a201bc1f5835d0a9a11f48a9819d01ca0fdc9e88a950df2403c11b902900ae3882072c037032226d4037d44b27a250ea036ca090ace287a002c06f000a00dc1c4854d01ca07240cb806d00ca0b3a036c19703920e2433b806d059d07261c483b30392215c03681f9250a433c460861329360f4a0e4c6c9031a47b419486bd06c60b3403681f9274e) (ReplayFast.packedGroup 6 0x153a1b7c6370da236ca12dc38707861c5c54290bf06de164412d8db2818f1a4406342f38eb22d82063c6fd12d2031a177c68105e60bba455d0bf115508ae11592b08dfb1a4434086fd14612b1e0e6896893474bdc32b8363264d0bbe1778dce8caf195c97b458186c6268c2c04ac38a4e1cf456182f0958b0e04285816c9587105c0c74aaf8d361a1c4b5418f82c6063a551c36323dd2a5643c8ec324f52a161b182cb12d20a8a539ca2718fe28e252fc3c102c642fc49e82fa949350fc6d84a3192d236c250bc1f51f41277e1c387c892e317bc987495f8a9a3142459c7170a8e45f2107c07b039310840e4820f000a039450b420f839222cc2998971196a083c0028025804a108c0b987c7111a257c66f887f149d22ce2108965000a0ac4503420f833a25c20e4c42103920ac410741c9884225c4459819d039228c41b6800513be50d44fc8ac1157e291c31683850c0e33824efc0050cee13344ef843524c62aaa33bc677140528c64b88421135e165400282b11371285e1588a5083931c5c47f81c893bf0ac452749cd899e27fa459c965139a284c459899c939b284c1b6896c938b00144f98a9b10ce29024dcca47099e29324c4c093004d01f6548807d15352306303838311810db6145836d11fd1ebe15b82b1162d017e1bb850b074614cc65284771096213442a94051f3a1f1c3c982bf1f2235443f883cb00be04ac1a1808d014a1eba210ca53021f26e44b28989142e282453389cd08420e1c17689c5021e490452a49c585da0e1c260819d138a2bac4e8c2c727b5273621089d113bd10862108a09147614cc0ee8a58884328c4210853314ca28ec4d7837114b510860ce8aed15de27343b389af0a0a2ba423b90590d521082518cb2916262cac60d89af0a622b641b88b22942f26244ee89b893bf29949e88a5c93bb1d845e549cd95da4f4457549bf8c92193c6704989937226fc33c898913a20e3c38e80050a9a1dcc4888a5c931326e44df89650cf227344c48a5693a31304176498985da130452e811b176a1a4c5e9898914aa14cc28488ed1aa127365908379071e2744592811b0d2646f45e98b1f160a0e7c68093310c0a273440949d1800a130459349cd964643c48738ad89397045c0ac49c595de490457249bf92ca200c33c89b90d4229924ddcda31766432498f49b994c6134c52c49b592ca200a170c05f05c205b236bc1470ba31b5c2e8832892cb2594487819714ad26be293856a92cb2594487819714d5197e32f82d292cb065c4878965135e01ec4da89b912e92166423811b071e21624dcc11b02c61a4c33886de936b26bc03d89b189822a4a4d7c005032e19e24d1c1cd2879262636181fe92ff30b44bac4c9098e30824b2c90f12ca065c54c84c912e30bb433c4965832e243c54e86790a6225946a1889f106a25c44b18ca5152125c6002838f0a9a1dcc54d8911086a2a4a4b2c197032a27ca33bca0113d619dc6a1495f940215444f5495982c60a2a4a4c4771611246e1f392e2921f0adc48d8a63121e251e0028941899201ea49cc5270c361ef2498c5090a162bc2490c2bd14a1247e285850715fd16b637e85ac9237246c15b8a529237243c17682b7057e288c0e284c12382297248bc2b714c9244634993db237a1c3438382cb2659243e1e38678915f148445748fb8e521222477c139223d23662fe908891af005c009814e8f57235c4af87aa91af0ffc205840d1c211f0e02883f284eb0e5c34c931f05f217f401d8274886f148c3e142cd91361f4c21b410b859a042c90b48518a2223ea2f1c2c7257e178c89585c111b11f7e0af853924ad198619c86608f7b0e4ca5387de8ea31d648e5823d0d1648241a9835120ba183c18f84bd0ea216fc382467d8202001a2bec57d0c1e185450b85910bb71a144a3457d8a4e51c46b38a490d2e18dc2be457987861d648e5857912e20d4c33e89690bb612f233ec7590cfa41722bcc5790c6e1ef22d8c73d1fe6168c2d8425199de09442b0482984aa20120d9c1b307951ebe81c80108f171cb47b1466b82be19aa39dced528d90c4e14783128cd70ddc1d287130f16204c3f0866a8d671a34414466b8a720ddc28a83a50f164b5c11684f3102202940738f9d000e061a188c759062106863ac81a085d30df48ef866b05d1094e29187410d66094c8ce466d865e4e5a0ffc3bf207a46e40ff87568cc3175c96845618212045c01340c18eb2030218ac2c30629106e291837d072e52740b780f9013e129c3968fc8876f1d645b0868d0c220edc383431187861ebc27292690ea618c41db430d88fe1582125c3850cde4cd47e992ea83c70e1438882c501f61994171866d0f060c4412581e281d74ae407541a1a7c60e5c42881a1061a0d6c330906308361cea330c4e70c221dac39a83b70cc1235617e872d1a5d06b619b83d2835706ac0d68806839f073c01348c18c5a338200fc393003d1afe35f8e5e91471b0c4ba486b93be11ba31ec63d1aa1161632d858489b70e1426d46ef838a3eec56186ef1b4d1e2691d878890cb0d04430474f8d621d3a41cd39d270905ae41b816b10b103061cc80fd018120ce19783d28fe31454a294789a64222f464a80e7019a1ab43c447d98aba3c923e6c45910e519d635686748f870e5c3a0931f23451ece1cb86170b3a1d023d5cf3f080e38623cec3970c2e)))) (q (q (ReplayFast.packedGroup 6 0x1304299837100f62a3c346854d1a7a15ac3b389af09d21c1c3868ab70d52302c9e78188812f0eec04b422b857a06d4115825715ee095c0da82a11399095e15e81b504ae096a150c3c30eb21a345f0857905e613943aa8c0b0e19096e1158a9284af06d4285853304ae1f1c426854f099e130403d89050afa382212bc50b078651cc66f80f904ae1d643468be10af20bcc7a682fd09ca2a442d3894484af08ac2d98a990afa08c6262807a84571d744ef41b5836a089e52384cd148508563a58a8a836b01544ce81b5042a2c0c2668afc842b06d429981dd13e907d60e5802683cb0b8499041b5a81e06d44d3853303ca077455041e58a661304266807b108a12ec4468471041a2aaa0dad3530a9a0af454984c1035f315403d41938d92239a04bc1f12889012e0258097281e046c98f86991efe0bf209dd321000e22f204bc097027606744bb413b82762b440c1c4d3155104ee025940f0236025c0a7807b12ee0e1c98d83672026198c02a813b02b614cca2d9495112620d42a788ff109d056e50d84d31421053e26384c9154d04ee52684d31485048e2998a0e821323fc03d40c785f200c40c740978096031c089809720261a6c6d188b70082265a063c3c700aa200a04bc6db057226e2038c1310459012e2a6805500e2048c38a80c7031e012c8b2813a80e3012c091815b0a9a0564084819d04be14ac3ba88b70f7a025c163885d00e20792084c54d00aa031c091804b034a04240ac814f0b2a503a09dc5e91bf904261da8715058e20b4919914f0bc64bbc3428dfd1b1e2022025c1230e2a153402a80c702b6012c08d818f03ea04ec2a68113034a0ed408b810913160fe432b413b988a04ec5ce84cf174504ee260924116f1012e0ad81230a9a05640c981af0096067412f852b02761dd445b87bd248e0d6c1b1856f1cbd012e091815b02b201545888193035e1654093854d034a07d4a2d804b042a11c40da84a319760bf4342896b114e03240c187d7113e0fb210ac9c90fa2212c5bf8f9d2641012e02a945b0246056c0ac8193035e16540fa854d034a0ed48c58127018e08548b2804b0c52449c51c404b88e20a94151895d06c6369c2da804b0f161cbc828884e842b27243e8884b11d22dfa0facb0b099e2c320d7c54d00aa06ba0c9c159028e4ffa091c54d00aa031c0ad8193076a048a0dac5e908e210245154193832615340ad8771036a459404b41b580aa064c0ad8b110369079689a85c5045506d65138a29146a28e42bb8a36835f031c0a7c8d703aa0d6c164814e8327153402a80c703260eec2a6815b0245064e163854d00aa031c0ad81a50ee2044c674930102b24bbc0ea869d028e41bc42981731c563cdc11393fe831f0b1c41680d70ac1056e02a854d031e064c99283c3034a044c12f852b116e0d8c165815a8327063c0c9863b13164c4a0c9c95f031e153402a80c70786056431d88791d862a54151836306d24bbc0ea825b11ad053e46b814f03aa502c038915a831f153402a82c7105a031c38b80d70ac24bbc8a788791b1e374a0add18d0c6e18c44b4893d283a2642091c76d07a1037695f85e681af059c2e540c7872240ba02ac0d700aa038c06386730782111c09e815105fa16d497b91b1054e0a843188231063e1c22063c681018d035e0ca805501ae065c2a680e32239035e02a80dd0726056c0c780d7088e04dc09e81510326048c6d886370c6224f452f82fd05962b1a091c44702a20e4c6e29311035e048c0f28a171279048e09e81370782058c40288bb04aa048a0d7c3930a960f0494581b514bd064e22383930782268c34b868512d2292206ec19712be015206bc0d701ba1584a14415b858e04fc41684472852035c2b04055832a40ac12b80c302b60bc48e2930902aa20140f2805503261a4c882419382b60bc412b80c3261220140f291c50396369c88a80e3078225c443e82aa831f05044e5819282b747140ad85b525f5056e0cb81f505e2085409e91c5222a153412b81af02ee14b4348868102b6063c20e84bd207e173438542158a9a1dca0d7c25705e205540cb911500f614bc178813d03ea15343b89165207e0854a1381ae84af07d40cb83c102c6153436e80e305e247140aa877304ae46c4414896b0d02399c17e85b503ca1a7c150425785e204f409b91c501c60f040b1817725f6195c1b1835506d6095412b8da70b6a19ec9779037261e0bbc3ca84508dbb22bc1789115238a055436e882912e20bf40e6896b1dca2b0a4b8d115155e2b0a414c2f1027a445407183c110fa40fc7d088290555064e8c58192915f0f0445780e305e204dc09e92fb06aa268a457c1f50782038c1789115238a04dc09e89710cae4bdc00a836306aa369c33d8cbb224622bc56141af835e29cc2a741f58e2a0e4c0fa82c7027e20b46af90df04aa07f42b08a5e83eb07d43468ac903ca0bc48e2880517e646c44cb9308959307d434683930782038c1788137027a268a539c84b112e29ca561c07b0e6b153426491728b6716cc54843ed946a28e48f48a2683eb0e4c38a8197078215343ba8847222a2b2456180c301c60bc4984880503ca451c34b868506c625ac15581f5256a0fb439a818e9587211c1c9871515852b261c983c101c60bc48e292fb026e04f41b189a325de1a144b59312950b0af415d8a28946311e455446fd88f2) (q (ReplayFast.packedGroup 6 0x65c09b84af016e012c0e6817503eb280c4f789f317da27fa0e6c9f10cee40ac4f64137832e073409b84c915a602c454c4137839a065c05b83030096153409b41cd832e012c0e5c1cb14d506364258855112e1e4c63f8877153904de09b867882eb058c2a483170e2a1a2c18c8bb9031a44b41a8835d119a41b42c781750c1e111425484bd1fee0fec49f418d8e2a15240b1868b06322ee409e8151100a12a40ba83551fee1104856915082eb41b421f858e826f058c2a48317032e0f0417891c5026e0b4c0e68773073605d40c683e9052e4b6c48c870a82eb12a438f870d02ea0f9c2ee8dce839b471417880e3082e152429081630e2a1a2c18c84a9100a0f9c98484411301063694083c102c6063409e813702aa201432c8255217e4bdc4be85dd048105de1358f26816f065405b81cd016e034615e8a46816f05dc0fa8197016e133c4818a98816f03440fa8177016e259448193350f8e204c2678a6307420abca4f8a4c83eb130403d41cb857a28f20bbc1cb032e05dc12d8a5c839744540e58177039b065c54941cb80f6072c0bb8a5d055e291a0e5c17700962b0453880b120562a0a0bbc177099a065c5474177878e02dc33c40d181a2065c4f940d1a89a02de260911500f502c663f8f9710ed025e05382c506660ba203ec165090622ca025c2d5009601f404b8965016101f61c381cb274a0e1c16a804b021e01f404b81cb041e14bc4b2822f016e06749ed8a1d13ce0b0c1c18a1f02ba34ea05bc2d50096083c260809712ca2852058c7af021d01f603e8097839a02dc0fa8097022603440e5804b02ee0b5410780b1021d073605b81f505aa025c06881cb0096083c087854d01620e442578773122102c626080b0816f02dc16a804b041e130404b811301a2072c52381778d262ed48e08bb302ee368c62f8fff0b6a0734240835b21ba127c79a831f0ead02de16a804b041e130404b81cb148e326c05b41f5833a025e16a804b012e0b54025810f0396083c0fa822b098e0a941c385f0845707d416a804b021e083c15382c701a20b540e5804b041e12bc1c393db098208ac5ec824d15c507d60fa82d50096043c1078257054f131c152c2b7178d095e4ee81ca83eb0b5402580b7041d03460e582d50096083c4b2810f0a9a0a94089819d25ea03440fa825684b702c452342578982095c157825b181d095e257825704550a9616a804b136a08be16a81cb0096083c257856b09da13944d787671a7a1a3438a87070e1a033c6058d3f0ade18842bf85f5045e1b8a0e5c2d50096053c10740b1855e2a4a04bc2b1021d01f616a804b12ca281a02ac4af0e69012e02a807d009605dc04b91c1039a072c05882ab13cd07d64dd82a6812f01542a681690bf2015403e804b02ee02c40fa8a0e809702c402a8a1b1282015403e80b105c20a94179804b012e0af458e8ad716362c5428488c720990bce17083c700aa4122170c2e10162015403d82ef8992286a170c07d0b2a012c05880550a9a283c4ef82ef0ed90ae644588931f3a1e4415c42a18f8e0a8215cc18505433e74388815f030e06ac17040b180fa02c434991c102ee0c040e682a10557368c4cb8ffe8543153402a807d016205dc0d281f5a382073408d86930b6a0c041c383b527b60b2c16481b48163012c15c81f505560af403e82b9009607d405882ab0a660bcc44582a100f6132452642a1a09a0a843319417194a2f5a155c19d14820aac4bf40b190960bcc15e884b05e6012c0fa819d05720aac03d895f01610bce7ce807d0236012c0fa811d05e6368c292811b08fe0a84a3e411d87220474018914e83eb01542a685f900960ae403e811b0a9a0bec1b58b5f0eda1ddc1c382ef00f60dbc8a780d7058e0a6c41681f486df13245448d510fa622344ff884515a10dae02a854d06d50bee02582b900fa01542a68a4d099201ec0d2836f05df0bbc17d862286df0ae42a6876d13be29021b5c9df03490bee38b811b08fe150c17790010bfa00ec21c42f380f6354451f42ef82360e1c1b782ef05e646dc17d9475039a0b2c4b4897285e71a6c343846685df160434385b4857301f415c89bb05490ae603e80550a9a0a94153d3d103490a9603e86990236012c1808c8f236e16d41ad82cb059207340dac96b0f5901f602a807d036a0af450341b580aa01f415281b4823b0e44163829b01ae20b408e8026854b0674507425ba4821304615407d80fa075615e8226816f02dc528417982260e440b082c7077622ac91940b7a48228fa03ec1b500fa01ec0ce89b08163212c4268f9d111a354412d892b14f901f615c82a5281e462c0da82a702260e44177807d20de14a40ea817906b60d8c05880b7028a4b3c0ac407d8a6601f2177c19d03690ae6152940f036a0a9c155c533033a01f4150d18b02260e44837852902f202c405b814505410a9e089852b04be1a346b98bf3294e4be42d38996854b06d40ce8a40854302140ac425b8aa230ca12bc4c124822f12115cbdb09822f720dac1b5045601541528802845726e4115805513ce0af412b8055045606d412d81b50456015412b82a1054e2d0c1b88b3c854f06d412b82a5876a2eaa12dc9af167e133459d425780aa25b4115c2bd045627e411581b504ae0e4c4f987670f91095e4e6822b836a08aca07853306e22a4c4d78aac845706d411592a1099a) (ReplayFast.packedGroup 6 0xa92155c6c10e150a8630a860f0b210a661a9949085131a0424f427180320e5c836868b06ee0574425884d10aa1f1c3c98f93079603e416f82d705c60a2412182711a62201a144c3970d16223c25442879fa2226a129c2a1102508be2578132844f11dc5e6420f8a62142c69a420d8a121c441d1853302be0dcca02854f050e213442a8783111a1e4c8e682d9256d07761bc85090a660c044de41d9872e148c2d8862f072e094a0e4c3870bc500e6420803883830dcc336411d8226047203ec52100f906c625781c882b705943bd413b82c6249a036c25d00d9043e16a820e81eb03d432f410985aa043a05bc0471f4e125c03489430b5207641f940ad87860a62055c50b051100e61b1865c804b00e40e04003815a000c0554019816e01b400c819d0276281c299802500da0424522413b8212213c03680190362148c5cd8109033a02dc503853314a24f440ad854f1096316403d815b0a66153c42588970275056e285850715c10426084806d148504ee5289215149904260d8803511fe131c03d400da402003204dc867156d01b60ad81b1044e01b404d8aa7006a14cc1b88a9f0992042204dc1b1044e056c00c806d27a22aa44338a9f0a4214cc1b686070aa212ec03d881f111611c404f8f9d082e410c62d8d510e5229fc0e688a3155501b60ee809b00da134c568406d836200642918b9b02b6089c269850b15a601b4299850b045e2b4a04dc1b100324f44106815b044e142c2998a310a9e212c44b80b715aa026c09d4227803206744fa81dd044d0a4e72b8200844f00640ce89f50032089c269819d13fd089e00c81b1033a4f44500420d87721d84485868f050507760ad853303b9056e1068019016e089c03d819102b5089e2638a10841b02dc5088227041a077450e4227803202dc0d88a1127a2134c50d420d8a62287a0d8c227281e00640ce8019036202dc50a89f928b614cc106807b03222a845608479052508362638aa08397279c9c08a0a836300640ce82ab003202dc02584cd099e13045a28c03041a06c40e542ab8032067405b80190096133453682ab11f227d2155c4cd098227d44ce807b0a660dc454f83f7124508361068c028527153c2b3813a841b244c57d41b18a0a14cc57d933506e21f1c61b884d0a4e153c2a98471041a30fa091cb5505262d3200cc2f314820aac179801906d60ba40d88533022a2a64264807b16320f64304847709760d541c58a9a80330bcc52082f3016e06c400c84770246182a00cc01905e62a6a1a7c52f0a662d0200cc2ab069e01ec00c836b85e62a4c179898c869f14bc155839903620d3c08a868b20da097c25485fd013e0f641aac477085e32921a7c2f313610ba617982e885f712cc0c441b185e606c454842f385f60bcc15e834f06e60d521a7c2bd069d0d561d18533194a212c42a8f9d0f263e440c38877256e049c0648a3f067619e49ab8a20869f012c51e42fb857a06c452242f3857a02dc503428da696222a135ca8105a628b212dc2fb14f108f61cc823c83ab130450a41cb93c6133c2698c388363072c52080b7039606c45078a9b0a66096a0d8c1d50362072c14682aa8363072c03d852f04d601ec0e582ab09822a4c0d88974851b24344c2940083ab072c52080b703962d0c155854d04d6075454c8775249e133c54982f300f6132c54741d583960aac0d889928397075415e82ab016e012c5038a3d039629441468a4d10b6293c4868940851b0a3415e81cb14a202dc503853303aa1d4452785090a9e11e4521428d857a072c52880b7140e0e8c0258a3d09fe212c42a8f9d0f263e4443b949f0796049c51f8a4d06761b0c1948a2103e219e20e5c2bd009628f415581d502c20a3452781b1149a2fb40e5428d857a02dc503828d0a66012c27f85090a9e0c0628489be851b0e8c299804b09fe212c4d98f9d112e28fc0c383cf051a4d2c51d42fb83062a2a179c1151632112c12f42e9816e283a170c4c7151d04e67ab8f3f08563952085c13902150b4e92f8629161d063644d87d303190aae05b8802854f029c51f42a5858a0d3c6a84037806e44f2117c6fd0277212c7ce9321109a1f1c2858381158a524c05180e71f3a057c38983b1035604ea0a1c14302b108ae59684c7166507367ce8897031b2e2c9904183865e01c20bac12502ca347a0a0d3e9077623bc01340b7832e02da09bc1630a960c5c1e281370d1e16b4141413782c614844598483078a19c418c8640816f02dc98b8678816f065c0c680b7026e01ec0ca81630a8a050441e85cd07f20734580911512ca1aa40ba822f054a1b24704822b04da060a152c531075e11cc3a3889b11421f1c3c988770b6508be0c680b7026e01ec0ca81630a8a050441e85cd07f20734354817516022c24115c9c51521073623f89d318c1072e145807a82eb012c5288a7b032e0654501818d02ea2ada0c6c0b7026e256403d4175953a337c15787c714ce204c8158877151904de0ca81370a5e065ca5481750a5e012c0e58ca506e2039451e8a3b031a40ac51f41cb94de2a4405882b7150240ac52d4175956e0dc45284137832a04dc0cb817512ea0adc2648a6320562a220bac4af016e05d40cb804b039a04dc29781cb045608bc520826b9536096e0ee8a8e845f142c15b822f04af0a24120c649120d08be545902b14c908ae4908a9c839b))) (q (ReplayFast.packedGroup 6 0x2f61b58019000606542c4806d016202042608a82810313f4295824f072a05841dd815b0b1602f4088896b03f603844e140798032000c0ce85890a5606541b58a91141e141c920847720b229f4354815b09fa4fa4088406d8a5e000c0118a9d143e319455b83730a0e060ca028a8d057e03241688a38807f00fc0ce836b0a5e503c1e284c915322acc2568ad0807f0dec01f83a100f614bc00181950992286c5599241194a2a249a5884a807f008c4704003810201e4084853101ca000c4b2803f13da295c5328241015500fe03c81090a620394001896500460dac01f89ed00da295c00c8211020e296c1388ca4807f039401f41098046299c072c08101c9041e011854d0241039615b80bb80320b841764081832e000a03cc195000501b65338a6317da295a001c36b0046000c5048a1f00da287428480790acd01b600180231412287c2608a1501ca284c00c938305dd000e0018109075a0b54087804b071e14cc036848b010249040728cf70c5a227c8938835025e04ac05d81071a92516c2b384c908f2053c46283c91551053e4f889d113fd041e02580bb071e50ec54089d106e102ee2d78b9115010206083810e80db012c12e82d50362043c0848533010249040728cf70c5a226c44f91270fae049c09788bd0982032c55688d1150601b455f81dd06922a4c0ce89f88103073c087406d8096008c2a689631a3a24e43428be7104e352a001c00306d6131c52c403f89822972001c06d0a660eb4086800319ee18b444f91270fae061c066836b116a14cc09584c114e2006460889ef0792132453c938314ed000e1b5810d00da108c05d814f0a1213041bf8713075a14cc0af8cf70c5a23042b3889b113a227c44b912719c211e425984b1111a1f84097812b05f6180c2ff864b10161c9c06584150fea19941a487a10f52159441084f500060f742de828f03be1e0c04082dd05b600fa0a7c4c1157e0064608945b1462159a05dc0bb06f6516a05dc53319ee227c260862d224e226c3e3871302be159c264847108f212c440584130032149c30d8453013e02ec39589f927062bea086c36b020f008c2638aaa80db14cc086806d08420f5c52d406d8a6604340a783a100f6008c0368107041a07cc4658cf7224e226c17d812f033a032c1a489f6841b043429980e5029f008c55b83d714f5041e15b8106821b0e8403d8533004604345338a5b194a0734425410d86aa0e8403d810d029e0adc08393d1041a03942608aac841b4f440e7c02309822b020a7c02315a60394559410d80462b540728ab4820f008c54e8a9101ca295a060d415141d00e65458ba51501008e01180c100963cec0a7854d00720692079c38f038a32a43098d1481af0e3c06b818f058e453c41681ce8073008c02580c10e2e0f0c8408161119e3ecc01c804b049e0f0c0a7895f10f218ec35f40398046012c060871702c20f0c8408731000a0e3c1db810d12ba0832011c019018200e40118f3b141500e6176852f004600e4083893101e603040a7854d14f223b46a88d8914d1041e00c803901e6030408383c3049e1c5c1ca802305da14bc1518e870fca14a40028161182218aa151c195165e12b459b410781820bb40028161054614a47438c11020e18aa151c0f30a5e008c15183790b3229ba151c52f00720304011814f0a9a3024652884b1f3a36246a88bfa8073006406080390af2008c176823d899229da01cc0f30182006401c802300320c441d0807b0a5e29bc53b89ef194a21543c982bf1aae28941518a688073030407683a10071083643c863b060103ce011814f14d503060608023121d03061b5814f05c1008e06080f3041a006479d82ed0a5e008c1eb823d026e096e15b8a5a847b006417684c1056e2972106c0190046068479d891681e703040a7801905da008c0798137136103ce0a7801905da008c0d0852f06dd03061d781950032001403d852f04b6304406080f307ae284a079c00500f614bc07983730306008c11e80f307ae053c2a68a811b12296c427820c81830014060807a84b70e8400c807b04b614a40b088b3004603cc743810702a212241a784c1142a1304297837303062a0a1a7c3bf0d79096e29780c109820f5c55640c18046030429780f306e60b540a7854d122e362412d8a1c81e706541d0814f069e008c079823d029e0064608836f95360f5c54840f3829e264a011c0190046503c1cd80f30706503c00c814f06aa2a6448f83a100f60e6c1b888550f2621dc1aa836e87070654011c023070600641d0807b0a5e0dcc1aa839b1436060c1b7c1d91511008e0a78803079e0ebc1d0807b0a5e0d54620839b05aa0dc442588551f3a1e4c1b782b710ee298c00c839902c2008c43c863b016a0c0459c80c91af102d643c86cd0da618ec1cc816112de008c0ad89791202252c180895d0b5602d413e436f829e2a62079c00501e50a8e3ce836e80730e640b08023049e0f0c43c863b00720a8a1e7c37b07350f16608801886f70dec00c43af829e200a1d0c00500310e6e1cd814f12bd0e6e1c18019000a01ec264838b856e298a1c1c14f12ed0dc629784c91c12153a1b7d39503e2266a1b5c2ed0031078e1d381e2829f0064002807b10c6053a1aac94700310c0601c89c285e7171419442e98e2a148ca0942d98a4a4f9a16bc63112ce1da438342a582be) (q (ReplayFast.packedGroup 6 0x2d40cf8005032a286454b83a3007e05e454381310a6e01c40898e87156203d40c580c9214605841e18449200501c6038819f01ad01c605a8005007e05e40cf871d032a039201fc195000602d40cf807101ae00fc0028a971596286405d83a3058e04749808a3310ca2aea01fc071016a067c1c88005049e065401f80bb01ad01c605a819f0226001438e8715032a097c00c80ab00e20b1c08e88b680e3000c0cf871d032a1c540558a4b06ea01c2055c0b5033e00140b08fb300da02aa090c3bb03f6456c41640b5833e02d208fc53d0a0102d605a8115800629d205ac19d023e006405a8003150e0dfc0ca81151431047e00c8003000a0afc519829b0636043a08ac537030503b6001871d0eee2b2c19e8669057a292c608924c816b000c56680ed003202d40ca800314321d3c54340b580320444002852b023e02d2076c003016a001408a80ed18962d4400183730a6e36240c18c1681db001400180ed159d047e3448080822b000c61780ed186102d605a800315962fb454b40b5832a000c5668a97159e02d4088c003021f0af452540b580062a5c1b98a190a6e02d40c18a86816b001425781d9016904363b2840282134a94393410794960af454b40f580f21f4a072c00301ae4bd450c8a8724822b3a06bc003159902ee00c800306f201c650c8acb150e14dc19b80708157000c0898a19159a2b2c5438abb10b2097c19b86af062a0bfa036c003098a2b2a02fc6070c0a2f52025cccf157500e600182b714c10016002819f0047000c5304005856e001200cc003152d0016001819f033a2a5a001c039021a00641b5804b071e000c0368005050e31fa002c01906d6012c01c810d017613042a680230006012438e87730a1209b4127800500be0f04055838f151224445414039817600e4285810d0032012c001824f000a017c1e080ab06d6035c63f889b0f8e514c04f8fbb25f5035e00c836b0992012c001824f000a017c1e080ab071e2a2c54487150d1a420483b895305e2471409e8bd3134500e605d810d0032012c001824f000a017c1e080ab06d6012401c80230a9a516c50089f112721ac44a489f68177043400c804b00060124011854d01ae1c743b980bb0032012c001824f000a017c1e080ab06d601241c7802314fa31fc26484351532244454940d78176142c08680190096000c127800500be0f04055836b0092008c2a68a9b14fa24e41d586b1044e2a4205dc0190096000c024811081570e3c2fb8d5f027e306442092aa80bf006402580030092039202ac71502b6035a00cc0ab00be01540018019000a02ec0cb80f5269208aa055c05f017603d41b5852f00aa29ac055847914d9017e02f810906d6015453c93d10479017e05d836b0992000c00c824f01ea142c0848055116a29ac53c810714de11dc02f9465141618a41e0900c8213015453884c106d503d601c805513dd02ee02a802314f5015602a806d021a0dac2638019000602ec0cb80f52692284207ac4c7155102ee285836b0a5e2aa412b8a8e80db0dac263803913e9015602a838d00060ed49bb806d06d6132402a800300320014011810f0176142c07a861b1fce065c04f872b0f8a225c0e6812281eb01541b584c900da0064001810f0176093c1da819701e902ee1b5803915e649040cb8ada80db0dac2648055000600641278005076a056c9e98197021e01b407a8d1d01764e7c341869503e21c8c0da40f59c12083c50d406da7a600e44ff405580aa01b407a801906d6132426080b1022a04242858a83270602c429880031502329423b884b28ca07343149005141904560588a8881eb25dc0368055000600641b589930a461a2c08a813b01ea047a08aca7d2482283a088c03913e5015600c839700aa04541b584c709822a8202ac36b09920064088806d12ee01540838523074a000c12783970a160eec011854d0eea382439e8ff30b6e1a0c22b876a82230dac2608039003204444fc8397022b148c345906d0d121844363914b0e12170c3b541118072008c0fa406d86d6132403684c90222000c00c810f022a04ec07a81cf0a461a2c08fd1c5094d01b60bd810f0032073c9c1806c82230444001902b022b008c50f4111804605ec00c836b09822b04083806c821f008c5694109816200e44f840e58072200a05dc38d004600641278d4f1a3a186c94791a3124a458419086a2815f105c89d4079911a2e9201fc1610226453c0188464807300fc0b0800300320dac0ca852f033a01e405780bb01ca00e45058a1d21ce0de42cc8a1280730dac05d92410006058400c8195033a01e407280af031a223408490e7129e00e2084c1dd14f103965358a0f129e02f69208a7c817702bc00c819d00f20dac297802314f62b5454e90e706f2166455b40af800600640ce8079032a0dac011852b0d121a8453d8a0b24820204534407981ca06541b580bb016204240578a0d032a0dac05d807901ca04241e280af016206344468038815f00641ca82d9015e04542928003049e02f2084c36b03aa0dac05883a506e6006400184c115064e640d9833b145d039603c836b0a5e000c00c8195049e0e540118ad5143e0dfc2608ac10a4a067408a82d9153a02bc0c18a8d017b0eec0858111259e050a03cc003003206541ca836b0a560674344858900da01e405e868b022a047c83688990951) (ReplayFast.packedGroup 6 0x1bbc011809f01e602ac40f428d851a006401f902b00710a360cb803e81d7073401f819701d5093663f807a81d70af400c403f849a06bc0ea81a5007e0a3406b8767056207349f1862d041e34f4075861100f61acc31e81fa851b06d40ea824d035e00fc10682e0807f06940ea824d035e0ec401f81f3036a008c1da8bab030e035a126c1a513ba0dc201fc24d051a008c1bd89dd007d0dee16583718ec2083a165c2b700310a361269353034903ce07981c5059509b699a8fd308a909360ea81b5041a06bc0d2824d00460a34170826d01ad0a361268023034a07540d781b5041a26bc17080d6849b06940d781d5036a0ed414689af0092035c0e68385108a093444592bd03f50a360d281af03aa06d41b893d301ae0a349a4860703990dc60d281af03f606d40ea820f022a0df41da8767257a035c445934904ae0732170c51711820b821b7c0190e3a02ac2c641c1836e07043fc887686d700640d7800305460da629a82f100f50d9e2ba8dd486af175c19f86fa851b0a3443f411f8a36105c08f435580f61aa499e434986922e121a7c5b90f710d264698051295503de1f7942f01ed0c8628c9182800316ec00041f983f21dac4cf431d838a09ec4ad867b21650c6e377883701ad0c5600c81d9062a06d4081811483bf12440ef4315810206bc0da88f303b10c369b989a08603185456f42ff87f2022217dc77f08760fc2178c199222a0bbe0cb803e85b716ac55c4187870a0b6c0c342ed856e19aa170c62d24c6449c90384e11135061e29c8713030d0b2e1c782cb0d020be2141c75f05050b7628e87b285b714e49f742d99e3a3c9c2138e4c859348bc1f88fa706390b0e1a082a284e307c41dd932104e222f2157c6ab054503f63b280fc85470e945ae429b8e8a1daa147c51d09a90a1e95c86e70d821c2c383859d093d09dea1789ac830f0574302818684e7066450342718192049c930832306a610044e140c7858e031c919405f80be2f62136c767041d095e06b884504ad097e0c7914e848317f40e682410c0e035c1c6831c84af06740da425388f6146c415884884a3520c856424b8ae24bf207ac51b221901c607a8070848305cc65c81f30c120732041c0831b1e0da41ab803b0bfa2b9a08ec36700620bda055c0d70c0a07ca040c1b10032020419b81fa810302ac00c82c703620d040d9824110de04740404241803206c41a081b3058e06d43cd81a5077a2d9c8b581f900460abc0e6838f038a339c868914f0cc624f407c906701ad07de06b81b103b2490c0da41e59136227c0c487c7111a1f5c8fb81e4830f0e145b486f5103e222c0198f9d035606140fb8186847b3b54438423b96de3f72115c3cd15f219243288f70844f3dec3288f6c83bb4aec3e7889516d1070e13781c280ef124c03b902703b90006184865309361ad4000888120b627620efc40510363f940ef400f88fe147438a853b105e003c18685010be613bc2c889870b923552001c00304ed083e00193ea841b000c46e41fb80062a1a0f9c0031561077e00184d683bb000c26c41d980062aea0eac0031431073e0018c1e839b000c52541b5800627f20d9c003146506c60018aca835f000c567419580062a92037c06f1f4506361d885390b06226c3e98c95030a1aa42cb418b93fe29dc55e8ab304962b420c1c18305a20a6c4ae4183a72a060c0f881c704fa43942cd80870475060e02b82d1030609cc0f8823701264dca0c1d39505a207c412780930df24e2c85d9373133e071c872859b047505fe12793bd1f91006e00d841f02fd05e63bf80510941056e2cd90e4829f14743b2855e82871c6438d84bc827b1d7c09e8142821b147408641438786221209ec6b924d504ee4d485e8825f07141c78fbb04a2453a091c003152e2a1c1978a7480af015c43782c9119d02a68148915238d023e28b83790e22220c96b823f0b1a204440985ff0c0a1f1c95d80ff05ba201c04780a90f460adc3f941138d164764904410f8746145c1bb8883045a094c40841098682204c44141078006015c0cf810680df01bc25240f581ea2cc43338b3681eb19a45a440ed81da319c79786f11ef103b633186e918ce1bdc79840e5828e27ea05dc44123a502d6278907e8103000c04040ab800629d454b833d1595020654b8a4b055e298202bc19d000a01ec02b80ab0006015c0ca80b5017603940cf8a97159e28640409399057e28ca072c00524ea01ea05dc00500f60fe42e380b481571b044aa80aa816b067c01f40ab8d9202060018195033e29d454b8acf14322a1c0408373216e30440254081800606540cf800500f629d454b8acd159e28645438ab106e642dc289804b21364732025c00314ea012c5664057833e015a038c8a916a5015e001803f032a28640388acf0a72015c5668a75159619a454b833d06e603b455885130c0a338415f86470c5228cc6889395150d01c602b803f000a06ba02bc003003229d4565833d000600fc0ca8a1900ae2b3c29c88c90cc62b2c3ba924f0c2e2a9404085d51a222a1a02bc003000a01ec2a0803f0b122ac41e188790c761b44365876b154a11f402b847521b100fe0018a61056e2a5a002c19d0006067c54b810f000602d40898e87000a0654038803f02f2067c54b8a1915622a1c1bc8513026202ac56781090cc64b646748a3305860cd486140ab8006))))) (q (q (q (ReplayFast.packedGroup 6 0x220c5548a4310be4aec766809f05c6038a079c19b032903ae0ca879f1fbe065415e888314860e5c5ad861b2732093c13d81c517f1012e025806d13e9012e0258aa9057a03ac53f8a4303063f7a075c3a5057a2a7c5218605103e163404f832f01c71bbc536406d833e0652025c19500da012c50880cb83320652025caa7009629fc7ef93990195012e55381950cea012a065c539074a0eec49581f101c6032c4088f9d112e4d840c28c9506c60cb2071c33d057a2eea06bc0d71ef61bb47c740d78de61ba47be40cd8e0e278438540cba56e4e141ba8bba818f14e41d88f9d112e4c843a39215024e1aa44a8807a80db067c0cc89f508861d94372871d1f5a1ffc06387c51f3a0afc7ef8a1100da28aa063c0cb064a17b406340cb97fe4cd461a40c7955229b42218aa6816335349ac8d7c815b068c54740a389ce5182050c53b11e9020621584291d2501b63b2851d04e229fc6a8807b1f5a0fdc086404b833e27d2024d1c7292d00fe53f8a111fbe0afc5159399272a18ec55540239eca19447bb401187e618041f8400d9f4e16a449b904b08320fca005c19d000708340da803f0362012c0ea800d03f6008c16a80490a2e0e1400581af0006028a005c01107720044011838700160f42024c03f0016008c06b884703b206c426881948047002c1078010801b004402581d5007e06c4106800b00463a9c0d781b5095e020408a800d01ae0e348a9402380f60044005804b03aa00fc0da8049022a02040fd806d1aa207643e988470f8e223406b8ecd0cc621fc2fe885f013e09040718fe700450206008800b19e50126008800b05aa083a005c00b0023012c0d2400b809600fc0da808103f6002c0118049022a004403d8779036a00fc025808103f6002c0118049022a004403d81d5022a06bc936876d26961f1499a81d908fe0284127843708361c3c28a81f2814302840d940498016008c04081fb0096075401f82c7105a0e1c0638049039a0ecc5af818f04be4bbc6c790bf015a374c14082bb036502b602482c7070e06bc3b6892b127a06cc0e4931b03fa37f2008c1d50a6e12bc1d981b1098a076400881af0eda49b490a86ab071a148c0d9889d03120cfc2eb878f01921bec33187410bfa17bc01d80ad218e0282056d1251e620d9c234897a802306c40ea875d01ae19a47e0888b11223e743c780ad036645bc1ab400b810207ec01f81b1036a002c08a80110eba035c9c081d911be02c403d4011807e06c402581d5001604545af8081035e14e467b862d1136481c89387c7019a032c00880b189960652008c1b5266a07641be820d00f61df40b6851511fe07ca005c08103f60b1c1c382850096075401f81b50162002c3ae8547002207dc07c906503fe0ac44cc81cc8023012c0ea81b501ae0eb408d848b058e0e1c28b82d517ee4bbc33186871d9a127c626807b0a6e0ae2005c1b50096075404081fb016200fc10681af0eda18b40059207224e1f1c06680cb002216bc0ec401187660b1c0938323064e173c288816d01f204040738bf7002245843df822e81630b1c1c383b3070a0e0406b81cd0eba06bc00587c7056a09d40d981d90a2205aa040c04b03aa00fc0d881b50606020405880d7071a1d740d780030a72490415a8cf70c5a062403d81b31136227489387c70ffa03ac08a859503b21444079838102d60732079c51119ee22743c7889b0f8e0ad40d9815d02da05bc04f831b032a07342ea8d3b060a4b42075c3a906fa0b1419983130fbd02c60da803f010206c40ae8711070a02c408a86691f82222c448889323ca1fec3c88243048a494442f81cd036e027c8af40b1807e06d402581d516be06c405887c50f9e3e7444a8d5116d247dc03d81f311fe0762058c1b50102217c04f80b106360ac40e640e3a57603e442f809f070a145c422872710fe073433185fd1b7e02c615a81b28147079491540a185760732040c1b5007e012c0ea80b101ae008c0d880810dea419c3038669039a012408a40818162035c1c287110eda2d7c01183a90362057404080a1022a0b1419986691f82222c4488893100e1fec3c882e710be06dc04f826511860732050c0f901ae008c1d481b105aa01240e688450c0e219c445881f03e63e7405080a31aa201ec0718181019221e431d88ff15464192071c20d025204b400881950f6a134408240b180460ed418181b1041a1d740d7800324824f5c64a818900f6045444d889f0b2a01243e387d703b207349908511070204a40b6867d02dd020638e871103620e241c381cd022a095c16283330cd2224444a880d0ff60d32025c0b105de038c05881b5032e00641bb803f010206c40d7836905461aa4355807b0296349c02540e381c64d7a025c04b016306d40cb801906ee00fc040836b032e006408880191e7600e2025c13f035e0da408a81b5032e00641bb803f010206c418a8bed06aa0a8a01fc03f032e0a340fd80eb007e06d400c804b035e03cc08a82f1016201ea079c019024606cc1c782cb004603cc06b81c51a2a196c4614123857e0062079c16307820e3c1278dc70e2a1a34840907712a603cc15f81b281e7093c1c781c50f3a1c9468a40ab86ee473443f86630bfa2f4c67380f902e20cc2025c1fb00320e7c1bb81a101ae02ac1b783cb1026223409b90f1009502ae06b81fb0032048c19a81b3056e) (ReplayFast.packedGroup 6 0x35615389f080bb22e454e403d857e0732000c0ef01aa01742d0859f0b36167410280011e9e3e14777803d237e1f6c3f1881921ea052c22f8e788297081422e8f8100c23c4c1198ea11c55000606a805d01de16742cf85a1040a117c22e8001046611743218f8b1de238b41ef8e7a8003081411b8267209e12bc10180010c863c52000c1b9000216e4030814b03d20a5c1848e7e80033e2c7788e7b0002079c7c68307052e3aea0dcc7e9204a06e43c642038c863d420a5c5b900c2469c73140ef81aa01742cd8f370c861c8206ac05d04ca3cb42ce859b0b42099402e859f0b0e3d9410282011e8e3db424782190c0a035202ec0030aba017202fd02d2909017602f80030ec616742cd82650b3e177c02e80f504ea05cc7938f610dee039652682bd153101762ef859d0b36099402f80030ec609d402e80ef040608cc3f686e11e563d8478486431ece03943a6814b06123daa101c59d0b3e0994140805d0bbe166c02f800304ea22243704177a90a0562077d04f0b4203ba02ec25d0b0e16742cd859f0b42099402f800301ea08042b888d3290212a4120904f290a0a3c2a3846f0e9a21f482781771dfa3d1470785bb061201720bbc87d209e069c01e803f02ee1bc470d8e1d1bfe080c6f64241a1f2313a0bbc54708de413c3a68e1e81df21f411b405f8006068c02f82650b42167c2cd859d0bbe1dd43b7871d0aba08141008f271e8208647b0405f800615742ef80030f4a166c2cf800301ea1684132820100be16742ef82050e3a03bc16e80c302ee1e9c15086f71e8505de72c82191ca1017e00182650b42167c2cd859d0bbe157410080f51e563c6c147848f046605dc827864311a63ca4207846d04820a344ed805e854310ac1378a44851f3c6c01f8e0685030a047a140d581aa06e2146c24112490a1e1c58a98850300fc70e42758eb6441a000c6eb000109962cf859d0bbe09940918ab3000609d455688d304ef06bc03d427583662aca132c00308e20992138c2bd148909962cf859b01e9097e34c818484a71d6c753413b8aba04b2088c765241103760b3802680330b640888018813b0ddc1ba89ea80ff01fc7a381b11c2d01fe0c0803f1c41008e001851909ce051c27284bf020a156428d82fb004604b416781590d92068c16384ed013a01d403f82f9025204ec3ee409d80061464273814709ca12fc08285590a360bec011812d059e056436481a30d521b5c96f819904a60b1c274944521be0d441ae80dd19ce030ca038c470312032404e83f90ac1008e00185590ab6041428c814709ce139425f86c90a360b1c0ab906506a20e3ca22860d05fa0b3c312851b020a05cc0114257a61219e2129c51f000509467cf8882848b164c3774243866e075a120c35122ad08be71281b51c2d083e72881b51ca904ee0f892a3027617042df89d4841b14f485690908407123c18785bb0ca626ac43d8ff1216a12d410183e483ff14ec81a4057808e0fcc02d857100ad07f606388108273048c09c41fb9efa3dbc3228f8c83ef50e4453416ba5ce113209bc1370d9e0c0204bc2310006025c0cf89f2812f000c3ad8bf100061d6c54880971aaa11745d0409780061d6c7538a7d03ee147424586e50caa07ec0b58ff30d2e0e5c5358097148107ee32a86d100061cdc3b588fd14820ac452b41f780061d6c28e853f0e720614156873d14d627cc1a883970ea62904262807b1d4e0a8453e8097152107ce023801083cb0afc4f941d9808e0fc428c84de83ab06047a441cf93d20acc4f641cd94520ad452b41c98a6a0aba01fc407007d06de2ec803e836b101401f41b389a200fa0d8c40d007d06be265803e834b130c01f419d882200fa0cbc40b007d06562ea803e83270ea41524001841200020c8c3a32235063e8e98276801f1d6c0074107878e041a030c061069d04761ac811c830b0a3c001401f803e000a0b8c10528e105be221800280a301441f983f509322092040ce97010238da05fc59f0f85022e0b8819f02e21c040c88679034206440b8818511e20d741a887010dce0f8c3af816f0d8219e45f8888f1a42022c22e812c811700fc236815b174e09fc1028723017e1174045818f0c9e1034715418f9e163dbc73985bb0f0106160b888f106be1d7c0b785430d8207ac15587f709ce13dc23f89e083030ffc01f417185e206440d2816f0322041a0b7c0030ebe0a1a0b5cff3126a1ce2054c6bb1299014e2e087868063014c0188b630151052e53e8a89067a29a209fc19f000504de2ed8300825b1eac01f4129807e17a43d5412388ea00fa08ac03712d644f2088c4292225041628e800280af01a422c832107f900e60c9934680330b6472484251c95002e1ed803e8007002c00c803900060af415f81cd00ae06ca079c00500f502b62908517070a1f1c44684db02de21fc27b88d8807f038401f80ad039d03860d1800a8197105c23d853d0c7621e423780e118c5012e23f9032807f3f7c15e804b155606540cf819516ae27d406580f310262aa4521824f057e28ac01f8a6d0b0a3eea01fc877007d03ce4fa8aa9111a06545d28869153d038e23d825320a2094463b406d882e1c5468e861b072e01b4828404b857e012a036d10d0172412c164404b9456012c03680e281d7236ca5540e393ea038c0ca8fdf17122842071c0eb01e61f14408888b057a)) (q (ReplayFast.packedGroup 6 0xdc21e901b0c461b240508043010e055c022803900921c0c00f801902460804149892f01020b7c5df40498c46007c0b98139024606d47a04023806e051c00185d10086068c0248087008e0114020901b004602643b7818504fa265448e82a88133051c36a89fb10f21ec2011c003008615040a3855f0a3a008c09b818c8127118c1154049828e04dc01b8147087a04b201bc3f90006042c0518043028e00dc163809310ae1b241a28299020201240ab813b0e061cea049d2df0006028c0d18147026e1dbc049839302ae0402049c2c70006028c0218147027612dc14c8048806f000c08580a30086068c0878765006e022409482c9072e061201bc1470006042c0878487004e12140d18037012602640c8839704fe07e461d40378006028c3ad876509ee010c2a0814708de12dc9308329053200dc964857313b5064633c895d26ad043e08584e7008604fc27c84f70a8205d40018487090a068c0a3810f07c6215c36481590532022441d92610e124f7435290e11a322f7c33c410f828e04dc0218627021604fc25b80ed138d042e1fc810f0216059c0b2c165004d043e0018541028e12fc36480430abe008c087819083333d6c0da8f42832315042af851d031b189c3708226821f15040a384bf0d92043a085c0030a82051c25f86c907f2010c2ad8035015e21cc1f8841f004e05240ab810f0275010e001810b07f200d4021802702ce107c1904043800614640a3847f0232010c0ac4185950a0272084c109050104de2f48001026d04f6117819d007e3d2a09bc10f05e6178209ac3a302be28dc4f4808f1449043e2f480011fad04260d881811c290036096800d020f041c6cb819d18dd041e0d8813482030b1c0a387cb229e068c30690df008a0bfc4cc8678818b0ec40c340ab950629a41368a8a803f007c0708a90803f052c509801f027e27dc0628a6f01562ad40b78ab30cea2a040808341145a24ac12d4101803e04fc4fb814b1426031453780ab156a05bc5598675150214e41bb83a31196000c15181c9256e0944354807b10223e7444b80c7155a144427992d702020234473878914b502ae0a58a13003e14e409f89f706ee041c54090b710fe02ac321930a81570314537814b1426007c09f89f7020e2a041318a4506ee42dc28b8335263a28b43e280aa820f041c559801f027e27dc0a58a13018a29bc08490f10af60b3452d4109827e27dc0a58a13003e2914a0c934b09c5041e00f813f13ee052c50980c514de19d40838a81068228b449581ed2831007e55b8109018a29bc1df801f156a04fc4fb82bd148a07b415f8a2c82132adc09f89f7018a29bc0a58a1300062a040848ab3066e0f4c03d810f156a1d6c0c28ff50d0a0a6c077410f827e27dc1bb814b14264adc40983a3000621842c18aac821304fc4fb80c514de052c509800302de022c55a807b057a14dc0988a45056e064452d80f9214604f2083c14b14260e8c001886116da07f455640c5800603140cf89f6818b052c50980e115220e8c08380030e7e2ad40848aad018a13146298ab700f6094c54041098006041c0a58a1301c22a441d1873f156a113c40880c7156e003c13b410781c22a445598109156a0b540a58a130006041c4fb810f156e0f8c0458a8100f64fe455682bd24622912087c14b02122ad416a8a91020e27dc55980030eca284c0878851037a2ab43549362821f052c5098a91056e296c19d832f145a2a049cc827082132acc0848ab701c22a441388a910296284c1d8815f000609740cf89f7056e023c6c08a5b06760cbc13541098296284c00183e30116067c540807b13ee20cc0d18a90816328b40058a2e80bb000c084819900ba287c53d921f06761f4c51c898f03e202c442b807a80bb0f1c15e8a5103da28e42bd805c82130de41e5823f0212204c3378a7b07aa0e3c490410980062b040ae83790796204c2c1807b124209740cc8a1f0a6e023c087409b800604dc00186e5033e280c56a81d7151a042404e818d0135075e1d18379000607845b888130b062b02084c003033e280c28b884314f60e3c16381ed1926042451c418d95aa0f1c001819f1406145c0cc8a1f0746210c53d818d151a051c16381d7068228e46468c46831b0e8c1218002826f066450f40ef857a02760018a4d01de01ec0708a41026e067c4f5809d031a291c0f38a510eb6293c8fc9381112a28f43c992df1aae28fa0f3c14b140e19d40628a3f147a079c15b8a3a83cf052c50385391256239c51086a90585063652680ef00f603845208003033e27ac04e81e714a206342ca8a3d270a204406382f1140d063652680ef00f603845208003033e27ac04e81e714a2293c0c6827283cf000c00788df149e28fc2c188ac826f000c077807b03ce291c52680e1148204dc52793fd033e06644f58a07031a160c52888131d4e078451f41e7949a03845208137149e4ff4077807b000647e4446819f13d6079c5288ea7147e0e7c5b841e780060e945b88861270228fc1a08a3d03322884503892b059a28ea09bc0e101de01ec526813f13d6079c5238003148204dc5288ea7147e314c51e839311fa19e209bc0030332281c0628675147a28fc7fa86d7026e291415b82ed14760d044958a2083cf29040018847147a06640078a0714a207f49c241b9901e00042f4414b8332000a077c1af1499) (q (ReplayFast.packedGroup 6 0x24c08c8f1a815f067c0be8165015d016e08d84230246181402d80931e8104660cf814f01c2108c02d8043010a021c08d8a9b15160cbc53c918b016a3d0454d832f14f2108c0b980a7838a0e3c859827a812b2af40a78abe812704fc00589f90846016c08d80930186291c14980a71966083a049c043150604fc08d809504fa024c9b94095846a07145388095065e03845494095836a3c92049c095027e27e408d826704f629c41c4839715260a4455f401b82ae04b2006c19f06da024c0ab8151023220f42e6803504d60034096825b07f2006c49f409388fe09940f3836d033e046c01a826b03e6041c049904a8237067c1398083023601c423f908b03ce00d4135843902ae041a038c08302a601c424283f70601054e0cf8083022e052413980e1027e1dbc0a9859b0b4a1864096807118b6032c5cc8043102d054e041815300e212141fb861282a703840cf8083022e0524139876f0c3e020c0a5813f00e2054c065816a82fb045c0b38fc4810709cc08d817d003e50bc091826b21a604b44978abc8097067c0254023804601c40a5811b04e60fdc25b809901da286a038c417022e067c1fc803501061402011c1e107f2046c0be8273285e008c0aa812d07ee0262011d42f02962854011827302b209ac0cc807103d206cc5aa40718c4601c483b8bc905f9078608d817d04e6055ca17827082fb063c23f91d8823709cc0cf85a303c209840c7847f03f20fe4396862322f21874819838f023605f41b2948e84c3247413081eb820a05220f0c5a304e6067c08b81d7082e1cb41b6940d1ff21a74242907f03d6026408340238296038450783a50e8609cc0a580e10bfa04fc0cf80230e3a1dbc0a481d709d6140c31193cb112a1e4c1bc8a1b13ce0adc0f0873f141228340358a0a804709cc0a58a1d0046007c081c61b01dd008e0a58a1d033e04140a4872d027e279c1398a1b0a2a008c505833d09e603e408181e71429008e0a58a1d04e604fc4f382bd013a14540cf810502920ddc50d83a50b2a28540118a0d0d5a0cdc0f092d709e6205404f80f90f1e2354330863284e7022c0cf814f0296038409f8273143a280456a8a9b06ee245c15e82bf149e28dc127939915160a043e2881110ee29e40e28fbb2382027c8a28abe8503067c7ce88971956445c45e87b709ee032414e846e84e7022c2fe8273103e1bd443f888b112a3e743c9827f141e22fc54e82e1006509fe04f808b056e0af415f8275140a281c3778a0b10ee00dc50642759f3a027c1c2815d0e220e8c0d580331472294402e86ef151a21dc53d403380661b62139c5fd0076022c4f389f314060adc15e82bf06f227b44f589e9273227c485b8ba52796007c287828b13f1075623f8264833306640cb81d4826b0afc09a8a0484e304b4135c5c30131012e0c7804a84cf030c04a8f98819f16740678706809f30a45c18c270672010c6074003809e000a024c049000503d607a80028223044400141f383e6000a02bc057000507660ec800284cb43ec00141ff83fe000a106c20d000505ae0b580028197032c00140eb81d6000a063c0c70005038e071800284c7489400140a38146000a008c0110005096e1a4800284a70c84001411f823e000a07ec0fd0005091e9188002848b091c001424396b6000a007c00f000509061418002829f053c001410d821a000a0bcc179000508fe9358002847b1f64001423785d6000a117c799000508ae5ab8002844f10cc001421d936e000a10cc8690005084e4178002840723f400141fd96b2000a0fcc49d000507de1f1800283e30a7c001419b8336000a0f4cba10005079ea55800283af2fc400141cf9092000a0ded2270005068e49d8002833f14ec00141918a7a000a0c7c519000506363ad8002830f11ec00141858eca000a0a6c75f000505262af8002828f1574001413b8ab6000a09cc559000504de2ab80028253155400141178a36000a080c101000502f605e8a9c821f166c2d1870882170d84805410988ba1e12080c55d027902d6091801e8143166c3cb409ba036000a04cc5e900021782048d03f00261faa033d3890861013e42488b308f6105c80d84a10e52368406590d503ee0242024c397244a3fcc3b586551299010e0a38003004600dc09b81a308f6010c1dd8049049e402a024c13f01860614984867e8087000c011855908f632740a385d10346150433c807300860e5c9128ff30ed6195405a4043806e000c0d18023050e300423d813f05e2010c00f81cd2812245c10981cf030e026a021c003006e068c33c8287028e000c0118037026e010c23d818f193a04f40ab814900e600d42ac808526fa26640138627083e21cc06b4039a54e00e201bc0030046156423d8c9d028e174402181a3027e150442b86c919e202a49bc83f908ba116425f870709f6167425e85e524c208cc0ac8037004e04940a6816f0bfa188c01c8245008b245c54d4039a8be27ca01bc11713c2043433c4023828e00dc9b28049000615040a380230d9212fc27d8299006e10f441180a910ae1744021901b007208f4384812d00ce0112024c14700461b2414c8003006e004c00a85610201011638493dd04f900e60a38003006e008c21e901b0d92028441186e500520c0c01c8159025a013c3818623003e042400c81231bc2080410e8f108073051c00180231046) (ReplayFast.packedGroup 6 0x8146658221006237f2029c031040a02dc10f8205037e0092018c2050062332c102803122ca1ec41dd8075030e064408b802520e6166c05086a7023e0524029912b023623bc0a7870301ba22c418c80b911f503768f9846d139d00c6102803100ea061c08b822904422eb48394031806202da05fca47057a2a4a05bc02510ba026a058c011209d0076631801d24a902be53e8131141d02a60828b7a814f207c54540998296283a04ac341225d02361fc8026810f021c1a083351511021e54c833914f901be7ce81f080c314d49038a1d13ce283c67e81f080bf018c5c0405994061ac44f840518b3608ec2f281bd0add00260288009028e38aa004c03f001101460048181007e386a012c117030e4432004c009004a021c02f8059022e06440c38417039e03d4026808d0b3e170c6248051230605da02cc02500b2017e6d78d830b3e1e5a02cc087004a00240378459012a020403083f704a601643bf9055008a017c74e8f7308d604dc24986e90e0a2af2030c009010240a422f845d10fa2e04048820b010a018202cc009010240a422f845904a602ec3bf90551cb63a747738e751ee63acc07381a700b20b942b6409580de051c7a7406f810e01bc0d88f4080df021c012800900de02541299055011901be043802500de0256048808c80c33b9c73a8f711e1a3dcc74e80611f4a074a037c4e9010e0094004806f011b06c47ab406fa0521fac82a80bf009a01bc13e809d03620a4a043c0250012384c711859f010e40a41f783f3017e37e40c78013009a40fc6f1806f04fa09a404e40878b86167c63c80090322061c20b81cf00a201346f483f508c2122c0ff904b1c0601eca42886b1c4e06bc6f790111c16081408e4025801206747098c79032e386c0128e27030e0206216819108b2412a012c1971c3631e42e98009004a11ac22d82971bde061c8148df908b2011443e8b8104162ea41128de8804b065c70d8653030e1bcc0cb8e1b18f2174c00490291bf20204245818f0ad2082c0128de9010b064422c8ba8810340a46fc86f30efe37a424981b70049018e0e7811f009a0fd42ba85710fce122202dc2b71445013e040806300b61cb402781290276051c083812d285e125c8194081828e046a031c05b0e5a01a45b783fc80b7013c0a3805b0ae21694096806900320ff202dc04f0252051c02d812d205250bc8e888992192096ca3a801307fa42b45b7856f08de1ccc0a5907504f1016e05a89e5009e051c8698069025200640ab83fd00f612a45b7871d034a0252027c129028e170c2cd8099030a18740ad85f3023621aa008c01900220882022c1390f9900e6541800b030e007a014c5e9019e465a00cc01102aa055c0348043285602248b28029008200e40228e491d1e3aac7658ef501ce069c031809b009e39b404684ab0fd2016c78f845d0031016e1038060809f004401c804502aa3aac02191651dea12bc0a581571d1e013c1878f211aba356ca0d813b1e45013e031942b1d96069c0738069011201047248029229a1eec3e084ab0fde0234736927708da0a1402d8f1e808b00e4034801101120104014804322ca50ac0ab8155029612bc022804f1d823a9471e81a900c6039c18381330f761f0425587ef011a399493b846d050a3b5c02dc5b903dd013e070814b027e055c0aa801103aa010ca15916500720114257805b009e06cc2498a350446082477f8f010b86456202dc1d528564594022808b043628bc5138493091a28a48b2805b146e27a45028a39070a23da02dc185172901167408e851d16082441f403982ae0044a15804322ca01a404480410072011402d81d50136004402181470101013e027808506820cd460a408596f20cdc5cf4081a2ca50ac10b80b080b706d40c081d502361144100805b1d29011601c818100d20044044804100864594a15815703aa05542e1809b008a046c100805b1d063a34040830704122dda02dc18109220b7c02d8e4503863c1a02dc209016100e603480110112010401c85c30136011400cc11b0032007a022c1470bd2033c2f24039836a06040ab84af047a3ccc74881df1e4500460008039030e004201cc001030e000408b819f006a02144a184950236021c07080af039e02dc24384b7004e1c2407680b301c9004608d80f500030214043805b0232009c053814700021c2c362870d008604fc008810d02de030c9409309241500460088085010e016c08c802704aa051c05380010e16042c06e4011814e016c0a380010e1a055c043801103aa010c0708d210cf208e40e282da800305540cf80a70152016c09c8147010e021409f80e1000208cc2ee8143097a10744ab802704b2117c22e80dd021225842fd8707013e030c2fe86630ed600e4022411d85c6158a053c26b00b6029c09c8147010e02140aa813f01c2067c08c83f7004e012404940a7814e055c043801103aa04fc0c58157010e00440ea80a70c4e016c02180ed103a037609c8085010e046422c80dd10e5046609c815502ae067c22c83e0814f021c042813f01c2462c08c8027014e024a08cc085010e462c013816702ae047402d81390022075409f80e1033e107c28084850126071417e85a30d3a0fdc3b540938186095a02dc05b02ae021c008801f016a046c0ab81d501263d04135864d1e7d016e0ab80870022075405a801f00b6)))) (q (q (ReplayFast.packedGroup 6 0x41a017c00500fa026c1f4895d030e045c0fe84170e2e094c03d8093078e00ba01ac1910bfa00ec03b83170062127c6d880df18c500c60c88187082e01dc18b80cb09b9001600281870062014c00dc3e70b46166c00d84a88063075c0c384170062001404983c7004a00d402c876f263e0184031816315ba0db403d81af03ea2b4c50d8a77146a20cc15b8a892732298a031c191082e00940308187022e094c03680e280c306440b0904b1211014e2fe803b0322024c1e3803503ae01840c28187082e001408b8253062e2e1c03d81150192052c029804515aa287c09f8d7d00de280a030c093078e075c081876e80b3001401a88ff03ae061404983c700f6052c0298045143e2b5409f8a0300ba08645de8a8c80a701ec0a581d7030a00c4049813f012221f40298059143a28dc92093991515016629a8093074a01644f38219113631fc3a48a0d0c524e4a02cd2411f3608bc1dd89f080a7024c0eb818500f614d40c38005022e038c02986a9248a0af444d89eb015a293a029c19103ae06141258729030e043c4b5927322a100865018ad50a2e210c0298ad3065e0174546400580b200140108191030e105c08b8071039e02e4059803512ae0232010c191030e105c08b8011027e01c456e8025039e46640268021170e049425c815880b3001402c81d7030e105c04983c7022e01c456e8025039e013401a8b8f189221cc0b887090edd01660c3918b00e2073c05c80b3011900f644d87c725aa027c7e44017941629a49cc8a24800b01ec00b803d000a280a01ec191002e2b0403d8059006228e40c38417022e05a401e838f10ea0714673808f0cc603e48338ad5029e131456940599242024a00bc14b0322061c03d8017142a01640a784c51435016604981d7057a281c1e38a1d0ede0adc504806118fe016444d4061941a04fc2bd81ca80b3086409f89e6802f024c0eb82bd01e6005c4f5809d045e06145274017832202c4079807b2482061c0188017019245443148639224e049c19583fd02b204849fb88e5144d005e0c8809301e602c405083c700f649040c3811700c20624314864322a200ec06d80590136018c67c801708710166354809f0172050405380588163064404980f3057a01ec0c38091029e0274050cd1d0c3600945c781ce81334e64517409381c2024c04c80a0814706bc54c409383ae03840c28a9b0146024c54e409980860262051c0990086026407081f7014309dc54c409981c202640c38a7d0752028454e811703d207f409f8a9b153227cc051807b098a04c46a68a93015a1f4a051c13f13e6028454e81e91536045c0fe8a990236003454991f711261e4442f809f039d028608b80e1030e00d4050807b05e204fc47f811b141e27cc5498063004a066c1178511013e2e3c3e28a9b2926347452040a181c21d0c05e80988127052c09f8a0f045e27ca048c0910c5a27b4504822f14c901760fb8a0300ba2b52048c2110a6a1d2444d8917056e08644f6408f832221d417b4033a4c600ca02bc15d00ad014e15e8052802f13ec00b4085820a03da03fc18526c5007625b801c80ef045c4594075820a100a031c18720a1016e0828cac80af03fc0f1405382be023a024c38f0639011e0828112808b01141d883a31539011650783a5143d00fe00a826b032a013c0a38f56807b2b042f584c504862b4a01cc191020a1c540c6821304561d1433c902d009100de0788a02805b089c33c402b94ba0adc5494029807a016c0e64017802613e491780628027005c00983e9284100660268988802b0054014802d0056038400c887d00f643cc084870b005f06bc143402d80520054029802b00d2006403d90f3215a12cc0fd402b8052005400c904e8053005401481570146075c0ec4029830e0054008804707e615c41954015802a01fc014802b1eba06c4712402b833a065c71040298052067c0fc8149022e4152014c1d70121005600a8053005200b409e8035030e01140158081205221f40428887005e06746fd8e2f044a37aa017cf7b1dd6089474f402d990e06746dc402b830e01145c04029802a04f4029802b096601ec0cf883d238e275c05d80090052061c2164029805612cc09e80d702f200a2015ce31033a3df2014c029033a38bc6fd8deb125a01da014cf7b1dd6397474f826f00ed0056014801308b2061c81f819f04d6170c00a803500a604fc01b8139005a10f46c8825310e63d5400f8f2302b20c3418585611ca6035402480cc805300ac014802d807e00b40cf826b00a600bc37f8e0d1c6220f41858037007100be01f802d04d600d46438459027221cc383402d88be379c029887d207e38140c3845d1c5a16e403d84b31c6204fc07486f9040a46946f2402b830e1faa014c0531c2e117c1358e71030e117409f8f51005221f481f807b1e061be425981a9052a394c7aa802b01d200b40038205060e04ac0694029830e04fc07084590322364401a825307f204e44ab8027012600d46c888731c2e09ac12e81591eaa04fc372803500a605d479180290e0e0b5417a830b040a0d0c76c8801005e06ea029c0531d62061c03a8eb500a63ac46868d0f036a067475780571be101d605880531d6237c46868d0f007e3abc82a8091031e504a029c1d700a6194475a405388e2064432786491d723aec0f5815a807b081401e403180a6) (q (ReplayFast.packedGroup 6 0xe5c0038013000227fc0a58147143600040038539056e298c001800509160e5c00983a5003e02d4042804f001600f47a087490c7e09ac79f4013832204140a48085002a05541358100800f00140c28075034a0fdc03d4005829604fc0018001003e001450089e713fe2e944458f9d000e07dc045874b13e1001e0028a03000a279c001801f14022e94445889724c627b44e083c703ca0af485b89e913d64e644f840058006000400f8007143a286c3028ba51116224c44a88970f221e4c0028a1f288e207c0ee82b714120afc017827f04990016001801f000e28745d288950f260004002801310ee282a009c001000e000c00f8a1d174a224c3c886051436511c40f82b714120e3c04f817f047d001e1d18003003e14540ae89c10002001c40888131f3a1f1c446816d28a62e9400e8ad115aa01740458214800f000c00f82bd0002220c15f800715a2293c48b8a3703062a2c1978a791fc6027c3f881d10f8a2b547ce808b0e95001e15f88830006000400f8605174a207c0ee888b013e3e74003832f1aa201ec13f8f95146a1bbc53b40078006007c302881f013e2e9444581dd018a0adc15f82bd07460004003805d04ea289c52a8a3f029a08fc37782d70155001e0018f95151228d40c18a62800b28340fb8a1a8003052c37280ef027e005c4f380070032001415f8cf913d200049cc89ef107227c2000c13f002e279c00c801300d6000200bc00700320f1c0098045000a1b94001801f06ee005c00d82bd1266072404e8a1d00f60e5c984824f057e3f2413c8a050046071c0a381450029006e00b8019000a1b941a08027140a3f8c0774017800e006414280050dca000c00f867505da031415e8341067a027400b8fe30036015451b40078dca0f1c09f80131406000c00f82bd013a00140228a1f00420e5c00c824f11d60a1415f80731f9209e451c81c514f6113c19e881305821f1c192933501f62b04003853700f60ba404140078006007c0528377045a001c12840218006007c5018ad50042077415f8a7b01f2307451c40198032004c00286e5078e000c00f82bd013a0adc4c1802914ce19d41768a55067a04bc529401d912e3e7438981ab0065006609f945e80270014372813f003a004ca2f83c703ca0af400c40138dca04fc00e8003003e27bc0098373102622346a28a01056e27b41e1823701dd007600286e5057a027400e8397034608dc0c6820306ba098c3318025056e09e452a81c114a5009637282bd013a007411b835d072e080c00283c71f7600a200ec6e50006007c15e809d000a007450e8025006201ec96f8a8b1aae204c3e3832501f2307415f8a3680631b9415e809d0e2e06b4545806b122d009600e8917003a29e450e844f10261f1c99a8abf0006007c19280f9067a1b9415e809d027e04d453c833d0e2e1b940018183151601cc1e9807b03ce0754040800c803b1b94001801f057a027428a8717000a2e9444a8793057e2f4415b801d004a00bc4218a6903062892017c003140a060c5064025856e28244218a52803b006c03581ed1445006e5138fe314a9006604e8fe313d10016001813f0186027c00f80050032007400d83770a2a0b04a2983370f9e22546a28025005e052c02a8982805f052c506401b827e006a00cc003027e030c002838f005e00c4163867b217600641a089e905a2517a00cc00301860e8c04f8019056e01544f64031805e0e8c001813f018600141c7809f13e20cdc00c80010406517a000c13f13e20cdc0018a03006e14e49208c95054601ec44e834b0ffa500c15f81db13d2000491a402f8746000c372813f018600141c7938b0df2027c00f83770a2a0b04a2982bf056e0cdc3e287cf1f3a225c44a8d45005e289c52a8a8b0092080c2fe8a8d2642497c0938649007d00be001813f018601cc1c7938b0df20b1c33d90b3125200bc51b818314c900be02a8a670de23252002c003027e030c04f801f000a00bc1d180310a2a0b04a2982b7066e0cf43e28a6914a6225c1698183034629ea018c02f07460014001813f0186027c4f7833d003200c44f881a314060adc9cc89ec80630644372813f013e00bc1d189ef067a006438a810502f6004c409883110223e7400180c3003e354441c807b1406003c0c681e9042627e402d83eb08e214342fe8066805f027c09f8003003e007401382c10035009e19e814b141500664e08003003e0f2c160881300f22802002c13f013e0064002801d8006030c04f83c7003e0e7400e8237004a181440f801a804b052c50e401d8296011200dc14b13cd006609f83a3000b0afc001801f13d2289419e82c08007001404983c70036000a009c9e713fe113c4f74003830e00640018b9701360104034814b027e01c41068089219e438c65483fc8007061c0f4811703fa09ac0968107219248bc03b80130972007424283f7114a184c0014019830e1c5c01281cf28aa01341fa8571004e041c03b805f0196121c1fc801911c619e2013c0110655006e0c88117000a061c0fe841700fa006c01281cf12360d1c1f4803102ce0d7c01381b900d2041a00dc191022e00140c381fd003600bc06491510d6e18d424f8317020e0db4195402f8322045c002818703fa00bc8a886b7093e0c5c6618197198100be0c8800500fa045c0c381fd006a026c1f4895d005e0d7c95681b900ca) (ReplayFast.packedGroup 4 0x12003c0e1000227cc001801f153618140038a93001609b4535400b81c200044f98a9b070a00140a6814b141e002c1ad90c1002e08741448706802f0014005835b2182022c03d800101c207dc53e814d0006007c18f906318e2222c975866319ce0144386400b829a3ed406c8240800f0384000822714ae2a6c4f9808b00f607dc0038a6b00061b7a003c00114fa0e9c1c287110006007c0a58a0f015e030429b819322361f4c3ea8249111a1ff402b92ea800b038401640018002001400383c70016005c56080d1062200aa00bc005027e001c00589f9000205bc538814b142a0f1c001801f05da02fc15b832f0676297404c8a828017001400081110006091c2b7824501fa0d443458185008e1c3403f8481019e090443686e28003052c005800115a6000c00f8a1b027e27fc15e82ed056e0274531801714ee02541978a3527322a2200bc001056e298c15e809d000a1c5403583c70002286c09f8003003e002c4ff82bd013a2b4c1768007157a001404388591469002e0008005078e08ac14340078002002c002800715a60f1c0f48039034a01ea005c191000a04140c28003003e002c24580a9029e1c5400b8014800f064424580050e2a0414001801f000e06140a780150152002c00bcd91034a40b403d400781de04fc00180050916))) (q (ReplayFast.packedGroup 3 0x38403d80070145002600080e1000e2a64118800101c2001c09f848b0012010c4d2400981c200040028003003e001c09f89f30296283c0628a9b09160e4c009400781c200040038a93000a000c00f813f029627cc50780c5153605bc53593350f8a3e7499081270029001e07080050e860004001801f027e052c4f98a0f018a2a6c07e8245048e0d4c1a8807b0b6602f487587c4800b03840028001153a000454c8007012e08ac5498a5704be29ac0a5800f141e01ec1588beb1482068c53e400780022a64001801f00022a6c30281b3035e2a4c03d803b0022012c00440058002038454e808b000a03cc00340058342) (q (ReplayFast.packedGroup 2 0x4001801f01c2001c004807b027e27cc0a58a0f018a2a6c0c280a2801303840008007028e0014001801f027e27cc0a58a0f018a2a6c0c2800d152606cc54c400781c200140008003003e001c54c80091526002c09f89f30a2a052c50780c5018e2a6c3e288470b6629ac02d949d0c2203e4075400b8002) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36713 : (runProg 6 (evenMask 217) (s36713,get4 s36713 0) p36713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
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
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h72 h76 h80 h92 h99 h100 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R (R Z4766 u8 8) u72 72),Z986,Z986⟩,⟨Z1830,(R Z5610 u100 100),Z1830,Z1830⟩,⟨Z2742,Z6812,Z2742,Z2742⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3857,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1146,(R (R Z4840 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u109 Z2115 109),Z6020,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2976,Z7178,Z2976,Z2976⟩⟩,⟨⟨Z477,Z4162,Z477,Z477⟩,⟨(R Z1359 u92 92),Z5163,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2328 109),Z6274,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3083,Z7594,Z3083,Z3083⟩⟩,⟨⟨(R Z745 u16 16),Z4466,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5363 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),Z6550,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3321,(R Z7845 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,(R (R Z4784 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u109 Z1917 109),(R Z5714 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2783 u120 120),(R Z6862 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z255,Z3886,Z255,Z255⟩,⟨(R Z1195 u88 88),(R (R (R Z4861 u8 8) u72 72) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2182,Z6078,Z2182,Z2182⟩,⟨Z2995,Z7285,Z2995,Z2995⟩⟩,⟨⟨Z504,Z4243,Z504,Z504⟩,⟨Z1406,Z5224,Z1406,Z1406⟩,⟨(R u109 Z2360 109),Z6372,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3176,(R Z7695 u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u80 Z819 80),Z4519,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1555 29),Z5401,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),Z6616,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4802 u8 8) u72 72),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1963,Z5799,Z1963,Z1963⟩,⟨(R u56 Z2843 56),Z6954,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4006 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4888 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2243 44),Z6138,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3031,Z7491,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z545 76),Z4347,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1431,Z5262,Z1431,Z1431⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6418,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3209,Z7743,Z3209,Z3209⟩⟩,⟨⟨Z907,Z4651,Z907,Z907⟩,⟨(R u93 Z1593 93),Z5440,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2603 113),Z6676,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3787,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1098 24),(R (R Z4821 u8 8) u72 72),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 Z2013 103),Z5976,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2942,(R Z7035 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4031 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1322,Z5093,Z1322,Z1322⟩,⟨(R u45 Z2299 45),Z6210,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3050,Z7543,Z3050,Z3050⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4399,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),Z5324,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),(R Z6504 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3297,Z7809,Z3297,Z3297⟩⟩,⟨⟨Z945,Z4727,Z945,Z945⟩,⟨Z1735,Z5514,Z1735,Z1735⟩,⟨(R (R Z2675 u100 100) u120 120),Z6723,(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z991,(R (R Z4770 u8 8) u72 72),Z991,Z991⟩,⟨Z1834,Z5623,Z1834,Z1834⟩,⟨(R u56 Z2750 56),(R Z6833 u92 92),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3868,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1154 24),(R (R Z4846 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2133 u97 97),(R Z6027 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2983,Z7210,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z488 76),Z4198,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1369,Z5199,Z1369,Z1369⟩,⟨(R u45 Z2332 45),Z6284,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7609,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z749 u16 16),Z4479,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5376 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),Z6558,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,Z7849,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u24 Z1007 24),(R (R Z4788 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1940,Z5735,Z1940,Z1940⟩,⟨Z2787,Z6876,Z2787,Z2787⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3983 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1199 u88 88),(R (R (R Z4866 u8 8) u72 72) u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2186 u108 108),Z6086,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2999,(R Z7319 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z524,Z4266,Z524,Z524⟩,⟨(R Z1410 u92 92),Z5233,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2364 109),Z6384,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3182 u64 64),(R Z7708 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4547,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5416,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),(R Z6626 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1056 29),(R (R Z4807 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1968,Z5861,Z1968,Z1968⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6982 u92 92),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z300,(R (R (R Z4011 u8 8) u72 72) u100 100),Z300,Z300⟩,⟨(R u93 Z1286 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2248 44),Z6152,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3035,(R Z7500 u64 64),Z3035,Z3035⟩⟩,⟨⟨Z554,Z4363,Z554,Z554⟩,⟨(R u29 Z1468 29),Z5296,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6430,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3235 u64 64),Z7756,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z922,Z4670,Z922,Z922⟩,⟨(R u24 Z1611 24),Z5457,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6688 u64 64),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3799,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1107 24),(R (R Z4826 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z5988 u92 92),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2959,(R Z7094 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4043 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,Z5106,Z1330,Z1330⟩,⟨(R u109 Z2315 109),Z6222,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3055 44),Z7553,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z671,Z4418,Z671,Z671⟩,⟨(R u93 Z1496 93),Z5340,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2496 49),(R Z6516 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3306,(R Z7814 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z958,(R (R Z4752 u8 8) u72 72),Z958,Z958⟩,⟨Z1756,Z5523,Z1756,Z1756⟩,⟨(R (R Z2679 u100 100) u120 120),Z6759,(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z995 24),(R (R (R Z4774 u8 8) u72 72) u100 100),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 Z1838 44),(R Z5666 u100 100),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2769,Z6842,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),Z3876,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,(R (R Z4850 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u44 Z2151 44),Z6035,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2987,(R (R Z7247 u64 64) u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z496 76),(R Z4214 u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1381,Z5207,Z1381,Z1381⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7625,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z758 80),Z4502,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1532 93),(R Z5381 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),(R Z6566 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1019,(R (R Z4793 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1948,Z5746,Z1948,Z1948⟩,⟨Z2828,(R Z6883 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z282,(R (R Z3994 u8 8) u72 72),Z282,Z282⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4871 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u44 Z2193 44),Z6102,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3018,(R Z7376 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z531,(R Z4275 u100 100),Z531,Z531⟩,⟨Z1415,Z5240,Z1415,Z1415⟩,⟨(R u45 Z2385 45),Z6391,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3198,(R Z7721 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4579 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5420,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2576 49),Z6658,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R (R Z4812 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1973,Z5954,Z1973,Z1973⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6993,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4021 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1299 93),(R (R Z4901 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2256 44),(R Z6166 u64 64),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3042,(R Z7520 u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4371,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1484 93),Z5305,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2469,Z6438,Z2469,Z2469⟩,⟨Z3259,(R Z7765 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z927,Z4687,Z927,Z927⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5470 u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6696,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R (R Z4831 u8 8) u72 72),Z1128,Z1128⟩,⟨Z2030,Z6000,Z2030,Z2030⟩,⟨Z2967,(R Z7136 u64 64),Z2967,Z2967⟩⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3062 44),(R Z7563 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z696,(R Z4430 u100 100),Z696,Z696⟩,⟨Z1500,Z5349,Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z6525 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3313,Z7833,Z3313,Z3313⟩⟩,⟨⟨Z967,(R (R Z4756 u8 8) u72 72),Z967,Z967⟩,⟨(R (R Z1760 u97 97) u100 100),(R Z5532 u100 100),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u113 Z2708 113),(R Z6778 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R (R Z4779 u8 8) u72 72),Z999,Z999⟩,⟨(R u109 Z1905 109),(R Z5708 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,Z6857,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,(R (R Z4856 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨Z2991,Z7269,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z500 76),Z4226,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1401,Z5213,Z1401,Z1401⟩,⟨(R u109 Z2356 109),Z6362,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7631 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4513 u100 100),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1536 93),Z5388,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2532 49),Z6608,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4798 u8 8) u72 72),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1956,(R Z5768 u100 100),Z1956,Z1956⟩,⟨(R u103 Z2832 103),(R Z6916 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z292,(R (R Z3999 u8 8) u72 72),Z292,Z292⟩,⟨(R u24 Z1212 24),(R (R Z4883 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u99 Z2230 99),Z6118,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3026,(R Z7391 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u76 Z541 76),(R Z4330 u100 100),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1422,Z5255,Z1422,Z1422⟩,⟨(R u45 Z2398 45),(R Z6406 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3205,(R (R Z7729 u64 64) u92 92),Z3205,Z3205⟩⟩,⟨⟨Z894,Z4599,Z894,Z894⟩,⟨(R u93 Z1583 93),Z5428,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2588 49),(R Z6670 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),(R (R (R Z4816 u8 8) u72 72) u100 100),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5964,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u113 Z2928 113),Z7013,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4026 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1311,Z5059,Z1311,Z1311⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6192 u92 92),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3046,(R Z7530 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4382 u100 100),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1488 93),(R Z5317 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2476 80),(R Z6448 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3291,Z7804,Z3291,Z3291⟩⟩,⟨⟨Z934,Z4706,Z934,Z934⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u56 Z2647 56),(R Z6707 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3467⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3850,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1142 u88 88),(R (R Z4836 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2047 56),Z6012,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2971,(R Z7166 u64 64),Z2971,Z2971⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨(R Z1355 u92 92),(R Z5150 u100 100),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2323 109),Z6256,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3072 44),(R Z7582 u92 92),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z722,Z4450,Z722,Z722⟩,⟨(R u29 Z1504 29),Z5356,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z6538,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,Z7840,Z3317,Z3317⟩⟩,⟨⟨Z971,(R (R Z4761 u8 8) u72 72),Z971,Z971⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5588 u100 100),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2720 113),Z6801,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,(R (R Z4767 u8 8) u72 72),Z988,Z988⟩,⟨Z1831,(R Z5614 u100 100),Z1831,Z1831⟩,⟨(R u56 Z2745 56),Z6813,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3860,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1147 u88 88),(R (R Z4842 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),Z6022,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,Z7180,Z2978,Z2978⟩⟩,⟨⟨Z478,Z4186,Z478,Z478⟩,⟨Z1360,Z5176,Z1360,Z1360⟩,⟨Z2329,Z6276,Z2329,Z2329⟩,⟨Z3089,(R Z7596 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z746 u16 16),Z4467,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),Z5366,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),Z6552,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3323,Z7846,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1004,(R (R Z4785 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1924,(R Z5715 u100 100),Z1924,Z1924⟩,⟨(R Z2784 u120 120),Z6869,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z264,(R (R Z3978 u8 8) u72 72),Z264,Z264⟩,⟨(R Z1196 u88 88),(R (R (R Z4862 u8 8) u72 72) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2183 u108 108),Z6080,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2996,(R Z7291 u64 64),Z2996,Z2996⟩⟩,⟨⟨Z505,Z4246,Z505,Z505⟩,⟨(R Z1407 u92 92),Z5226,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2361 109),Z6378,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3179 u64 64),(R (R Z7696 u64 64) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4526,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1556 29),Z5405,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),Z6618,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R (R Z4803 u8 8) u72 72) u100 100),Z1042,Z1042⟩,⟨Z1964,Z5840,Z1964,Z1964⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6958 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4007 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1254,(R (R Z4889 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u44 Z2244 44),Z6146,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3032,Z7493,Z3032,Z3032⟩⟩,⟨⟨(R u76 Z546 76),Z4350,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1437 u12 12),Z5267,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2420 109),Z6420,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3211,Z7745,Z3211,Z3211⟩⟩,⟨⟨Z908,Z4662,Z908,Z908⟩,⟨(R u93 Z1594 93),Z5441,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6680,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1099 24),(R (R Z4823 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5978,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2946,(R Z7067 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4038 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1323,Z5095,Z1323,Z1323⟩,⟨(R u45 Z2312 45),Z6212,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3051,Z7544,Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4402,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z5325,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),(R Z6510 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3300,Z7810,Z3300,Z3300⟩⟩,⟨⟨Z953,Z4730,Z953,Z953⟩,⟨Z1736,Z5518,Z1736,Z1736⟩,⟨(R Z2676 u120 120),Z6726,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z992,(R (R Z4771 u8 8) u72 72),Z992,Z992⟩,⟨(R u44 Z1835 44),Z5635,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2754,(R Z6834 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z194,Z3873,Z194,Z194⟩,⟨(R u24 Z1155 24),(R (R Z4847 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2136,(R Z6028 u64 64),Z2136,Z2136⟩,⟨Z2984,Z7217,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z489 76),Z4202,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1370,Z5201,Z1370,Z1370⟩,⟨(R u45 Z2333 45),Z6288,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7611 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z750,Z4486,Z750,Z750⟩,⟨(R u93 Z1529 93),(R Z5377 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),Z6560,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z7850 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1008 24),(R (R (R Z4789 u8 8) u72 72) u100 100),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1943,Z5737,Z1943,Z1943⟩,⟨(R u56 Z2789 56),(R Z6877 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z3986 u8 8) u72 72),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1200,(R (R (R Z4867 u8 8) u72 72) u100 100),Z1200,Z1200⟩,⟨Z2187,Z6090,Z2187,Z2187⟩,⟨Z3005,(R Z7343 u92 92),Z3005,Z3005⟩⟩,⟨⟨Z525,Z4267,Z525,Z525⟩,⟨(R Z1411 u92 92),Z5234,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2365 109),Z6386,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3183,(R Z7709 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4550,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),Z5417,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),(R Z6628 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),(R (R Z4808 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1969,Z5868,Z1969,Z1969⟩,⟨(R u56 Z2852 56),(R Z6984 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z314,(R (R Z4013 u8 8) u72 72),Z314,Z314⟩,⟨(R u93 Z1287 93),(R (R Z4895 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2250 44),Z6154,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3037,(R Z7512 u92 92),Z3037,Z3037⟩⟩,⟨⟨Z557,Z4366,Z557,Z557⟩,⟨(R u29 Z1469 29),Z5297,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2424 109),Z6432,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3237,(R Z7758 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z923,Z4671,Z923,Z923⟩,⟨(R (R Z1629 u16 16) u64 64),Z5459,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),Z6690,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1108 24),(R (R Z4827 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5990,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2962,(R Z7106 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4045 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1332,Z5108,Z1332,Z1332⟩,⟨(R u109 Z2316 109),Z6224,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3056,(R Z7556 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R Z693 u16 16),Z4422,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5342 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2497 49),(R Z6518 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3309,Z7815,Z3309,Z3309⟩⟩,⟨⟨Z959,(R (R Z4753 u8 8) u72 72),Z959,Z959⟩,⟨Z1757,Z5525,Z1757,Z1757⟩,⟨(R (R Z2680 u100 100) u120 120),(R Z6763 u64 64),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z996 24),(R (R Z4775 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1871,(R Z5669 u100 100),Z1871,Z1871⟩,⟨Z2770,Z6843,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,(R (R Z4852 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u44 Z2152 44),Z6038,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2988,Z7249,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z497 76),(R Z4215 u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1382,Z5208,Z1382,Z1382⟩,⟨(R u45 Z2337 45),Z6352,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7626 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z776,Z4506,Z776,Z776⟩,⟨(R u93 Z1533 93),Z5383,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),(R Z6567 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R (R Z4794 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1950,Z5752,Z1950,Z1950⟩,⟨(R u103 Z2829 103),(R Z6900 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z283,(R (R Z3995 u8 8) u72 72),Z283,Z283⟩,⟨(R u24 Z1206 24),(R (R Z4873 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2199 44),Z6106,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3022,Z7383,Z3022,Z3022⟩⟩,⟨⟨(R Z536 u12 12),Z4314,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1417,Z5241,Z1417,Z1417⟩,⟨(R u45 Z2386 45),Z6392,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3199,(R (R Z7722 u64 64) u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4583 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5421 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),Z6660,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,Z5956,Z1974,Z1974⟩,⟨(R u49 Z2895 49),(R Z7000 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4022 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1304,(R (R Z4902 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u44 Z2259 44),(R Z6168 u64 64),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3043,(R (R Z7521 u64 64) u92 92),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z593 76),Z4374,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1485 93),Z5310,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2470 80),Z6440,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3260,(R Z7767 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z931,Z4691,Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5471 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z6698 u64 64),Z2628,Z2628⟩,Z3462⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3843,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1138,(R (R Z4832 u8 8) u72 72),Z1138,Z1138⟩,⟨Z2041,Z6006,Z2041,Z2041⟩,⟨Z2968,(R Z7151 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,Z5135,Z1351,Z1351⟩,⟨(R u109 Z2320 109),Z6244,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3066 44),(R Z7565 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z708 80),Z4435,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1501 29),Z5352,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),(R Z6528 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3314 u120 120),Z7834,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z968,(R (R Z4757 u8 8) u72 72),Z968,Z968⟩,⟨(R (R Z1761 u97 97) u100 100),Z5533,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u113 Z2713 113),(R Z6795 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1000 24),(R (R Z4781 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1906 109),(R Z5710 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,Z6858,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,(R (R Z4857 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2179,(R Z6058 u92 92),Z2179,Z2179⟩,⟨Z2992,(R Z7271 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z501 76),Z4230,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1402,Z5219,Z1402,Z1402⟩,⟨(R u109 Z2357 109),Z6364,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7689 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4514 u100 100),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1552,Z5389,Z1552,Z1552⟩,⟨(R u113 Z2549 113),Z6610,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R (R Z4799 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1957,(R Z5776 u100 100),Z1957,Z1957⟩,⟨(R u103 Z2833 103),(R Z6931 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z293,(R (R Z4002 u8 8) u72 72),Z293,Z293⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4884 u8 8) u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u99 Z2232 99),(R Z6126 u92 92),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3028,(R Z7394 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u76 Z542 76),Z4334,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1424,(R Z5258 u100 100),Z1424,Z1424⟩,⟨(R u109 Z2409 109),(R Z6408 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3206,(R Z7730 u92 92),Z3206,Z3206⟩⟩,⟨⟨Z904,Z4615,Z904,Z904⟩,⟨(R u93 Z1590 93),(R Z5433 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),(R Z6672 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1091,(R (R Z4817 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5966,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u113 Z2933 113),Z7022,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4027 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1316,Z5070,Z1316,Z1316⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6194,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3047,Z7540,Z3047,Z3047⟩⟩,⟨⟨Z618,(R Z4383 u100 100),Z618,Z618⟩,⟨(R u93 Z1489 93),Z5318,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2477 80),(R Z6494 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3293,Z7805,Z3293,Z3293⟩⟩,⟨⟨Z936,Z4722,Z936,Z936⟩,⟨Z1723,Z5493,Z1723,Z1723⟩,⟨Z2652,(R Z6708 u64 64),Z2652,Z2652⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3852,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1143 u88 88),(R (R Z4837 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2058 103),Z6014,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2972,(R Z7169 u64 64),Z2972,Z2972⟩⟩,⟨⟨Z465,Z4146,Z465,Z465⟩,⟨(R Z1356 u92 92),(R Z5154 u100 100),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2324 109),Z6262,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3074 u64 64),(R (R Z7587 u64 64) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z724,Z4458,Z724,Z724⟩,⟨(R u29 Z1505 29),Z5357,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z6540,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,(R Z7841 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z979,(R (R Z4762 u8 8) u72 72),Z979,Z979⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5596,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2731,(R Z6805 u64 64),Z2731,Z2731⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R (R Z4768 u8 8) u72 72),Z989,Z989⟩,⟨(R u44 Z1832 44),(R Z5615 u100 100),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2748 56),(R Z6817 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u76 Z175 76),Z3861,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1148,(R (R Z4843 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z6024,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z7205,Z2979,Z2979⟩⟩,⟨⟨(R Z483 u12 12),Z4190,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1363,Z5194,Z1363,Z1363⟩,⟨(R u45 Z2330 45),Z6278,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3099 u108 108),Z7606,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4474 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5373 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6554,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3324,(R Z7847 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R (R Z4786 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1936,(R Z5716 u100 100),Z1936,Z1936⟩,⟨Z2785,(R Z6873 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z265,(R (R Z3979 u8 8) u72 72),Z265,Z265⟩,⟨(R Z1197 u88 88),(R (R (R Z4863 u8 8) u72 72) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2184 u108 108),Z6082,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2997,Z7310,Z2997,Z2997⟩⟩,⟨⟨Z510,Z4250,Z510,Z510⟩,⟨(R Z1408 u92 92),Z5228,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2362 109),Z6380,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3180 u64 64),(R Z7706 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4531,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1557 29),Z5406,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2554 113),Z6620,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,Z5842,Z1966,Z1966⟩,⟨(R u56 Z2846 56),Z6963,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z298,(R (R (R Z4009 u8 8) u72 72) u100 100),Z298,Z298⟩,⟨(R u29 Z1255 29),(R (R Z4891 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2245 44),Z6148,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3033,Z7495,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z547 76),Z4358,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1438 u12 12),(R Z5274 u100 100),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2421 109),Z6426,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3232 u64 64),Z7746,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z920,Z4666,Z920,Z920⟩,⟨(R u93 Z1595 93),Z5447,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2605 113),Z6682,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R (R Z4824 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5980,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2953,Z7085,Z2953,Z2953⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4039 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1327,Z5103,Z1327,Z1327⟩,⟨(R u109 Z2313 109),Z6214,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,(R Z7545 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4410,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z5328,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),(R Z6512 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3302,(R Z7811 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z954,Z4731,Z954,Z954⟩,⟨Z1737,Z5521,Z1737,Z1737⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6730 u64 64),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z993,(R (R Z4772 u8 8) u72 72),Z993,Z993⟩,⟨(R u44 Z1836 44),(R Z5653 u100 100),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2759,(R (R Z6838 u64 64) u92 92),Z2759,Z2759⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1158 24),(R (R Z4848 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2149 44),Z6030,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2985,Z7219,Z2985,Z2985⟩⟩,⟨⟨Z491,Z4206,Z491,Z491⟩,⟨Z1376,Z5205,Z1376,Z1376⟩,⟨(R u45 Z2334 45),(R Z6290 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7618,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z755 80),Z4491,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1530 93),(R Z5379 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2525 49),Z6562,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3329,(R Z7851 u64 64),Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,(R (R Z4790 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1945,Z5740,Z1945,Z1945⟩,⟨(R u56 Z2796 56),(R Z6880 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z3990 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u24 Z1202 24),(R (R Z4869 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2188 u108 108),(R Z6098 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3006,(R (R Z7352 u64 64) u92 92),Z3006,Z3006⟩⟩,⟨⟨Z529,(R Z4273 u100 100),Z529,Z529⟩,⟨Z1412,(R Z5237 u100 100),Z1412,Z1412⟩,⟨Z2381,Z6388,Z2381,Z2381⟩,⟨Z3195,(R (R Z7711 u64 64) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4551,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5418,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),Z6654,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,(R (R Z4810 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1971,Z5898,Z1971,Z1971⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6987 u92 92),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z317,(R (R Z4014 u8 8) u72 72),Z317,Z317⟩,⟨(R u93 Z1292 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2253 44),Z6156,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3038,(R Z7514 u92 92),Z3038,Z3038⟩⟩,⟨⟨Z558,Z4367,Z558,Z558⟩,⟨(R u29 Z1477 29),Z5300,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,Z6434,Z2435,Z2435⟩,⟨Z3242,Z7761,Z3242,Z3242⟩⟩,⟨⟨Z924,Z4682,Z924,Z924⟩,⟨(R u80 Z1642 80),(R Z5464 u100 100),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6692,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),(R (R (R Z4828 u8 8) u72 72) u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5992,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2964,(R Z7118 u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4046 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5113,Z1341,Z1341⟩,⟨(R u109 Z2317 109),(R Z6232 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3060 44),Z7559,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z694 u16 16),Z4423,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1498 93),Z5343,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2502 49),(R Z6520 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3311 u120 120),(R Z7816 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z960,(R (R Z4754 u8 8) u72 72),Z960,Z960⟩,⟨Z1758,Z5526,Z1758,Z1758⟩,⟨Z2681,Z6771,Z2681,Z2681⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,(R (R Z4777 u8 8) u72 72),Z997,Z997⟩,⟨(R Z1894 u39 39),Z5690,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2777,Z6845,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R (R Z4853 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2156,Z6046,Z2156,Z2156⟩,⟨Z2989,Z7266,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z498 76),Z4218,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1383,Z5210,Z1383,Z1383⟩,⟨(R u45 Z2338 45),(R Z6358 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7629 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4507,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1534 93),Z5384,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),(R Z6568 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R (R Z4796 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1951,(R Z5754 u100 100),Z1951,Z1951⟩,⟨(R u103 Z2830 103),Z6903,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z290,(R (R Z3997 u8 8) u72 72),Z290,Z290⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4874 u8 8) u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z2215 u35 35),Z6108,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3023,(R Z7387 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R Z537 u12 12),Z4318,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1418,Z5244,Z1418,Z1418⟩,⟨(R u45 Z2394 45),(R Z6398 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3201,(R Z7725 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4587 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5422,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3764,Z87,Z87⟩,⟨(R u93 Z1082 93),(R (R Z4814 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,Z5958,Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z7010,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4023 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1307,(R (R Z4903 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u44 Z2263 44),Z6178,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3044,Z7523,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4375,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1486 93),Z5311,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2471 80),Z6444,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3261,(R Z7768 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z932,Z4698,Z932,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5474,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2645 56),(R Z6700 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3463⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3847,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1139,(R (R Z4833 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u56 Z2042 56),Z6008,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2969,Z7158,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z452 65),Z4134,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1353,(R Z5138 u100 100),Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R Z6252 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,(R Z7578 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z714,Z4442,Z714,Z714⟩,⟨(R u29 Z1502 29),(R Z5353 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R (R Z6530 u64 64) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3315 u120 120),Z7835,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z969,(R (R (R Z4758 u8 8) u72 72) u100 100),Z969,Z969⟩,⟨(R (R Z1762 u97 97) u100 100),Z5535,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2714 113),Z6798,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1001 24),(R (R Z4782 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5711 u100 100),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2781 u120 120),Z6860,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1192,(R (R Z4858 u8 8) u72 72),Z1192,Z1192⟩,⟨Z2180,Z6062,Z2180,Z2180⟩,⟨Z2993,Z7278,Z2993,Z2993⟩⟩,⟨⟨Z502,Z4234,Z502,Z502⟩,⟨Z1403,Z5220,Z1403,Z1403⟩,⟨(R u109 Z2358 109),Z6370,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R Z7692 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4515 u100 100),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1553,Z5397,Z1553,Z1553⟩,⟨(R u113 Z2550 113),Z6612,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1039 u92 92),(R (R Z4800 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1961,(R Z5786 u100 100),Z1961,Z1961⟩,⟨(R Z2835 u120 120),Z6949,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4003 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4886 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u99 Z2235 99),(R Z6128 u92 92),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3029,(R Z7396 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u76 Z543 76),Z4342,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1426,Z5259,Z1426,Z1426⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6410,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3207,(R (R Z7731 u64 64) u92 92),Z3207,Z3207⟩⟩,⟨⟨Z905,Z4618,Z905,Z905⟩,⟨(R u93 Z1591 93),Z5434,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2600 u35 35),Z6673,(R Z2600 u35 35),(R Z2600 u35 35)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R (R Z4819 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5968,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u113 Z2934 113),(R Z7026 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z343,(R (R Z4029 u8 8) u72 72),Z343,Z343⟩,⟨Z1317,Z5073,Z1317,Z1317⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6196,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3048,Z7541,Z3048,Z3048⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4386,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5320,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2481 80),(R Z6496 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3294,(R Z7807 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z941,Z4723,Z941,Z941⟩,⟨Z1733,Z5498,Z1733,Z1733⟩,⟨Z2663,(R Z6710 u64 64),Z2663,Z2663⟩,Z3489⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3854,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1144 u88 88),(R (R Z4838 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6016,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨Z2973,(R Z7171 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z466,(R Z4151 u100 100),Z466,Z466⟩,⟨(R Z1357 u92 92),(R Z5155 u100 100),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2325 109),Z6264,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3079,Z7589,Z3079,Z3079⟩⟩,⟨⟨Z741,Z4462,Z741,Z741⟩,⟨(R u29 Z1506 29),Z5360,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),Z6546,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,(R Z7842 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z980,(R (R Z4763 u8 8) u72 72),Z980,Z980⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R Z5598 u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨Z2734,(R Z6807 u92 92),Z2734,Z2734⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z990 24),(R (R Z4769 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u44 Z1833 44),(R Z5616 u100 100),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2749 56),(R Z6831 u92 92),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u76 Z181 76),Z3866,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1151 24),(R (R Z4844 u8 8) u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2122 109),(R Z6026 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,Z7207,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z486 76),Z4194,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1368,(R Z5198 u100 100),Z1368,Z1368⟩,⟨(R u45 Z2331 45),Z6280,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7607,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R Z748 u16 16),Z4478,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5375 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,Z6556,Z2522,Z2522⟩,⟨Z3325,(R Z7848 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3641,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1006 24),(R (R Z4787 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1937,Z5732,Z1937,Z1937⟩,⟨(R Z2786 u120 120),Z6875,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z267,(R (R Z3982 u8 8) u72 72),Z267,Z267⟩,⟨(R Z1198 u88 88),(R (R (R Z4865 u8 8) u72 72) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2185 u108 108),Z6084,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2998,Z7312,Z2998,Z2998⟩⟩,⟨⟨Z512,Z4254,Z512,Z512⟩,⟨(R Z1409 u92 92),Z5229,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2363 109),Z6382,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),(R Z7707 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4543,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5410,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),Z6624,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1051 29),(R (R Z4806 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1967,Z5851,Z1967,Z1967⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6970 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4010 u8 8) u72 72) u100 100),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2247 44),Z6150,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3034,Z7496,Z3034,Z3034⟩⟩,⟨⟨(R u76 Z548 76),Z4362,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1439 u12 12),Z5295,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6428,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3234 u64 64),(R Z7747 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z921,Z4667,Z921,Z921⟩,⟨Z1606,(R Z5454 u100 100),Z1606,Z1606⟩,⟨(R u113 Z2612 113),Z6684,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R (R Z4825 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u103 Z2019 103),(R Z5986 u92 92),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2958,Z7087,Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4042 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z5104,Z1329,Z1329⟩,⟨(R u109 Z2314 109),Z6218,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3054,Z7552,Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4414,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5330 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2494 49),(R Z6514 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3303,Z7812,Z3303,Z3303⟩⟩,⟨⟨Z957,(R (R Z4751 u8 8) u72 72),Z957,Z957⟩,⟨Z1755,(R Z5522 u100 100),Z1755,Z1755⟩,⟨(R Z2678 u100 100),(R Z6747 u64 64),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z994 24),(R (R Z4773 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1837,Z5656,Z1837,Z1837⟩,⟨Z2768,Z6840,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1160,(R (R (R Z4849 u8 8) u72 72) u100 100),Z1160,Z1160⟩,⟨(R u44 Z2150 44),Z6034,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2986,(R Z7238 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z492,Z4210,Z492,Z492⟩,⟨Z1380,Z5206,Z1380,Z1380⟩,⟨(R u45 Z2335 45),(R Z6292 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,(R Z7622 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z757 80),Z4494,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1531 93),(R Z5380 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),Z6564,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3333,(R Z7852 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,(R (R Z4792 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1947,Z5745,Z1947,Z1947⟩,⟨(R u103 Z2827 103),(R Z6882 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z281,(R (R Z3991 u8 8) u72 72),Z281,Z281⟩,⟨(R u24 Z1203 24),(R (R Z4870 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2189,(R Z6100 u64 64),Z2189,Z2189⟩,⟨Z3009,(R Z7361 u64 64),Z3009,Z3009⟩⟩,⟨⟨Z530,(R Z4274 u100 100),Z530,Z530⟩,⟨Z1414,Z5238,Z1414,Z1414⟩,⟨(R u45 Z2383 45),Z6390,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3196,(R Z7720 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4555 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5419,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,Z6656,Z2575,Z2575⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,(R Z5951 u64 64),Z1972,Z1972⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z6991 u64 64) u92 92),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4015 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2254 44),Z6162,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3041,(R Z7516 u92 92),Z3041,Z3041⟩⟩,⟨⟨Z564,Z4370,Z564,Z564⟩,⟨(R u29 Z1483 29),Z5302,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6436,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3258,(R Z7762 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z926,Z4683,Z926,Z926⟩,⟨(R u80 Z1648 80),(R Z5466 u100 100),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2616 113),Z6694,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3823,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1114,(R (R Z4829 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u103 Z2027 103),Z5998,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2965,(R (R Z7127 u64 64) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4047 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,Z5114,Z1342,Z1342⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3061,(R Z7560 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R Z695 u16 16),Z4427,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1499 93),Z5345,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),(R Z6524 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3312 u120 120),(R Z7817 u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z962,(R (R Z4755 u8 8) u72 72),Z962,Z962⟩,⟨(R (R Z1759 u97 97) u100 100),Z5527,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u49 Z2682 49),Z6774,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,(R (R Z4778 u8 8) u72 72),Z998,Z998⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5700,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2778,(R Z6847 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,(R (R Z4854 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2170,Z6048,Z2170,Z2170⟩,⟨Z2990,Z7267,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z499 76),Z4219,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1400,Z5211,Z1400,Z1400⟩,⟨(R u45 Z2339 45),(R Z6360 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7630,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4510,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1535 93),Z5385,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),Z6606,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4797 u8 8) u72 72),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1953,(R Z5758 u100 100),Z1953,Z1953⟩,⟨Z2831,Z6909,Z2831,Z2831⟩⟩,⟨⟨Z291,(R (R Z3998 u8 8) u72 72),Z291,Z291⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4875 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u99 Z2229 99),Z6114,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3024,Z7390,Z3024,Z3024⟩⟩,⟨⟨(R u76 Z539 76),Z4322,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1420,Z5245,Z1420,Z1420⟩,⟨(R u45 Z2395 45),(R Z6400 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3202,(R (R Z7726 u64 64) u92 92),Z3202,Z3202⟩⟩,⟨⟨Z883,Z4594,Z883,Z883⟩,⟨(R u93 Z1582 93),Z5424,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2586 49),Z6668,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3420⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨(R u93 Z1083 93),(R (R Z4815 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1976,Z5962,Z1976,Z1976⟩,⟨(R u113 Z2927 113),Z7011,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z340,(R (R Z4025 u8 8) u72 72),Z340,Z340⟩,⟨Z1310,Z5058,Z1310,Z1310⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6180,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3045,Z7527,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4381 u100 100),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1487 93),Z5314,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2475,(R Z6446 u64 64),Z2475,Z2475⟩,⟨Z3263,Z7803,Z3263,Z3263⟩⟩,⟨⟨Z933,Z4702,Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5479,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2646 56),(R Z6706 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3849,Z141,Z141⟩,⟨Z1140,(R (R Z4835 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u56 Z2044 56),Z6010,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2970,Z7165,Z2970,Z2970⟩⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,⟨(R Z1354 u92 92),Z5141,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2322 109),Z6254,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u44 Z3068 44),(R Z7580 u92 92),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z715,Z4447,Z715,Z715⟩,⟨(R u29 Z1503 29),Z5354,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3316 u120 120),(R Z7836 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z970,(R (R Z4759 u8 8) u72 72),Z970,Z970⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5544 u100 100),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2719 113),Z6800,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1002 24),(R (R Z4783 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5712 u100 100),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2782 u120 120),Z6861,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1193,(R (R (R Z4859 u8 8) u72 72) u100 100),Z1193,Z1193⟩,⟨Z2181,Z6070,Z2181,Z2181⟩,⟨Z2994,(R Z7282 u64 64),Z2994,Z2994⟩⟩,⟨⟨Z503,Z4242,Z503,Z503⟩,⟨Z1404,Z5223,Z1404,Z1404⟩,⟨(R u109 Z2359 109),Z6371,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3175,(R Z7693 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4518,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1554 29),Z5400,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),Z6614,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3357⟩⟩,⟨⟨⟨Z61,Z3732,Z61,Z61⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4801 u8 8) u72 72),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1962,(R Z5787 u100 100),Z1962,Z1962⟩,⟨(R u56 Z2841 56),Z6951,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4005 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4887 u8 8) u72 72),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2238 u108 108),Z6130,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3030,(R Z7490 u92 92),Z3030,Z3030⟩⟩,⟨⟨(R u76 Z544 76),Z4346,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1428,Z5261,Z1428,Z1428⟩,⟨(R u109 Z2411 109),Z6412,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3208,Z7742,Z3208,Z3208⟩⟩,⟨⟨Z906,Z4619,Z906,Z906⟩,⟨(R u93 Z1592 93),Z5436,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),Z6674,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1096 24),(R (R Z4820 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5974,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u113 Z2939 113),Z7029,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4030 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1321,(R Z5078 u100 100),Z1321,Z1321⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6202,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3049,Z7542,Z3049,Z3049⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4394,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z5321,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u108 108),(R Z6502 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3296,Z7808,Z3296,Z3296⟩⟩,⟨⟨Z943,Z4726,Z943,Z943⟩,⟨Z1734,Z5510,Z1734,Z1734⟩,⟨Z2669,(R Z6712 u64 64),Z2669,Z2669⟩,Z3491⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3855,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1145 u88 88),(R (R (R Z4839 u8 8) u72 72) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),Z6018,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2975,(R Z7172 u64 64),Z2975,Z2975⟩⟩,⟨⟨Z476,Z4155,Z476,Z476⟩,⟨Z1358,Z5162,Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z6272,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,Z7591,Z3080,Z3080⟩⟩,⟨⟨Z742,Z4463,Z742,Z742⟩,⟨(R u29 Z1507 29),Z5362,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),Z6548,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,Z7844,Z3320,Z3320⟩⟩,⟨⟨Z985,(R (R Z4765 u8 8) u72 72),Z985,Z985⟩,⟨(R u44 Z1829 44),(R Z5608 u100 100),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2736 56),Z6810,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3581⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36713 ok36713)
