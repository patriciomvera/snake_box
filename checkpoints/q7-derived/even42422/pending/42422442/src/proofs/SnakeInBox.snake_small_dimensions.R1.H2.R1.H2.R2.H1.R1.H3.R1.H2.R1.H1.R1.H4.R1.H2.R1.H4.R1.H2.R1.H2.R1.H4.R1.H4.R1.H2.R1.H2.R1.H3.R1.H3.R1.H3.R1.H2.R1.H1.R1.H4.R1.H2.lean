import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s24637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 4496539676) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 138546786926622) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412305) (lf 828747553519894548) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298276040563618382004) (lf 1071964470836232230) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 22541129293831) (lf 963870386754863158) (lf 22541129293831) (lf 22541129293831)) (node (lf 34638441930775) (lf 1116992771199516712) (lf 34638441930775) (lf 34638441930775)) (node (lf 1549304248285167688) (lf 1108015261108060268) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 8389599329)) (node (node (lf 1225023080250851340) (lf 109955994943504) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4228309023) (lf 9150404811357684154414) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 7231862345302922264590) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 10551960982613777399830) (lf 100059182252060) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035271) (lf 109957605867592) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 936845489583292438) (lf 7315497005) (lf 7315497005)) (lf 3293529))) (node (node (node (lf 1597575) (lf 117653516083230) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852366) (lf 963869282075574302) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14295916691) (lf 828752501791981604) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 936849889374634040) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033287691) (lf 1135019267223158860) (lf 5033287691) (lf 5033287691)) (node (lf 135252279746710) (lf 1135024762163740712) (lf 135252279746710) (lf 135252279746710)) (node (lf 1728715) (lf 828737101985267720) (lf 1728715) (lf 1728715)) (lf 3449251)) (node (node (lf 10182981046450943836164) (lf 963865983540641808) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97926681079912863791333380) (lf 9298113871936450363438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1107963581577871374) (lf 6778560549) (lf 6778560549)) (lf 3506485)) (node (node (lf 99517413499013) (lf 1116987273641295900) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 117654187327566) (lf 15772262603) (lf 15772262603)) (node (lf 7449960495) (lf 1062946280089419812) (lf 7449960495) (lf 7449960495)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 112161125400616) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 6443089950) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 130852286480422) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131113) (lf 9002947964452679057476) (lf 8121131113) (lf 8121131113))) (node (node (lf 80999653353768227677749252) (lf 1135023667417153620) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711622837) (lf 9297978762848117375020) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 6051171644292049518604) (lf 16980353237) (lf 16980353237)) (lf 3375377)) (node (node (lf 14429642899) (lf 1116992771199516688) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821732469624815622) (lf 954862082686828596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 6789140490831622602772) (lf 7449927751) (lf 7449927751)) (lf 3547567)) (node (node (lf 22542605918217) (lf 1116992771199516700) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 698139315229851656) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385143260479568) (lf 8781541981979301953572) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3309943))) (node (node (node (lf 2617319431) (lf 107213927219244) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 1116987273641295912) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 1044936279022436408) (lf 135804653068487) (lf 135804653068487)) (lf 1024123)) (node (node (lf 43433863553039) (lf 5234720784) (lf 43433863553039) (lf 43433863553039)) (node (lf 1400987) (lf 9298113870836938735660) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 1062946278478807052) (lf 942181) (lf 942181)) (lf 3359007)) (node (node (lf 1269787) (lf 6443089936) (lf 1269787) (lf 1269787)) (node (lf 7047028807) (lf 7822338321638029361206) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 7231862349700968775702) (lf 136904835899593) (lf 136904835899593)) (lf 3539277)) (node (node (lf 11611234443) (lf 1135023662652096540) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784527) (lf 828747552983023628) (lf 52232238784527) (lf 52232238784527)) (node (lf 139104933028083) (lf 114361021104166) (lf 139104933028083) (lf 139104933028083)) (lf 10939072528)))) (node (node (node (node (lf 155655) (lf 5235040284) (lf 155655) (lf 155655)) (node (lf 130303739076749) (lf 94564442800158) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448785) (lf 85222217793558) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 1071965570347876390) (lf 2023543) (lf 2023543))) (node (node (lf 9740061023700435124228) (lf 1135014320695902262) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424767508503) (lf 963882476215304232) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 639585916427550728) (lf 761931) (lf 761931)) (lf 3162371)) (node (node (lf 1543675923) (lf 6442778640) (lf 1543675923) (lf 1543675923)) (node (lf 1515697) (lf 9298059828740921819182) (lf 1515697) (lf 1515697)) (node (lf 1990851) (lf 8781388847497343172622) (lf 1990851) (lf 1990851)) (lf 3391789)) (node (node (lf 303139) (lf 6442696732) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 1135017065582428232) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 96768029409316) (lf 139104127639757) (lf 139104127639757)) (lf 3473755))) (node (node (node (lf 1335443) (lf 136350381572126) (lf 1335443) (lf 1335443)) (node (lf 131403519221903) (lf 918834384642424862) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933445) (lf 936838892849070116) (lf 5704933445) (lf 5704933445)) (node (lf 16577880279) (lf 1044949474571255888) (lf 16577880279) (lf 16577880279))) (node (node (lf 7453250302387237781643) (lf 117653516173379) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136297) (lf 783720899605282860) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 1044931879700856840) (lf 1810525) (lf 1810525)) (lf 3383707)) (node (node (lf 12147925125) (lf 918833285130780688) (lf 12147925125) (lf 12147925125)) (node (lf 112713432342661) (lf 1116988373153349678) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 7231952417295469838350) (lf 15638241445) (lf 15638241445)) (lf 3473719)) (node (node (lf 1026919682631049378) (lf 95663954444316) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388921869) (lf 138546787385422) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 8560118002699601379364) (lf 16040943791) (lf 16040943791)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 6442999848) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 116554675683358) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653250196) (lf 108863463579718) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 991337) (lf 9076861042636729712710) (lf 991337) (lf 991337))) (node (node (lf 112711552835717) (lf 1135024766928781398) (lf 112711552835717) (lf 112711552835717)) (node (lf 499755) (lf 7822338316140471222316) (lf 499755) (lf 499755)) (node (lf 6510338127) (lf 738667307253137420) (lf 6510338127) (lf 6510338127)) (lf 3522833)) (node (node (lf 963870385950048390) (lf 963880277192015888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035945575462789314) (lf 9298113875234985246772) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 8560027921910960783380) (lf 6912794663) (lf 6912794663)) (lf 3260741)) (node (node (lf 57727112241161) (lf 954875276826345500) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 96767426232328) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 8707800041680603316260) (lf 16577896691) (lf 16577896691)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 1135001675037114412) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025317) (lf 963865983540641832) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917328870719638) (lf 1044942876092203076) (lf 999917328870719638) (lf 999917328870719638)) (lf 139104597410012)) (node (node (lf 81605370723237347941498886) (lf 136347495137296) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094074909) (lf 1116987273641721900) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 9002839847275296391180) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 1269907) (lf 116554675683344) (lf 1269907) (lf 1269907)) (node (lf 57729796874309) (lf 1116992771199713334) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425608) (lf 8707601875600417259542) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457359)) (node (node (lf 1417261) (lf 136347495694364) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 738668406630473742) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664576181) (lf 882806686598234150) (lf 139104664576181) (lf 139104664576181)) (lf 10939383824)))) (node (node (node (node (lf 1106053) (lf 13087014940) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 918829986595848222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027423944) (lf 936831194120192022) (lf 14027423944) (lf 14027423944)) (node (lf 13798705064518622167126) (lf 1062963868517138470) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 9740205152083120300038) (lf 963880277192015907) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93696104730989123407855654) (lf 116553870327848) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 8559928836122088685576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3252619)) (node (node (lf 12013723795) (lf 900814488306286608) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 9298077843139431333934) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 828740400520151054) (lf 7315726437) (lf 7315726437)) (lf 3408175)) (node (node (lf 1400995) (lf 117653515862044) (lf 1400995) (lf 1400995)) (node (lf 936859236700815496) (lf 9150539935839179931724) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 936838887815561252) (lf 130307497500845) (lf 130307497500845)) (lf 3514795))) (node (node (node (lf 872488965) (lf 138546787147806) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 1135007169977434142) (lf 11879702701) (lf 11879702701)) (node (lf 7852433429) (lf 11812429862) (lf 7852433429) (lf 7852433429)) (node (lf 16577650871) (lf 8707800052675719594040) (lf 16577650871) (lf 16577650871))) (node (node (lf 42333143932939) (lf 136352529055822) (lf 42333143932939) (lf 42333143932939)) (node (lf 1405189058262892584) (lf 7527082324569524437036) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 6510321693) (lf 8707691939896383438856) (lf 6510321693) (lf 6510321693)) (lf 3293449)) (node (node (lf 1237015) (lf 98962489376784) (lf 1237015) (lf 1237015)) (node (lf 8412634141899923931268) (lf 7896026217641687826484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 9002839848374808018958) (lf 16443547845) (lf 16443547845)) (lf 3277113)) (node (node (lf 30239724216359) (lf 918833285130780700) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162573) (lf 9298276022413756923988) (lf 59928820162573) (lf 59928820162573)) (node (lf 909421) (lf 7305793448880598712356) (lf 909421) (lf 909421)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 138549404860456) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 1117010363385823262) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839151127) (lf 129754184507500) (lf 5839151127) (lf 5839151127)) (node (lf 136905775554793) (lf 9076861061328427384936) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 112161729912970) (lf 1135043453861691459) (lf 112161729912970) (lf 112161729912970)) (node (lf 1007679) (lf 954857684640317484) (lf 1007679) (lf 1007679)) (node (lf 6375989279) (lf 7305649320498383061004) (lf 6375989279) (lf 6375989279)) (lf 3277079)) (node (node (lf 1237129) (lf 112155421147152) (lf 1237129) (lf 1237129)) (node (lf 1035945575395639430) (lf 1135006070466150452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 882786895388786708) (lf 15638257863) (lf 15638257863)) (lf 3211591)) (node (node (lf 57728185999369) (lf 1135019264605519900) (lf 57728185999369) (lf 57728185999369)) (node (lf 8117504253868195217548) (lf 1044920334828765192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108019665060905138) (lf 8707908128071660404772) (lf 1108019665060905138) (lf 1108019665060905138)) (lf 3441021))) (node (node (node (lf 9597689991) (lf 1116988373153112110) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 98962489376808) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1071965573368102982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139544861982818492)) (node (node (lf 11678113930) (lf 116553869934608) (lf 11678113930) (lf 11678113930)) (node (lf 8389107741) (lf 7896017207143898185774) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 6051198666989325418510) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 10478020865789331144716) (lf 1117010363385823248) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259970569) (lf 963870382258569270) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 828744798566662166) (lf 7449976939) (lf 7449976939)) (lf 3359063)) (node (node (lf 11068532865973856059428) (lf 95660598951966) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1712209) (lf 96767426281486) (lf 1712209) (lf 1712209)) (node (lf 136905641205973) (lf 1062950674377408550) (lf 136905641205973) (lf 136905641205973)) (lf 117660831105040)))) (node (node (node (node (lf 1597573) (lf 10939072542) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 95663954444318) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 1107970730551590934) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 1062977062656868390) (lf 16712130803) (lf 16712130803))) (node (node (lf 109960357789828) (lf 112161125417036) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669463) (lf 138546787237928) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 7674584199774221926408) (lf 1810587) (lf 1810587)) (lf 3318163)) (node (node (lf 29139004465171) (lf 1116987273641295888) (lf 29139004465171) (lf 29139004465171)) (node (lf 1663171) (lf 1116988373153202222) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1044913185855160334) (lf 7852630117) (lf 7852630117)) (lf 3375413)) (node (node (lf 55528894341157) (lf 810742494416699420) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1117004865827766348) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 1107975676205776932) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3424615))) (node (node (node (lf 1409392645) (lf 95668450738216) (lf 1409392645) (lf 1409392645)) (node (lf 3557187603) (lf 963882476215304222) (lf 3557187603) (lf 3557187603)) (node (lf 134705007206597) (lf 108862053597222) (lf 134705007206597) (lf 134705007206597)) (node (lf 991351) (lf 9003074058645175894072) (lf 991351) (lf 991351))) (node (node (lf 24740957921293) (lf 963886879429279828) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622839) (lf 9297969755648862617644) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 7674737322161552801800) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 10256632915856606773254) (lf 100060793061392) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 47834058006599) (lf 9298059832039456702516) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 6051207677487115059220) (lf 7449944167) (lf 7449944167)) (lf 3473723)) (node (node (lf 88859811084653856798556166) (lf 98962489376796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 1135043453861691488) (lf 114912724082885) (lf 114912724082885)) (node (lf 893033) (lf 9076680879959936892964) (lf 893033) (lf 893033)) (lf 3162487))) (node (node (node (lf 7231862348606289805445) (lf 954870334929666092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93091568025198314593337380) (lf 1135043453861691422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 882806692436803640) (lf 65426780905495) (lf 65426780905495)) (lf 1121531563521933496)) (node (node (lf 17043571204107) (lf 95660598853648) (lf 17043571204107) (lf 17043571204107)) (node (lf 1548459) (lf 1135001672419491884) (lf 1548459) (lf 1548459)) (node (lf 6510321745) (lf 882782497342275596) (lf 6510321745) (lf 6510321745)) (lf 3440925)) (node (node (lf 1515669) (lf 1117004865827602448) (lf 1515669) (lf 1515669)) (node (lf 40136939708425) (lf 7896107283534492270646) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1071938082556919828) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 3154468875) (lf 136347495546908) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898083468) (lf 698136016963354636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329169461) (lf 9076861023945032040484) (lf 68727329169461) (lf 68727329169461)) (lf 3211649))) (node (node (node (lf 13355835527) (lf 98962489499700) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 918834384642424872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967255) (lf 1099005862830047336) (lf 8120967255) (lf 8120967255)) (lf 1949918)) (node (node (lf 44531361898509) (lf 138546786844688) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058221) (lf 819750794927980590) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 6789077437138304417806) (lf 1876131) (lf 1876131)) (lf 3211559)) (node (node (lf 34636696838159) (lf 1135043453861691408) (lf 34636696838159) (lf 34636696838159)) (node (lf 7047028745) (lf 1135007169977778230) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 1044917583901671446) (lf 1941613) (lf 1941613)) (lf 3178841)) (node (node (lf 97318390292645) (lf 5234819102) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 1062934733740933134) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461493) (lf 891820483057057830) (lf 139104664461493) (lf 139104664461493)) (lf 136352529055760))))) (node (node (node (node (node (lf 155653) (lf 10939072540) (lf 155653) (lf 155653)) (node (lf 130304007577765) (lf 918828887084204062) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465169) (lf 1044920335634071572) (lf 5436465169) (lf 5436465169)) (node (lf 9150688575524852891828) (lf 936857579513495590) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 40133315338247) (lf 963877534855512118) (lf 40133315338247) (lf 40133315338247)) (node (lf 65425170178103) (lf 109956397858856) (lf 65425170178103) (lf 65425170178103)) (node (lf 1549304248956272712) (lf 1108015258960576620) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 1024097)) (node (node (lf 1225023080250851336) (lf 112155286634512) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4228243487) (lf 9297978763947629002798) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 7305649321597894688782) (lf 1990891) (lf 1990891)) (lf 3375401)) (node (node (lf 10551960982613777399822) (lf 112155286552604) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455614601) (lf 7896161336625625464904) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792429613) (lf 9002839852772854530070) (lf 68726792429613) (lf 68726792429613)) (lf 3342681))) (node (node (node (lf 1204363) (lf 117660831105054) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594819598) (lf 98962489376798) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 828752499644497956) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 1044936280431722552) (lf 16712130743) (lf 16712130743))) (node (node (lf 80396297311661228071944203) (lf 1135019269370642508) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1515577) (lf 136347495694376) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 1044909887320277000) (lf 1728667) (lf 1728667)) (lf 3482023)) (node (node (lf 10182981059645083369476) (lf 95663954444304) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926681115941660810297348) (lf 963865984212058158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 828759097989333006) (lf 15906709733) (lf 15906709733)) (lf 3359031)) (node (node (lf 125906229502117) (lf 1135001672419213340) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 1117010363385823310) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 7231952429390097743908) (lf 7449927759) (lf 7449927759)) (lf 3195245))) (node (node (node (lf 4630814725) (lf 10939383848) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 136347495546910) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 134150821412902) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 991349) (lf 9076861041537218084932) (lf 991349) (lf 991349))) (node (node (lf 81000834017446539126980612) (lf 117660831187030) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2039993) (lf 900814489917128748) (lf 2039993) (lf 2039993)) (node (lf 16980353229) (lf 792711609138135052) (lf 16980353229) (lf 16980353229)) (lf 3408145)) (node (node (lf 12282159239) (lf 1135007169977434128) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768159698950) (lf 963869282075787316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 7231862348601457147924) (lf 7449927719) (lf 7449927719)) (lf 3178821)) (node (node (lf 57727112241189) (lf 1135007169977434140) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 698140414741495816) (lf 114912724033677) (lf 114912724033677)) (node (lf 1990771) (lf 9002902910864219226148) (lf 1990771) (lf 1990771)) (lf 3342711))) (node (node (node (lf 4764803079) (lf 1116987273641484332) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573477) (lf 1135001672419213352) (lf 134702322573477) (lf 134702322573477)) (node (lf 122609976533143) (lf 1062950677531951160) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 25840603750411) (lf 116553869918224) (lf 25840603750411) (lf 25840603750411)) (node (lf 103366039781530) (lf 963864884700430380) (lf 103366039781530) (lf 103366039781530)) (node (lf 827459) (lf 7231952416195958210572) (lf 827459) (lf 827459)) (lf 3408159)) (node (node (lf 237595) (lf 136347495546896) (lf 237595) (lf 237595)) (node (lf 4899528713) (lf 918834385984782390) (lf 4899528713) (lf 4899528713)) (node (lf 1117020816129425608) (lf 7305649325995941199894) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359055)) (node (node (lf 15772000427) (lf 117654187327516) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 936833944040112140) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641320661) (lf 127555160834086) (lf 136905641320661) (lf 136905641320661)) (lf 4496621584)))) (node (node (node (node (lf 286727) (lf 116561319460892) (lf 286727) (lf 286727)) (node (lf 6936768500368374268044) (lf 1116987273641295902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416017) (lf 96767426347030) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 1098987168514752550) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9740205138888510980100) (lf 918844280247222307) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239992635415) (lf 112156629106728) (lf 30239992635415) (lf 30239992635415)) (node (lf 778315) (lf 792711608869699592) (lf 778315) (lf 778315)) (lf 3195139)) (node (node (lf 5570207763) (lf 136347495235600) (lf 5570207763) (lf 5570207763)) (node (lf 12617973936) (lf 7822338317239982850094) (lf 12617973936) (lf 12617973936)) (node (lf 1990819) (lf 9002749776382260445198) (lf 1990819) (lf 1990819)) (lf 3457325)) (node (node (lf 319523) (lf 136347495153692) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 9298276015816687157320) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 828752495148056612) (lf 139104127639725) (lf 139104127639725)) (lf 3490139))) (node (node (node (lf 1597587) (lf 136347495456798) (lf 1597587) (lf 1597587)) (node (lf 96768768688270) (lf 100060793061406) (lf 96768768688270) (lf 96768768688270)) (node (lf 5704933397) (lf 1044925283906158628) (lf 5704933397) (lf 5704933397)) (node (lf 16577880247) (lf 1108015262517346412) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 117660831105102) (lf 1155085) (lf 1155085)) (node (lf 66524279119913) (lf 9150368781461153497132) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321749) (lf 7231952413996934955016) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 14295408773) (lf 98961281417232) (lf 14295408773) (lf 14295408773)) (node (lf 125908377247941) (lf 1135002771931267118) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 7305739393590442262542) (lf 16443613413) (lf 16443613413)) (lf 3506487)) (node (node (lf 1026915284114751620) (lf 1116988373152940060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1135043453861691470) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 8707691955289546227748) (lf 16040911023) (lf 16040911023)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 13087014952) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 1117009263874179102) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 114361021718608) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 9003056057440805912656) (lf 8121032761) (lf 8121032761))) (node (node (lf 94567463469188) (lf 136350381572192) (lf 94567463469188) (lf 94567463469188)) (node (lf 516147) (lf 7896125292435443646508) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 792723703766220812) (lf 6510338079) (lf 6510338079)) (lf 3195157)) (node (node (lf 1237141) (lf 109957605818384) (lf 1237141) (lf 1237141)) (node (lf 963880284776317062) (lf 963869282746941492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118569510) (lf 9002749779680795328532) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3293509)) (node (node (lf 31338833158153) (lf 963882476215304220) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 828747552714588168) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 8781587017975575740452) (lf 16443662515) (lf 16443662515)) (lf 3375485))) (node (node (node (lf 2617434119) (lf 954870335063883822) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025301) (lf 95663954444328) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 1062957274601717828) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104597409980)) (node (node (lf 95667109314694) (lf 138546786828304) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389107765) (lf 1135001672419639340) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 8560226075896518934540) (lf 843843) (lf 843843)) (lf 3522847)) (node (node (lf 1269899) (lf 1117009263874179088) (lf 1269899) (lf 1269899)) (node (lf 44535120437257) (lf 1135007169977630774) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093896) (lf 9002749780780306956310) (lf 136355080093896) (lf 136355080093896)) (lf 3490127)) (node (node (lf 24741897609229) (lf 138546787385372) (lf 24741897609229) (lf 24741897609229)) (node (lf 100948774286038799349235726) (lf 738675560569667598) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028069) (lf 891813885987192870) (lf 139104933028069) (lf 139104933028069)) (lf 116553870237712)))) (node (node (node (node (lf 1138821) (lf 136352529055772) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 95662746484766) (lf 1433647) (lf 1433647)) (node (lf 1712332) (lf 1044920335768289302) (lf 1712332) (lf 1712332)) (node (lf 13798705064518622036022) (lf 1071971067906097190) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 9740205152083120300036) (lf 963880284506996808) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 93696104730989123407855638) (lf 117653516173352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 738665108229881864) (lf 1827037) (lf 1827037)) (lf 3260675)) (node (node (lf 14161436819) (lf 954857684640038928) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 954858784151945262) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 882783596853903374) (lf 7852597349) (lf 7852597349)) (lf 3440943)) (node (node (lf 1466531) (lf 6442778652) (lf 1466531) (lf 1466531)) (node (lf 1044945627757707400) (lf 963882476886474828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 1044925280483065892) (lf 139104127393965) (lf 139104127393965)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 138551552344094) (lf 1409359877) (lf 1409359877)) (node (lf 11879694508) (lf 1135017065582231582) (lf 11879694508) (lf 11879694508)) (node (lf 64327135043605) (lf 101158828163099) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 9002947957855609290808) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 42334217674763) (lf 138549404860494) (lf 42334217674763) (lf 42334217674763)) (node (lf 12416639157) (lf 810742496161595436) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 9002839845076273135624) (lf 6241820749) (lf 6241820749)) (lf 3326217)) (node (node (lf 47832446984211) (lf 1116991671687872528) (lf 47832446984211) (lf 47832446984211)) (node (lf 8412670170696942895236) (lf 819754094670823476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 9076626824669780443150) (lf 16443547813) (lf 16443547813)) (lf 3309881)) (node (node (lf 56628540153895) (lf 98961281417244) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 1117010363385905238) (lf 59928551661581) (lf 59928551661581)) (node (lf 909417) (lf 7674728330355460833316) (lf 909417) (lf 909417)) (lf 3195253))) (node (node (node (lf 11074183301) (lf 918828892922937388) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864341) (lf 1135024762163740702) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667591) (lf 130853696135278) (lf 7986667591) (lf 7986667591)) (node (lf 136905775554745) (lf 9076870070726705397868) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 918828891447050372) (lf 1135043458626453624) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417835) (lf 963864884029276204) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 7674584201973245181964) (lf 1827031) (lf 1827031)) (lf 3326231)) (node (node (lf 1515671) (lf 954875276826345488) (lf 1515671) (lf 1515671)) (node (lf 1646665) (lf 9298276004821570879540) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 891794094777745428) (lf 16577847527) (lf 16577847527)) (lf 3227975)) (node (node (lf 10920940896786378440740) (lf 116553870327836) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8707800064226900869260) (lf 1062934733338279944) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 9076843009546522525732) (lf 2007157) (lf 2007157)) (lf 3506557))) (node (node (node (lf 10134560903) (lf 963877534721294388) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 1116991671687872552) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510272597) (lf 1044949473161969744) (lf 6510272597) (lf 6510272597)) (lf 16577847519)) (node (node (lf 11678113926) (lf 117653515780112) (lf 11678113926) (lf 11678113926)) (node (lf 1548469) (lf 810743596881182766) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 666610812726706190) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 10478164998020038606868) (lf 1135024762163740688) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7047094345) (lf 9150548930943806783542) (lf 7047094345) (lf 7047094345)) (node (lf 16040960235) (lf 882787994900414486) (lf 16040960235) (lf 16040960235)) (lf 3408215)) (node (node (lf 11068532857727317475340) (lf 100059182333982) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412365) (lf 828747553117241358) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641205941) (lf 1071957873766367270) (lf 136905641205941) (lf 136905641205941)) (lf 10939531280)))) (node (node (node (node (lf 1138823) (lf 10939383838) (lf 1138823) (lf 1138823)) (node (lf 11142112669538808283150) (lf 1116988373152940062) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167571) (lf 90170355662884) (lf 5839167571) (lf 5839167571)) (node (lf 136905775538391) (lf 1108013059601661990) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1138699) (lf 963882483530252364) (lf 1138699) (lf 1138699)) (node (lf 101167352135830) (lf 116554675683368) (lf 101167352135830) (lf 101167352135830)) (node (lf 1827027) (lf 8560027915313891016712) (lf 1827027) (lf 1827027)) (lf 3326211)) (node (node (lf 46731190509587) (lf 1135001672419213328) (lf 46731190509587) (lf 46731190509587)) (node (lf 1728707) (lf 1135002771931119662) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1062927584633077774) (lf 7315693637) (lf 7315693637)) (lf 3391797)) (node (node (lf 88253503491431971867082756) (lf 954857684640038940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231115) (lf 9298276018015710412876) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930401964) (lf 828759099465728036) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3178857))) (node (node (node (lf 2483134469) (lf 107214061027368) (lf 2483134469) (lf 2483134469)) (node (lf 3691405331) (lf 112156629106718) (lf 3691405331) (lf 3691405331)) (node (lf 121510330671253) (lf 114359611818022) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147497) (lf 9076861034940148318264) (lf 8121147497) (lf 8121147497))) (node (node (lf 42333143965709) (lf 963886874261880899) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 7822239236948668891180) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 8560226073697495678984) (lf 6241755165) (lf 6241755165)) (lf 3162383)) (node (node (lf 10256777031044682629126) (lf 954863182198259728) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 56630687948871) (lf 7822338320538517733428) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986815079) (lf 675621310516346900) (lf 7986815079) (lf 7986815079)) (lf 3506491)) (node (node (lf 88859811120682653817520134) (lf 1116991671687872540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323595) (lf 129752774959212) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315726417) (lf 7674737337554715590692) (lf 7315726417) (lf 7315726417)) (lf 3211639))) (node (node (node (lf 1105927) (lf 94564442800163) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 918828887084204072) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038389123694614) (lf 891813891691561016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905708437688)) (node (node (lf 25839664226315) (lf 98959536390160) (lf 25839664226315) (lf 25839664226315)) (node (lf 1548443) (lf 7896161321232462676012) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 1098955282677284876) (lf 794717) (lf 794717)) (lf 3473693)) (node (node (lf 12416360585) (lf 1135019264605519888) (lf 12416360585) (lf 12416360585)) (node (lf 5436416071) (lf 900819987475267638) (lf 5436416071) (lf 5436416071)) (node (lf 8121032745) (lf 9076861015148939018260) (lf 8121032745) (lf 8121032745)) (lf 3195211)) (node (node (lf 7181033515) (lf 138546787237916) (lf 7181033515) (lf 7181033515)) (node (lf 61028331806795) (lf 738675560435449868) (lf 61028331806795) (lf 61028331806795)) (node (lf 112434676557187077582389332) (lf 101166881374246) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3244417))) (node (node (node (lf 13355901063) (lf 107214464090164) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 100060793061416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510256201) (lf 1071986464089030764) (lf 6510256201) (lf 6510256201)) (lf 16510730462)) (node (node (lf 44531361898505) (lf 94560953106448) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091061) (lf 7822239238048180518958) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 738668406764765198) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 52228882882575) (lf 2684600348) (lf 52228882882575) (lf 52228882882575)) (node (lf 114912455614661) (lf 9298276005921082507318) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389501035) (lf 1062931982679588886) (lf 8389501035) (lf 8389501035)) (lf 3211609)) (node (node (lf 97318390292621) (lf 117653515862046) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465225) (lf 738675560972320788) (lf 5436465225) (lf 5436465225)) (node (lf 139104664330421) (lf 936856480001851430) (lf 139104664330421) (lf 139104664330421)) (lf 138549404860432))))) (node (node (node (node (node (lf 548869) (lf 112163272884252) (lf 548869) (lf 548869)) (node (lf 103915728511117) (lf 954857684640038942) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223437) (lf 1062934734143586324) (lf 6510223437) (lf 6510223437)) (node (lf 9298262528114529304756) (lf 1044943972181000230) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 22541129293829) (lf 107214598307894) (lf 22541129293829) (lf 22541129293829)) (node (lf 31339772698647) (lf 1135017065582231592) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248956256328) (lf 792710509358055432) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 991329)) (node (node (lf 1225023080250834952) (lf 116553870016528) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1548473) (lf 900815588220796974) (lf 1548473) (lf 1548473)) (node (lf 1925315) (lf 7674584203072756809742) (lf 1925315) (lf 1925315)) (lf 3244331)) (node (node (lf 86441664369572064459407374) (lf 5234737180) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595147913) (lf 9150548940839411433544) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 8707800033984021921814) (lf 68726792233005) (lf 68726792233005)) (lf 3359067))) (node (node (node (lf 1335435) (lf 10939531294) (lf 1335435) (lf 1335435)) (node (lf 97318524510351) (lf 1116991671687872542) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 882795697320525860) (lf 14430134419) (lf 14430134419)) (node (lf 136905775440055) (lf 1062950678941237304) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9597722763) (lf 116553870327875) (lf 9597722763) (lf 9597722763)) (node (lf 31339772813353) (lf 138546787385384) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 1062924286098194440) (lf 1663131) (lf 1663131)) (lf 3514795)) (node (node (lf 12147925139) (lf 1116988373152940048) (lf 12147925139) (lf 12147925139)) (node (lf 117111747322053) (lf 9150548926545760272430) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 936845489046421518) (lf 16443580645) (lf 16443580645)) (lf 3408183)) (node (node (lf 125905692565637) (lf 954858784151683100) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053954476615417994) (lf 1135024762163740750) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449731119) (lf 7305739405685070168100) (lf 7449731119) (lf 7449731119)) (lf 3244397))) (node (node (node (lf 9463472261) (lf 6442778659) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 138546787237918) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 101166882185272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131113) (lf 8560226107782356140102) (lf 8121131113) (lf 8121131113))) (node (node (lf 81000834017453136196747268) (lf 1117010363385823299) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 516157) (lf 9150485875051465343020) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 7674512144379207122956) (lf 1826911) (lf 1826911)) (lf 3457297)) (node (node (lf 14429642887) (lf 918844280247222288) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 98962489589812) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 7305649324896429572116) (lf 7986798663) (lf 7986798663)) (lf 3195205)) (node (node (lf 31338833174537) (lf 963880277192015900) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960662733) (lf 738675560167014408) (lf 130306960662733) (lf 130306960662733)) (node (lf 7986913395) (lf 9076689887159191650340) (lf 7986913395) (lf 7986913395)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 1116999921515298860) (lf 1543626759) (lf 1543626759)) (node (lf 134702322573461) (lf 900815587817930792) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 1107986673805738040) (lf 135804116066455) (lf 135804116066455)) (lf 8389566573)) (node (node (lf 43433863667727) (lf 117653515763728) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548349) (lf 9150548925446248644652) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 7674674273965792755724) (lf 827427) (lf 827427)) (lf 3440927)) (node (node (lf 253979) (lf 138546787237904) (lf 253979) (lf 253979)) (node (lf 57729259986953) (lf 9298077847537477845046) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 7674584207470803320854) (lf 136355080093924) (lf 136355080093924)) (lf 3408207)) (node (node (lf 11745452171) (lf 1117010363385823260) (lf 11745452171) (lf 11745452171)) (node (lf 43435743043599) (lf 1062934733606715404) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641320629) (lf 129754184122406) (lf 136905641320629) (lf 136905641320629)) (lf 112161125400592)))) (node (node (node (node (lf 548871) (lf 117660831105052) (lf 548871) (lf 548871)) (node (lf 8707709976289488486564) (lf 1135001672419213342) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223377) (lf 828747553654112278) (lf 6510223377) (lf 6510223377)) (node (lf 65428660084791) (lf 1107994367903711270) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 79791760605864921497911300) (lf 954873077803057187) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633159703) (lf 1117004865827602472) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007711) (lf 6789041405042750504968) (lf 1007711) (lf 1007711)) (lf 3219847)) (node (node (lf 10134659219) (lf 138546786926608) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 918829987938271278) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 9076536752677232869390) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506477)) (node (node (lf 352291) (lf 138546786844700) (lf 352291) (lf 352291)) (node (lf 128107132035209) (lf 112156629123148) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 882795691481808932) (lf 139104127590605) (lf 139104127590605)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 136352529055774) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130853696299178) (lf 963870381587218462) (lf 130853696299178) (lf 130853696299178)) (node (lf 7852433477) (lf 1062939682415673380) (lf 7852433477) (lf 7852433477)) (node (lf 16577781975) (lf 8707746009480191049784) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944059559947) (lf 13087014990) (lf 15944059559947) (lf 15944059559947)) (node (lf 11511308765289750364200) (lf 9297942734051098345516) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510321741) (lf 7674674271766769500168) (lf 6510321741) (lf 6510321741)) (lf 3211529)) (node (node (lf 14295670933) (lf 954862082686615568) (lf 14295670933) (lf 14295670933)) (node (lf 117111747289221) (lf 9298276001523035996206) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 7674674275065304383502) (lf 15906676933) (lf 15906676933)) (lf 3178809)) (node (node (lf 1026919682161262724) (lf 1135002771930857500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388872717) (lf 9298122900026426048596) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 8781478931584518651940) (lf 131407344877742) (lf 131407344877742)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 136350381572136) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 1135023662652096542) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151175) (lf 114361021456464) (lf 5839151175) (lf 5839151175)) (node (lf 991289) (lf 9003074071839315427408) (lf 991289) (lf 991289))) (node (node (lf 112159649513604) (lf 136352529055840) (lf 112159649513604) (lf 112159649513604)) (node (lf 516139) (lf 918828888426643500) (lf 516139) (lf 516139)) (node (lf 6376054863) (lf 6789140486433576091660) (lf 6376054863) (lf 6376054863)) (lf 3277077)) (node (node (lf 10134659209) (lf 1117002666804314128) (lf 10134659209) (lf 10134659209)) (node (lf 1035937878814244998) (lf 9298122882434240004148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 9076536755975767752724) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 57728185999397) (lf 112156629106716) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886822541) (lf 882790748243132424) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 9002947946860493013028) (lf 16577880243) (lf 16577880243)) (lf 3391869))) (node (node (node (lf 4764917767) (lf 963877534318641198) (lf 4764917767) (lf 4764917767)) (node (lf 134702859460773) (lf 1116988373152940072) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108003719927611542) (lf 1044943975603830854) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104597278908)) (node (node (lf 9597698182) (lf 112155286552592) (lf 9597698182) (lf 9597698182)) (node (lf 4094009373) (lf 9298276000423524368428) (lf 4094009373) (lf 4094009373)) (node (lf 942147) (lf 9002947933666353479692) (lf 942147) (lf 942147)) (lf 3178789)) (node (node (lf 33537050976269) (lf 1135023662652096528) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028805) (lf 954863183003811894) (lf 7047028805) (lf 7047028805)) (node (lf 136355080077512) (lf 9076536757075279380502) (lf 136355080077512) (lf 136355080077512)) (lf 3539279)) (node (node (lf 59926403915789) (lf 1135043453861691420) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 738668412469018638) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028053) (lf 936849882931986470) (lf 139104933028053) (lf 139104933028053)) (lf 116561319460880)))) (node (node (node (node (lf 1204357) (lf 138549404860444) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 954858784151683102) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712328) (lf 1062934734277804054) (lf 1712328) (lf 1712328)) (node (lf 113038991888536552793096246) (lf 1098992666072973350) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13490004103) (lf 1117002671837872200) (lf 13490004103) (lf 13490004103)) (node (lf 93696104703966975552176150) (lf 6443089960) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 792723703497785352) (lf 1810643) (lf 1810643)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 963864884028997648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 963865983540903982) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 891790796242862094) (lf 7047258181) (lf 7047258181)) (lf 3457327)) (node (node (lf 1351717) (lf 136347495235612) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747592) (lf 9150548943038434689100) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598604) (lf 1062939679260983332) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195235))) (node (node (node (lf 2483101701) (lf 94568939094056) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 112155421147166) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 101165472088102) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 8707908139066776682552) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559941) (lf 138546787237955) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416639157) (lf 810742497369554988) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 7305793433487435923464) (lf 8389369941) (lf 8389369941)) (lf 3358987)) (node (node (lf 30238650327047) (lf 1135006070465789968) (lf 30238650327047) (lf 30238650327047)) (node (lf 8412670172895966150788) (lf 9297978767246163886132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 8560226076996030562318) (lf 15369543845) (lf 15369543845)) (lf 3359035)) (node (node (lf 30239724199943) (lf 954862082686615580) (lf 30239724199943) (lf 30239724199943)) (node (lf 100344827939109294114947140) (lf 1135024762163822678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944145) (lf 8560172045895129923620) (lf 7449944145) (lf 7449944145)) (lf 3277173))) (node (node (node (lf 13221666949) (lf 918841537910636588) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 136347495694366) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839052823) (lf 134152231018612) (lf 5839052823) (lf 5839052823)) (node (lf 136905775456441) (lf 9076897092324469669996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112161729912964) (lf 2013495312) (lf 112161729912964) (lf 112161729912964)) (node (lf 94905178124558540946620442) (lf 94564443078700) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338129) (lf 9076536751577721241612) (lf 6510338129) (lf 6510338129)) (lf 3375389)) (node (node (lf 12416376969) (lf 963882476215304208) (lf 12416376969) (lf 12416376969)) (node (lf 4899528773) (lf 900819986267308086) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 936830091722539028) (lf 16040911047) (lf 16040911047)) (lf 3260743)) (node (node (lf 1400875) (lf 117653516173340) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1098963530357309448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727597867061) (lf 8781713118765142343716) (lf 68727597867061) (lf 68727597867061)) (lf 3539325))) (node (node (node (lf 13355786375) (lf 98962489376803) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 1135006070465789992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885333) (lf 1062963871671484496) (lf 8120885333) (lf 8120885333)) (lf 2015470)) (node (node (lf 95667109314694) (lf 6442696720) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548461) (lf 9150395804158429397038) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 6051207674188580175886) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 10478164998020038606860) (lf 136347495694352) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5436416009) (lf 9298122883533751631926) (lf 5436416009) (lf 5436416009)) (node (lf 16040943787) (lf 891795194289373206) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 11068532865973856059404) (lf 109955994943518) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436465229) (lf 936833944174329870) (lf 5436465229) (lf 5436465229)) (node (lf 136905641074869) (lf 1098979471933243430) (lf 136905641074869) (lf 136905641074869)) (lf 6442999824)))) (node (node (node (node (lf 1204359) (lf 116553870237726) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852390) (lf 1135002771930857502) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430150867) (lf 96768030367780) (lf 14430150867) (lf 14430150867)) (node (lf 136905775538359) (lf 1071986461069115430) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1006739467) (lf 112163273048140) (lf 1006739467) (lf 1006739467)) (node (lf 135252279746738) (lf 1135023662652096552) (lf 135252279746738) (lf 135252279746738)) (node (lf 1827019) (lf 8707601867903835865096) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 29139004465157) (lf 819750793317302288) (lf 29139004465157) (lf 29139004465157)) (node (lf 1613893) (lf 954858784957300782) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1071934784022036494) (lf 7315693605) (lf 7315693605)) (lf 3424565)) (node (node (lf 88255274378863047984037892) (lf 963864884028997660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7181295691) (lf 116554675683406) (lf 7181295691) (lf 7181295691)) (node (lf 1135037413527748780) (lf 936845490522816548) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 100066497314856) (lf 4630618117) (lf 4630618117)) (node (lf 7717969971) (lf 1117004865827602462) (lf 7717969971) (lf 7717969971)) (node (lf 134704470204565) (lf 127553751547942) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440295481) (lf 7674737355146901635140) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 42334217707533) (lf 963886881576763476) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515701) (lf 819749696624312364) (lf 1515701) (lf 1515701)) (node (lf 8389369885) (lf 8707908112678497615880) (lf 8389369885) (lf 8389369885)) (lf 3211535)) (node (node (lf 10256777044238822162438) (lf 963870381587218448) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 98530627489893313900199942) (lf 918833286473154612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 738671705299648532) (lf 7047274567) (lf 7047274567)) (lf 3522875)) (node (node (lf 88859811120685952352403462) (lf 1135006070465789980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 698134917183275016) (lf 112713566560397) (lf 112713566560397)) (node (lf 893009) (lf 8560181053094384680996) (lf 893009) (lf 893009)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 94568939520044) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025196665124454420) (lf 94563234840616) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116164807) (lf 936849887965347896) (lf 135804116164807) (lf 135804116164807)) (lf 136905708339384)) (node (node (lf 25840603766799) (lf 100059182235664) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466539) (lf 954857685445673004) (lf 1466539) (lf 1466539)) (node (lf 794705) (lf 828759097855115276) (lf 794705) (lf 794705)) (lf 3490077)) (node (node (lf 1515657) (lf 116553870327824) (lf 1515657) (lf 1515657)) (node (lf 57729796874311) (lf 9150485880549023481910) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 738672804811276310) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391821)) (node (node (lf 90068884478223274941366282) (lf 116554675683356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806791) (lf 85221546704908) (lf 61028331806791) (lf 61028331806791)) (node (lf 112434528969722038816768052) (lf 107763951239206) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 10939293736))) (node (node (node (lf 891795199122014343) (lf 1116991671687995444) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1499191) (lf 963870381587218472) (lf 1499191) (lf 1499191)) (node (lf 8120967253) (lf 1099008061853302892) (lf 8120967253) (lf 8120967253)) (lf 16510730462)) (node (node (lf 44531361882121) (lf 95660598951952) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091053) (lf 7896026214343152943150) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 792723703900438542) (lf 1990887) (lf 1990887)) (lf 3260711)) (node (node (lf 10551816850382935736334) (lf 94560953024540) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128106595147973) (lf 7896125307828606435400) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501005) (lf 1071939182068547606) (lf 8389501005) (lf 8389501005)) (lf 3227993)) (node (node (lf 130304007577771) (lf 6442778654) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523123217) (lf 85222083575828) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298276040563618513108) (lf 1044942872669356070) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 138546787147792))))) (node (node (node (node (node (lf 90119) (lf 10939383836) (lf 90119) (lf 90119)) (node (lf 130304007577741) (lf 963864884028997662) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395921) (lf 738675561106538518) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298276040562678857908) (lf 1062958370958917670) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 40134926016521) (lf 1116992771199623222) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424767508519) (lf 954875276826345512) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 6051171642093026263048) (lf 778333) (lf 778333)) (lf 211114555015264)) (node (node (lf 1204243) (lf 117653515862032) (lf 1204243) (lf 1204243)) (node (lf 1548465) (lf 900815589428756526) (lf 1548465) (lf 1548465)) (node (lf 1925283) (lf 8560027918612425900046) (lf 1925283) (lf 1925283)) (lf 3375405)) (node (node (lf 1335331) (lf 117653515780124) (lf 1335331) (lf 1335331)) (node (lf 128107132035269) (lf 9298122893429356281928) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016824868412175078228012) (lf 9076861016248450646038) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3391835))) (node (node (node (lf 1597579) (lf 13087014942) (lf 1597579) (lf 1597579)) (node (lf 131403519221931) (lf 1135006070465789982) (lf 131403519221931) (lf 131403519221931)) (node (lf 1744981) (lf 891802896575283236) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 1098979475960266808) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13624270987) (lf 116561319460942) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136309) (lf 1135043453861691432) (lf 66524279136309) (lf 66524279136309)) (node (lf 999920077649821850) (lf 936845488643768328) (lf 999920077649821850) (lf 999920077649821850)) (lf 3547567)) (node (node (lf 14295408787) (lf 1135002771930857488) (lf 14295408787) (lf 14295408787)) (node (lf 125907840344261) (lf 9298122879135705120814) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 1044931880103510030) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 810742502000967812) (lf 963865983540641820) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 136347495694414) (lf 1679437) (lf 1679437)) (node (lf 61030076637231) (lf 7674674287159932289060) (lf 61030076637231) (lf 61030076637231)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 10939531304) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 963886874261880862) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 107763951951940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131065) (lf 8707800060372300988486) (lf 8121131065) (lf 8121131065))) (node (node (lf 112711552835723) (lf 1135024762163740707) (lf 112711552835723) (lf 112711552835723)) (node (lf 499763) (lf 9298059827641410191404) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 6051207673089068548108) (lf 6510338135) (lf 6510338135)) (lf 3490065)) (node (node (lf 14429905047) (lf 109956397858832) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497927) (lf 1116991671688085556) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 7674584206371291693076) (lf 7986798631) (lf 7986798631)) (lf 3227973)) (node (node (lf 57728185999399) (lf 1135017065582231580) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323533) (lf 85221278269448) (lf 130306155323533) (lf 130306155323533)) (node (lf 111830139851395719213236274) (lf 8560226089090658467876) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 1135001672419213347) (lf 2617368583) (lf 2617368583)) (node (lf 101716973625493) (lf 95662746484776) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 891820488761327684) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852565098911132447113276)) (node (node (lf 81605370651179753903570950) (lf 6442680336) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4094074925) (lf 9298122878036193493036) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 8560117989505461846028) (lf 876647) (lf 876647)) (lf 3473695)) (node (node (lf 221195) (lf 963886874261880848) (lf 221195) (lf 221195)) (node (lf 5436416069) (lf 100062001217590) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542600) (lf 8560027923010472411158) (lf 128108541542600) (lf 128108541542600)) (lf 3440975)) (node (node (lf 15772016811) (lf 1135024762163740700) (lf 15772016811) (lf 15772016811)) (node (lf 61028197523471) (lf 698140415144149006) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 130853695766566) (lf 139104664576213) (lf 139104664576213)) (lf 112163272884240)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939531292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 819750793317302302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027423944) (lf 891797948437413910) (lf 14027423944) (lf 14027423944)) (node (lf 65427854778423) (lf 1044949469739221030) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 9740205152082650513412) (lf 954873085252239432) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93694038668630720082395158) (lf 1135019264605519912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680011) (lf 7674485120582419595272) (lf 680011) (lf 680011)) (lf 3227907)) (node (node (lf 12013707411) (lf 810742494416699408) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 9150503890549486485550) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 96766553014286) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 1351843) (lf 5234819100) (lf 1351843) (lf 1351843)) (node (lf 1044949476249747652) (lf 7896161338824648720460) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 891802890870767652) (lf 139104127590573) (lf 139104127590573)) (lf 3318163))) (node (node (node (lf 1089541) (lf 138549404860446) (lf 1089541) (lf 1089541)) (node (lf 130853629149326) (lf 100062001020958) (lf 130853629149326) (lf 130853629149326)) (node (lf 5704818709) (lf 1071946881670430756) (lf 5704818709) (lf 5704818709)) (node (lf 16577781943) (lf 8560226100085774745656) (lf 16577781943) (lf 16577781943))) (node (node (lf 24740957888523) (lf 136347495546947) (lf 24740957888523) (lf 24740957888523)) (node (lf 1405189058262908968) (lf 6715425585324827770924) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 8389402717) (lf 8560117987306438590472) (lf 8389402717) (lf 8389402717)) (lf 3260681)) (node (node (lf 954862087049461892) (lf 963869282075574288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670172896167502018) (lf 7822239241346715402292) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 8560117990604973473806) (lf 15906676901) (lf 15906676901)) (lf 3211577)) (node (node (lf 8412526040113556504708) (lf 819754091852234780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132727140365) (lf 1135023662652194900) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449976937) (lf 9076626836764408348708) (lf 7449976937) (lf 7449976937)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 138546786926627) (lf 11074117765) (lf 11074117765)) (node (lf 31339638464533) (lf 117654187327518) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667603) (lf 127555161251944) (lf 7986667603) (lf 7986667603)) (node (lf 8121032761) (lf 9076861048134287851600) (lf 8121032761) (lf 8121032761))) (node (node (lf 918828891447050372) (lf 138551552344160) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516123) (lf 9150503889449974857772) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 7231862344203410636812) (lf 6376054815) (lf 6376054815)) (lf 3162391)) (node (node (lf 12416376981) (lf 1135017065582231568) (lf 12416376981) (lf 12416376981)) (node (lf 8486466154191170060422) (lf 1116991671688233012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 96766955667476) (lf 16577798375) (lf 16577798375)) (lf 3162439)) (node (node (lf 57727112224777) (lf 1117004865827602460) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132676) (lf 936833943771676680) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16309182643) (lf 9076734923155465437220) (lf 16309182643) (lf 16309182643)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 107214061436974) (lf 4765048839) (lf 4765048839)) (node (lf 134702859460757) (lf 1135002771930857512) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553853078) (lf 1062958374113345606) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104060407996)) (node (node (lf 95667109314694) (lf 5234737168) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389107757) (lf 7822230230848925761582) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 9076861010750892507148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 51129237020685) (lf 117654187327504) (lf 51129237020685) (lf 51129237020685)) (node (lf 4899512329) (lf 9298113876334496874550) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 96767089885206) (lf 1925227) (lf 1925227)) (lf 3539285)) (node (node (lf 11068316684945203691532) (lf 94560953106462) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100949364644900102929432590) (lf 85221680922638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028021) (lf 1044936275599491110) (lf 139104933028021) (lf 139104933028021)) (lf 117653516083216)))) (node (node (node (node (lf 1335429) (lf 138551552344092) (lf 1335429) (lf 1335429)) (node (lf 34637770711055) (lf 963865983540641822) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027423944) (lf 1071941933532561430) (lf 14027423944) (lf 14027423944)) (node (lf 13798705064517816729654) (lf 1107999865461932070) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 13490004101) (lf 1135017070347386952) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730988573316399126) (lf 136347495546920) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 6789140484234552836104) (lf 1810635) (lf 1810635)) (lf 3293443)) (node (node (lf 1220629) (lf 94564442800144) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 95663954706478) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 936826793187655694) (lf 7047258149) (lf 7047258149)) (lf 3506479)) (node (node (lf 29140078370853) (lf 138546786926620) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249731208) (lf 9298122895628379537484) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930598572) (lf 1071946878649942052) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 107213926793256) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 954875276826345502) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 107762541953062) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393785) (lf 8781713129760258621496) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 24740152582149) (lf 138551552344142) (lf 24740152582149) (lf 24740152582149)) (node (lf 1515703) (lf 9150395803058917769260) (lf 1515703) (lf 1515703)) (node (lf 6241820701) (lf 7674728314962298044424) (lf 6241820701) (lf 6241820701)) (lf 3195149)) (node (node (lf 47832447049751) (lf 900819985864507408) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630279) (lf 7822320306140008218676) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9076861011850404134926) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 88858040197222780681601030) (lf 963869282075574300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 9298276023513268551766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909393) (lf 8707745998485074772004) (lf 909393) (lf 909393)) (lf 3309941))) (node (node (node (lf 13221798021) (lf 94568939372588) (lf 13221798021) (lf 13221798021)) (node (lf 93089501971846011145191444) (lf 138546787385374) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7986667543) (lf 135251742646390) (lf 7986667543) (lf 7986667543)) (lf 136905641238713)) (node (node (lf 1171471) (lf 2684583952) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 1116987273641574444) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 96766418796556) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 1220745) (lf 112156629106704) (lf 1220745) (lf 1220745)) (node (lf 57729259987013) (lf 7822320307239519846454) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1044916484390043668) (lf 16577781959) (lf 16577781959)) (lf 3293511)) (node (node (lf 3154485291) (lf 6443089948) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 1107970729612066824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528305913909) (lf 9003074047650059616292) (lf 66528305913909) (lf 66528305913909)) (lf 3383707))) (node (node (node (lf 10134610055) (lf 98966986031156) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759956) (lf 900819985864507432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272585) (lf 1062977065811017832) (lf 6510272585) (lf 6510272585)) (lf 2015454)) (node (node (lf 9346855575561) (lf 136347495153680) (lf 9346855575561) (lf 9346855575561)) (node (lf 2072765) (lf 9297969756748374245422) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 675618011981463566) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 85837127663780156267462668) (lf 138546787385360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729796874249) (lf 1116992771199860790) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071986469458493610) (lf 936831191234166806) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3490135)) (node (node (lf 11068532865973856010252) (lf 112155286634526) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535523155985) (lf 1044920335231418382) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664461525) (lf 1107986671322202150) (lf 139104664461525) (lf 139104664461525)) (lf 13087014928)))) (node (node (node (node (lf 1335431) (lf 116561319460894) (lf 1335431) (lf 1335431)) (node (lf 11142328842320922066958) (lf 954862082686615582) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16309199059) (lf 828752495148040219) (lf 16309199059) (lf 16309199059)) (node (lf 16712130791) (lf 1108015258624950310) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033271307) (lf 1117004865827602499) (lf 5033271307) (lf 5033271307)) (node (lf 1107986675685277846) (lf 117654187327528) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826971) (lf 96766150361096) (lf 1826971) (lf 1826971)) (lf 3416479)) (node (node (lf 46732801187861) (lf 954858784151683088) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926090784102505085681668) (lf 9150539919346505515054) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1098956382188912654) (lf 7852564549) (lf 7852564549)) (lf 3473717)) (node (node (lf 88255274414891845003001860) (lf 94564442800156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291179273090748661770) (lf 1135023662652096590) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1044931881579905060) (lf 1957999) (lf 1957999)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 109962102112296) (lf 2483200005) (lf 2483200005)) (node (lf 12282405043) (lf 117653516173342) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 129752774836262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147449) (lf 8560226106682844512324) (lf 8121147449) (lf 8121147449))) (node (node (lf 42334217805837) (lf 1117009263874179139) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622837) (lf 9150404810258172526636) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 9076861008551869251592) (lf 14832804045) (lf 14832804045)) (lf 3244303)) (node (node (lf 12282159251) (lf 100062001020944) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 9150503893848021368884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 792723704303091732) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 31338833174565) (lf 100062001020956) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301381) (lf 698136016694919176) (lf 121510062301381) (lf 121510062301381)) (node (lf 860241) (lf 8707755005684329529380) (lf 860241) (lf 860241)) (lf 3277175))) (node (node (node (lf 1543577607) (lf 94564442988588) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025331) (lf 94564442800168) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 936849885817864248) (lf 118211661586583) (lf 118211661586583)) (lf 136905574121656)) (node (node (lf 43432789811215) (lf 109955994845200) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466523) (lf 9150539918246993887276) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 936845488912203788) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 101165137297544) (lf 117653516173328) (lf 101165137297544) (lf 101165137297544)) (node (lf 44535120453641) (lf 9298059833138968330294) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 6789140491931134230550) (lf 136904835915977) (lf 136904835915977)) (lf 3457357)) (node (node (lf 11745468587) (lf 1117009263874179100) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 96767426265100) (lf 44535523106831) (lf 44535523106831)) (node (lf 112434676557187076642734132) (lf 108863462883366) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 4496523280))) (node (node (node (lf 1122313) (lf 1135014320561684532) (lf 1122313) (lf 1122313)) (node (lf 31339772796951) (lf 100062001020968) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549291054145634376) (lf 1108015258624950299) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 1024121)) (node (node (lf 1224988445433233416) (lf 100059182333968) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4228309039) (lf 819750796135940142) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 6789140487533087719438) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 10551960965571011592206) (lf 95660598870044) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 110514274869385) (lf 963880277192065096) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389500973) (lf 1098960780235423766) (lf 8389500973) (lf 8389500973)) (lf 3277145)) (node (node (lf 103915728511141) (lf 136347495235614) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223439) (lf 96767426330644) (lf 6510223439) (lf 6510223439)) (node (lf 9298276040563618513076) (lf 1062957271447273510) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 138551552344080))))))
set_option maxRecDepth 524288 in
private def p24637 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2044fc45a38e8a1f24397456d85ea0c2a244c7bd0d71121e29c8e78873b1f5c3b141998e9203163d386cc800f001c326800703320eac247848b0912020c06282cf05960b1402f806100c600340008639052a1c8c39586a90d4a1b543bb817308b610bc18f8e8108fd0a0e73f86ca818b001c247848b059603f402f806100c6017431c82950e561a943bb845b090d001e2ef828301060eac0cc87b1085a10bc1ce848f0916122407e8081001a002c00380010ada168c28d857f06421d143a3874b0d1a1a4434c872f0d721bcc15880c5033a39f22d1c0830f6210b421782d105960b14040805f00c6017433387190f961f441f786a90d42168c3b887af0e3a116c2e3877c8adb0b14165839d0332177c141856d0c1d1df624187930f02148434c825d0d0f1ccc158456d81060eac3d8842d085e123c245808100be018c00680010a360c843a287470d1a1a44397877b0f4a0ac4241858708b607b42b6460f8bbe0a0c04183ab03321ec4217848f0916122416782c500be018c30781730daa1aa43b8845b09061a1c3be87bd0fb5183e1d582cd058a03f4040808300be018c02e800d000e000430786a90e0e1a1c3ec868d0d6e1d1406283210a4207c2307c48b1d21177e165848b091e0eac1ce81990bbe147c28d848905a20b1407e805f00c2018c02e860f0cce1e643e5460f87560664041860f0f63003400084851d020c7a3d4c7c90e89177e041805f00c2018c006800106421d14346877b0bbe120a307c1990f521a343ec86868bbf177c307860d0f251ea6217842d0756122c16580fd0102020c02f806100c6017400680010d6e1d14190851b1d1e1e6635487230ec60a541f783998c120e622b6c25d0ada1dc2243c301090e134c4c347738d461da2384c7cf0e111c6616882c50106017c03187630ece1aa435087cb0eea199c22d842d1d09177e14a87a908b5152e35087748733167c33a4199873a0eac247848b09120e6418082cf059a0b1407e8081010602ac02f806300ba003400380010d0a3a5435486d50e0e1c6434181990ee60a0c2ef854b085a0c7c74287450e8e116c34686910eea1cbc35c86a1056203143b3825107de16c40f845df863a020c02f806300ba05cc08b842f1d0a116c3ba86a10ece0fbc2cf86790926126c1eb8441146d152e18e85df063a0b44165805f00c2018c02e805b0cee19e42cf855307de1d943b3869f0d421ec43ba87990b8e116c41484131b0a16e428d854b0f2536167238d85062e11941a848299d1627b431089e68ee70b2c041805f00c200340008773085a147c18f8e850e921a543da85db09d2183474982950f531ddc3c8872a8ee70c7416582c50102020c02f806100c60174006800b0012000474c8301059e0b140b984870bbf124c1eb8982890f0b2c33b86790c12167c14a83ef0e4e1f143b3419989123a5435486830e0e1b54041848b091e0eac1ce8685059e0b3416582c500be01840068007000215e40cc842d0a3e0c7c74287470e921a4434a86b90f6a176c2ef84e90c1a3a4c3bb86a50e560a54129825102e607c406241999d2a1aa434187190daa020c07e848b091e0eac342831d06020b4416782cb058a017c031805d001a002400087a90506066408b842f063e3a143a4845b0d2a1dd436686a102421d9c24383ef0b3e19e4249849b0882293451b8593140906661ce83ab091e122c24480fd0102020c02f806300ba0034003800102e620a4239845b063e1dcc3ba87450e8e1a7c350868d0d221ec43b3872f0d72171c1f782b1018a168c12e81990f2520a61d58983130e134c33b86790c4218a4316857314b220b4414858d0a191ea607e83ab0daa1c1c38c85790f520b2c16280810106018c02e800d001600240008e87063e1d1c3a4874b0d221a5434c86b90d9a1bcc74b8e8f8e321c1c36a83ab09120b3c16682cb058a001c000817304b6031474781f09d0f15e41d58489059e0b3416582c5001a001c000842f08e605cc12d8e8f03e2031435c86910e8e0c8428a85c10b3e3a1a74cc42f063e1d243a586950d321b343798e978246048412c84870a42067274ac0fd0916020402f806300ba3a463b1877107de167c7484e938106017c031842d0a3e3a143c9860d08b53a46247848b060219d433c860909a6116c4fd4e8f801a002c00085210642067c746c74b0f1e1bca745c4c307ad3a2617a8e749d0f0b3416285790d0607c433c84d314a6281c2c98a389d0b0034000831f1d071204740c7451cff1f243bd4e7d859e0b2c162825d02e639ee38e87c50db11e4e006800b00020c8427787930e8539e600680010a2a0c842ae86c98e8a1f243ce46a782d603b2243c0b91cba040424384890d921a9c1f54e778ae6165a2b6c7d70e3115ae2b584f10ad91f4e36e87d28f571a8c3d5476d8322064c17146a78d4e1db273ac1df041d39ce0388099002603b2738c6a30d8a040236bc7cf0dad1b1e35286c68e371f3c38d431986320c6c2534e6f80f60d32736c57f03e939ae11f8e6983be0be41714e6782c612f40b94e658a620cca376c6ed1cc71f1c37b40f181e2006c07947158f5a1c52387c7d70e1d398620e84428f9b1f3c3e646e18fae1b82374c7910dd1397e16b829c8f271f1c3c946dd8d4a1b7272ec163017205d472dc1011cb31b5c3e786c29caf395c56780bb1231395e05c80bf12b1) (ReplayFast.packedGroup 6 0x93c2d18df880130094009806100c61cac0058df91b1e14d40d6806100c6017468a82251872092c11f800905c610c41368e0a8b5f029c030806302a637ac32680a700c2018c02e8d151bbe001c040808300b603b40098023004a052c0a48d5308961ae46fc8a77070e38140058d8f0a6a06ac10185af1c0d168e00483870a4e118e213833288bf06ac73581ac874b1854270855c869714942b24283804603b2006c00d00021c62053c0fd0102020c030805d02a6168c1a58d171bda19340a9814b1aaa029c6f6831700b603c41a880ed045213c428085570aa2004c0118e131c1e0524005829d1b2208fc0d640a782a637b40a58d5508961ae46fd845f08c6112c61d831700b603c407680a70452004c25382831c250d2e0a9806100ba016c1a58d11074a18fc3278d211a32119436643a580ba01841a581531a22052c679867b07491b3618b83810aa20d3a1d2c05d00c22fbc18b80810106016c3b383a506a2346468985550ec519ee02e80610696052c6798bef0106016c22586b9074a344a1a5c5a302a60c5c030805b01e21d9c114834b0cf60d442ab86cd1bde18ec6fb46cd8c9e18fc70d467b88c619ea1a5c05b01da009401180130b4603c4114876702a6052c18b80070102020c03086cd06a20d2c0a484f10aae0dec14e823f035a1cc46f48def1be61bd46c547318ee21cc46fe8d570822364a3b8ce011ab210446cb47318e62354437a8d3c8e63002c3958d8c8d9b016c3b3815308ca051c32e8a808d2b08fc14e45a382a6052c18b80fd0102020c030805d00b637846ed8d4f0f6210bc3b38de30c9e1b3435c8de708961dc2136c53100ae07fc13681ae88731a543bf848080130024000843905591046290800d000210bc12783230b460ab2207ce57139e02f44d043b98f4e1cc2003c0fd00be01840318007077235d402f80611aee017c030805b1ae60dec16785551afa10446bd806100be016c3b385af1af10ee607e806100c60ee470183b900c2018c02e8d1501e2018403183b91bbe001c2078df88efb0c540c780570059103e030806300ba34541148e09081e381c2d78e05070e1052005c24f001510e609187af0e5d002e00580010a72193c28b87a4881f0f0420943bf884e12021dcc00701fa018402e805b08720ee40788d16877303c46898bef074b0dec18b82cf069613c427d846308be0efc25383b9074a004c19843bf877e103a21cc00701fa020c030805d0296054c3be8dfb1bc2345c6aa8ded0452384c61d831704fa016c07680a70026008c0a4844b08c6119422f8e17094e18fc141c283079238442d78e0f06fa1d921e4c52d07920cd2141c42708720a0c1298e148efb018402e805b0f621df4689837b00c2017402d8767059e34642aa8d1d0b5e346c208c3c108211df618b827d00b608a407680a70ece1a9c00980230292118c22f877d06f60b3c2788331077e129a3bece011bfa129c2d7877d1bfd1ec618b8ddd1862343c1bd80ed014e0b3c1a5801309e2118c22f8331066612fc25342838012000414147af8f921b2a34cc6990f6d1e962ae819f0f331ddc3ce47938a6a015c198477d878a104a3bac06100be016c07e8d770ece35e432783170102020c21786b90d9a112c6be87718aaa0d42003c00704fa03f402f80610ee235dc07e806100c6052c0a98e0301fa020c030805d00b6345c6aa8ded01d6008c0a4844b08ca1ae431f8e168ee3001c3b8805f00c201740788cf68ee3052c0a9877101e21dd235cc42f0012000435c428382460a0c24047778f921bba3bac06100c6017468a4771862e0204041806100ba016c00680010ece03c46798d111a3210bc28a864f0d9a0c8c68e87450aaa1a341a8877b0ed3112c24044878102020c02f80610c9e1b3424386f5085a0ecc6ae8d7f1af6063c029852f040609c40d7476787021d962a882ce8deb14e428a800b0002121c2ae80bd0f42067434ec69d0de902a60b580a88ec73474395c42f0d9b003400085150a72193c36647198a2a1b362ae86c906451ae62408e850ef61f2405d86cb024119ee232867a8bbf1e9c3bf40a7814e03b220cc31706950b3e18b834c800f0b3c04080fd000e106405d85de8d4319fc574460f84c614cc2e586048bbf0174031805f0bbe018435082f50c1d1aa625e84b115d51a8e26584d115a91a8635082f70d451a9601181488d47297c3418a628d43018c030805f00ba177c307c30b02a635ba2efc16304620c1c3078a5f02fa296c41b883509961b9c35187690d061a145318a61098619b4337858d0bbe17842c483ef0a1a167c34fc61f0ce91a461f585c78ee61b9a167c08101fa001c1674419800e03f404080b9059f0174031805f12f6264c0b284cb02fa1b94373898f0d421a8c3ba876907d60fbc247859f0cea19e430484d308b62642003c0fd01020184003830105fe27c43528301015625ec05d83010c1e377416782f51cea27dc1e08de0859f0c044f742c58b3e19e214ac127025600b2003c5c700ba018c030805f010203f400386a506020bfc34880bb13e20c0430789fd063a0c0416882cf058a132425883eb0ec61d943b386a90d3e1a8436a87870e4e05cc2488117085e106414a830b05ea280c50282cb897e110214ac30105960a8c16182950c7227fa352c0b90d230c044bd460f846227ba2efc23114b9001e00385c78602)) (q (ReplayFast.packedGroup 6 0x10bc7558dcd04d6351a083c0610aa20c5c04886ad0d621f243c787450f661bfc399864d020e13a414282871aca373c2328eac89d3062c18b81bb055a13a42a38dcf0ca2373433282530bb6351c213842d1b66051e1be85270f49041e0a3806101221ab43e487450d621e3c37f864d0e66041c6b28613050e373c2328eb28c2701840c581bb110e0ab45ae854704960df46e78eab1b65041e03080910d5a1f243a286b10f1e193435587c70d9e1ccc14282ad0496041a0a3c06101221ab43e487450d621e3c37f864d0e66062c2a8827d0c2606ec1568d6509d6151c1258dcf1d5e051c7558ea89d7f09f41428eb31d7b11946b24ebb82b2351a75cc78309013ade21684311b661e946a34eb58dae1b8a759c551062e0d3c319837d0b9236cc4a68dcc9d6336cc4c7c37d0699185e4c78744828f0c5c0a3834e8c2709f402f80910d5a1acc35886ab0f921cfc3c787c70e8a1f0c39986cf055a092c0838eaf1b9e115c30b84e90c253abe2a883170c4e3ab6328834f1b9a0df46d9894d806e39f2083c05f129a36cc186803706460c847558427085e0ecc6e78d4719a6115c026813d020e04ba4a6c37d12993aae01b83231cfa109c6e685251ab13aa61be8db29d373a6c6e34ea7831615240dd4ea583160a1474fc1bb1d3e1bda74dce9b1b2236ec7528ea08ae3153c2b84ea58a9e18d403180910d661ac439f878f0eb21bfc75185c90c863732751c30f031615240dd834104fa112c3194cf399e60d022b8c54903160c3c35686b30d621f2439f878f0f2a1d6437f83410372112c10985710c653a866dd80631b9e33cc74c4e9f8f8e1aac0484e9d8eae3a1c0dc4e9b9d3636ea2b8c5030b8616b427785711b953a6e6c885490316018c04886b10f1e1bfc0dc82130d661cfc3ac8e991b9e37246ce890b0ca208cc6e682f50cca19ac4864e99861e151422983409afb062c6be4e978c92157274ac53f050a193c6fd88371d093a4e2dc8dc89d231aac0474e8f829635920fdc20503f60b8a745c7a90ea13a1e3c786fe819f081c06783a7079a36cc01b83208a23004400d85111b9214541038db3079a033a742c5110ab939ae0198e6a9cff08146bc4e7d861a147c73cc42d06451b2e35687c90d9605240a581071a8e10c40198253024539ae0a58d469ccb16a428647b1861e1d54357833d011e024406f8e0d1a9e3412237c31706fe1ec2236c46d093611ba725c5c90a621432723c1571a8d38ce21783229c370c547324e1780be04f4001808e9c270a346fd4e0d806a00c46694e0b861e0d0409d8e099bc21d52703c54508b20d02702cd7f00c6380e3cf808f1c031e3c3584dff8aae01d41a745698a4a195c2b44dfd80ca0274007403f831200fa6fdc18b1bed1bee37d86bf8f7a1afa6fcc18b038a06e44c8808e9bef14fc03581ba9be7172432986329bd70c5c1a44de98316042414281bb027a379e37e8de18f4e1b4213dc079069909e613d82d704f1377e1c38ddd8a4e158a6cbc4930ced361631186748c0f063c02781a68c03037c07089f08b3b181c27a86008b371674279859a8e171eb43854d7f8a7a15726bec6f70e9e06e40708a369af714d40d74d79814a032a285c50b005935ce6b98d791ae638ba6bcc6471c9535de3b6802c971b100c20684091719273605e89cc9aeb1cfc3d0419d831200ec0f6819c9ae7193c3228e329ae302940754d6f814a033a6acc5c90c05355e07781e1014a084239ec2d50e821cf2393c7c50e4d35560b580cc9aa7107c2e84d518f921eca6a7c0a501d934ee0c881e1005933ce3ec80909053018c4144a5d850e06ea51bc549140b0c3c19f47b58f4e1ed24f7c23f05c5264673186aa8ddf0234377898f8f921ab241bce630f3520a6187833f0fb702343ecc74f0f8e1aaa141c01d05051f460ef822a8f6f0f7c4a347b180960cca3d2c05506651dfe2a685648eeb0c3419047718f8e1d3a3b3c499094a0f423b1c18903391cc6186851506d20c82395c5ad0e33077c171403f849e145c01f819e8deb14541b6855c81ab17ec33640d181a2004c06a46cd880e0402318c4d30c6219da35cc165060603940c1468d8c3219da33dc5f70bce14322d7c54b0dc9168e33f89e88a73130c33744878cda19bc2e4852b0a19117e0c780490a6609a40d644118d5a09b6007868d0d15029e30c867709361742041c527065d002628b819c800f002402f800700c601846ba400d85761972003c00901fa017c0308d770012017c030805d00b635bc67b87671af2001c6be8555045216b42b985b91af5001e00380610012017c02d87670c9235e2003c0610012017c6b780070612018402f805b0ece35e46b782a11ae2155c167837b1ae6121c3ba8d3a800f0184004805f00b61d9c6bc8539000e020404180a714ee05641bd8d3b001a35ca053c05b0012017c0308767000e020c0538d7306f60b3c5ae85570cb9029e02f80611ae235e46b7807f090e057a006c42f0019002607e806100c6029c70180a700c2018c02e8ddf1a2a0024704800b845203c2004c0a700c2018c2d780090c9a37ac14c86391c190026053806100c6017468a805b01e6029c03080630012054c6f5400980c2018c0538ddf0b5e001c040808300c2018c02e8d1500b603b4012801300c6018461c814b1aa60024702800b1b1e14a422f400b804e004c03080630822) (q (ReplayFast.packedGroup 6 0x1d0c048c7c70d9d02066e38091014a1544040850f028e13a432b8dcd0a3e3b3c6d944e58d4a03aa0a3cda7028e13a40528cf30aa20c5c04084e509be3644030808f0d621e3c37f8a5d0376373c7598651069e37341be851f1b6513a604080a50aa2263a086c4e509be03ce14281ba814b03cc31a8dbb00c6029432a86571b9e1eec6e640a59b4e051c6d380a51b75041e18a805109d103ce0798d91038a369c6dd8063020e373c74c845302b2054c3aa8d471aca1e9c084828d0da204f2083c519010103ce6dd80f31b4e041c031808109ca137c04786b10d561e3c3e386ff1b2235f408681b881e703cc00180331a8e36442b88e8e81e7020426f80f31b210d2e74c8e8714b903ce031808f1bf21aac10987c71afa03cc6824081869618d46bb80850f72195c6e680811cfe36ec32a8dcf1b223ac42a38457051a1b2a73fc6551b9e195c6e686350f773a64229874f0f8e1de424084311d751ee67618d768d97171430a87bb0f721f243e387450ef21b2a6bbc34b0c6a39e46bb8da70caa195c6e78dcd0b8a39fc6dd8cf3011e1ab435987c90e7e1d143c186ca9cff3a6422985451d9539e60308d909aef02946dd8cf30696023c358878f0dfe35dc6e78d9114bb062c52e4d778d661cfc3c186ad0f921d1467986350ca23734365ce791cfa3ab2052cd9d00c636442a480a519a6383407b8df9021b3414077c21301e102962a480630d9615240318c29014a03bc047802f000600dc01985711b66351c6b28315021a39fc6bb4eb3850e0a1475e8dce8d9734146be87c70d561b2a758c1531ac93aae3a2842f0f921dec242434b9d8e0d2a754c5650ad6149c1c843cb821204f21a5c34b00ba001c6828d4f19a50d2e1e58dbb069633ce2a8831719e50d2e1e58dbb011e3b046d985510d5a1f243a28e7d06963732750c4ff0a0200b21e5c0630796373c6c88ea51aca39ac75040ef83161ac43c786ff01dd3a861e580631d42023a752c30f051a381c7538e879d0e1d5a750cdcf0d661cfc3ac87948797153c30983ca9d3f1d143e486ad011d15be18b852300a20df4274c3cd06610f2e6c8856f1b7613a418b854f185200bc01b8e0d1b66149c1be834f0662117423083cb077a129a274c0611d3e13a46d34e9f80c2023c35686b10f921e3c3a286ff0e66193475f82ad80c2062c2a781bb055a13ac1258eab1c173adc6d94cf3806e3ac2274c4e9011d15be6c880611b9215bc03086cb1b4e1ec60ac808f0066351a365c061011e000c2b88e6b1ac915c62a48061050a115409e8e0b0da21e9c3d8456f8d6215c43c7827d0add041e0198eba81df06e410980ee8123371c08384df09c2143c04886cb0c6a33cc6e781471b4e195c6e68d910a3e01846d98ea10aa23a7a750c0610ace0df474fcecd1b7533ce3658ec501211b2e2878eb30a3202446c881c51b4e36ec6e7806109c2137c74c84530eae1d3c3c787c70f821aac3658dcf00c20a347548d648d9718e430a45198a1e1a62048c4e509c2137c28c86350d96373c6c8806119e6369c32b8ea11b9a0c5c2a880910a3e1acc6d9873f06fa1f0c1a7844b0c2133ce03082871d3d1b2e28c86350a1e153c3288dcd0a3e00046d986b30e7e1e0c3658dbb06fa33ca365c5190caa369c00086b10f1e1bfc26f86511b9a364403084e5037609f47528d650d661cfc3ac84e30682112c3654ea38c3214323cac0631d31146628c87951d46263e28785648a33372428d8db3062a14642a8898e8a3336ec28c8ea38a9e3a8228cc0631b9214646e680010d661cfc3ac8e991b9e172435986b10e7e1e3c3ac86ff1d463642083cec7020d3b3e1be85669d9b3a642298ecb8eae1e3c3e086109d931cfc3e14ec79b2207146d3874b8612367234cc54f0ac9176e01b842d1cfa176c34c874a9d8b1954761c1471b4d3b062a88eb786fa3772759c5510ac93abe21e826b0c053ab62938db29d53022c0198e9b829e351a0a3c1c51b21041e6e381070a46051c3ca86351d36369c32b8dcd1b22018404886ad0d661f2439f87450f0639e274dc7950c6a148c00086ad0d661ac43e4873f0f1e1d143c186ff1b22062c0308e791b9a194452e8dce9cf31544679837d1b660c3401b8e7899e70c5c1a78769084e3ada52ec54714b9024e2b985988003024400080928f2b1544309c5230ac9051e6e38dbb061e018c6c88549028e3a8432a86511b4e37347528d6501221acc358873f0f1e1d6437f83411d4e112c13e86ca8c1b15cc2d6456f8dfe3a9a0a3cdbb0a92018c18786131b4e051c0198d4719e611543d241478a92062c031830f011a20a435686b30d621f2439f878f0f2a1d6437f83411d4e06e410981471b9e1834277856f0b4e372c3d9c54d0b59051e2a4818b0372084c18781468c2736ec2a480631d4a359473585490316018c187808d10521ab435986b10f921cfc3c787950eb21bfc75381b9050e084c6e781478a9e3a8c28185c309de169c2d68dca820f371c6e48e9b062e364403081071b4e024435687c90f66184c27486550cae373c6e685c50cca176c213842d086236cc0a38d4689d31ab43e4874509d1184e35687c90e8a18d4274c6130eca0df46d9830d006e0c8c21784e91a8e373c14687a5829e3592274c30d09d1184e030818b0d5a1ac43e4878f0e8a1bfc0dd84eb0a8e373c3b2837d1b6613a601b83231cfa) (ReplayFast.packedGroup 6 0x1f1c37b80f31b210d466d38d911d662134313883c867f369c0a78c990102193c014844b1a8e1854359873f0f421f0c0af84651b9e14ec2ae84e10c21053e64c80810c9e00a422585591b760e54187853d00c60d0423187570e9e36cc3c787c70f3e1aac2ae8e85011e143c6e481071c1900a6014872d029e1cb464c833f1b9e351c3d38dbb00f60c5c04083510aaa161a103c081040e0f3435d85988f4f018c74c87d90c290cfe39680291d3600a439682990c6e3264040833f1b76155c6f98dcd1b22144c29f80610aba0d2430a433f80c6185419f8d908e5b35940148d910c6e326402f87b1010214fc35986b10e7e1e3c3d086ff0aba384c2898dcf1b9a02046c8853f0d661ac439f878f0eb21bfc6fd827d1be6155c6dd8461861e1182014c72d029600a2231c0371c061bd2014cc991b220184040853f0316118c396807b062e369c3278d470c2a1acc358873f0f1e1e8437f86f5037629746d9827d1b9e155c3d3802902911cb664c8da70102193c6b2805f1b220a1407986f70f8e1cb415743a588ae0e923d3c6b30e7e1e84369c0810aba3a142898dc91b9a392c35dc5730b0f16cc6e544639932369c040864f0ab236ec1ca80630d7635942318dcf1b22161c19fc18b010214f418786b30d621cfc3c787590f421bfc19f8e850372372410986d288c7018c040853d0c9e3a6422987570e9e224c3c787c70f3e1aac3bc855d0dea023c240850f1b6600bc23146bb993236ec03187b8874b18f414486bb0a760e923d1c43306470c341914519831606ea079c18b0a7e03ca067c0cf01ba146239ac18b0c8e086474e46d38b4a372c368c5530c19144607b808c819f367464c8081003614440678e92874b1e843e183a48d771cfc35986d31c2d18de32480808c37144c3228d7e8c2b00cc04745879cd6023a230c455068111762e485311d5d0d266ba86b28103161c04083531b8e154418b845d0692371c39a86571b9a19546e785c51b22151c31a806b08ae0a3430a87c30e7e1b4c1e58d4708c2056c64c44619b8e161c2a8808106a60dbc3d1445d9cde3592224c31700f611941a7434d80d637a21a4c5871b8e15440408353062e0d2403a834c869336446d38587062e02041a98dc7193201840e286bb002201ec6b282850692373c2a3845706de11246f48db31b9a351c2938333887a0cca1a4c6bb003e004431b8c991b8e161c2a8831701020d4c614836f1b66149c1998331097e0d2422e84610c36129c1d0850c8693161c18b8dc701020d4c1a44637993202046e386370a4e0dbc6d946378b0e371c2a8808106a6158a224c1c500c2151c31b84488d77161c04083530eca371a2c3c08106a6371c6dd830f0d76016c39a86350da2326403980711aca364468285490b0e369c32a86571b9e37341aa8455051a17146d986150a4e1efc3d3875506860f9c6e587c18a9a159a2c3cdbb0d761b4464c8d910a92062c0388d0500e6359402d830f1b8e0a143e0854d0a9e372c6e7821907ce11642c347c19b7602041a98dc706aa1e8e6d985270acd1cd604083530ad6371a368cdbb06c6020235dcdbb01020d4c1b18355193213ac6d94587837a3a1c1a144eb80960262273c51f086617721a5c7c70d750ab66f48e46827b1f5c39a82d48103371c040813d0e9636440c58075193201ec6b2805b0022008400d8da7038a0a146ce82ad0696139c26f84eb0a8e373c3288dcd0da206dc37c86f70f921f1c3d187450d56023c01b8e0d019e36cc0658dc90a4e0df419881e90cca0e9c2c346d180f601d46c88c991b4e071402d80791a0a0ab46b280210696151c6e782850c4629ec07289f2869315441a4434b850a07140c5855103761bdc37e87c70f4e1aac368808f1c2e00dc2258db306fa0d22156cd911b4e07146b282850696137c2a38dcf1d8236cc01b808f0d5a1ac43e4878f0e8a1bfc399864d05590d2e0e28285031615440dd86f70f8e1aac04780371c1504f60408dc70696057409e47538212048e2178041024504f66e3813d01011afe11382e2827b36ec6c8854919320d2c09e86350caa195c6e78dcd0f2a114c2e287570f1e1f0430a828d1d6104f61a581531b220d2c02d8d651b761524187845506821d543d386d102b2351c084813d051a373c2a78ea88d4b0f9c3528646869736ec1a58d910a92369c0398d65050a0c3c02d875289d3115427446878a46024a323c54107ce28121a5cc991b4e36ec02d86bf00ee05140a18d91038a0d2c6e786470c6a19440a58dcd1b4e07146a3803304a6023c358878f0d0d191e6d38c99038a34141a58dcf0a9e18cc2e48dcd0c8e052c6e685491b4e07146a382790066094c5128df901ba0394414498f8a0616b23dcc4551b2213a618784e88d7f359464c8da71b760c3c02d84551b2213a60e285490d7e0a1475340819b8e020464c87bb010232646e3815d02a2369c6dd84e91aca263c22a806d071636cc3dc8e46931f0a146c844e989d2369c04c80471a8e012c6d9806d08aa364414287b98c9a1ee23ddc3170aa20e141a6444994ba171430a8ec90e011116222849508910d2e037834a8f730424217813d09021b4c39f87828ea711541a087550f4e1b4409e81091c8d1b2e18a83328d7f3a1c1a046a581d21afc3a9457189e616b228ccd711a0913a60a88d64828f0e2c6ee40a5808210bc0848323027a)))) (q (q (ReplayFast.packedGroup 6 0xe943c0428187be11545bf40a58006027c09d81510c6e055c0ae82a10136019414480a501f2333c6668cd505023322144cdd31b260a343e240a58512368c6a08daf1b160c3428a828d01490a261d18d8d1a7a366418685150512029622b80a487470a1449b409b9ace357c6b08d6d1aba1454033809a8503145404d413b8eae01d41a78788813f05443df8cf519820e8c001809f1a0e149c3d38d0308aa2dfc3e0875e813f33d45f48bed00961f1c681830f00da115429e889106821d443aa8de10bbe14c426a84d902ae05746788cff021200e41e5864f027609b41408481013e060c21586eb092114c6241847f0c8a109c29847c799ea18dc6868cfb051a115c31d8b59170a0aec15047c588ae2d623dfc4190746054400187bf07be334407c83ff12951efe5bf87c30f7e115466347c399a21efe07c8946855b071c14284550559138e0c5828501e6071c01486f909c609b23dec3e307be37023dcc43d1c35106603a84188f632e1409b8b5c8f43137424243a380060e8c3d087a70f5b0d6c68147a780ea0d3a3d0c4eb00ea0e8c29381510f82000c3d380f902ae05743d087930a9e19440a347a786b633423c9c79306b637046e283e308ae257a3d2c7e907f21fca3d0c79704f20d6c6688d451b82370c07c83e304a624aa3cbc35b1b491e4e1ad8d628747000c3c980750e9d02a61d180a88f2b309c2534793800610643a74791850a0a1c6b6478f875a1dd23c6c5230acd1e2e34487428f130dcc1b38db48f0f041c6df478586e6341a308c6111d0e18f23c1ce5f06151e061d687308ed710bc1298b368ebb1d7430845318d9614c4685475f87be0f7468446fb81d21bec0dc475d8eb20ccc0dc475b9b3e071c6c4475786ce0d6c6d8400f818a003a3a7c37306b636f21a7c551069d1d2e2a98e648bb70dbc2ed474580c237e23a0c3651c091cfe1768e5c86430c34190409b8a7e026a39ac5410e6913a603784e88e77071c74a473985de39b20ddc3150375186e1b0861a821b01ac0864737862a392a396c06f1d491c8e1878e0680130624004417382c605ca0bec16502f9060e0b281828ccf1984333419b8312066a0cfc189033d05d60b1817482ef058c0bb417182c605c218fc30d063d06160b28184830305940c0417f82ca05fa0dec18b037906de0c581b686830c3c1a041b9831606e219ec30f06790d0e187834288bb0db422e46eb8e821baa36fc7410dbd1c763c8876a8d371cfc34d46b38e7e1aca34bc78f0d2d1c163c787808e031eb43af46c58f5a1b1237bc7c50e391ae63e786b88d271f3c34946d38f9e1d7235dc7d70d75028e3eb80a28d9f1f5c39141dd8f7a07721cfc7c9073d1ade3e486b68d131f1c34444ef8f2e13ba248c78d09211b263c484908d771e1424846b98f0e12421cfc75b073d0b5639d82d48d6b1ce416a46938e6e0b520eec70503b9028e35a80a2801f1a4c007468f8d1e003a344c689001d1a5e34b800e8d371a6c00746b18a06165a345c54900de194e1ef8a048c8f01a4323463d80de3a9a31bc3171bfd189e1b1879484f70c5c13d451d831e35ea0cec51d033918460378a368b0f134435c403f839a00fa1e4c3150791020e18a8082822b05a408a41af831e06ba0d6c18f035906a60c781a88357063c0d54335862a0cd21a7c317069d09260c98248834f063c0d34331862a0cc2197c315065d11262ab84488a770c543c944e19b1e36c429f80ce88df01a40378cfa83770f0c198408185ba0a72001c00302a20202067c36d019d00a629f818b005206ea231c26505c502063a5808086a339f47408484867f124416a83510f150ab6035818b0796379c6fb420786da0cfa040c0031aca36440358207010214fc6d3846f038e0d4c156831708c6000a237cd65040e0c5c00180811b4e193c6c8818b0a7e071c1428df70e021cfc3c187a10dea15746d9850f06fe11bc213848108c7112c22b8dff1b9d1176020833e874b3a2c50241078a5a041a1a8c7910e750cce39f870081e7071c07942078006055c1034321807a02f419042078e96351c0408dbb0a7a369c6c881c7040e054400142079aca11546f4414f8aa615cc28640cf80821bd4364833e8137071c31e8a5d005320dc2ae400584da1d42001c0031d8e3262001cc9901020de464c8d9100c2053c04d8d470f4a026c6a38c99029e364431b80810a7e36742318db300061574742850f0a2637246e682071c1a023c358878f0dfe384c6e7865308b9000e04d8d47010232640148d910c6e14fc2318db300aa062c225879d0f361e7c3e487c70f1e1d1436786f70d6206e40478001042600140018e0d019e04ea04dcc9900520ccc6c88637010214fc22586150d661cfc3d087c30aba138404d8d6508ca18446e7409b9b3a32641998d910c6e020429f84631b661854359873f0f4215742878e851b92081c669818b0d621e3c37f81b90426138c35687c90d1600cc084800f1bfa026c682807901d50cfe18685151c650cce0a780290896326404085591b760e54187853d00c60d043ab874f0f1e1f1c3cf86ab0c3618546e68d47067e35fc37a850f1b660c5402a8332867f18546a380810c6a18ec6e7845d1b6600dc047414f993239e419f814b005202046d3864f029e32646b283a51b9e0d442ab83170a76161c29f8d908b0f020423186d31b6514ee0408d650f36) (q (ReplayFast.packedGroup 6 0x394c29b8e491b0e027401c830f07ce042422a869b0eb20d0a140c35306e60d6c7288e4900ea1d92090c0710502048472183a31ca2057419e8e3a8243093414082ad1bb20484728833d838e387a090c049077e0d4c1c2838d0a52387c7248e4f035615241008cef075a04840ab8d5a8243048419e8742877f0a040388099009237640ae8e3b055b06fc70f428180e2055c6ad82811ca20e8c7218041055a01246ec852102ba38ec127819f0de203143a9831e855b01c404c835305590e8e025838b01310a0612683a302ae356c32780cf1c8601c4025809906fe39241408e1e855b01c41568e511c3e02641c28e49050315240ae815102ae38ec6c382811ab50e8e29f8e1e855b0ab42df8e4e855b0ab4724807107060262156c53d055a0cf63b8806d063f05446c342ad8a2a1d0c3cd845d1afe356c327815b1c750a261d689028053390c1448d3700ce14fc0ae8e3b0c9e00a406782851ab605346c34289838e09360ae8e3a837b14fc0e481b8836f1ab435587771cc6067c3b181b90a320b9c12681d705fe1a4c3928292827701840e4861482730f4c24b83d88243010409040e392e225d4239896a80db01b423040d98bc2143204fc23f04e5026e0f3850c812315343094065812201940ae83a280cb024403283530006026c1c2838b013e363c6c683df00d205446ae8455067a1d443aa87af1bc205740ab8d8b1a7a1d4c15383ca813f026c048806700ca0d4c00180e307be1a2c3a887550f5237842ef806507160d4c0ae815102ae036409c86350006027c206847f085a10bc6a08d4b0c7e149434c8d4c827318d44af809f88aa027c69c854f055a1592071c065070a19340ae8da4813702440ae86490c9a36a2048c06506a6026c1c2838b012233ec6818d0108de15240a88cf508aa0d043aa85df02ae12042178cf081b71214740831e8123019404d838b070a0d4c00180911b1e36341ef806902a2357422a833d0eaa177c0ab8481085e34f2048c06501360d4c001809101b605440ab868b0eaa177c09c845501c504e669c842f0f410486217831e81b701941a980030d161d546f08067071603660ae815102ae03646b08d4308aa0f2a048c06501360e141c58db106a6000c0a88d6302ba055c6d28d45050a024204dc09b00ca0d4c0908cfb1a0e340c09d846f02a233d422a83410eb20ccc07980da8243019404d838f00960d4c00181211b26363c1ef80690a7a28143aa85df0b76365429681511aba115409c80f919920f341df8334827302846c7412182ba026c0328353000604846d48dbd0d161d546f0806702a2055c6b38d4908aa0a22090c5bf0005038e26e8482814311544af409b8136364c032837f1b1a000c1a980a102ae34f2050c4dd036d026e032837f0136341c68080a101b7057467f40a18a7e071c37a80cf0f3633c4731814d19ea01ac079409b82ba01941bf809b01b6000c1a981510142055c6d48d67050a3524048c109008210bc3d0830d00ce062c3bd87790f5209b40488e63064604e426f80e303790286001806506a6026c1bf80db02a2019c0c581c702ae357c60f8c23061a3504084804108ba10bc3a187490d1203142ef80a1013a1d4c090848509020ba4258817509aa0fe622883bd8d761b520dbceab08b9036e6da81c71b45026e0ae809a81b335841428da281370194033818b06fe0d4c001809b02a20ef42df8da91b6a359c186828502ae35240848041085e03640db810d01b61e2c19140d98df21bf41368de101b204e21dec90b0b7e36a46b382850c4623fa04dc06706fe0d4c04d8daf1ba636e429f8029019e1e440a68d4c81370dfc1a9815101360a84146845714f90e8e3268cfe805314543278028869f00f43c0434d8a3e0c8a09dc53f0a9236f2032c419027605440328cf51a061154036815702ba33c467f8cfb050a15241e58e0906810a2614283ca80cb01940018151027610640ab815d05120f7c26e8b80855b149c2928d611ad6010473e42898006358c6d28d8f050a0ab43e08dc104321ef45aa828916090ab66d28d450a4e14946d8844504f21dac6e1409f88a635b2032c15d083204ec04f815102ae019467a8cf119fe341c67d82ad1a050a0622a834c80cb000c0328d5f05023692032c34f00ca0f7c6de8d451b1e071c1d1406596fe019422a8d8e80cb019414283bd038e36f46a4868b08aa1d546f083ca877b0a143088dbd1a8a0e8e327873b0f0e13821a7cd631a72359c6ae864f038e14fc34580cf0ee235843cd81071d0a35a209dc0030276000c1d187ad00ea0d3c3c243a3813e041c0228151000610643a7852706620ef420583a2874b2c5409b8af885130a2411743a3800605743cb8157074609e41d283f907be24c46a282531b850e964af847712c10e8e3d2874f0a4e1f043a787930a9e1cdc32885c90aee18cc144c2dd053502963ad8d9a813f027c0a88003027602946608d0119ea0eb41448d0308aa2df40ab8cf1085e0e8c5c1428980ea0d3c3e38d06814b000c04f813b02a202943d381570512019400182811b6233446a2830d007a02741d68109085e0c7c3a18689111622341d1c4bf088212841e84289998e358c07c87b6814b000c04f813b02a20294144815d02ae0a046d88dbd19a21f0c6a28da5007a1e04217864f0e92177c1ff84848513331c6b38d631ac214f41ef8069007a) (ReplayFast.packedGroup 6 0x37641a582b10496094c72a83a98a6606a21a5c0ef0c6a192c72885290efd098629a80570355066e35783b90d5a1ddc0148cbf006603bc127803f033e0ac472885210c6a15346ef8e4281cf1ab43bb8029197e00cc0738dd9049e00fc0cf8e510a4206ec72140e781ce390c1e180d081cf1ab43bb87a9005232fc01980e70a1e14a422883711ca1039e02781aa8183356c0148cbf0d7638ec70f81c50066062c69b805d03d2039c7278e2b04c202243f186ad0d561abc35b87770772066c6ec820119de027406086891212046434282b084c307a40148cbf006603dc67782011bb2093c0cd86f10de60ee470082b1049a115a073ce2b1ab600a465f80330d7638ec70f81c503d234dc02e80fb01121ab43bb819b1bb20bd4640823103f21f8c47e8215042e0b8c11a8029197e356c0198e1f0d7638ec0e28d3700ba03ec04486af0bbe1aac1a586ad0d6e062c63f8c8303d20804677809d0186030413683a7075a0ea41d7816d0216046c721873d0a7612441a983e101ce133c265847e8337093c0cd424d805232fc02e8261011e03dc1a9824d19dd1bf62938ece8df3143c28b85131bb2395402b84e08d770c247154653863e390a31bc05304f517762e5824889d700a465f805d06a60df43298e4888a313ac2288dd889d7143c29a853309d6390a29bc0530a6609c40d640018052000465f43358a6a015c19a45318a0613cc30145118062017428844e3800e0002270c26903590c861bc8e5081df394c07785b31ca10ab629087750ec60e9c0f48d6e8377149c1c38051037509ee2948267035903be0778e2a84c300a40448cbe84ab14843ba42058a8600c407b853081df00a465f820519de03bc72780fd055a0dd4271890081df00a465f84e1005232fc1028cef006217741568e5304aa390c29384390a6e15447248e1f0e6a03bc69b4255805232fc1028cef006217741568e9f04c2376429084e3005232fc1028cef006217741568e7d04aa395435685250eee159c3b18551064209ec72444e384c2376431b84e31c9d18de1a98029197e081467780310bba0ab472980fd011a1ab43d4869d0c6e390a34ec5210f1d138e1a9869c84c300a465f820519de00c42ee82ad1ca6138c13085370aa2392470f87351a6e177401480ef197d0986294856704c2393c271869d805232fc1028cef006217741568e53070239242a0827b01ee34dc70f80ef9d22398c07781b884f7394c2a08029197e081467780310bba0ab404688290d56398c70f85a5037109861308e43005232fc1028cef055a0fc413d426189c614a41028cef055a394c0148cbf04c210e472780fd120218de1be8e490c2715043094439870e159a130c52900ae06b4271843903fe081467785dd055a394c0148cbf0a6e15447248e1f0e6a34dc3098e4f070e14ec36584bf04c1184e01880fd07ba20a2130c56b0bea0b04309807704c204b413b4261847e09041308e6102910e861d085768873387c29481ab00ae394c2a18e43040a33bc2ee82ad04aa1aac73181b907a7084c119427b827203f41444255805232fc018808f01120d4c1ac80f71c9218dc69b4205805232fc102802f006a0f4c6ec42058d3a17741568e53005232fc70f8543040a1aac047835304aa39242a8827b0ace34dc29482191bb21aec0dc42059ca6150c1848e3b0bba0ab473184390372361c1098219046634dc100820500ee355a2eec029197e018470f44e189c20dbc2ee46eb8fb201b235dc029197e00d437f8e01011e0d4c126c36f1c8601441264255805232fc12a835900a2390a34ece4f0b6e394a326c2130eb918de03c87648c2738ec6c382a1050a29da308c02906ea32fa2eec5271c8516ee2a1806101f614c610c808d132206e2276c36f1c850ab67158e1f005232fc0e282ac89d71e8c72a44e38a5213861a98029197e0d8c72484d98aa2159a26ac37d0661120e2a0806300620f7407e846f88c2281212ac029197e0d4c1af835904a90f4e10083d288c31f6404544578c963942228c041049e067a21cc06b050a1462215c533035910660218357033e1e646bf43d9825a398208ac14102290f4e29481aa8797010c290831f049e1d3434e819e863f10bc1914029805238aa12ace4f1c86093629381ba824311541ad834080cf14d40d640299c3e05440148e511b0e019c72480750f75019e0ab8d5b04aa048469b80670a9201b422a87551bc20f2c142824c805309540ab8d5b024214fc18f81c7038638ec6ec845f009239543228431005239240aa8d87077f01b422a834388721d5219ec109013a00e4002402980ea02641bf8028800b0c3c002806c863f14fc12a81211a6e019c0ab8d5b063e3764024833d1c76193c0678e430a6a06ac1008cef013a00e40a88d870212138a19ec1211a6e055c6ad8255063e3764024853f00ce062c22f8e550c8a10c428980cf0aba390c3ce85351aa206ac0d68201049633bc2ee809d007213b4136810902aa361a18fc517050200fc156c3091c750a0629f87770f3a3a5a0d3c049034d09561a982551ca20d841b68e491c8601d4275425586a6048469b80670316055c6ad82811c860d5472480750aa202642b38049008a14946ec8cef1caa095404e831f001f01041868109001e1d4a140c2811c9e0d4c0908d3700ce062c0ab8d5b0096149c1d181bb0f82159c03a807319de))) (q (ReplayFast.packedGroup 6 0x272405c8952833b148c24f84a3071a159c2a8854f1892315c233835508a62e0a041c10d17be0b8416d80570096082c60e8bc90766020a0cdcc4b17920d7c5ef80fd0f6e2fc2049c16b01ee1bd2041c04b179200bc04980830aa2153c6188c4918ae114c13d409380962f24291835306520e1c1be8c4b1892120c0498c528107012c5e480550932128c0cd83c11bbe020c2cd85ed0885066e62580fd06ea066c625410d876231445ef831d188e012c5e4810d06a60d8c1bc874e821b012c5e48057183a00bc1d9810d03390ece0e08c30863b2f7c62883b1005e129424c84a3063a146c1d983d70e5207b460e804900a62f245ff844106de0224217874d13921acc05c808b00c230c23a7c74f189d1ca624c84a5063a0f5c5ef8c5107660ec416d82e1041e1d540298bff063a126425187288eab1264252831d07ae2f7c62883b307620b6c170820f0e7601640ac8bc9183a0ecc62281cb14b51d3e3b28c488e7730740238bff0e76093c0ae8c448e770b6c16f873a8e7b1a9c5fc41238496048a39dcab102ba09ca394c441085e2b22392c72500ae012c5e24725979a012461246f982d603d237ac0f517e10ec616d82e1041e12940b4849902d631445ef86f9183a07b41d883d507ae0c540168c310a0213e441a81c30872313a1d8cc1d03da05a40b586f507620ecc6258c47062a00b427c8c3106620e245e481c110691be65ef8c5105b60b8410784a502d212640b5818f0efa00b41eb8c470766215440280b90fcd1bd60b4816b10a6215401646f38c4219da06ac4c105f603521a1c45306863a62378c26903511b3605f81748d770c6c18b84688d5f0fcc25680bf02ea0d3435746b7832208aa357c4ad076d1a5e2f485f90a1907de258868883e707dc16481f28d130bb405c81748ca7105409c464b9c7e32ec1ac8e4484bb0b4c12e46418c42184626986768b0b06540f7451d85ee19ba289c6f704b113be2698678897314bc0d543af85da0ebc2ec86df0faa12e20dec5cd03791396272822089db14bc0d444eb8c4619da272c6e90e2d138e169825882ef1c3436e817689ab075c0fa44b98b0a12e433343b787360eda245c5ef0cd9120634b84ee88ff156c0d882a91bdd11ae0968442830b0c0426781370c16061414984618e4e1b9222bc1c11bc51146105852f035910ee0d88290886f0e6c1f6443384461c5439443e18b8e0fb210ec23703621ad438a821c87a7122c1db43b99cf609721d7c2e7096602fc08f8176869b1c0436d434b8ee60faa1a4c52903510abe05e80dd03061b34140c6c50dcd09ee03083630a92023c3ec8340849b10bc0208e830645081e026812e837b043c12441af80ee1392060c517006a1ab435587771cc600240cf81bd05ce075c060410d8de63804077c4e3011d030629f8061037a146411b82ff04421c5435a400181de000406082291c5503060788000806700cc30a8617040d00fe219834c805319043a04001805232fc70f803f0002070406080531bb1000601f8159000103ce29f864f0de9000671d81af005232fc69b805d0002390c01b80f3011a1abc1dc86ab1cc61ab43d4803f1c3e052c6c382a1050a043449f82af08fa0c8a079c029197e34dc07d8e4f007e06bc0008e43006e387c02e808f0d56398c0ac814b1c76361c27480f31c9239441c08414835f00a465f84ed000300fc02a80c10001039e28b80350a7e017435686ab0eee398c004819f037a146411b82e7042a085c09e870703e9030601f8e1f005232fc0e081c50392376471d827b1ca100060608cef1a6e00a465f80e71ca206ec72780fb0c220002073c0c119de387c0148cbf1a6e0de40d7800101f638ac72783c301a207a41008dd9006a0a04004400181ce00020d7c0c119de00fc02a850f0a2e144c6ec8e5504e206bc1008e2a81cf387c0148cbf1a6e01743558e630692394429f80e70a321be41268e3a86931abc2ef86ab0ee20304677803f00aa387c69b80ef0a9a149c0dd8e4f0c221a2c724837d0f721b2c72a84271bd6112c321848081cf38043cf8e1f005232fc29f83791d2d030601f80551c3e34dc0148cbf018239440e4853f01ce1ee472a851306f2191428883490ab9039e70f8029197e0304728853f1a6e07241a985110d56398c02e8519049a039c71d432189fa263a126ce1f007e0a140a58d8681cf387c0148cbf1a6e0304728853f03921444700879f0df23a5a060cd37005232fc07b80311c3e01740608e490a920d8c07383871c9e118427540e78a4e1f0407740c18a4e00fc077854d00aa0df43658437018212743b28deb00f611aa060c03f0a4e01541be86cb08761354055841507a90226019836f063d00fe6ad8029197e1aec71d8e1f038a00cc69b805d0182039c72780fb01121aac731803f03720f4c715403f9a6e00a465f805d1c3e356c01986bb1c7607140738e4f01f6022435687a909be0dd4329803f1ca200a465f8d5b0066387c35d8e3b038a34dc02e80e71c9e03ec04486ab0ee21a2c724837d033713744a5403f805232fc6ad80331c3e1aec71d81c51a6e01740738e4f01f6022435783b90d5a1ddc060803f1bb2015c28e824b0c9e0ac2073c0c11ab600a465f86bb1c76387c0e280331a6e01740cd80f719de039c047824d0641066e6ad80c1005232fc35d8e3b1c3e07140198d3700ba022435783b90336) (q (ReplayFast.packedGroup 6 0x70404640a1807a1d7c5fc403d87e2129424c80ab07aa05a40b5809d01f203a45e98c3f01420f8c1ef8c7b18de0c5c2aa8075051a0b3c6358385007a0eb463b834f0e8e122406181e906621f94016433180921d9c1e8428d80ea012c2ae837f09f20cc2050c0e917a603e424f84a3051a01d40398c6f182a11a4050428d81d22f4c07c83f1094a126405583d5051a31ac1d68950851b02ac170816905b605ac2ae877d100e226410880bf10ad04262da8c7681d300c402e80f9013a0fc4252849901560f5461f818b0892305414681c50eca07046318c2d0c6e14a4602876b02120cd413686ad0d7a1de407483e318f50cd6186833518d50a361ba85111322027407c805d187e1bec63d8449182a00c41f884a5093202ac1ea82df0a221ab435587a90ee21a2c6378555051a14646fd854718ee000426f829b0dfa29e41d68c6a851b00c4142828d18c6000426f85bf18ed0cd624c84a300ae14d419a84e1035a099c22144df8aaa195437e856518d6143c3c74449987e00c402e878106ea144435686ab0f521dc43458c6f0892398c28c827d0ef5112626f853f0a8e31dc640844906fa1e3c635477b8d561dc402e81690d1631bc03d814908ca000452e877a8df708642a183e30df51e0661f81c50ef7054c63147798a9a159c1a9808a8ed7127c10c8c7b0efe195433b4767838630b23b2cc3f039231da3afc0710d4d1d7663981c918751d6e11680f08eaf127c33c475598960f74624474f87c60f7c638473b9cae23a2394c7290e7603dc07c8bce8e772ef407d8be28e532efc5ec80fd17e91be661881c9189d1bd62aa860c8ddb0f9c58a44678c42119a13dc45504f51b2e32a8698800b00ec170849f09462f7c0028bf101ee2f240398075181608ac624846908aa057409144e9942e038451f41239862302c16f8c4505360a1451680dd15f9001602d8011093e128c038807900ee2f246248c31181603f4018818b0a92312c091846906c6115427489c5188a02b40ac800502122ffa091c03106a61524036845509d21d4413d8c450f5e07240e08159189e30745ff8529070e06b40848123188d0d861b0836d0d950d86633836118d11b2e1aa8c6c8a5b13dc27c802c81eb14b4025838901e91a9622a88bc8caf15cc3d9455d82d205ac18a804b0059142e4a288df017e24421e8c8d7120602fc47d424d85c209321e5c5e10ba109c62f0866c849b08b437c419d8d0a24920c3c6ed0371043601a803117b503ce03187db0c4d03be3f884730fd902be01880ee8107018c1a0405f84e204ba01dcbdf0106313c02f8c4500762f2401881d106f203bc700879f0c9e02bc62380f3186102be0b4816b0efa307428b855d0a7e30c201dc083189e017c622864f17be043417082db030e09340c7820b183a30c401d8517039a14fc057883f0aba20d43ce879b017e1ea40ce877518920dfc623424d8106313c02f8c45021a061c1e5864f02d205ac0168315062e311c624851502ae05445ff8c0b08aa09321e5c04b0092011c6238c1d17fe07341e5418786da142c32b40af831e200c0e18c1c80bf1a940418c4f021a0f4432b8153181605a40b5815d02b22f245ff805f021202bc0168315062e31241c98455112502be5ef8bc90062313c17082db031e061c1058c1d1862070c09d8803106a1f7405746a597be020c627810d07a2195c0a98c0b05c205a416d849f02d61aec016818f030e082c60e8c310076070c035815d02b22f245ff80ef100620d43ee8109015f1ab4057826c87a3020c62783d11861195e1a9836d06e6176e6238c4b0b8714b407a43d187a20de41b68bc90a17012c62343d18b8614fc1e88bdf1d2e00bc3ce879f0f52380428580ef1791170e0e181c9183a01245e445698ae619e2285c04b008e311c22e8bfe87a3145428b8c4700ae30721d8c16902d6142428540f587820cc2041cbdf094a05a424c816b010603d40168315188e0ec462583d1075a312c26e889c87632f7c0b58169010603d40168093021a148c1d8451b8caa15921d9c0630396023a1d8c5670aca0c5c624838d1792018c18a8c4706aa00f40b5819b011603dc0768bf0863b071404741478bda19b207ac0f51792051c3dd8c48828f020c049810d0a46051c1a98566828f03d45e48bdf031e307401d8c3105b60b84105808301260434291819d0e860c740df8c45028e311c34e8e7d189631541c68568828f024c24c84a3028e0e2c32b86cb02b6110a18ec4a5093220d4401883f017e0e2c1c683d110810676618806f0a92063c60e81691cc61dc40368e990682302c62b844b02920a6413e8c45037e18f207acbdf031e307461882db05c2082c0e08835100602e43f0409382d205ac7504083821a2f7c00c80170106067407a8bc9188e0dbc049419b86de1ab435587a90ee225343138c550ca2315a049c523093e024c2b3856507023124353806317e2027407b819b0ae61a34286419b97e2314c35282191861024e170854d0aa2314c618822d1892018404986f917e2027410c86a481eb020c623819d1792005c00c810d0a461d9c07a819b0ae6024428685950c6a170c33185e118aa147c2ed419b98a616dc62540f5833a020c2a880f518920e440cd40f585c205ac2a6822d01e906760868083188e01240238bff05b60b841058bdf0932128c2178441033a312c3b383ad0e76) (ReplayFast.packedGroup 6 0x11c097815b0496318c3278418807f00fc637802918d600046168521008600f41a98041182a115402a83b318c6030c04187510f5202240ac8c0480ab00f403f803f00520e4c6378c6b000230b4290804306a60b6c24c86ad0d561ea43b8894d0646189c63e8427190214942e4865100dd010602080010161010601f8c6f00c600a46358001185a1484021803d06a6052c602831f0c2e185201fc02918d600046168043007a0d4c0058c75070231dc0e7803f011e00fc0208c05000230b40058c75007a0e0463b81cf005231ac290804303120c341a98bbb02d2058435687a90eee0c8c3ba819f0012109c259842904960b9c097820700222f940f580bd075602fc059826d04721a9c5fc88d500aa052c60a405582f205ec19f4041800230b40058c75007a0e0463b81cf005231ac1a98033007f016c02e873c800300a4635803d06a6002c63a80410092014c5e98c05000231bc1c08c7708ba1d34359813b187d0006020804917a6018c008804f17ca00bc01e83530002022c07b873c8003010401e8049066e00a41c9852918d6014c602842f17a6018c01783530d5a1aac3d48771007e189c63e8c8100021a62020c0550a6e00f41a9804118ee002c63a838118de0e345e9806300aa30140148c6b085e00042518499088214a416d81ad04d2318c02f8c810b9201be33785fc80bf18fc1a140018c6a19441a1800080ab002c63a803d008231dc1c68bd3070231bc0148c6b0a520d4c16d82df18fa25343a187710c4e32042a78055035a146c13b4055807a002c63a838118de0e345e98353005231ac63e894d0e9a1acc03180370c6e318c18e8c3e8083063c0148c6b007a002c63a8169093e1264251816b00aa2f4c1c18c6f00be31f421f842d008202540a6802d182a1aec3524041801631d401e805517a6017c0148c6b070631bc29e8515031e0d4c0b482db05be05ac6028041063e1d0c3b8806d182a01cc01684f7035a055413b405f807a002c63a805517a60e0c637853d005231ac22f8c630c9e14dc60280cf038e30fa02ac02918d614542ac818f007a0d4c0b4816b006e01546378317005a1d9402d8033180a023c35687a906462534213805f18f90156014807f0ab200f419b83928053002c63a806f001631d401e838917a60e1c3b2800b18ea00f41c48bd300aa30140148c2d02d605a43be803106f631bc031830f070e31dc29e83531776058404786ad0d56398c3b8808300da2814266844d182a01dc5fc8c3f01ee02741f2818b0c7a06e4136823b042e085407288d502de05b419f4055805230b402b800b18ea00f41c48bd300620dec6378063070e31dc1a9816900aa023c700879f0c3631f421e805e80ab14d402b800b18ea00f41c48bd3070e31dc0e881ad04ce318a014c00b18ea00f41c48bd3006202846028055001631d401e838917a600c41c38c77039e145c1bd8c6f018200a463e40c1814230140058c75007a0e245e9838718ee073c28b837b18de05a421e812f04d6318c32787408143002c63a803d07122f4c1c38c77039e145c1bd8c6f00c614f41a98bbb02c218543a086ab0c9e18ec3b8806d036e30fa037cbe500a20f0c6aa406985c20b6c0b580cd01a2013c106403d8016105463a400b80d2002c5fc803d18de0f7c03782e1187e028463b85270f8231ec117821906b62c12050cc3f00d2002c5fc803d18de0f7c0508c2d06ba070c541406980162fe401e8c6f07be127c060806f014230b4251838b18ee01a42ae8073187e305423481c308aa2a4a034c35300162fe401e8c6f07be01a4060806f071631dc29e8a050eb20ccc0508c2d0fd2206c61f80dd038606e201ec06f007a2f9402880c106fe01d404982ce81832f4c1ba806f007a03a461f8bd30182002c5fc805d01f6028461680351776058404685bb01ce31ec63b85550df903a60058bf917a6017407d80a1185a00d463783df06be11bc061c549187d030605080b1818230b2037c3f1093212941e78c6b00162fe40508c2d007a2f940588d5503d201145e980fb06d6017403780c1838230fa037c52100861bbc3b1400b814230b401e8be507e2129424c816b18a202c40f4800b00f203040758c6b079e084c11480430a42355463d8c3f008a150c5e981c100c2061c3b1400b814230b4353807117a630fc0e08c51001631bc2a4806f0d4e01c45e9835f18f60f7432680f0818300f45f2805118a205ac03c80eb012608a463d86fd021102c6252849902d603440658051079d028601e8be5009e05ac6288201019500f60908c3f01422f4c03080c1006203f401e8bf9016207143b28c630a52030c03c807718de305404584830d5631ec3b8854d0e46159432a8c80818700f439e40b1818202845e980fd007a2fe41f884a5093202ac1ea816902d602c43be828918d502c60188061011a1aac3b88e630d5a062c252849901560f5403c807718de305418785490c7a0d0409b813313ee25ec058826c818302845e9803101fa00f45dd8161185a030c63b8377039e30fc03085b501820232061cc3f185a030c635812105c202ac16d821101422f4c0e080e8824302841ba8bd281d302845e98061006203f401e8bf907e2129424c80ab07aa02343558e630ee2142c1be8c6f0a9218f40908341037209f460a844b042606ba061c0a117a600c407e836b0d3a1d343598c3f00c2))))) (q (q (q (ReplayFast.packedGroup 6 0xce0288c4b0002003c0178c49009a0024291807f00160b6c24c8391062a00cc01d800517be007c018861301e6314c62b85730a9a143439b8c55090e190c2ca83250c52186407140338002003c01940518002003c0178c49009a0024291800b00a2311c03680371892018c002808d01e6066c34c8c5680a30e1c2e1404d86a60d641af85da805f003c000802f06ea0dbc62580b1188d00be017807917e20b841158c3100c200242a8800b000201445ef82050099014601782e100f208ac618806100121544000800b0082023c3558e6300be01363068c52805f0c5c0078c3100c20024005800102d205ac01d802d008215bc0c78c47183a14841b7808f0d5a1ea43bb82550ec60e9c044400f802200ec0288c4706de01746248011007600bc004800b0002003c6188c4b009a314c2dd8d4f17e101362a88011009a00ea02ec0110076000400485230016018c02e8c3118a6093439a8bf0809b148c2b9804c80bb15cc2a6804d809a15cc00b801905b6126404e404d8b2a03242cb400f8aa20e043c6400980120de4004800f00020d4c083836f18d100260048c4e80670f346aa4009801e00240088051009a002c6238bff1a9e2fc402e80328013003c06280cf000205ac06580091d1a02ca067cd55001d031600780410001030e10480ca81670e9c1e383cd18961cc46234009801600040f4820900123072020c16b008102260f480d2808300bc01b8035188e30741e6820901a5003e005803b000a016c007808900ee010462780b317ba30e460480310a7a1bac04640b38112003c059803b00ee002c624827b18150306605872318ad0226007808918910276243809c8113313c04480b380622f7a044cbf106ca00ec02d800500160234355877105c208ac000864718a615cc01480f318ad01061b1837918d9003e020803b001e01e4170822b0022002c00086f50162022461840b186f6170a044cc53021a00ec02d800500be1bfc700808d189e0dc4623405f8a8606e410c8bf0801f00ec03c82e10456016c005800100821bd40078c53188e30c45f88c4f17be0dc4102400f86f6003a020cc4f0b7e312a007c3c10a75002e000800b00821be40078bc8808301040078bc902a60222020c05f008200ec00782e1016215442a6875b00f902c602f80410076004429181ad01620b042b240b1801e2f24044cc31038a3112020c04f0081017e0078c31183a07045e4400b8002017c04e8523001e153c365856500d61944005805301110286304867c813b127c33b40978262057a044c00f05b60b7c035827704060d2202fc001001e05a404b805f032a14bc005820300a61bc4008802f00ae06a412580890e4a2f445e08bd50a2a0db418f842f0c8a1d2406285df0f6a1d4c2738bc30b8a2f5c14c876902910226044809d02a6304a04ec1c902a63022044c09d180631e4634851f011102760e4837917fa310c61b809d12990226044809d83321d4a02fc00f00bd025e007804b80962f445e381c71795020e5fb81d117e501ae04b8bc5178e06fc5e5405f8106017c5e8404b809601aa04bc0970396071460d4097986a07046104083810630f40e08c2a810707240e78c1a80d731840e48c3480bf2f1c0e18bc4809707440e28c3c808314bc10481aa801f05440ab8083001e0574020805f07160e1424f84a308d2057416f829b00d6012c14281bf013a115404a8096813b129424f8499094631240238794812f05a40b58881110600b2025c4a3093211040b4816b17fa30e40258c3680bf057400780410a460b6c24f82df09460264038807508d201ac02f8bfd17de30e422a8c31008e1f041398c1b1882093c1f38b4280bf01ac24f84a308d2057416f829b05c20a140df805f045631245f88455024624f202fc52305c2011c3e08c2717d608bc02f8c2e80d730240df8c0b008e301a020c06b008230d2035cc01181a05a424f8499094605ac1c58385088231642348c5b009710bc22a88bd117202540164041981a01ac0c58c01093e128c04c807100ea2fcc2348c5b08aa152402080f5020e31745f0835b0679010660084990946110462c842f06aa2e0a007c15d0096003c6068c0118b230d4035842f012e01043c6856b18b6153c31a835506863192007c4a30932012c220804505b60b7c0ae804904e601fc252849f0536003c6038bfb18361c942178285012e01045ab83550f29003e2518499088206240df8c0917fa30dc5ee824f085e2cbc49689b5143e04d4056800e8117022c630408382ba020c6308c4f008e022e61581bf1879020e0ae80831862071c622408382ba011c037c06f039a070c61a406f9842071c60d406d878e355202fc21907ce0e945094055893e0b8411784a308d22f9c6048c0f182e306422982190dd9011e024800a8083148c26c403f82d205ac296403d893e04c4251847105c208ac6258bf1189230c46298c570e9e086422c8b148053154c2d6400b840612e2000c00b18ea00f41a9802918d6000461680430a4200fc5e9838d070631dc637853d008207346318155182a01b43a887a9063e056c6024041807a002c63a803f17a60e0c637838d18ee14f40148c6b000230b4290835300821d0c3d487710f3a01b46bf8c150c9e05546314041807a002c63a803f17a60e0c637838d18ee00a46358001185a1484021835302d20c8c18f8427180a) (q (ReplayFast.packedGroup 6 0x1b9c37281370dae1c543b987270a960174733804303b600e4056805b01e233dc67c81b50125016e17886d71cce045c02e80ad00720bfc0ed80430f9a12f433082f90496054402d827704e6174c0d081f90cce0b8c2d8816b02d2088c01681b5012601dc5f9405b815a00e409b824b046a09040a4805b00ee01ec08d82b101261ccc6448d151c020d8c057411b8526042e2298d2a812704dc267816505620a1c397873304da1c1408d810b0d7212141428092847719fc551421b8cfe2ca20e9c67f16ed030e30482f103620bfc1118c890e221c4c0e886d70e4e346473382970ca2030a0ccc2bd033208fc14e8623154a08fc46782f9053a0a6c31781430296054409f827305be012c0d1856483330be41858aa505f208c419a8a5716f20c0459580dd07820b4c11a82c70436066438b86d50e061ba40be83cf04fe2ee44f5855b06fe08ec0e943c181ba0c041e18bb9079e1b9c38a83c104450f3e06e810703062ed426286f2879b03c468843c386020aa40c28bb509a619dc33c86090b3e10cc21d43c18b4a2ea219ac33516f10ece0918ba6875b28240368a48875717d40968278874f01b45d743a580fe057a1cfc6231b2e19b21c4c59f1b090e162bc81f4870709e429785690b310dfe08b812d02e612dc5d7437d82460a6458b4207840e28621bdc67509a618ca1b9c40306e50de62048b9286ef09cc171819503aa07ba1b9c12301be0ab2028c4090966014212ac10104aa1b021b6c59f04450dae0918b1683331b8406e8199091a060a1b0ceb500850d7e5948a55020e2eca1aec27d14d50c6618c848686b31824148434f9d6a048a1a1c4b70683100c39f433f822e04b40b98171096e02e456e41db83b61684110433d8806040219acaa503622caa140ca5f1586282456a808701be0a02199c49509420f5a146c28d13c50cc60f182e283330594370870f033204f2193c71504450c8e13d89a8863f262406e89a8863b1b5c73342e182ae09e216fc2f905c609cc0d08d3a855f068c2f98278855b39c43734285850a0ce4247845a8533041c2c38ba0851b033c571428b9412033c4c442899552033c4d4424d849a2af2142c3fd06720faa140c3fd00c509f64fe8107153d09ee4c4810713c509ae311869484d30c0c0c142678c460a720d9c297052606cc3a2423d84360b4c14b41098212010211dc19504e5028e07082ff03ae0bbc3308163097a02e439f80cf0daa1b6c387813d0d8a1c2c10d8221047608f407f81f503de150c0da85a707b6160c01a80a30901041e06e8303020d099638586da84ab1b8410a424d819e26fa11cc9bf00862d8a10cc9a900862c3210bce250cca389a10aca2f16ce1344517816f0305082606f873e840f1694520420589e215c20f4c2dd05b20b8404d41dd8806040a099c39302660e520dccad501be28220dbc2430ba106be42e88610a1906a612185e5014d067e25a89dc821317cc084419b8b0e0c0c272419984360a2c0be418d8f9a199a0c5c6e10305062636986c2830f04b4064410f8c5e043a0bdc1e5045d05e6317862b01371db404d82e282df2d9c06f8a2e82db03c409d802e82cf090c1714161826e05f20adcb2901ba29520acca6b152a161c4fe415585c61db40f1850c827704ec58b80df1431053e5948ba70b0e29520a6ca8b0086264a09dc0dd01c2290209ac601152904ce19384128247037c2688182824316ac286410f8c561432086c3f7076d042632f865b0ac20102083c4cf030503ce2d483a081d304dc267818081cf04b422240cf897a1a22064c3250889031614e861d0c4a1432061c117046a09da060c303055d02ce17686ae8163149c21c40a382ce028a04ec18d03b9024e188839e811b0bb4038405f85f6017a02ec2f100b900f6132803c811319e40a7867680e7138c0f7407189761b32036c4b70d11010e25d804280c7060c140810280c3124c24d85f508d5017e2f7866a80bb12f40ba405588120402028c1010d821b0c37086d307a6060a026c5930a71010e05d81748083187c751403d821e1772017cc8b1a4e0724687400f99fa343c0e08c8a801305ac0758728800300245e4804d0002003c1a9803d0076355401783cd008500f604a800f8002127c251803d0076001403a807308d2003c6278c491816010422a894880830d8407a83731895003e01e803b0016000400782e100e208ac03a8041186100f6026800100da041c028809300ea01c4039805d06c215342a7803d00a90176000802f00850146000804d020e014404c804d000200bc03a836100850146000804d1aaa05ac06585910acd013600880450075010e60e8c470086017a020cc4918a601c45f883e70432299a019c16902d620e441d802c805f05ac061400f803e008429185730a9a14342b1849f0d1900260078009001600040178c49009a014462580330082018c62980890076018402e4089800200cc020800f005e31240268107188e017e005800102d6033406583a703d2082460e852100bd018e000804100660144625800f005e31240268063001605ac2a087550c2620a45028bdf01f61d4408380cb17e21ea43bb8c4704120ab460e40618a9e007c01085230ae6143430c8562808300c40208bde80bf1dd4746876280bb315c02e80fb17e201dc618872d1815017662b854500c6023441486ab07be1dc45f880770181) (ReplayFast.packedGroup 6 0x295c135810905660bcc01c8aeb047e0d5c4f582ed1752037c201873f020212dc36086c3175e1b84384812d024609cc166858482f713fc2a9817b005909ae1be810905660bcc11f803904d61a842d182ef0172033c36d870b04ee127c33c86770b5203f40a581ab07ca006400b810e84ef0acc179823f06ee052c07e426b8212074e159826a833f14a432f410988b2114c01c82f3057a042421483d1015e074c2d180b9084e1172084c03908521904084819f137e05bc5b384bd0681067e1778039033e0c9c4c4828b13fa12f436a86db0dbe15fc367870b0faa07cc0fa86670396070416682d30ba60d620cfc2ef06fa084c01c830108ae1b8c37286d70e121f3439380cf051a15fc4c9813700160214043819f0cb6117c1ee419f8ba6067a084c37d0c82084c01c899f0d52282455e8a5f0d462b5457182f1060202140438403084e104406f8137050203e405d86e30dca1b5c3e687271cce0cfc13b85d30212199a13bc65b04ee117e30482350365042642e8861035215e42dc85b108be089411480f3021219d222fc6350186346468e85610abe16a40d7435986b2196a22cc03908b210a401c844904fe168c05c807701be117633f8ba688b300e4320845908532de41ab842914ad1166224827f08b226fc0b7835c88b30c0422c427f864e2904145840304fd116622b86e30dce1b5c36280cf036a275a22bc41101d22e82224ca09157a1a8c2248ad488a70af41b6444d89a2112606f840304d910f628184fb0c65107620e843b864a0b2a21cc52b0b2d10ce269867c851f1184147442f81da1ada0d5c27307ca06aa214cba9084f037c20182ad0821106627d859688230c0409143fd95d202e44f443eb85f6122a07cc3eb133e02ec566407b80f603e407b80fb19bd0fae05c89cc86fb0af41be43e78a5e09d21f2c2730a6609da1f1c19b16cd0f7e0eb819a87bb09d4171819503aa07c21edc59f09c9014606e805087a709940fa43d180721a821e7c0dd070d0f0e0088d78874f033c1d3419b8b4a066a1d2c5790a710e1e18186e10e1e060c11084c50589067e33385f5033d023e208808e86ff07346f1414f8dbe053a1bec03904660db6179830a86bb02e403b435795d602e44f5434f9942324c0e68ca2864f282405c898881ff1b8c37386d70d8a03fc16f8aa500ba264a18ecb2b15fe28641448b1706020d3a16fc1b11a22072c67d42c784660c2a0c5cb79049a28bc5b386d5060613440c542b18292057a14dcb2b13522aa4144829781720a1e36d870b03e509fe72c810482b305646cf8457195105660ac81c9039e3622136c30100c509560a1829a82b332540e18c9e80730af417c8039014308c4185403980720be402680a1026a264c54580bb0812040436080db8dc20562050c039050a0be4185804d01420a1c09882551476036c52a425580720be4026830b050a0284143813104fe0c0c06e82550c6209b42ad80f108262e3469a426d93d22e64136835e84ab00e417c804d16c626fc20480bb04a909fe5948b0d01b7156c20480f10276104c69a40a180720a1417c830b014220944138a1904fe04c423f8a54814300e414282f9009a028409882970362036c154855b1bdd036e06e830113d22e6406d8409017604dc0808bb30d82134c387836d0cf10a5e17c804d16522c34154855b0812104c717428585f217e42c7866a814300e417c85ef0c820a143368193092609fc43788c301ba06c409b80a0850f0a140c9823f110a09fa142c2f90bde017c101827484ff0be42f7805f0b1e162c10182750486197c286854f0cb509b605d840905590776178804283b70bc4733409d813a1a3a0dac0df03b9068e251849f08d106661ab8cb882fb16440664039857a00e207ec23f053500e601c823101f900e615e8038829f1f543334039807203f617c830a81f3322c66180fd1a4901ee6458c8501f2329a01cc3090071012e6438c8d039a324201cc03900f609ac025411b8cfe16945d3404b847e0a6c17c8151029609cc0d181f90262012c171407b80720664135823a807301ec01c819903a6046c10d41318aca1dfc2a78674823706c405780dd02360aa41e6411b81ba0bfc06d81371766134c33c859f04461c5c374814e81b70bfc0be86e702362e9a05ac5a5044502be33f8a5481430c040be86e70dca1c543938223047a167c050407b807208ec0cc40398c6a066401c864100f62bfc5918a191352133c09b830105e2060437186d700ba399c02180b5162e03c409d840300c6021c58380c31a22345c0e88d19070e02bc68940c3839207146978d2d070e34a4057c42f01b501ee320807b015e28bc5b8830301ba041c3738715044616945b340af8c820bfc05780c3026e03741be8ba10dce046e2d28326818702bc09882ff1312081c09d82f10186088c08b831d0e21030e52082070806088c38b86c7074a040a057c2ff015e03740be86e70dca1c543938223073208f2057c64105f2262452782ff01e204ec52082071a2233dc20184cd0446054438b80c30e3a3484049c45307dd01ee32082f9036228bc5b880dd020e1b9c36287ab01e22d9c2d2819b0806075408181c9038a07042e08bf319fe199417182631a6101de02e8e5901fd016e304865a8073066431a86610496212c4238845109229ac09a8a7f13fa264c17f82f1097a19041ae8a9f0dc6))) (q (ReplayFast.packedGroup 6 0xb3409189fc8013028c0378a6b14fe2a94004823b13fa0bfc01c8a71046e190454f827d026e1b94393805b0525028e0378a6b154a264c25e803914e20bac53f8009054e2a8c320827d0dc61b5c3e6814d1cce017408b8253023e02ac3338a9b0af20324146865b0cbe0cac30f856680df01bc1858231085201bc1858231001204d410980a3010b04d411b8085133e26242d189d7060219040918427089a278c37280b7010e0602042c237013a19940428185832e05c2042c6a114121124320830108ae02140438ae30dca060632d81370e4e18240d9417181720a1c06740a38072028a09ac039166626fc55e824d0afe065c14b40a393722ad451180b900cf109c5a2405780ae019a037c0a300dd03fe36c86f704ad02d63328aa9032e0a6a051c009014626fc01c8b3305d62bfc51780b501fe17642ea8b6d16ee190432d865f16e2187c08386e30dae08e4733811701921114195856681ff2bfc51780dd01e234c205ac30301ba26fc25e803916660bac1558b770c822dc408384cf0dc61b5c3e682391cce045c08f825316da199c06485bd16b6021c03140a3801202d405180ff0baa08dc09a81b102760f3209acb2914321904180865b16461824088c137099e0a4c230818081ff00e457981b1144603741e640b58012028c01c80b515e608dc1758a19060219fc5948df50c822c8c09b84cf1b0606040a886e319661c6c07ac1c104b102d60d88df4814700e415282a915e6288c5a782ff036203743208b4b020e1b9c38a80b5168900262e980090146297c55280ff1325028e00485d301462af45bc80ff137d028e01c8009075203d42e98039022208dc15280a315d60d5c4f5819705ce09646668c210e3e1c84068870b0dba07cc0f783a702e216f42dc81d5022e000c6d482e30376177408982ca8147174c08882a5046e084c175809d133e26244eb81970602048c12c86f70dc9027617582a5046e028c25e816305d6198411b885f10b6282456a84490602048c2138007010a1b8c05686d70f9a1a4c7338667023215ec04e40a3832e028c067411180722d444dc8ab501ff02e42bf814e81d700e40d88af3046e03aa07ac009058d01de01c8b5110ea21e44dc8b3300ee2bca075c2eb15520a240cb80a38a261b62045c039063a04ec0c582a516a221d443c89b900ef2ad40518b4480130284004403f9cf6096a004c30b0ba600e400481d5007e29c45358aa513fa29fc4c9813505d608dc330816506060e1c25e86b50f961c5433385b1044100fe01f806f80ee2caa01fc1d5007e01bc51780dd07c501be0fe81f903aa03c40d882ff0cc201bc17582a51866344410e80dd040d01be0d88039144603741c382df1a361b04022c5bd020500fe330803915e626a457f8a1905d608dc0b1830105aa1ba41b540098616174c01c8009007e08442bc804514e22a944c982eb097a199c06d87ca808b14ac2bc803900161db417185cb007a177408981110c0a008c0158015003a03ac044813b02be124c04c8441030a10ec07a8b8d1a5a34d40e38d16807f174c055803f154a264c09a814f008a017201fc009015600e4037808b00ee35c401f407780722d445bc833514ae08dc1e0403f807200fc03582e3007a1774088815e808b1b6c36285bd020100fe055803900fe055c0228099007e0b8c2ee81130046033421d859d01fe26fc51780dd00ed03fe320813b01fe01dc191403f894600fc6aa83b108761812045caff1432109c58b40758be21432037c01d0bba07ec251849f00d601bc33b867902a201d42e4855308d218cc328808a801300e4100842b00ae012410180150022177400482e3093212941eb400985c6104c004414f897a0bc40a7805c8357083c106804f085506160ab83a3088105ee01280170199048652a83fd04d5042616983ad131103f66728cad01ee34b2023c5a9024100e615e837d02120bec01c830b008e08fc1e8851d0cda17e40bd80fd053a052c0bc8019035505ee2bc849f00161d5c33b8847109616a4087404782120bec18580d5007205ec0c9823505ba090c11281850cda011c24984c30cf20e0c07c84130d0e04a41e4865f072e0a2c6b9837716ed06161be8109044a00e42f785f902620a04193837d021208942f785f9056200e40c285ab0d2e06bc4088885115a09de05c8426830b0df408480d5007219e4269822f01ae0d640c28b67137e0d0c5b6418580720d6408480d504ee1b8c36b82d307fa0cfc05c818513c50b4e21382d313ae12dc5ce4359957a2ba41e1818515c50ac628284fb0b520dec044428181a2009c2c486970b560d62112c37d02120bec01c866b0a3a14e42fc849301f219e433b874b104e221421388ac82f70df408482fb06160f44336803902120bec1be830b07a2147414085ef0bd217e41ee876d05c6089c11286790cea134c319817b002a004409482b0864f28bc4fe8a55064e0aa42ad8ce682f7155c14081ab0296049403e817a87bb15e424f800b0eae19dc423884b0e950f4624984990d7e19e2013c0270032032a19fc33f01720f0e55e8a5f05522ba21bbc26b14a90d6611783418786353a140c15705010cfe4c989bf055227a2169c68905a5011e0ab804704f10b4e4df8989084e275a146c4bf07ae1284223428b8806102c5c04281835601241394277860219e4269845684d7109c5d3410984d6) (q (ReplayFast.packedGroup 6 0x2e410f82ab1196233452a8ba70443121c20180df09521cfa10fcc21199a1db406884c3063108663118039008a0bdc00481fd09261474336852b026208644dc89e900ee065c10ec55b1b51086602284930a3a0bdc336852b093e1db401c821910f6288c5a2810f0806037c2c4873f09762cf210cc2ed0172002431180450926147417b866d0a5604c42bc849f0eda00e40fe819703e61c3436e80430432086e2ad82ab1b51086631188cd1732162408740eb8b9a0922049c301022101160048039008a0b0c075809316a103ae0048045056e10a4004804505861a84161800901d6168a10bc16302ca262210ac4c1087d081e118818a8403037403141fd875213b433541fb8a9a19720f7c2f702690776175866682470d84091418585fa09c206dc025003e10ba026c4bf07ae01341ea403f85d200fc05140af8b16163c087404d864a1052004c0af00720bd406d81df04620024026899314e22a5454582e9097602ec02186db0e0204342bc8184837729545bb83010765036e05782f500720024026899314e22a2c17484bb017605d406d86d480130024551867f1549002600480af03570bd40c5400980122a9411d82b901090026184800883170b0c1854185835619aa0c0c247053905c611b825882b714240158248829b008c00a80cc81eb172c07a414785fa013209ac4c1028d04761cd83f707d900fe08f803e8237091414f40af815e297a033c03900ce288a080c025002e032a07dc4c301f502be4c980af13fa02e4176811b059a2a5406f84030e7e040425486c30a3a1c241c2411b93fa02e41b98a94821715e428e40f980722ad44cf82e901f22b3402184091cb5040e17b866c81f716342f5866881b3130c29c866d0b12163406c407189aa099403840f58982180a067c6230f05030e210841f049102de08c811d0d3502be52f89fd010a2a944c984bd0d121b5437082b7016e29fa042c04500122a9404289fd1326297c06786db0e161b5437080b90e720b340918a94810b00e453882eb132615b41188a6b0c6209f437186d7029a399c0518117153608ec3118d850cee19742a6865b093617c421d856680df14a40d64045808a00e40428b5113d6295c174806f04622bac1ab81971752037c20181010d821b0c370870902460b340f7406f80722d44004830b05ae0bd403782ab04ce2ee2042c04500120214118830701ea03ec0cb80c3101e204405785a281f700e443d8877015e024a07ac85d10c21a84057c6231b0a19dc113849f05c6091c023865b0a4a1972042c00900720c2c16b82f5015e021407a8d2304ce1a8405c834119b903d60dc80f5017203ec66e8e2101a20f1c2bf8e24815f002401c80af04ce01da057c0090072040c08581cb04ce030c057410b80720d7413380ae820706e407a81cb018503d60dc80cf0db61b1405c803904fe041406f8b450b7a0612075c197018715fc0b8408593720c2c17a8085133d02be55a82ab15d1024e33f8b4e808b002401c804516a22cac4f58a5705d203743188bb5020e1b9c3628715012602bc0618bb90ab603c469786430262149469840c384ce188c6c282350b3e03c407a40af855607145dc83890365024e0da8ba8808b002404982eb008a168c4d4863104f61b9c38a86c513120c7c13386231b0a08d42cf81b301e2275c07580f4808b002404982eb0c620604022810302160774733811d015e18c406e80f105321b9c33f811b0d8a1c545d381b3080606d4696808701861052085c6d50dc219fc1af4103808a18c417582670c46361411a859f01e204ec69980f50532293c0858a4081eb1b8c373871b0e2a06cc15081510cb632342e980f4808b18c425e82eb0556011452a835f02b62ecc1818134808b18c43118d850cee167c24d813b008a167c1758a410806040c0ee8e67014628ec08b818b1491040e36a86db0e1e1b1408181c50367088c166821e808b12f4175830305321b8c37386d70f9a1b1438a8e670446094c0e280450ccd06060c0821b0c622c8c31180f102762c5c699810b880634b420a865d0702042a0c0c6311646286404982eb05562ca43118d850cee167c24d813b162e060410c8e670146045c58e818b8cb6197421d85f10f81060620184cf0daa1b841ce817f08aa0fba09ac4cf0dc61b9c36b87cd0e2a399c12986670b6216f411181c500c5024e01c8af3144603743188b4b020e133c37387730cfe2d3c3118d85026a167c0788b451a66100c0494135807218c45a581070dce1c54362830301ba36142cf8223168a03ae0e281b481d3013c0d6409d8396341a03bc9b9055627a2004c07713262a9400482f514be033c36a86e114fe02dc4fe408b8be2178c0234077801200e417a83070116002418382f5007201dc4dc89bf133e0a94042c1971b360ea4276821680ef002417a82e501d201dc55e824d032e02e436a86db0dc21c2c0f782cd042901de004807705ea03a410980850ba60272074c039156a033c36a86e100722ccc5118411168902d62f8865e80ef002401c82f5060e01dc045cb5116f20a94037407780120bd4045830700ee02d457f8abd049a28bc0eb83cf0da902d66ed81b1016a03aa05bc4111529028e17484b7023e05ca037cb5115d60d5c0cb8cdd0c0e366a02dc30101d100260378aa50012264c185823114be02e406786d50db61b843858739152a) (ReplayFast.packedGroup 6 0x8ac32886550ac214a42918245006a088c121823b0c4225ca11dc47712ed08ae32886550ac214a42918245006a088c20586210012091404386510ac214a42918527006a090c23b84db0476111411c8117169a279c07c86db0d8a041405580bb0ca62e5a111c243044615b41b68ac71672065c6cd82a50c462d7a111c243129e18245c489c71466188c3108b5f170e0c0409b805b0dc61b9c37286d70e2a1c9c0fb8ac704622c2406e81b10479024618180dd0996018a01bc253006e072c0e28d94806f36ac0e08df0806b194432a85610a52148c293824504b218d401a825304560b8401b856d02ae088c341800912d2239c12b8931023e024201bc6510caa14a42b085230a4e091412c8635006a094c170854f09e608ac34180370462088c1268415001224c44b4896104ce17641fd8e4084cf0d9c2168e4c806f105401b4259848a158432a865104b215b4118825b0d0619942de89230c4624fc0d884151c29096e341800884b315fc34182568447111409586530446026212bc009122d0936004894a845708ac2be86830012255a115c561082e194432a85290ac2148c29382450c6a00d4129854f09e600dc1708157088a08ac1188683001225a449888e712ae0ebc48b422b86160b64739822a806f16b401b824d037e38c42db8e36849b000c2db8dd4806f38742db8e10806b00d46db8dd70d060dbc01b824c806b072c01a8e2d1c720dbc341824c84a7327465881bf194909362168350848b091434180091211091632885230ac2090c5428aa508ee1884550424385ee19aa105c4b10956238c105868503de23a20cdc589074105ce072819a81f30ba40b9404b809603e209ac2fd02690586180816081e7079c079407385ce01ca120c9cb08e6272211dc47708f62eb2114c229112611cc447423985820eaa114c47708f622f208ac1250229089606e82688447006c00880ca84432c842398b26843f294c2398a4c8437128424b844284330bec338420b895e12c447541bb89621cfa08ac425022906e6292852904e906be25884ad095627220d5c1ab08f211f452341ab949611cc528418185f61a5c338417d817625f20b7c47708f21ec208ac241022905b625784b1095a27420aac2f902a9056e315818082b302f405c8982827704ec0ad81590386073c1a7415b827607440e3834e82b3325c0e48d8a827704ec0ac81bf03960d3a0accdef038232ba09dcda91b26071464d4133920e11e4485412181463ad402d401d803a004409740758bc601d2084c0bf0b020a1c0464071817e16040384091832e34fa042c4990216002a032c4c10cf619b201fc5d7007d013e291852b0cb101162918e76804f15d41084023885606b4297866a8013011401382f50616002401c8065056e0574011808502da077c0488677093e0b8c115804f1cea14bc0d680ed80260044076404f809e353c0d6801d09ea0922048c1df05ea08ac0ef822d0122077c0c780051cea0b8c29785cd02b61d2a048c04f1a9e06b400e8079026603ac20a828b05c61d746534023808a009c17a830b02ba019400480230cea04240ef820d01220562011c045004e0bd4185815d056e002401c810903be036c106820b0af208b400582e30b9a056c075874b004600540be4109827603c4007409d866200a2042c5290261019602281ab004d01161848045004e01940ff82030072021428e866b092613042998d590ced01960138009010a051c118809d0276019204ec027046203c2025c04b03a2027207cccff1a5e073c02540458612009c17a8009007202140848135008a080c0fc81ad0a3a19ac00a84990bc20924171406588262e3407c8120808b009c00480850462051c0228065027603c42098b8d0006072c647406581e20482022c0270012021411881470c8203c40b7813b08262e34022806482df009c0428147024104d62c785eb0cd5048609d8413171a34b2084c1470462188c6cb851d027603c42098b8d040634b407cc003008b06fc68b4027808a0bdc01c800903fa009c185815d05860564033c2f702621494291866a804f0c2400480270072011417b8067133e2ad45048abd15aa06e41748301054a08dc208844d01f21b8c37284c30dae1c6c393866d0146174c56e8259026a070409086390521019e1198027008a0bdc033816f0cea19dc1138493093e147433681090eda0b8c29585cb1022011a0b7c009004e08cc03381970072011417b81fd0c1206bc33c85a9045205bc4c489bf13ae0a94112416f8c1200240138067035e19e42a981970072011417b81fd0172042410f84c3054a03440b78cc080cf00e44dc8b330172019a0d7c4d30926009c00481091312278c4df811186020a9411b8110821300240cb80450a3a0bdc336852b0af2009c01c81fd017207cc383870d0dc21b740518109026a04c410d81ba821304245b64027808a0bdc0138077856e0c2a013c309001208cc01c804505ee07f403b86750cee365c2d585a90452127c28e866d053a1db429585cb035e011c4138811004e21ec45680b9032e037c6604077808a0bdc317807710c221740dc80f9098614e42c4848680ef18bc1198039008a0bdc10c86790b5208a403b89b910f621dc5118221168901de10c86790b5218bc3118039008a0bdc00481fd032e088c4c489d700ee089606f8cfe844700240cb803903fa)))) (q (q (ReplayFast.packedGroup 6 0xfa15cc2b1061a0c4c08f8434856309c426d880909ba20040b281830fbd061e2fa8186855b04dc02d85af08b50a86454847311490a7614e88c508fa22ea14ec47908e622fa14dc7ef08e61faa146c82108e62072133c04710e222bc1ff82668273130409c427180121fd2133c30304e1060e189830f0622060c06f84d105a2099a140c1db097a0ef20d6c1ad004a0cb4220418381be060a138c0e503070c3c18884d10d22060a133c34b0d91040601c8976807702ec01d8224802f0bdc261801680a7014c0374017802e040209cc017027105ee00b817a84c3005c1304259802e0a3210ac0170535082600b828082ab005c0aa41f3802e07ca077c01701dd060600b818080cb005c0324075802e01d2057c017015d036600b80d8808f005c023408b802e022a087c017021d010600b8040818b005c0624089802e02220d6c01704cd064600b8258831f005c39b4099802e0852016c017035900960168017802e06440c7802505ea08342bc80010ed9005e1388017053a1fec2068099046221a440a88b3105e12c4104429d8d0609c204cc3070eda127c33c85070a0216b200bc0170fc20c1c04c40b5898619c201ac0350169036e20080da83330da40cc40a185ea0282024c529009108f617f823c82df112c0b740cf8572033a146c4d30cfa066c140426189a60a0433b41ed8d0a26520c9c685121505ee269813985ee0406146867881a7037c548403384720984073401f817601c200bc0d3028e0bf400b801f0eda05ec042800504e2210440c88030462103405d80710065036e07081ba81a70bdc138876d010a206440188350962103439f80df1085030626580c081970ba40214099810a1db2038c27f007703741564025802e064400f8193004a01c417b82e3000200ec2bc853901a501c60388191003e064c18281ec80e30ac4065829d031e036c0388579020202641c5838d027215fc2c088a08133005c00f809883db0b8c080803a81970a7415083050562005c01280db03da032c16241ed831e07b416342c5831e335c64281c11995036e4018851108e12f43f086890daa1b8440c84cb044a036c41c42a18322064c15082e2853b0a7416242c7992a366c0e28d88858b1fec34187f2853b000414e876c856321a4341885c853b141c27c8597002e0094065818f19c236846f283051c4a06fc14e42a1802e007c01280cb00750a7e06f833c82f7005c01280cb028e05ea14ec8350172200a14dc10f0ce90a5e1fa8436819b17ec1ec401b80360044066411d823a010a14ac33907dd066e0f3819a8523187c2d58674851b055433b42818c5a18a40d6427f8996089213dc0b907a607da138c0090fe509a63368493093219dc3b6804083e70bf40c281350cde162c0d641558aa619bc2b981f2801b188c0064019803205520c0c0190301019600c806480eb006403a40af803202ba06cc01901b1011e00c804681170064045409b8032026a0f4c01903d1043e00c810e82f300640bc404180320102062c0190189022600c808884cf006414a425980321a5a114c0191a75085600c867a83e7006424341ad80321432016c0190059012602481ac836b065c0f9415b95462a5c5308a8d025e2652077c01902b6011a052c2b30d2901c60528071037e0dfa038cddb0386388a028c2ed00e1008617b830a80330084077827f00320142077c0ef07e2104c13f80190d061a1446988b1028e20b443280df0376204a0bfc2ad030504be2c080b2804309fc00c802081df09fc00c8290812f08c43e8402184fe0084342889480a313fc27b8317062a15941c7402b85e60a5a00cc26704d208540158019045100ae134821504ce03ba00cc019058609a417b830b042a00ac36d86e708e6202c13d881e805700641348215005611cc40f402b84d20854161840d0f560a04362801905ee0c5c18a802b036a01fc1c983910ab2194420986750a72167c2bc85c0805711cc4534019858609a417b830b04b20854133802b003222f440688230fe20144097887301461b5436d86e10d8a22ac3f8882304e2037c03f809702fd0a0617b865f048619b42ac857909260b142e0405185ee141427b83eb0bde017c261839f0af2226c2cc8883017608c4180805110d909ee0fb810710b208c4435426984d2099c1408473119109a6140802104ce23242638817096218d418a831b1182039c43f82690ffe09ec1658117106603e436a86e1073a016c4448d850b3e22dc06f83ef02fe0cec1df427b8502228c13d86db0d8a0a044518021112e0c5c18a87ff0176041403f828c84f70ba413d429986ca32da14bc2bf06150a4e2c3839b01ca0fcc1f0420186060802148c6850ff10a36209839085170fd41db428989860faa143c237054e182c04942818d0609fe00487f684fb1824088411d823a0e7436a40e78bea039a12cc4c50996131c12c427b80861ffa138c7f1036a208a12bc2311d11008612b83530042006404c42158bda0c5418d821484d7130c336425786a6095a133c4d304cd095e20a825684d310343ff425784ae0c5c18a826883330dc40cc426984d232d41ad8cb684d30d9c1aa8cb884af0dbc12b4267862e0c6c2334259862e0c6c233882284af0c5c18a837506c638f2129c039121109363b086df0119091607283de84770be473483310b5908ae0cb8108844732ac2168cb2806b) (q (ReplayFast.packedGroup 6 0x190426986770cf2154c01484f303c604c4017830b0592064c0a3808508260a6400d81c2805f183417a8309057a083c074820c803b258c4ae893911c200fc49540138b4a0a5a000c001001f025c150800f00f203b46a78256801f02840a982f5046201dc15081df08da0a0c07581a305c50006078800f00fe00040a3864100d5003e000801d0026051c3208069004601ac05780dd005e343c0078529038a1594691815305e101ae01180af081a024200ec0130002051c3208023081a105469280dd015d004e00081470c82008c206801300fe024405740138c8200040a3806901ea03c4057830905ea051c01183030996103406e817f0156018c009815f00fa01ac00e8127025608a2035c115025208a200ec01d09a618c433b8679013a1b440b5849902d21294035877d07ad016607e81c51a2d004e0a28141029608a420e801306520b3402c81a10b3a03dc11140f58002051c320856b082a1034034802301e202bc26580dd00e2080469a80ab00fe074418480fc813b134c04e4001800213ba011c68505fd006e17a820303f2006c28e866b05c606940d080f48037080c0fc801b00450006078800080f71a0c5c5401b85ca19aa000c2f5003600040ae830a8003006c17a807706160af400082f50826134c33b807b029a06f200dc64105ea0c141908413081a134c3188677005218b436884f30efe0c2417e813902f619ac30184990476098c01e8211038602ac00d819900fe1a140a8419983320e54232815e83331034167832f03320baa182c1e300510bf605786850d0627b4596801f17350b3634282fc82a327fc0488a6c80b3052c0a88059059900a6014861085ff1a0c59642fd8d062ec2034c6850d062a9a002c4a305c5000600080050af201a2178c3450a9e11b2107c60d041d0bae532807113e9083e10785ac80fb0d1c03e42df81ba0b7a07bc1c505d610b466d80f71a3d0bae68980f719b1088e11182eb085a34c407b8ce885d7338c07b8d288387000c0e181cd037e383a0e1ce2f038637b2172c26305c5095e11881df05ea114412b41cb8396000a16fc0df16350b7607080dd1485033626080cc812b025403e41818986060216ac04704b108a611480c700490a661ff840512a1083e0f1820e837b18a40de82490662082214bc4c9052d06f627884f509e60924395409d8cee19e40de809c845308a401241998c96066414c8e3c845308a405442cd828a0b32169c68511d10b360a0802485931a0c342897885731a1447b40af8d061a1452c4049809204bc0438147015e028415b82b905990b06174812285730ae4164868505822e54168c0bb084d02be024812f010e051c16680af05721a142658b9500762c92166c68513c90126043812f028e02bc17b8413059a062c11882c304e203c469682d11a2e07140e381bf191e34d4001820300be0122168ca691512007c4fd42cd810e27540a389cb0586261c0508183134d0b263428b72858f1a1457242c581de0852160c68517450ae63428a50855b10341564041826a0102158c47d15b5023e0208674800f001c0474185826a07cc0c280470d3d0abe05e8426855b100c5d042818b1e162c016425d899203842d2829683e300d4020408785022ed4097808704ba294a05bc2e902e9007e203801e810f0a045da82f5010e08c40c581f0810f0a045da812f13ce12c420688c7164e294c26580dd04fe01c418180630dc61b9c05680070dae1c543428bb71542021c1568b4d01f2028c05b8eb8855b2e942d281b30362074c5ba42a789ea1ac2130c26115a50a861188452847b06c40d98399047909c613884e8853b3ad40fb41ff83f207fc171429b853602f405d899c85372b2c05c89ca8503096c09740af881a0de2021c6c10d860e1c36b82c90085023e057808e816f02bc05b41dd896a17640ee427181ba037c58a4267846200aa130ca93032e2d0a12ec9e715ce12c4206873f01be2e920f8c685176d060e268825c825f25bc0c181f112e604bc17e8261040e2482130c96f03e225cc097895f0992051c4aa88f304bb169407285870b8e0a5a097c91512de04bc0c1c68512e104be0f8897311ca25bc4af812f12aa130c1f58183125d07c6341896e831f0b04157418385ee0ba40f7851d0cda259c2bc89070ba6047c05181970db61b6438586f704ba07c2057c2a1015e0ae40c7818304e220ac13384fd0a060934130829c815f063c0c18271015e19d413082150c121a1441588c5055a221a057c2b9030609c415886790cea124c269843d0a3a02bc2c48685113e22bc0978862849b0bdc032418f84e21a1413884dd09e613c40c182b109620c34188818f05ee019445f8281048615e42c7858d10c6093444f4281856209c425885d303220a9c43e418f84e2137426b84f309e2060c15884b102c60c4c187831111a20a6c33082810d92045c3b983e90b3e19e433a849b0926134c14e8441031e110a15cc2710d0a060c138868311a10a863428270853722d40c182710d0222ba146c4c1013219a20c1c64104e21a0c15884b102c6137415c81ef051a0a6c0c182a085730ac413884b102c620c445a81830ff9093612683b4855b09c42638313061e0ab2123c24707950a06158816306260c44140410f898219b433482d70b1a162408782151aa6011a153c2b90ede1b7c05141b7884606da01fc237054e) (ReplayFast.packedGroup 6 0x14e42c6858900f500a600e802305ee092c01480ff00ca03d4059853908f215e40358a1a81ff12c415682710e7e0b1a014c17b09de130401485310ae6090a032c68501fe088423980170936019207fcaab1632026606f819a80cb12c413f81070dc62b7c23b86d7158a06b407c401d85a60ae4011824b00ca04bc318817b0982130c00e8685123201544ac407b856e0b12032c07305d212c403d81390d0a250448c890b00aa08dc1528121032e04444ac80ff12d6182408b80650ce901ee22584b108e611e4099891912d60854087895880e706743428919048a258a011c073015e012401180a1056e059c0cc807b00b5008e16480af0092008c13f819900f71b8c36b82c9049612c406580a308ee11e4166807b01321a0c5cd4073833203a4057807300d1074634281d080e70b2420681f70db21bdc36d870b017212c439f80df03a2190c03941d18d062eaa0dcc12f0372236446e814911ad06e60e881b9024224720e8c1d10292048448240b3816611e452140b3889611e40d58a0b016628f2111cb7308222e8a110c40d08f2078c03841d188e624ea047c29103a2023a10cc6851449085617480bf0b02005207fc0ff01f1052e07382390352018429a814a842309144ed420f8d0a26ea106c24513410826342898a840b1a0c53a41f98d06289a0f9c997131a05244e141a3856a08fc17d800f0bf20f9a0a4c2a5060605220b4c1b1054a37b2092c237054a049209fc1f903e5009615a8024824b0c0409f4113899a05a2052c2f3014900ee204803a818f0b6c092405184960142054c113034500c606380a8800f00c40034099864a03e405b811701560814064852b01310816064843b083e17fa101c683169107ee4f0847313cd01ce155819700e505c6173819702e107e62398479172107ce5ca847d171d05c6152817083cb12c4256898283c7103c39d409986660b2a032c5ab0b52019404c82d7088a354c19580468187030c01e82ca83c339dc11741df83de270a0ebc581051507460f4857680bf0fac249828900be17bc32f86870cf1041e14e810682b3042c1588158838f1a0c4f0415995ca042e239847915bd038e23c80e2810b02140ac8a02804b08fc12a810b004905ae0e38a60805f19d433b85ab0b52124c017410b82d6042a0e3c99503ee242a0dfc26f08c506f6485847d120905d6206817480f71a1403d41678d0a1a0c5bd4141808e089c0b340db8b5618b421940cd8d0623e2060c68513fd01b634282dc80a3012408a804300a201b426584050182267401d812e81830304097406d822a010c028808700da272c565814100be15e4035812e80db0bcc14485390af201b4097806b058d01b64ce824513a90146179812f010e261c0248a0700a201ac1d28a38808701b408a80cd0c82000434280db0086014448c40db85a603044d040cd80da0454320800101ea1a14028898a80db036c036811480b301fc02c406d837e000432081bd019a01b436a86e104fe1a144ac406d8d0a01b20ccc683033106fe2698017037b1904000830309960b2407484ef044a03740eb83da81b704543208001037a23b4501898301b628d20dec4d3002e02ba0dbc0e501ba25920d6c117087504ae20683ff11dd045608a81ad15e204ac3418af703de11cc57741ad8c8204ae08a868515e904563418115036e012409a8641035a2874493805b0dce1dcc23b8221161204b403085f5019219e4588859f02562c6a0dcc92703de247a0dbc115035f08cc01541ad83a62c0a091c9ad03de269208ac1150046035434289ab124a2c7c2398b25009218c42698aab1602005c1768301161e048c58c41a58d0a1a0c5a941a38b9e09220d0c6831379066e20681ba83331a144f6419388e611e44ef4185936e11cc4da418193aa11cc4e940a983c202a20bfc4b1095a273a035c1d700d505d61ff8964809f013c73b4161897e06b209fc137051e058208dc623057604fc08d4149846e06c402d8137051d00560da826502e9004600a8011029105f60be81cd037e38620becdd1038e36520b6c16d02fa071c0e88ca482fb38640e28cbc82db38d465881c91be1055619082050c09049624c849f024a1d5a052c2b3047e06e42b2854f0149043e0aa810f0b1216342f38047042905a61fd829482ab03cc087828d0bee16ac10a40d981b216242c682d5041217a40db40d98986086407981810bf216ac12c40658b5216ac03240a781f6055406c82d7014e011c0cd802c814f1784053415589f616ac047412582aa19da012c125025200920afcd850c460aec045865a82a308d40494041830a124c33c86770b5201020a6c4eb0c46361415d849303f607ca0a5c0470cf101e627586231b0a0aec24d84930b5616a403c802d0bd6013c334414580ae0e5a046c44f0d71015625d8581017e02341a6828a8087037405d804300a905063428b9480db25645c88acf00da273a09cc963050e24e209ac2f90bde017c09a858b04d1004e53780131531042e0f289ee8167130408580b28257037c14b41278d0a26aa08ac685143503f63428b3e81ef1a144ec40f58d0a282a075c685139d03a6341868515d902762658292812f26345228a0d01b623e2048c16d03de06ba042c0bd02f901f620682988093000402440798c3a091a035c2ed04f500be17d81910cd9003e17d85f90cd50006007800105ea))) (q (ReplayFast.packedGroup 6 0x234014c00500620074014814708260bdc0508231004e0124206806702ba01dc0a98685012629ca014c029004e001410781f70db61c0405c840d096200740338035007603f4068841319d619240eb8b46807700a40138005041e07dc36a86e10062007400b806509a61a14111403588f206ec06f8b468063009c00e84cb000a0454018814701fa00ec1074031804e001408a827f0dc61b5c01481f7041d00a60028685156d009e00e82f7000a1a1449988db0316009c08a8231014e24ac48780551251009e0028027121e051c49581831251009e00282451255007600281a5004e0bd41038005034a009c102801d022a132c18180dd0c82021c13f86e70e2a1b943938015005210340318d850b3e06cc0e081c500e202ac07884eb093e188c17a82c301020b8c32d800d0c1e33fa014c0050051009e013801d000a069432080870342041c0fb81150daa1b8402d84730406057c014c6831669009e00286831571007600286831269005609b823c8023112c07140078daa1b8413f81aa800b00a400e8641002a0bd4024818b046200140a3807d01e2104c0a68309012207bc003801112fe26044bd8985054a0384696401183de00c40c082410b4a0272003c4c702c6001c0088a0f142228544f88a1301960e6c20d82a50dbe317c248401185d2004401380e102d227e2013c0531a5a02ec15289f6802328ac51480e10b4a0472003c4c708e6001c5858b1305a22bea003c03b16c205245434005802a007417a818b0462012401486410586009c002825b03e626b2002c01d04620b0c02482f50052096c0028a1d1462280415281b1143a03c452280e11a2100162398005153a2dbc0a48b20800b103425882c3098e190412580f105be014c0028b03002229ba002c0ad0176103425884c7049609fc10086e308ee1b5c07c8117023200140a4884f000d00165b58b6516be05cc064832508760754061800480230a94092813704da07040e48cf919fe34bc008806e804f0074125840d04b6009c4d6898d00e202ac00681fa804f3614311824b096200d450e8a4501c2009a01ac4b10c46361412582df004f014c055803d001b188c2758d85001a196c32b854d006a009c03a40539cb602da01ec1550cb500d6249849b00ae014c2204015803a005417b80c703de00a4320824b058600d41488079014e034403e841303fa000c01e80850536023c2398241017a266a01ecce5049e09446628ced0bd6178401e809a811f092c047847301460a6c13086db0d8a0a7a047c08f15a22b241688aba811f066c0cb80d2806b007404680148063198c2398122802b0074320808700520b0c12d80310522025c00a898d141a066c06b821f011619d433c80350c3212740f481e1011d005632080950586022c33a86790c1200d430c849d011e15e4059801503be04444cb40b395820444531401585d212c40cd80b901be005454c40978c82057c10f8641012b07ec2398ae101322e7a018c02904b6007432080870062025404b89a3042226b204bc2df081a131c258873f155a219c5608ad904fe0c0c0a48173084e11dc371806303b21b5c003811901f1025604b8a1c811716a404581f10cb500c611980ce8053007401482f50c8204bc0c58231006207bc04a847311e1025600e80290c8204bc34182f5031608c401881ef029a06e2018c683098e007447c8927121a05244a1811b1b0a13ac078896502ea06dc2cf849b0b0e060c23986e712b625b43b9803102260fbc0b0894f066e050c04a4029803a1904097824b005202cc17b81ef014e01f420981fd000611cc4898197120902ce014820b0d060074320812f11f223ac48d896500aa256c239896d02be250c02d86e30dae11dc07c894f022e10ec064849b011619e2014c683003a00a4046c2f70466062a014c8f91236249c011c24512c9007600e8049098e008c0a380c705ee019c0598029014208c40ae871900fa104c1518153046a023415c820903ca058c23c8a3d1486032c1cd8c4d07f23602046c41300fa092c046868501262a0454b8a8d06020b040f640939c52329c6c081cf02de0514001408d82ca104c03e84c70d0a082c09c895912820e6c049805b026e1b8c608808c8167007401482b7014100a600e8023028e00a415c82090d0a286c51e80cb0daa0e7412e8a428053008c00e80670092131c0a380c70052103434280b3028e104c07880f701fd02ce34280b303d903fe692801b061203ac00140f781be037458c40eb9a6a073469640b394da00ec5464029803a008c0a3868512b224940c18962803b00a41048023003a00a405986851342270407b830108220dcc37181e30e36130c08185d302e207b2059c029041202cc014801d00461a1407b8065134203ac0bf81e30b0204340c4829e816700a410480290d0a01ae07b820d024d00a600e802305ee00a407a81f701721b6c38586851486015451e85390af206d44ff4029805212c400e802305ee092c0358685081a02cc068841303c602dc36d86c500ce07f40ad8ceb0006073c08240b38d0a005c26980b31746026457240b385ee14e42c4868508e601ec56b8abf15be104412686e30b561b5c33a827d02d501ee0fb819b0daa037c370805b16d101ae01484b1003a008c17b824b00ca034403e84130d0a078c05b86db0d8a0adc67281fd02b6072c082406585ee) (q (ReplayFast.packedGroup 6 0x4005c67f00350006002801d005e0a1c01c82f7003e01dc00082450306009c0a38032800b0014019802f0016060c00f400b800a00cc011803505860284004c01f00aa009a002c2c30046001410980a70142000400d8027031600ac2bf82d900520024018808b0459002605187d303b90016320812f0586007c0178023006a161c07282450dc61b9c37280270dae1c5439381470036008402e80ab002a00e431181d31b0a196c0028154800700f400d4001800e002400582f7000608c401380210612000401182ed001a0094014819705560424009801d006607bc07d858904d600c406285d3023e028c11a83b8801b008c013802100720a941548029003a0a240198055003d002e004801b000600840168231004e0c24000800b001a00a4007803903a602940be400f8462009c00d800b001a00a417782a9003a08e40188011005e12d408b804104f21b8c2e9818c801b065c15582a5003a00e40af8d85006217640be80ef0a4a375a005c00b001a00a2005c00b05e6003c2778675005e00dc11f81790a5609d201bc12f0462010c153802700360bbc01c863300b61b8c11c87cd004600c400884bd0862199a007c2f304620504022813b0a560b82006c23105560a9400e8039001a3612001c307000500361538047008a14ac32f4003804200340148231004e003c00d867f003a00b41848001032e36ac02182a70016190409780031b52011429186751b0a026c017860902a200e2001c59b0b7e16cc0018dad078a0eec02782270ce6129c31180a905c5003e18480010462009c010800d0052065c007801d00ce0872007c0a7006608ac011400d804200b400583090002003c13c80370bde17e42fd803105e600340a084ef025d00de184800105e6003c139823504f2174c04f8039005a08c4013801b0cc20bbc017802300760c0425e814f0cce1f2c370813d00b607ac0978dab0a5639dc277400f822e003c008c01b004600bc0ed80110daa1b84020400f801e04b409482f3061208c433580310046009c336826b079200cc06880bf19d210b4671400f804604b401884b704620004184802d022e00840058027037e07540f3800f017e00cc01b84390512055c033813a806f055c01b40418c82074c097805b007100b611880270af201042bf801b05ee14e2012c025013d003e176817703e900061848007046200041d481a7069213b4010816d004e01042bf801b05ee02d2000c00f00460124007801b0462009c00081950cfe00740d48291021200cc079802d0a66067a024c00f032a0bcc0008231004e004e29c80330212008a000c5790002002c118800f097214bc179814109de04bc07680490026012e06a800d00610126153804303d208ba021c4f1083101060198581004d00460078011007b19fc00e40018002094a01dc001042d00e6000893e806b000449140338002255a018c00112d100be00088f48053000449840278002245a011c00111cd00860008908803f00044b0401d800225d200dc00112ed00460008100801f000401c400d800200e423a8974801300040048922800f00040044005856e0bd400640018002007406382bd0042004c00882b9000e0a140508147003604c420680c1000a04540788413000601b40754007803a0004009801101aa001c095800f0355001e00e80010026004410482b901ea07dc06a80050086001c08a4013857a04d402f40118002007406382f30022007c01782a10026008c01380d900fa003a013c68515ca2dcc4f282771745003e03382a1057a008406382f309de036c06c85a902820644209800f0a5e070c6b9815a8047112c00e800101aa1a140c9807b02b1007e0088001003a035400280510086045401181470326007c09f40238022001408a80dd003a014400080d50d0a01ac0cd810a8023007400080d50046004402440238002007415e8021018e0354179807300ce008c09784ef01b2050403e8413001e14bc0e181bc8047007400080d50021004e0d1823f02f1000600e80050002004c0578641010e1a0c206802304ce074c500811501e2291451880e1036211dc68b8a330826061c10f40238066087a009c0cd0003007400280230002021c013826703a60454014827f01ba1b9c37287150e4e1a0c009847316de005454e401380520014011801d004e099c08a840d00e202ac26582010d0603c413f86e70ee603740d482bf025a018407385f5031e19dc044865f0436187c02680b100b2004c5474029800a008c00e802704ce04540e98001010e1a0c486894300b604dc37386e50e2a1c9c0db823c804f008c000808709960074179800505920af4150830b022a09fc06e80690dce1b9438a8727002a059c052823f01e21034100807f010607fc0254023803a009c3208087004600a40a5868308e62e7c5708099038d00a601381af0039008e013801d0c82008c0a580870d0611cc4b64023800a045434180231235009e16480e9033210340dd80df03a10076013802903de00740028641143e11cc5104029803a001410c4027803a00140fc401d804e00140148031003a103402081150092051c00081ef00e2061423980bb167500c600e8031005207bc01380050c8201e4053840d007600d45988b430536109a01dc999155e2ac41688ab2806b00d44d989af055e26c201ac4730376037c5a04031803a) (ReplayFast.packedGroup 2 0x70002001401e40018002008c00d84d3002e00cc00480050002000c00584d30cee18a431684ef0036031c01c801d050a0a04098804700320084121803504be11fa005c023000a0004001801d007200a401f8031001613040bd40038c6200060978005000200a40258005000500060978005003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24637 : (runProg 6 (evenMask 217) (s24637,get4 s24637 0) p24637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h83 h84 h96 h103 h108 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4123 u78 78) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1133,(R (R Z5206 u79 79) u84 84),Z1133,Z1133⟩,⟨Z2039,Z6190,Z2039,Z2039⟩,⟨Z2995,(R Z7593 u83 83),Z2995,Z2995⟩⟩,⟨⟨Z147,Z4490,Z147,Z147⟩,⟨Z1366,(R Z5360 u84 84),Z1366,Z1366⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6682,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R u64 Z3276 64)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4789 u72 72) u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1565 29),Z5529,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z7085,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3506⟩,⟨⟨(R Z747 u16 16),(R (R Z5061 u78 78) u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1850,(R (R Z5763 u103 103) u112 112),Z1850,Z1850⟩,⟨(R u56 Z2750 56),(R Z7335 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4231 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1172 u24 24),(R Z5241 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2116 109),Z6358,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3031 127),(R Z7635 u24 24),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4614,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1411 u83 83) u95 95),(R Z5406 u84 84),(R (R Z1411 u83 83) u95 95),(R (R Z1411 u83 83) u95 95)⟩,⟨(R u109 Z2322 109),(R Z6807 u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3333⟩,⟨⟨(R Z481 u12 12),(R Z4820 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1735,Z5570,Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R Z7105 u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3569⟩,⟨⟨Z926,(R Z5099 u78 78),Z926,Z926⟩,⟨(R u109 Z1905 109),(R (R Z5823 u103 103) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2791 56),(R Z7507 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4278 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),(R Z6434 u83 83),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u64 Z3063 64),Z7745,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z268,Z4668,Z268,Z268⟩,⟨(R u76 Z1455 76),Z5452,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2361 109),Z6887,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3392⟩,⟨⟨(R u76 Z542 76),(R Z4846 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1789,(R Z5625 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z7204,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3620⟩,⟨⟨Z992,(R Z5135 u78 78),Z992,Z992⟩,⟨Z1962,Z5962,Z1962,Z1962⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7535,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4352 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R Z5324 u84 84),Z1341,Z1341⟩,⟨Z2232,Z6510,Z2232,Z2232⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z310,(R (R (R Z4760 u72 72) u78 78) u103 103),Z310,Z310⟩,⟨(R u93 Z1496 93),Z5492,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),(R Z6977 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3460⟩,⟨⟨Z618,(R (R (R Z4878 u72 72) u103 103) u112 112),Z618,Z618⟩,⟨(R u44 Z1826 44),Z5673,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2668,Z7310,Z2668,Z2668⟩,Z3679⟩,⟨⟨(R u93 Z1076 93),(R Z5176 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1986,Z6058,Z1986,Z1986⟩,⟨Z2973,(R (R Z7570 u24 24) u83 83),Z2973,Z2973⟩,(R (R Z3986 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4159 u78 78) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1140,(R (R Z5217 u79 79) u112 112),Z1140,Z1140⟩,⟨(R u56 Z2046 56),(R Z6242 u83 83),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2999,(R Z7601 u83 83),Z2999,Z2999⟩⟩,⟨⟨(R Z162 u12 12),Z4508,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1370,(R Z5384 u84 84),Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R Z6735 u83 83),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3317⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4794 u72 72) u84 84) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5549,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u113 Z2518 113),Z7091,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1857,(R Z5781 u112 112),Z1857,Z1857⟩,⟨Z2768,(R (R Z7489 u24 24) u83 83),Z2768,Z2768⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4242 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1184,(R Z5249 u79 79),Z1184,Z1184⟩,⟨(R u44 Z2138 44),Z6370,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3037 127),(R Z7661 u24 24),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z244,(R Z4627 u103 103),Z244,Z244⟩,⟨Z1422,(R Z5426 u112 112),Z1422,Z1422⟩,⟨Z2329,(R Z6823 u24 24),Z2329,Z2329⟩,Z3341⟩,⟨⟨(R u76 Z499 76),(R Z4829 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1751,(R Z5578 u112 112),Z1751,Z1751⟩,⟨(R u113 Z2552 113),Z7118,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3577⟩,⟨⟨(R Z931 u84 84),(R (R Z5110 u78 78) u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1928,(R (R Z5830 u103 103) u112 112),Z1928,Z1928⟩,⟨(R u127 Z2828 127),Z7516,(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4295 u84 84) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1304,(R (R Z5293 u79 79) u112 112),Z1304,Z1304⟩,⟨(R Z2188 u108 108),(R Z6458 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7789,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨Z292,Z4688,Z292,Z292⟩,⟨(R u29 Z1470 29),Z5474,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2384 45),(R Z6946 u83 83),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3399⟩,⟨⟨(R Z564 u79 79),(R Z4862 u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1812 u103 103),Z5636,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),Z7209,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3637⟩,⟨⟨Z999,(R Z5158 u78 78),Z999,Z999⟩,⟨Z1967,(R Z5982 u24 24),Z1967,Z1967⟩,⟨(R u113 Z2921 113),Z7541,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4362,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1348,(R Z5334 u84 84),Z1348,Z1348⟩,⟨(R Z2237 u108 108),Z6546,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z323,(R (R Z4765 u72 72) u78 78),Z323,Z323⟩,⟨(R u29 Z1506 29),(R Z5500 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z6989,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4884 u72 72) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1830,(R Z5684 u103 103),Z1830,Z1830⟩,⟨(R Z2678 u84 84),Z7315,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3684⟩,⟨⟨Z1095,(R (R Z5184 u78 78) u112 112),Z1095,Z1095⟩,⟨Z1998,Z6113,Z1998,Z1998⟩,⟨Z2979,(R Z7578 u83 83),Z2979,Z2979⟩,(R (R Z4018 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4172 u78 78) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,(R Z5226 u79 79),Z1146,Z1146⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6263,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z3020 u63 63),(R Z7607 u83 83),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R Z166 u12 12),Z4565,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1382,(R (R Z5390 u84 84) u103 103),Z1382,Z1382⟩,⟨(R u45 Z2312 45),Z6742,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3322⟩,⟨⟨(R u65 Z446 65),(R Z4803 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5557,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7096 u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3538⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5082 u78 78) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1866 u108 108),Z5799,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2779,(R Z7493 u83 83),Z2779,Z2779⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4247 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1229 96),(R Z5256 u79 79),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u44 Z2152 44),(R (R Z6402 u24 24) u83 83),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3044 127),Z7707,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z256,(R Z4640 u103 103),Z256,Z256⟩,⟨(R (R Z1439 u12 12) u32 32),Z5434,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u45 Z2333 45),Z6834,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3357⟩,⟨⟨Z512,(R (R Z4833 u72 72) u112 112),Z512,Z512⟩,⟨Z1761,Z5592,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z7125,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3585⟩,⟨⟨Z941,(R Z5118 u78 78),Z941,Z941⟩,⟨Z1940,Z5850,Z1940,Z1940⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7522,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4306 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R Z5300 u79 79),Z1322,Z1322⟩,⟨(R u44 Z2193 44),(R Z6474 u24 24),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3080,Z7835,Z3080,Z3080⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4723,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1476 29),(R Z5481 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2397 45),Z6950,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4868 u72 72) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1817 u103 103),(R Z5645 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R Z7217 u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩,⟨⟨Z1009,(R Z5163 u78 78),Z1009,Z1009⟩,⟨Z1972,Z6006,Z1972,Z1972⟩,⟨(R Z2942 u125 125),Z7552,(R Z2942 u125 125),(R Z2942 u125 125)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4411,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R (R Z5347 u84 84) u112 112),Z1353,Z1353⟩,⟨Z2241,Z6586,Z2241,Z2241⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4777 u72 72) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1510 29),Z5515,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),Z7039,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3493⟩,⟨⟨(R Z692 u16 16),(R Z4891 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1834,(R Z5693 u112 112),Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z7321 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3716⟩,⟨⟨(R Z1117 u24 24),(R (R Z5194 u79 79) u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2030,(R Z6122 u24 24),Z2030,Z2030⟩,⟨Z2986,(R Z7583 u83 83),Z2986,Z2986⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4190 u79 79) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R (R Z5230 u79 79) u112 112),Z1167,Z1167⟩,⟨Z2083,Z6286,Z2083,Z2083⟩,⟨(R u127 Z3026 127),(R Z7618 u83 83),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4590 u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1396,(R (R Z5395 u84 84) u103 103),Z1396,Z1396⟩,⟨(R u109 Z2317 109),Z6798,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3326⟩,⟨⟨Z465,(R Z4810 u72 72),Z465,Z465⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5563 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7101 u83 83),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3563⟩,⟨⟨Z901,(R Z5089 u78 78),Z901,Z901⟩,⟨Z1871,(R Z5808 u112 112),Z1871,Z1871⟩,⟨(R Z2783 u120 120),(R Z7499 u83 83),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4258 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1260 29),(R Z5279 u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2179,(R Z6414 u83 83),Z2179,Z2179⟩,⟨(R u64 (R u44 Z3058 44) 64),Z7724,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨Z261,Z4650,Z261,Z261⟩,⟨(R u96 Z1446 96),Z5441,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u45 Z2337 45),Z6848,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3375⟩,⟨⟨(R Z533 u12 12),(R (R Z4841 u72 72) u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1770,Z5615,Z1770,Z1770⟩,⟨(R u49 Z2576 49),Z7174,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3594⟩,⟨⟨Z959,(R (R Z5122 u78 78) u112 112),Z959,Z959⟩,⟨Z1951,(R Z5866 u112 112),Z1951,Z1951⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7529,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩,Z3850⟩⟩,⟨⟨⟨Z87,Z4344,Z87,Z87⟩,⟨Z1329,(R Z5310 u79 79),Z1329,Z1329⟩,⟨Z2209,Z6494,Z2209,Z2209⟩,(R Z3100 u128 128)⟩,⟨⟨Z302,(R (R Z4754 u72 72) u78 78),Z302,Z302⟩,⟨(R u93 Z1486 93),(R Z5486 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2446 44),(R Z6961 u83 83),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4873 u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨Z2628,(R Z7223 u83 83),Z2628,Z2628⟩,Z3651⟩,⟨⟨(R u29 Z1056 29),(R (R Z5169 u78 78) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1976,Z6030,Z1976,Z1976⟩,⟨Z2965,Z7559,Z2965,Z2965⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4451 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R Z5354 u84 84),Z1357,Z1357⟩,⟨(R u44 Z2248 44),Z6662,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z357,(R (R Z4782 u72 72) u79 79),Z357,Z357⟩,⟨(R u93 Z1531 93),(R Z5524 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z7057,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3500⟩,⟨⟨Z741,(R Z4901 u72 72),Z741,Z741⟩,⟨(R u44 Z1838 44),(R Z5700 u112 112),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2734,(R Z7326 u83 83),Z2734,Z2734⟩,Z3725⟩,⟨⟨Z1122,(R (R (R Z5200 u79 79) u84 84) u103 103),Z1122,Z1122⟩,⟨Z2035,Z6150,Z2035,Z2035⟩,⟨Z2990,(R Z7588 u83 83),Z2990,Z2990⟩,(R Z4040 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4126 u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1134,(R Z5213 u79 79),Z1134,Z1134⟩,⟨(R u56 Z2040 56),Z6210,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2996,(R Z7597 u83 83),Z2996,Z2996⟩⟩,⟨⟨Z148,Z4492,Z148,Z148⟩,⟨Z1367,(R (R Z5374 u84 84) u103 103),Z1367,Z1367⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6683,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4790 u72 72) u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1567 29),Z5530,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z7086,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3508⟩,⟨⟨(R Z748 u16 16),(R (R Z5064 u78 78) u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1851,Z5768,Z1851,Z1851⟩,⟨Z2752,Z7350,Z2752,Z2752⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4232 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1173 u24 24),(R (R Z5242 u79 79) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2121 109),Z6359,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3032 127),(R Z7637 u24 24),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z218,Z4616,Z218,Z218⟩,⟨Z1413,(R (R Z5409 u84 84) u112 112),Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R Z6812 u83 83),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3335⟩,⟨⟨(R Z483 u12 12),(R (R Z4821 u72 72) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1736,(R Z5572 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2549 113),(R Z7107 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3572⟩,⟨⟨Z927,(R Z5100 u78 78),Z927,Z927⟩,⟨(R u109 Z1906 109),(R Z5825 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2793 56),Z7512,(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4282 u84 84) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R (R Z5289 u79 79) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),(R Z6438 u83 83),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z7761,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z270,(R Z4676 u112 112),Z270,Z270⟩,⟨(R u96 (R u76 Z1458 76) 96),(R Z5468 u112 112),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u109 Z2363 109),(R Z6889 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3393⟩,⟨⟨(R u76 Z546 76),(R Z4847 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1791,(R Z5626 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2588 49),Z7205,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩,⟨⟨Z993,(R Z5136 u78 78),Z993,Z993⟩,⟨Z1963,Z5966,Z1963,Z1963⟩,⟨Z2893,Z7536,Z2893,Z2893⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4359,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1342,(R Z5325 u84 84),Z1342,Z1342⟩,⟨Z2233,Z6514,Z2233,Z2233⟩,Z3158⟩,⟨⟨Z314,(R (R Z4761 u72 72) u78 78),Z314,Z314⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z5494 u112 112),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u49 Z2493 49),Z6982,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3462⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4880 u72 72) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u44 Z1827 44),(R Z5675 u112 112),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2675 u120 120),Z7311,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3680⟩,⟨⟨(R u93 Z1077 93),(R (R Z5178 u78 78) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,Z6070,Z1987,Z1987⟩,⟨Z2975,(R (R Z7572 u24 24) u83 83),Z2975,Z2975⟩,(R (R Z3987 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4164 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1142,(R Z5219 u79 79),Z1142,Z1142⟩,⟨(R u56 Z2049 56),(R Z6246 u24 24),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3009,(R Z7602 u83 83),Z3009,Z3009⟩⟩,⟨⟨(R Z163 u12 12),Z4553,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1374,(R (R Z5385 u84 84) u112 112),Z1374,Z1374⟩,⟨(R u45 Z2303 45),(R Z6736 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3319⟩,⟨⟨(R u1 Z415 1),(R (R Z4796 u72 72) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5552,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u113 Z2519 113),Z7092,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5070 u78 78) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1860,Z5786,Z1860,Z1860⟩,⟨Z2769,(R Z7490 u83 83),Z2769,Z2769⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4243 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1195 u83 83) u95 95),(R (R Z5250 u79 79) u103 103),(R (R Z1195 u83 83) u95 95),(R (R Z1195 u83 83) u95 95)⟩,⟨(R u44 Z2140 44),Z6378,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3038 127),(R Z7680 u24 24),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z247,(R Z4628 u103 103),Z247,Z247⟩,⟨Z1428,Z5428,Z1428,Z1428⟩,⟨(R u45 Z2330 45),Z6829,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩,⟨⟨(R u76 Z500 76),(R (R Z4830 u72 72) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1755,(R Z5579 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z7119,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3578⟩,⟨⟨(R Z932 u84 84),(R Z5112 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1931,(R Z5835 u103 103),Z1931,Z1931⟩,⟨(R u127 Z2831 127),Z7517,(R u127 Z2831 127),(R u127 Z2831 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4296 u84 84) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,(R Z5295 u79 79),Z1307,Z1307⟩,⟨Z2189,(R Z6462 u24 24),Z2189,Z2189⟩,⟨(R u64 Z3070 64),Z7805,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4698 u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1473 29),Z5475,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R Z6947 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4863 u72 72) u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1813 u103 103),(R Z5638 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2600,Z7212,Z2600,Z2600⟩,Z3639⟩,⟨⟨Z1003,(R Z5159 u78 78),Z1003,Z1003⟩,⟨Z1968,Z5986,Z1968,Z1968⟩,⟨(R u113 Z2928 113),Z7542,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4396,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1349,(R (R Z5335 u84 84) u112 112),Z1349,Z1349⟩,⟨(R Z2238 u108 108),Z6550,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4766 u72 72) u78 78),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1507 29),(R Z5501 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z7010,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4886 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1831,(R Z5685 u103 103),Z1831,Z1831⟩,⟨(R (R Z2679 u84 84) u120 120),Z7317,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3686⟩,⟨⟨Z1101,(R (R Z5185 u78 78) u112 112),Z1101,Z1101⟩,⟨Z1999,Z6114,Z1999,Z1999⟩,⟨Z2983,(R Z7579 u83 83),Z2983,Z2983⟩,(R Z4023 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4180 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R (R Z5227 u79 79) u103 103),Z1148,Z1148⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z6270,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R Z3022 u63 63),(R Z7608 u83 83),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R Z167 u12 12),Z4568,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1383,(R (R Z5391 u84 84) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R Z6793 u83 83),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3323⟩,⟨⟨(R u65 Z452 65),(R Z4806 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7097 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3539⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1868 u108 108),(R Z5802 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2780,(R Z7495 u83 83),Z2780,Z2780⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4248 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5275 u79 79),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2156,(R Z6405 u83 83),Z2156,Z2156⟩,⟨Z3049,Z7709,Z3049,Z3049⟩⟩,⟨⟨Z257,(R Z4642 u103 103),Z257,Z257⟩,⟨(R u96 Z1440 96),(R Z5435 u103 103),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2334 45),Z6836,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3359⟩,⟨⟨Z528,(R Z4835 u72 72),Z528,Z528⟩,⟨Z1762,(R Z5593 u112 112),Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z7126,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3586⟩,⟨⟨Z945,(R (R Z5119 u78 78) u103 103),Z945,Z945⟩,⟨Z1943,(R Z5854 u112 112),Z1943,Z1943⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7523,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4334,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,(R Z5301 u79 79),Z1323,Z1323⟩,⟨(R u44 Z2197 44),(R Z6478 u24 24),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3082,Z7844,Z3082,Z3082⟩⟩,⟨⟨(R Z298 u78 78),Z4724,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1477 29),(R Z5482 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6951,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3430⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4869 u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1818,Z5650,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z7218 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3645⟩,⟨⟨(R Z1011 u24 24),(R (R Z5165 u78 78) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1973,Z6010,Z1973,Z1973⟩,⟨Z2946,Z7555,Z2946,Z2946⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4448,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,(R Z5349 u84 84),Z1354,Z1354⟩,⟨(R u44 Z2243 44),Z6606,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4778 u72 72) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5516 u112 112),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2507 113),(R Z7040 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3495⟩,⟨⟨(R Z694 u16 16),(R Z4892 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u44 Z1835 44),Z5695,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2708 113),(R Z7322 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3718⟩,⟨⟨(R Z1118 u24 24),(R (R Z5196 u79 79) u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2032,Z6126,Z2032,Z2032⟩,⟨Z2987,(R Z7584 u83 83),Z2987,Z2987⟩,(R (R Z4030 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4222 u79 79) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1169 u24 24),(R Z5232 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2084 45),(R Z6350 u83 83),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3028,(R Z7621 u83 83),Z3028,Z3028⟩⟩,⟨⟨Z194,Z4600,Z194,Z194⟩,⟨(R (R Z1407 u83 83) u95 95),(R (R Z5398 u84 84) u112 112),(R (R Z1407 u83 83) u95 95),(R (R Z1407 u83 83) u95 95)⟩,⟨(R u109 Z2318 109),Z6800,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3327⟩,⟨⟨Z466,(R Z4811 u72 72),Z466,Z466⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7102 u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3564⟩,⟨⟨Z904,(R Z5095 u78 78),Z904,Z904⟩,⟨(R u45 Z1873 45),Z5814,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2784 u120 120),(R Z7501 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4260 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1266 29),(R (R Z5280 u79 79) u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2180,(R Z6418 u83 83),Z2180,Z2180⟩,⟨(R u44 Z3060 44),Z7725,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z262,Z4651,Z262,Z262⟩,⟨(R u76 Z1449 76),Z5447,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2338 45),Z6857,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3382⟩,⟨⟨(R Z534 u12 12),(R Z4842 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1782,Z5618,Z1782,Z1782⟩,⟨(R u49 Z2577 49),(R Z7175 u83 83),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3595⟩,⟨⟨Z960,(R Z5124 u78 78),Z960,Z960⟩,⟨Z1953,Z5935,Z1953,Z1953⟩,⟨(R u56 Z2852 56),Z7531,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3852⟩⟩,⟨⟨⟨Z88,(R Z4349 u112 112),Z88,Z88⟩,⟨Z1330,(R Z5318 u84 84),Z1330,Z1330⟩,⟨Z2215,Z6498,Z2215,Z2215⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z303,(R (R Z4755 u72 72) u78 78),Z303,Z303⟩,⟨(R u93 Z1487 93),Z5488,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),(R Z6968 u83 83),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,Z3455⟩,⟨⟨(R u76 Z605 76),(R Z4874 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u44 Z1823 44),(R Z5667 u112 112),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2646 56),Z7285,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3663⟩,⟨⟨(R u29 Z1057 29),(R (R Z5170 u78 78) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1980,Z6046,Z1980,Z1980⟩,⟨Z2967,(R (R Z7567 u24 24) u83 83),Z2967,Z2967⟩,Z3889⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4452 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R (R Z5355 u84 84) u103 103),Z1359,Z1359⟩,⟨(R u44 Z2253 44),Z6674,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R (R u127 (R Z3262 u95 95) 127) u128 128)⟩,⟨⟨Z360,(R (R Z4784 u72 72) u84 84),Z360,Z360⟩,⟨(R u93 Z1533 93),Z5525,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),(R Z7082 u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501⟩,⟨⟨Z742,(R (R (R Z5057 u78 78) u79 79) u84 84),Z742,Z742⟩,⟨Z1845,Z5705,Z1845,Z1845⟩,⟨(R u56 Z2736 56),(R Z7327 u83 83),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3726⟩,⟨⟨Z1124,(R (R Z5202 u79 79) u84 84),Z1124,Z1124⟩,⟨(R u56 Z2036 56),Z6178,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2991,(R Z7589 u83 83),Z2991,Z2991⟩,(R Z4042 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4156 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1135,(R Z5215 u79 79),Z1135,Z1135⟩,⟨(R u56 Z2044 56),Z6214,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2997,(R Z7599 u83 83),Z2997,Z2997⟩⟩,⟨⟨Z153,(R Z4496 u112 112),Z153,Z153⟩,⟨Z1368,(R Z5380 u84 84),Z1368,Z1368⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6719 u24 24),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4792 u72 72) u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5543 u103 103),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2516 113),Z7087,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3521⟩,⟨⟨Z750,(R (R (R Z5065 u78 78) u79 79) u103 103),Z750,Z750⟩,⟨Z1854,Z5776,Z1854,Z1854⟩,⟨Z2754,Z7372,Z2754,Z2754⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4234 u79 79) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1177,(R Z5244 u79 79),Z1177,Z1177⟩,⟨(R u109 Z2122 109),Z6362,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3034,(R Z7638 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R u65 Z221 65),(R Z4623 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1415,(R (R Z5410 u84 84) u112 112),Z1415,Z1415⟩,⟨(R u109 Z2326 109),(R Z6813 u83 83),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3337⟩,⟨⟨(R u76 Z488 76),(R Z4823 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1749,Z5574,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z7110 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3574⟩,⟨⟨Z928,(R Z5108 u78 78),Z928,Z928⟩,⟨(R Z1920 u103 103),(R Z5826 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2797 56),Z7513,(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4293 u84 84) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),(R Z6450 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u44 Z3066 44),Z7770,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z272,Z4683,Z272,Z272⟩,⟨(R u29 Z1468 29),Z5470,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6909,Z2382,Z2382⟩,Z3395⟩,⟨⟨(R u76 Z547 76),(R Z4859 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1799,(R (R Z5627 u103 103) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2589 49),Z7206,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3633⟩,⟨⟨Z997,(R Z5151 u78 78),Z997,Z997⟩,⟨Z1964,Z5974,Z1964,Z1964⟩,⟨(R u49 Z2895 49),Z7537,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4360,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1343,(R Z5330 u84 84),Z1343,Z1343⟩,⟨Z2235,Z6526,Z2235,Z2235⟩,(R u64 Z3169 64)⟩,⟨⟨Z320,(R (R Z4762 u72 72) u78 78),Z320,Z320⟩,⟨Z1500,Z5496,Z1500,Z1500⟩,⟨(R u49 Z2494 49),Z6984,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3463⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4881 u72 72) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1828,Z5678,Z1828,Z1828⟩,⟨(R (R Z2676 u84 84) u120 120),Z7312,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3682⟩,⟨⟨(R u93 Z1082 93),(R Z5180 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1990,Z6082,Z1990,Z1990⟩,⟨Z2976,(R (R Z7573 u24 24) u83 83),Z2976,Z2976⟩,(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4168 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1143,(R Z5220 u79 79),Z1143,Z1143⟩,⟨(R u56 Z2050 56),Z6250,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3015,(R Z7603 u83 83),Z3015,Z3015⟩⟩,⟨⟨Z164,Z4561,Z164,Z164⟩,⟨Z1380,(R Z5387 u84 84),Z1380,Z1380⟩,⟨(R u45 Z2304 45),Z6737,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3320⟩,⟨⟨(R u65 Z434 65),(R (R Z4797 u72 72) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5554 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z7093,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3533⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5071 u78 78) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R (R Z5791 u103 103) u112 112),Z1863,Z1863⟩,⟨Z2777,(R Z7491 u83 83),Z2777,Z2777⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4244 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1196 u83 83) u95 95),(R Z5252 u79 79),(R (R Z1196 u83 83) u95 95),(R (R Z1196 u83 83) u95 95)⟩,⟨(R u44 Z2150 44),Z6382,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3042 127),Z7692,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z249,(R (R Z4632 u103 103) u112 112),Z249,Z249⟩,⟨(R Z1437 u12 12),Z5429,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2331 45),Z6831,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3352⟩,⟨⟨(R u76 Z501 76),(R Z4831 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1756,Z5584,Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z7120,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3581⟩,⟨⟨(R Z933 u84 84),(R Z5113 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),Z7518,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4302 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1315,(R Z5296 u79 79),Z1315,Z1315⟩,⟨(R u44 Z2191 44),(R Z6463 u24 24),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7809,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4700 u112 112),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1474 29),(R Z5476 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2393 45),Z6948,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3417⟩,⟨⟨(R u76 Z593 76),(R Z4865 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1814 u103 103),Z5641,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z7213,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩,⟨⟨Z1004,(R (R Z5160 u78 78) u112 112),Z1004,Z1004⟩,⟨Z1969,Z5990,Z1969,Z1969⟩,⟨(R u113 Z2934 113),Z7543,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4400,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1351,(R Z5337 u84 84),Z1351,Z1351⟩,⟨(R Z2239 u108 108),Z6578,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4775 u72 72) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1508 29),Z5506,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2502 49),Z7013,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3488⟩,⟨⟨Z688,(R Z4887 u72 72),Z688,Z688⟩,⟨(R u44 Z1832 44),(R Z5688 u112 112),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2680 u84 84) u120 120),Z7318,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3688⟩,⟨⟨Z1114,(R Z5190 u78 78),Z1114,Z1114⟩,⟨Z2001,Z6115,Z2001,Z2001⟩,⟨Z2984,(R Z7580 u83 83),Z2984,Z2984⟩,(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4182 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R Z5228 u79 79),Z1160,Z1160⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z6274,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z3023,(R Z7609 u83 83),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z176 76),Z4580,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1384,(R (R (R Z5392 u84 84) u103 103) u112 112),Z1384,Z1384⟩,⟨(R u109 Z2314 109),(R Z6794 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3324⟩,⟨⟨Z455,(R Z4807 u72 72),Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7098 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3540⟩,⟨⟨Z883,(R (R Z5085 u78 78) u84 84),Z883,Z883⟩,⟨(R Z1869 u108 108),Z5804,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2781 u120 120),(R Z7496 u83 83),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4254 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,(R (R Z5277 u79 79) u103 103),Z1254,Z1254⟩,⟨Z2161,(R Z6406 u83 83),Z2161,Z2161⟩,⟨Z3052,Z7718,Z3052,Z3052⟩⟩,⟨⟨Z258,(R Z4643 u103 103),Z258,Z258⟩,⟨(R u76 Z1442 76),(R Z5438 u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2335 45),Z6839,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3361⟩,⟨⟨Z529,(R Z4836 u72 72),Z529,Z529⟩,⟨Z1763,Z5596,Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z7146,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3589⟩,⟨⟨Z953,(R Z5120 u78 78),Z953,Z953⟩,⟨Z1945,(R Z5855 u112 112),Z1945,Z1945⟩,⟨(R u56 Z2846 56),Z7525,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4336,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,(R (R Z5304 u79 79) u112 112),Z1327,Z1327⟩,⟨(R u44 Z2198 44),(R Z6482 u24 24),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3087,Z7846,Z3087,Z3087⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z4751 u72 72) u78 78) u79 79),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1483 29),(R (R Z5483 u103 103) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2440 44),Z6957,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3451⟩,⟨⟨(R u76 Z599 76),(R Z4870 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u44 Z1820 44),(R Z5664 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),(R Z7219 u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3647⟩,⟨⟨Z1042,(R (R Z5166 u78 78) u103 103),Z1042,Z1042⟩,⟨Z1974,Z6018,Z1974,Z1974⟩,⟨Z2959,Z7557,Z2959,Z2959⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4449 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,(R Z5350 u84 84),Z1355,Z1355⟩,⟨(R u44 Z2245 44),Z6610,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z4779 u72 72) u79 79) u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5518,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2508 113),Z7054,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3496⟩,⟨⟨(R Z695 u16 16),(R (R Z4895 u72 72) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u44 Z1836 44),Z5696,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2720 113),(R Z7323 u83 83),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3719⟩,⟨⟨(R Z1119 u24 24),(R (R Z5198 u79 79) u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u56 Z2033 56),Z6138,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2988,(R Z7585 u83 83),Z2988,Z2988⟩,(R (R Z4031 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4227 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1170 u24 24),(R Z5233 u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2110 109),(R Z6354 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3029,(R Z7623 u83 83),Z3029,Z3029⟩⟩,⟨⟨(R u1 Z195 1),(R Z4604 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1408 u83 83) u95 95),(R Z5401 u84 84),(R (R Z1408 u83 83) u95 95),(R (R Z1408 u83 83) u95 95)⟩,⟨(R u109 Z2319 109),Z6801,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3328⟩,⟨⟨Z476,(R Z4814 u72 72),Z476,Z476⟩,⟨Z1712,(R Z5567 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R Z7103 u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3566⟩,⟨⟨Z906,(R Z5096 u78 78),Z906,Z906⟩,⟨(R u45 Z1885 45),(R (R Z5818 u103 103) u112 112),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2786 u120 120),(R Z7504 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4266 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1267 29),(R Z5282 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2182,(R Z6426 u83 83),Z2182,Z2182⟩,⟨Z3061,Z7733,Z3061,Z3061⟩⟩,⟨⟨Z263,Z4652,Z263,Z263⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z5449 u112 112),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u45 Z2339 45),Z6869,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3384⟩,⟨⟨(R Z536 u12 12),(R Z4843 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1787,(R Z5620 u112 112),Z1787,Z1787⟩,⟨(R u49 Z2578 49),(R Z7202 u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3596⟩,⟨⟨Z962,(R Z5125 u78 78),Z962,Z962⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7533,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4350 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1332,(R (R Z5319 u84 84) u103 103),Z1332,Z1332⟩,⟨Z2229,Z6502,Z2229,Z2229⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z308,(R (R Z4756 u72 72) u78 78),Z308,Z308⟩,⟨(R u93 Z1493 93),(R Z5489 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z6971 u24 24),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4876 u72 72) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1824,Z5669,Z1824,Z1824⟩,⟨Z2652,(R Z7307 u83 83),Z2652,Z2652⟩,Z3672⟩,⟨⟨Z1065,(R (R Z5173 u78 78) u112 112),Z1065,Z1065⟩,⟨Z1983,(R Z6050 u83 83),Z1983,Z1983⟩,⟨Z2970,(R (R Z7568 u24 24) u83 83),Z2970,Z2970⟩,(R Z3911 u84 84)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4459,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1360,(R Z5357 u84 84),Z1360,Z1360⟩,⟨(R u44 Z2254 44),Z6678,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z366,(R (R Z4785 u72 72) u84 84),Z366,Z366⟩,⟨(R u93 Z1535 93),Z5526,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R Z7083 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3503⟩,⟨⟨(R Z745 u16 16),(R (R Z5058 u78 78) u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1847,Z5755,Z1847,Z1847⟩,⟨(R u56 Z2748 56),(R Z7328 u83 83),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3727⟩,⟨⟨Z1125,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1125,Z1125⟩,⟨Z2037,(R Z6182 u83 83),Z2037,Z2037⟩,⟨Z2993,(R Z7591 u83 83),Z2993,Z2993⟩,(R Z4043 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4158 u78 78) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1137,(R Z5216 u79 79),Z1137,Z1137⟩,⟨Z2045,Z6238,Z2045,Z2045⟩,⟨Z2998,(R Z7600 u83 83),Z2998,Z2998⟩⟩,⟨⟨Z160,Z4503,Z160,Z160⟩,⟨Z1369,(R Z5383 u84 84),Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z6734,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩,⟨⟨Z406,(R (R Z4793 u72 72) u84 84),Z406,Z406⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5546 u112 112),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u113 Z2517 113),Z7089,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3527⟩,⟨⟨Z830,(R (R Z5067 u78 78) u79 79),Z830,Z830⟩,⟨Z1856,Z5777,Z1856,Z1856⟩,⟨Z2759,Z7390,Z2759,Z2759⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4236 u79 79) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1178,(R Z5245 u79 79),Z1178,Z1178⟩,⟨Z2136,Z6366,Z2136,Z2136⟩,⟨Z3035,(R Z7640 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z233 65),(R Z4624 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1417,(R Z5415 u84 84),Z1417,Z1417⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6821 u24 24),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3339⟩,⟨⟨(R u76 Z489 76),(R Z4824 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1750,Z5575,Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R Z7112 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨(R Z930 u84 84),(R Z5109 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1924,(R (R Z5829 u103 103) u112 112),Z1924,Z1924⟩,⟨Z2803,Z7514,Z2803,Z2803⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4294 u84 84) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R Z5292 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R Z6454 u24 24),Z2187,Z2187⟩,⟨(R u44 Z3068 44),Z7771,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z283,Z4685,Z283,Z283⟩,⟨(R u29 Z1469 29),Z5471,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),Z6918,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3397⟩,⟨⟨(R u76 Z548 76),(R (R Z4860 u72 72) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1800,(R Z5629 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2590 49),Z7207,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3635⟩,⟨⟨Z998,(R Z5155 u78 78),Z998,Z998⟩,⟨Z1966,(R Z5978 u83 83),Z1966,Z1966⟩,⟨Z2916,Z7540,Z2916,Z2916⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4361,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1347,(R (R Z5332 u84 84) u103 103),Z1347,Z1347⟩,⟨(R Z2236 u108 108),Z6534,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3183⟩,⟨⟨Z322,(R (R (R Z4763 u72 72) u78 78) u112 112),Z322,Z322⟩,⟨(R u29 Z1505 29),Z5497,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6986,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3464⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4883 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u44 Z1829 44),(R (R Z5682 u103 103) u112 112),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7314,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3683⟩,⟨⟨(R u93 Z1083 93),(R Z5181 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1996,Z6106,Z1996,Z1996⟩,⟨Z2978,(R (R Z7574 u24 24) u83 83),Z2978,Z2978⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4170 u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1145,(R Z5223 u79 79),Z1145,Z1145⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6258,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3019,(R Z7606 u83 83),Z3019,Z3019⟩⟩,⟨⟨(R Z165 u12 12),Z4564,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1381,(R Z5388 u84 84),Z1381,Z1381⟩,⟨(R u45 Z2306 45),Z6740,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3321⟩,⟨⟨(R u65 Z440 65),(R Z4800 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5556,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R (R Z7095 u24 24) u83 83),Z2522,Z2522⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5080 u78 78) u84 84) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1865 u108 108),Z5796,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,(R Z7492 u83 83),Z2778,Z2778⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R Z4246 u79 79),Z35,Z35⟩,⟨(R (R Z1200 u83 83) u95 95),(R (R Z5253 u79 79) u112 112),(R (R Z1200 u83 83) u95 95),(R (R Z1200 u83 83) u95 95)⟩,⟨(R u44 Z2151 44),Z6386,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3043 127),Z7706,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z255,(R Z4639 u103 103),Z255,Z255⟩,⟨(R (R Z1438 u12 12) u32 32),Z5431,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u45 Z2332 45),Z6833,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3355⟩,⟨⟨(R Z510 u78 78),(R Z4832 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1759,Z5591,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z7122,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3582⟩,⟨⟨Z934,(R Z5115 u78 78),Z934,Z934⟩,⟨Z1939,(R Z5845 u112 112),Z1939,Z1939⟩,⟨(R u56 Z2841 56),Z7520,(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4305 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1321,(R (R Z5298 u79 79) u112 112),Z1321,Z1321⟩,⟨(R u44 Z2192 44),(R Z6470 u24 24),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u44 Z3072 44),Z7810,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4704 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1475 29),Z5478,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),Z6949,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3422⟩,⟨⟨(R u76 Z594 76),(R Z4866 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1815,(R Z5644 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R (R Z7215 u24 24) u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩,⟨⟨Z1005,(R Z5162 u78 78),Z1005,Z1005⟩,⟨Z1971,Z5998,Z1971,Z1971⟩,⟨(R u113 Z2939 113),Z7544,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4404 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1352,(R Z5338 u84 84),Z1352,Z1352⟩,⟨(R Z2240 u108 108),Z6582,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4776 u72 72) u79 79) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1509 29),Z5514,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z7029,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩,⟨⟨Z689,(R (R Z4889 u72 72) u112 112),Z689,Z689⟩,⟨(R u44 Z1833 44),Z5691,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2681,(R (R Z7320 u24 24) u83 83),Z2681,Z2681⟩,Z3715⟩,⟨⟨(R Z1116 u24 24),(R (R Z5193 u79 79) u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2002,(R Z6118 u83 83),Z2002,Z2002⟩,⟨Z2985,(R Z7582 u83 83),Z2985,Z2985⟩,(R Z4027 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4184 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1165,(R Z5229 u79 79),Z1165,Z1165⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z6278,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨(R Z3024 u63 63),(R Z7610 u83 83),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R u76 Z182 76),Z4584,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1386,(R (R Z5394 u84 84) u103 103),Z1386,Z1386⟩,⟨(R u109 Z2315 109),Z6795,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3325⟩,⟨⟨Z459,(R (R Z4808 u72 72) u112 112),Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5561 u103 103) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7099 u83 83),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3542⟩,⟨⟨Z894,(R (R Z5086 u78 78) u84 84),Z894,Z894⟩,⟨(R Z1870 u108 108),Z5805,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2782 u120 120),(R Z7497 u83 83),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4256 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),(R Z5278 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,(R Z6410 u83 83),Z2171,Z2171⟩,⟨Z3056,Z7723,Z3056,Z3056⟩⟩,⟨⟨Z259,(R Z4644 u103 103),Z259,Z259⟩,⟨(R u96 (R u76 Z1445 76) 96),Z5440,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u45 Z2336 45),Z6840,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3373⟩,⟨⟨Z531,(R Z4839 u72 72),Z531,Z531⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨Z2575,Z7165,Z2575,Z2575⟩,Z3591⟩,⟨⟨Z957,(R Z5121 u78 78),Z957,Z957⟩,⟨Z1948,Z5860,Z1948,Z1948⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7526,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4338 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1328,(R (R Z5305 u79 79) u112 112),Z1328,Z1328⟩,⟨(R u44 Z2199 44),(R Z6486 u24 24),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3093⟩,⟨⟨Z300,(R (R (R Z4752 u72 72) u78 78) u84 84),Z300,Z300⟩,⟨(R u93 Z1485 93),(R Z5485 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),(R (R Z6959 u24 24) u83 83),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3452⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4871 u72 72) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1821,Z5665,Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R Z7221 u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3649⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5167 u78 78) u103 103) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z6022,Z1975,Z1975⟩,⟨Z2962,Z7558,Z2962,Z2962⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4450 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1356,(R Z5353 u84 84),Z1356,Z1356⟩,⟨(R u44 Z2247 44),Z6654,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z354,(R (R Z4781 u72 72) u79 79),Z354,Z354⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5519,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2509 113),(R Z7055 u83 83),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3498⟩,⟨⟨Z696,(R (R Z4896 u72 72) u112 112),Z696,Z696⟩,⟨Z1837,(R Z5699 u112 112),Z1837,Z1837⟩,⟨(R Z2731 u125 125),(R Z7324 u83 83),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3722⟩,⟨⟨(R Z1121 u24 24),(R (R Z5199 u79 79) u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2034,Z6146,Z2034,Z2034⟩,⟨Z2989,(R Z7586 u83 83),Z2989,Z2989⟩,(R (R Z4032 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4228 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1171 u24 24),(R Z5240 u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2115 109),Z6357,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z3030 127),(R Z7625 u83 83),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4611,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1409 u95 95),(R (R Z5403 u84 84) u112 112),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2321 109),(R (R Z6806 u24 24) u83 83),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3331⟩,⟨⟨Z478,(R Z4819 u72 72),Z478,Z478⟩,⟨Z1734,Z5569,Z1734,Z1734⟩,⟨(R u49 Z2530 49),(R Z7104 u83 83),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3568⟩,⟨⟨Z907,(R (R Z5097 u78 78) u112 112),Z907,Z907⟩,⟨Z1894,(R Z5821 u103 103),Z1894,Z1894⟩,⟨Z2787,(R Z7506 u24 24),Z2787,Z2787⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4274 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),(R (R Z5286 u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),(R Z6430 u83 83),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3062 44),Z7742,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z267,Z4663,Z267,Z267⟩,⟨(R u96 Z1452 96),Z5451,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u109 Z2360 109),Z6876,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3385⟩,⟨⟨(R u76 Z541 76),(R (R Z4844 u72 72) u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1788,Z5622,Z1788,Z1788⟩,⟨(R u49 Z2579 49),(R Z7203 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩,⟨⟨Z991,(R (R Z5133 u78 78) u112 112),Z991,Z991⟩,⟨Z1961,Z5958,Z1961,Z1961⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7534,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4351 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1337,(R (R Z5322 u84 84) u112 112),Z1337,Z1337⟩,⟨Z2230,Z6503,Z2230,Z2230⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z309,(R (R Z4758 u72 72) u78 78),Z309,Z309⟩,⟨(R u93 Z1494 93),Z5491,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),(R Z6974 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3458⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4877 u72 72) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1825,Z5670,Z1825,Z1825⟩,⟨Z2662,Z7309,Z2662,Z2662⟩,Z3675⟩,⟨⟨(R u93 Z1070 93),(R Z5175 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1984,(R Z6054 u24 24),Z1984,Z1984⟩,⟨Z2972,(R (R Z7569 u24 24) u83 83),Z2972,Z2972⟩,(R (R Z3979 u72 72) u78 78)⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨Z1363,(R (R Z5358 u84 84) u112 112),Z1363,Z1363⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6681,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4787 u72 72) u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1564 29),(R Z5527 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z7084,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505⟩,⟨⟨(R Z746 u16 16),(R (R Z5059 u78 78) u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1848,(R Z5762 u103 103),Z1848,Z1848⟩,⟨(R u56 Z2749 56),(R Z7329 u83 83),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3729⟩,⟨⟨Z1132,(R (R Z5205 u79 79) u84 84),Z1132,Z1132⟩,⟨(R u56 Z2038 56),(R Z6186 u24 24),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2994,(R Z7592 u83 83),Z2994,Z2994⟩,(R Z4044 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24637 ok24637)
