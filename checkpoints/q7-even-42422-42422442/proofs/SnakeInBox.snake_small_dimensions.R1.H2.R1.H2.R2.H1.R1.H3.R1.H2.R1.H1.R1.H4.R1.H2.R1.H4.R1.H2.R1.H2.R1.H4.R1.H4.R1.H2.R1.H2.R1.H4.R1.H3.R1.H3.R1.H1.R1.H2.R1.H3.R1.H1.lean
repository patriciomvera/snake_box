import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389533793) (lf 1098959680724140052) (lf 57349)) (node (lf 352291) (lf 131952334995528) (lf 352291) (lf 352291)) (node (lf 16980091061) (lf 8264952088618760306734) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095064) (lf 90168208523300) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 4899086345) (lf 3309863) (lf 9076861023945032040484) (lf 4899086345)) (node (lf 57727112224777) (lf 783705504295010320) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 131953610063926) (lf 13758980235) (lf 13758980235)) (node (lf 57731139051561) (lf 138004547862608) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 96217938911371) (lf 3539303) (lf 9076870070726705397868) (lf 96217938911371)) (node (lf 4362461225) (lf 116558702215196) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610181) (lf 138552827412566) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194347) (lf 6789149491433807593480) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171532435) (lf 85766403784732) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 1080956277062369320) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 698139315632504846) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 882782498147827724) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1335431) (lf 3383707) (lf 828744800177422358) (lf 1335431)) (node (lf 125906229469349) (lf 14362632278) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 8265096203806836424750) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1130531060959739942) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3391803) (lf 7969876246530466807864) (lf 13624254603)) (node (lf 1044936279962468516) (lf 9664200720) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827885064449117683724) (lf 1135023662652096576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 1130534363923857512) (lf 1925227) (lf 1925227))) (node (node (lf 44531361882121) (lf 3244399) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124835161132302352) (lf 819741998432305182) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 134704738771141) (lf 698139315229851656) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 8707745983091911983112) (lf 1974385) (lf 1974385))) (node (node (lf 5973155863) (lf 1008893184392585246) (lf 5973155863) (lf 5973155863)) (node (lf 1515577) (lf 131952670539816) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1071941932995690510) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 8781325797102559870990) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10000343173) (lf 3326223) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 17046683715) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 963869282075672628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1130522266074546232) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 3539273) (lf 972885277557784644) (lf 95118293049483)) (node (lf 7315234853) (lf 6346436651858344083484) (lf 7315234853) (lf 7315234853)) (node (lf 1958091) (lf 13690830920) (lf 1958091) (lf 1958091)) (node (lf 68726792233005) (lf 5460866824533992112136) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 8265105202209998159902) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 1044920334828765192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 925801) (lf 8781713103371979554824) (lf 925801) (lf 925801))) (node (node (lf 1269907) (lf 1080958479508570156) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 8264952087519248678956) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 972862741596012564) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 972855590743834638) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617434119) (lf 3522845) (lf 7969876235535350530084) (lf 2617434119)) (node (lf 1384489) (lf 6715371526736136437776) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 139650057355316) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 1130522266879852612) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3539287) (lf 1071975465952673872) (lf 1171471)) (node (lf 4228243471) (lf 7527082315773431414812) (lf 4228243471) (lf 4228243471)) (node (lf 12396716465226405969936) (lf 9298167931624653324364) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104127590605) (lf 7969660047360073564168) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810733704834072708) (lf 79169669324816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 6936804533563976614036) (lf 783718698434543656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1130494775330652172) (lf 1777753) (lf 1777753)) (node (lf 16577880275) (lf 6789077436038792790028) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671546511) (lf 12080930868) (lf 10671546511) (lf 10671546511)) (node (lf 2056363) (lf 7822338316140471222316) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 1130522263792844822) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 747678907372978196) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 90119) (lf 1729450434148171840) (lf 8781695095570539806740) (lf 90119)) (node (lf 1400995) (lf 138546787188803) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 100067235512366) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 1130531060825522212) (lf 827427) (lf 827427))) (node (node (lf 92918464454789) (lf 3244337) (lf 7969876236634862157862) (lf 92918464454789)) (node (lf 57728185999369) (lf 95667175669776) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921925) (lf 131948912115776) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807456308923179341512744) (lf 135250333057104) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480967) (lf 3260777) (lf 10671480967) (lf 10671480967)) (node (lf 7583834159) (lf 138548935098396) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726248130400632900) (lf 138553498501216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058031) (lf 8707610875103090622472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 954848888547205148) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 11274879016) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 747682759824424974) (lf 778315) (lf 778315)) (node (lf 1135041812513980628) (lf 1044912086343876620) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 729663413244969092) (lf 3293449) (lf 882787995705966614) (lf 729663413244969092)) (node (lf 125905692565637) (lf 15033720928) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 8265105211006091182126) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 1130534359494672422) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3277117) (lf 9002893914660080746552) (lf 24740957888523)) (node (lf 3154485291) (lf 9664266256) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 1144031961552699456) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1130534364192292972) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 3482023) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717969971) (lf 100066161770526) (lf 7717969971) (lf 7717969971)) (node (lf 121510330671253) (lf 738675560167014408) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211049) (lf 1044909887320621064) (lf 7584211049) (lf 7584211049))) (node (node (lf 5973155849) (lf 1134993975838007326) (lf 5973155849) (lf 5973155849)) (node (lf 3825655849) (lf 139649252048936) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 1130538755930636302) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 7969732108252646506510) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 8560036937906308562980) (lf 11074117765)) (node (lf 127005338443943) (lf 6641530507245635469328) (lf 127005338443943) (lf 127005338443943)) (node (lf 125358554316997) (lf 954862082686779444) (lf 125358554316997) (lf 125358554316997)) (node (lf 15638241445) (lf 1062950675384467512) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479126669) (lf 3490125) (lf 1098986069003206724) (lf 112710479126669)) (node (lf 130303739076749) (lf 7822176177757792567324) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826959) (lf 14362001480) (lf 1826959) (lf 1826959)) (node (lf 110016824881924623227781164) (lf 7969624018563054534664) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3557007381) (lf 3359103) (lf 3557007381) (lf 3557007381)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 1071941932593037320) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 6051171644292049518604) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10478164980977407000588) (lf 1135001675037114412) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548467) (lf 8264961094718503436332) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 1130533258775068692) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 8560262105793049591822) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122439) (lf 3490079) (lf 972867685371740196) (lf 1122439)) (node (lf 57727112241189) (lf 8264898028930557345808) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 963870381587300406) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 1130533261996294212) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961376916589078724614) (lf 3490139) (lf 1071984262045827152) (lf 9961376916589078724614)) (node (lf 131404458746023) (lf 954848888547180572) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 139651667968076) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 7231799291609604079624) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230220957683957892) (lf 1080953530431176720) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 95668786282536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1130511268005314572) (lf 6510288983) (lf 6510288983)) (node (lf 68727329415253) (lf 6789140486433576091660) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671595665) (lf 12215148598) (lf 10671595665) (lf 10671595665)) (node (lf 4362575925) (lf 8855392013067104190508) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 1130533258909286422) (lf 1827031) (lf 1827031)) (node (lf 115457101795695841518534718) (lf 8560117993903508357140) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 7231862349700968775702) (lf 548875)) (node (lf 88255274414894044227608610) (lf 13690830915) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 1080959575597252654) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 1130504672680280102) (lf 942187) (lf 942187))) (node (node (lf 92368171745412) (lf 3359031) (lf 1062940778772955174) (lf 92368171745412)) (node (lf 101716168335497) (lf 98965710602256) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132727140421) (lf 963882476215304256) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404841) (lf 1062968269717995608) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187857) (lf 3539307) (lf 1187857) (lf 1187857)) (node (lf 4362444817) (lf 774706002158518302) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726248130400518164) (lf 9372081028500401651824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718443) (lf 7969822176946659196936) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870386419851410) (lf 10469531676) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802505322663) (lf 8855392010868080934952) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 1130511268139532302) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 8707836057283482812428) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 972859988790345750) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 16107462768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 123156980039726) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1130538757541249062) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 3195205) (lf 1062950674377605176) (lf 42334217707533)) (node (lf 11745452171) (lf 117657408552976) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 16107044928) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 1108015261108060268) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724123619464) (lf 3162487) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308936883) (lf 1080950779504230430) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 828747552714588168) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 925807) (lf 1107960283043332104) (lf 925807) (lf 925807))) (node (node (lf 1261056277933621256) (lf 11275624488) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 11511056563710617616424) (lf 7527055302971760164908) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8389402717) (lf 1130494775867523092) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280234678) (lf 9076536752677232869390) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13221798021) (lf 3473689) (lf 7231952429390097743908) (lf 13221798021)) (node (lf 100617059360903) (lf 6346391609265000529936) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964839556) (lf 9298077846437966217268) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547845) (lf 1098979474550980664) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3375445) (lf 8781623064364780814404) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 7527046286976412385308) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843418185) (lf 17046683720) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639757) (lf 639585919246123016) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 83418980840616371454885892) (lf 3211649) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573477) (lf 774711499716657192) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577667287) (lf 1107970729612066824) (lf 16577667287) (lf 16577667287)) (node (lf 16175186152) (lf 6051198665889813790732) (lf 16175186152) (lf 16175186152))) (node (node (lf 14832345237) (lf 918829992434565166) (lf 14832345237) (lf 14832345237)) (node (lf 1564851) (lf 1008900880973955116) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 738675561106538518) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 7231799298206673846292) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 1098968476817162276) (lf 11208417415)) (node (lf 31338833174537) (lf 6641602564839673528336) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460473106039078920) (lf 1080963973643829302) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577847527) (lf 1130537660042870852) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365067) (lf 3408225) (lf 1108015258624950352) (lf 87420906365067)) (node (lf 1071952929991475342) (lf 1144000075715313692) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 9298239993616737894484) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007367613317292) (lf 8707538817509052563464) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3691175955) (lf 1134986279256612880) (lf 3691175955) (lf 3691175955)) (node (lf 31339772698647) (lf 98967321215016) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385289) (lf 1044920335097200652) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781798484) (lf 8560027917512914272268) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10604478608) (lf 131952334995520) (lf 10604478608) (lf 10604478608)) (node (lf 4094074925) (lf 8855446056262632734764) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 1130537656955863062) (lf 1826975) (lf 1826975)) (node (lf 1148555359906676926) (lf 7969876226739257507860) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 8781388851895389683734) (lf 1204357)) (node (lf 99517413531813) (lf 14227767363) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 11677532206) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 137999850012710) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3178809) (lf 8707908129171172032550) (lf 1006739467)) (node (lf 128105521160357) (lf 918813493921579024) (lf 128105521160357) (lf 128105521160357)) (node (lf 59929625468997) (lf 963886874261880896) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992019110461608) (lf 1130538760896692312) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1140973577) (lf 3309933) (lf 1140973577) (lf 1140973577)) (node (lf 7583834153) (lf 783713201413275678) (lf 7583834153) (lf 7583834153)) (node (lf 134704470319301) (lf 698134917183275016) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203773452463) (lf 9076626821371245559816) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825393685) (lf 86865713848350) (lf 3825393685) (lf 3825393685)) (node (lf 9076653869361651925142) (lf 8855401018067335692328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 1044920335231418382) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 666610815545278478) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 8560262110191096102934) (lf 2483200005)) (node (lf 30239724199943) (lf 1144046255204073539) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 819754093060210740) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 101165472284728) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3375433) (lf 8560262128882793775160) (lf 81000834017446539126980612)) (node (lf 3020251173) (lf 139647641436176) (lf 3020251173) (lf 3020251173)) (node (lf 1062962225558880396) (lf 17046683712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792478765) (lf 1130537662861443182) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 3277175) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 10603790366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834291348) (lf 85221278613512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584194665) (lf 9002983960264349253640) (lf 7584194665) (lf 7584194665))) (node (node (lf 221203) (lf 94568939323436) (lf 221203) (lf 221203)) (node (lf 12416630964) (lf 810742495222071340) (lf 12416630964) (lf 12416630964)) (node (lf 6241820701) (lf 882790749048438804) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 7969822180245194080270) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1543577607) (lf 3391773) (lf 8707691955289546227748) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 86871082516496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15436791942) (lf 123157382692916) (lf 15436791942) (lf 15436791942)) (node (lf 1892455) (lf 138001863278660) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 9076843027138708570180) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 7527055294175667142684) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418129) (lf 9298113888429124780108) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823917) (lf 5534689829625983565832) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626117) (lf 774698305241579536) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 8855211866882985787432) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 1130484879725854732) (lf 14430134423) (lf 14430134423)) (node (lf 7852679219) (lf 666609716033650700) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960965571011592206) (lf 819754099167117364) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466539) (lf 918828887084433452) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 882790749182656534) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054703804) (lf 7231862348601457147924) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1140924423) (lf 3162407) (lf 8707908128071660404772) (lf 1140924423)) (node (lf 2751766537) (lf 7527046280379342618640) (lf 2751766537) (lf 2751766537)) (node (lf 7181279307) (lf 116560447045686) (lf 7181279307) (lf 7181279307)) (node (lf 16577781927) (lf 138003205521488) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3162467) (lf 9076861052532334362712) (lf 9731956871)) (node (lf 3154485289) (lf 7822338307344378200092) (lf 3154485289) (lf 3154485289)) (node (lf 1089988771796639890) (lf 123159664394326) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13503521126143666995246) (lf 7969732104954111623176) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5838921751) (lf 774704902311346204) (lf 5838921751) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 9297978760649094119464) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564376788) (lf 1130534357749841932) (lf 14564376788) (lf 14564376788)) (node (lf 13724936101521842143284) (lf 7969822179145682452492) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 15033680016) (lf 138546787147840) (lf 15033680016) (lf 15033680016)) (node (lf 8389107741) (lf 9298239971626505338924) (lf 8389107741) (lf 8389107741)) (node (lf 6510288977) (lf 828752501791981604) (lf 6510288977) (lf 6510288977)) (node (lf 8523849793) (lf 9076680871163843870740) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 90117) (lf 8389533761) (lf 1107966880113098772) (lf 90117)) (node (lf 417827) (lf 131948912115779) (lf 417827) (lf 417827)) (node (lf 12684992669) (lf 98967723868206) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 137999715794980) (lf 843877) (lf 843877))) (node (node (lf 4899282953) (lf 3326247) (lf 828753596270444582) (lf 4899282953)) (node (lf 3825541129) (lf 7527055287578597376016) (lf 3825541129) (lf 3825541129)) (node (lf 1925323) (lf 138550679928886) (lf 1925323) (lf 1925323)) (node (lf 62129453998121) (lf 130852286480464) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671480971) (lf 3178857) (lf 9076897092324469669996) (lf 10671480971)) (node (lf 3154452497) (lf 9298122869240100470812) (lf 3154452497) (lf 3154452497)) (node (lf 48933972254741) (lf 139652339056726) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 747672310303211528) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 85766739353628) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 11274813480) (lf 105015777091735) (lf 105015777091735)) (node (lf 761931) (lf 698140415144149006) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 7969876222341210996748) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1204363) (lf 3178761) (lf 7969822184643240591382) (lf 1204363)) (node (lf 125905424130181) (lf 14362001475) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325175) (lf 8855392014166615818286) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 1062940781927301158) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3440955) (lf 8560172056890246201400) (lf 11476787339)) (node (lf 1044928033423917192) (lf 1143993478645547024) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 1144030862041055296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1130537662458789992) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957261) (lf 3285391) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835160998084624) (lf 7527091324072197799966) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 119311307415701) (lf 1130484879457419272) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 9002893888271801679880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825377289) (lf 1080950779504255006) (lf 3825377289) (lf 3825377289)) (node (lf 35737953558581) (lf 9298239969427482083368) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1130534357884059662) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 6125057700878335901710) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074084997) (lf 3408145) (lf 7231871364596804927524) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1144052852273938499) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 1008905279020466228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1044936279022436408) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 3391821) (lf 1044942872669454404) (lf 95117487743109)) (node (lf 7315234829) (lf 6641584557038233780252) (lf 7315234829) (lf 7315234829)) (node (lf 1663119) (lf 1080980466318344264) (lf 1663119) (lf 1663119)) (node (lf 110016824881924623630630988) (lf 5534653800828964536328) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788950) (lf 1130531058946473992) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7584161873) (lf 9003074032256896827400) (lf 7584161873) (lf 7584161873))) (node (node (lf 1269899) (lf 1080958476085649452) (lf 1269899) (lf 1269899)) (node (lf 1007679) (lf 8855247897879028072492) (lf 1007679) (lf 1007679)) (node (lf 16980386013) (lf 1044920335634071572) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 1044913185855504398) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 8560172045895129923620) (lf 9597689991)) (node (lf 2751782949) (lf 756683906530738192) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 100060390490166) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 1044942876092203076) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 3359067) (lf 1098997064119550032) (lf 25840603766799)) (node (lf 7449468943) (lf 98966515908636) (lf 7449468943) (lf 7449468943)) (node (lf 12396716473473078755344) (lf 131955086458956) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 139104127590573) (lf 8559955857719852957704) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954848892909928580) (lf 954842291477438480) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424759972) (lf 783718698971414568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 828747552983023628) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880243) (lf 675616915288408076) (lf 16577880243) (lf 16577880243))) (node (node (lf 12819095703) (lf 12080144436) (lf 12819095703) (lf 12819095703)) (node (lf 2056347) (lf 8265060173910305767468) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 1044920335768289302) (lf 1843423) (lf 1843423)) (node (lf 8523800687) (lf 7231952420594004721684) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 9076861015148939018260) (lf 155655)) (node (lf 1466531) (lf 139646433034307) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 954858784151830574) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 1062939682415673380) (lf 876647) (lf 876647))) (node (node (lf 756683911430455428) (lf 3195187) (lf 8560172046994641551398) (lf 756683911430455428)) (node (lf 101716168335525) (lf 9371729694952907980816) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921869) (lf 589888) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282128667113555558440) (lf 138005219033168) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 7583686673) (lf 139648446742556) (lf 7583686673) (lf 7583686673)) (node (lf 102762089264516544363790356) (lf 139653010145376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114734831) (lf 9002758780282980319240) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782145159) (lf 1008892084880957468) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 8855355982071061905448) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 1130494775464869902) (lf 680011) (lf 680011)) (node (lf 1135041812513980596) (lf 1062926485121794060) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1089541) (lf 3326217) (lf 7969876227838769135638) (lf 1089541)) (node (lf 6641602578041397330052) (lf 15033172035) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 532543) (lf 8855401021365870575662) (lf 532543) (lf 532543)) (node (lf 1089999768121016482) (lf 1098969578946330662) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 42333143932939) (lf 3350935) (lf 9076680890955053170744) (lf 42333143932939)) (node (lf 11745468587) (lf 1143993478645612560) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 1080987063388209216) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1099008061853302892) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956877) (lf 3195253) (lf 9731956877) (lf 9731956877)) (node (lf 92487031301390908245950482) (lf 9371765731446508404766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206549) (lf 1130493675550572552) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856913489) (lf 1062924286098538504) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056275651919880) (lf 1144001175226966046) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362543157) (lf 6641611587432091074604) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 698140415546802196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805189939383) (lf 8560027918612425900046) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 8707610890496253411364) (lf 13221601413)) (node (lf 100616656707719) (lf 6715317483540607893520) (lf 100616656707719) (lf 100616656707719)) (node (lf 116561924366468) (lf 12080185396) (lf 116561924366468) (lf 116561924366468)) (node (lf 16443613413) (lf 1130533261190987832) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552868493) (lf 3539277) (lf 1107993268392165444) (lf 112711552868493)) (node (lf 846771849111306380) (lf 8855193845887406506012) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1958031) (lf 15033172040) (lf 1958031) (lf 1958031)) (node (lf 139104396091627) (lf 5460875831733246869512) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704491029) (lf 3383707) (lf 5704491029) (lf 5704491029)) (node (lf 93089501971846011145191444) (lf 139648580960286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748119) (lf 1130534357481406472) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 6789041407241773760524) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10478164998020038606868) (lf 1144008874291871788) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 100067101294636) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 1071941933398343700) (lf 14832803997) (lf 14832803997)) (node (lf 8389566573) (lf 8707908115977032499214) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 1044925280483409956) (lf 10134610055)) (node (lf 3825541159) (lf 8855193839290336739344) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874249) (lf 1008906378532094006) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1071964473856475204) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448974183116652550) (lf 3539291) (lf 1108013059601662032) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 1080949679992602652) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 117661971955796) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 675614716265152520) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519248516) (lf 1080943082922860560) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424645268) (lf 810740296735686696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 85221547048972) (lf 5973401673) (lf 5973401673)) (node (lf 68727329415221) (lf 7231862344203410636812) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15100797085) (lf 112155286855744) (lf 15100797085) (lf 15100797085)) (node (lf 4362575917) (lf 116559775957036) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 1071941933532561430) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678942) (lf 8781478922788425629716) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 738672807629848598) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1144026463994478659) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 11677466670) (lf 4228309039) (lf 4228309039)) (node (lf 942115) (lf 882796796832153638) (lf 942115) (lf 942115))) (node (node (lf 92368641532038) (lf 3408183) (lf 1071947978161913894) (lf 92368641532038)) (node (lf 128105521160359) (lf 819734301850910736) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 13690830912) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 1130533263338471512) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9346855575561) (lf 3178861) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583834157) (lf 7527046288075924013086) (lf 7583834157) (lf 7583834157)) (node (lf 119311307530437) (lf 139654889193596) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485231) (lf 8560117987306438590472) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870385950048390) (lf 1134992876326379548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 116559507521576) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 85221681266702) (lf 1810635) (lf 1810635)) (node (lf 1135041811574325428) (lf 9076861010750892507148) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 1044917583902015510) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 16107044931) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 131953073193006) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 882806692436803640) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 3227973) (lf 1071957873766563896) (lf 42334217805837)) (node (lf 15772016811) (lf 123154966773776) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 1135039055815114816) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 1108015258960576620) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3211639) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 10603724830) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1130504670667014152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211025) (lf 8560262102494514708488) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269787) (lf 783720904101576748) (lf 1269787) (lf 1269787)) (node (lf 101717107974313) (lf 8264925065921484406828) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321693) (lf 828747553519894548) (lf 6510321693) (lf 6510321693)) (node (lf 1112522164304265398) (lf 747675608838094862) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7231862348606289805445) (lf 3490073) (lf 828752496758816804) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 6715326490739862650896) (lf 127005875364007) (lf 127005875364007)) (node (lf 1892567) (lf 116560312827956) (lf 1892567) (lf 1892567)) (node (lf 16443547813) (lf 1130537659237564472) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552966797) (lf 3391829) (lf 9002983993249698086980) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 8855211860285916020764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 8265096220299510841420) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639725) (lf 7969633025762309292040) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626131) (lf 702640711203520528) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573461) (lf 7527046293573482151976) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564384919) (lf 1130538755527983112) (lf 14564384919) (lf 14564384919)) (node (lf 16175169768) (lf 6124985642184786214924) (lf 16175169768) (lf 16175169768))) (node (node (lf 8117414155484147122316) (lf 1080959579020197934) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 1080958476085624876) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 747682760361295894) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 675621313334919188) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1237127) (lf 3260709) (lf 1107975676206120996) (lf 1237127)) (node (lf 57728185999399) (lf 6715389541134645952528) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532535098123517960) (lf 12214403126) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1958119) (lf 1107993270875504708) (lf 1958119) (lf 1958119))) (node (node (lf 96216999387275) (lf 3440993) (lf 1099009158747635792) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 918820090991411228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 138552693194836) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 1143993478645309456) (lf 5838659603) (lf 5838659603)) (node (lf 65424767508519) (lf 819747495990444072) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288969) (lf 1130531059214909452) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101522781798452) (lf 8781388846397831544844) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 123155906789520) (lf 131948912074816) (lf 123155906789520) (lf 123155906789520)) (node (lf 4094074909) (lf 123156845821996) (lf 4094074909) (lf 4094074909)) (node (lf 17114587295) (lf 1130538756467507222) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 8560172037099036901396) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 9002749780780306956310) (lf 1335429)) (node (lf 95119098552453) (lf 1135023662652096579) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 8855355985369596788782) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 972868789379727398) (lf 1990885) (lf 1990885))) (node (node (lf 80396297311661228071944203) (lf 3211577) (lf 9003056034351061729318) (lf 80396297311661228071944203)) (node (lf 128104447385737) (lf 954842291477413904) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 1008922871206674496) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542568) (lf 1062977065811017832) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44531361898505) (lf 3342701) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583637521) (lf 95668115193886) (lf 7583637521) (lf 7583637521)) (node (lf 117112149942421) (lf 1130480481410842632) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040911023) (lf 882780299124572168) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972877333) (lf 86865915412510) (lf 5972877333) (lf 5972877333)) (node (lf 9076626847213796245654) (lf 117659019165736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1130531059349127182) (lf 1827019) (lf 1827019)) (node (lf 13798732086116386390070) (lf 8559955861018387841038) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 8781623039076013375510) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 16912769148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336097181701) (lf 100067638165556) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693605) (lf 101163324801080) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017453136398098442) (lf 3408201) (lf 8781623057767711047736) (lf 81000834017453136398098442)) (node (lf 3020251149) (lf 6420178592157042720796) (lf 3020251149) (lf 3020251149)) (node (lf 1062970472097464460) (lf 1144052852273938496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 1108016360619688046) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3342711) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 7896125284738862252062) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 137997836746760) (lf 1761367) (lf 1761367)) (node (lf 925805) (lf 8707908112678497615880) (lf 925805) (lf 925805))) (node (node (lf 221195) (lf 94562832375852) (lf 221195) (lf 221195)) (node (lf 12416630952) (lf 810742495758942252) (lf 12416630952) (lf 12416630952)) (node (lf 6241755165) (lf 1130511268542185492) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 882783597659455502) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 8781478931584518651940) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 6346436645261274316816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852101) (lf 131953475846196) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 972885277557686299) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980976582794) (lf 3408215) (lf 9076861041537218084932) (lf 7527046286980976582794)) (node (lf 3154468879) (lf 95667980976156) (lf 3154468879) (lf 3154468879)) (node (lf 62127843385361) (lf 117661435084876) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091597) (lf 6789068426640514777096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108525670533) (lf 783715955024183312) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 94569274638376) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038103) (lf 698140415009931276) (lf 14967038103) (lf 14967038103)) (node (lf 16577896691) (lf 7969660049559096819724) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399830) (lf 98966985769012) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466523) (lf 1080958476085690412) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 1130511268676403222) (lf 8523604055) (lf 8523604055)) (node (lf 1139548161054572732) (lf 738671708118220820) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4899020807) (lf 3211559) (lf 8781695104366632828964) (lf 4899020807)) (node (lf 7046766629) (lf 8855211853688846254096) (lf 7046766629) (lf 7046766629)) (node (lf 5167996939) (lf 8265105215404137693238) (lf 5167996939) (lf 5167996939)) (node (lf 1892519) (lf 127553751547984) (lf 1892519) (lf 1892519))) (node (node (lf 96217938927759) (lf 3195235) (lf 8781713156148537688168) (lf 96217938927759)) (node (lf 4362461229) (lf 112160655638556) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 131955757547606) (lf 1744981) (lf 1744981)) (node (lf 13503584177088541573166) (lf 8560027915313891016712) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 30238650327059) (lf 783715955829489692) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 918826688061112360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034163414) (lf 1098963530625744908) (lf 15034163414) (lf 15034163414)) (node (lf 139104664576213) (lf 8707691942095406694412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15033663632) (lf 139648916504640) (lf 15033663632) (lf 15033663632)) (node (lf 95509714830349899516968988) (lf 138550008840236) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12986944728738600517712) (lf 882795697320525860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523751521) (lf 972858889278717972) (lf 8523751521) (lf 8523751521)))))) (node (node (node (node (node (lf 155653) (lf 8389402689) (lf 8560262109091584475156) (lf 155653)) (node (lf 1351843) (lf 1335368) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 819750794525327406) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 972867689868099620) (lf 876645) (lf 876645))) (node (node (lf 79791760605864921497911300) (lf 3178801) (lf 8560118003799113007142) (lf 79791760605864921497911300)) (node (lf 7046897705) (lf 7822203192758487072784) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 139650191573046) (lf 1663115) (lf 1663115)) (node (lf 13282160193960349040712) (lf 138004682096720) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 7583686697) (lf 123155772080156) (lf 7583686697) (lf 7583686697)) (node (lf 64327672045637) (lf 131956428636256) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735783) (lf 7969741112153366380552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488007) (lf 918820090991370268) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 918826688061177896) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007709) (lf 1130485979371716622) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 8560172032700990390284) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1335435) (lf 3211529) (lf 8781478923887937257494) (lf 1335435)) (node (lf 99517413499013) (lf 1144031961552699459) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 116559910174766) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 1130533259983028262) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 8707746009480191049784) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 918813493921644560) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939107644646129676) (lf 1080981565829988416) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742763) (lf 1130538761970434152) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435957257) (lf 3309935) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 698140414741495816) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 9076680864566774104072) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5972860937) (lf 10940039198) (lf 5972860937) (lf 5972860937)) (node (lf 3825655861) (lf 9372026945722454507560) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 1130537656418992142) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 7231862345302922264590) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221568645) (lf 3358995) (lf 747687703466000420) (lf 13221568645)) (node (lf 100617059377319) (lf 6198808649475800924176) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 12080119860) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 1130531062167699512) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 3440973) (lf 1062957271447371844) (lf 112709673787525)) (node (lf 59926403915789) (lf 756690504137375772) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 14227767368) (lf 16040681615) (lf 16040681615)) (node (lf 110016824881924623630630956) (lf 6789032397843495747592) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1946329107) (lf 3416479) (lf 1946329107) (lf 1946329107)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856315822102) (lf 1062934733338279944) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 925777) (lf 9076861008551869251592) (lf 925777) (lf 925777))) (node (node (lf 1286173) (lf 11544059948) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 98967589650476) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 1130531059751780372) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 1062927584633421838) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 8781532974780047196196) (lf 10134560903)) (node (lf 31338833174565) (lf 756683907067609104) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 918834384642506806) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1130531062973005892) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 3391835) (lf 1108004263508508752) (lf 25840603750411)) (node (lf 61026049777679) (lf 7896026204447548293148) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078722576) (lf 9298239989218691383372) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104127393965) (lf 8707529810309797806088) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087519248530) (lf 1008895936393117712) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424759956) (lf 8264925063722461151272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 1130504670935449612) (lf 5973401685) (lf 5973401685)) (node (lf 9224480056519836713138) (lf 7969669056758351577100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579351) (lf 100066497396790) (lf 14966579351) (lf 14966579351)) (node (lf 9224227824150015983770) (lf 8855355984270085161004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 1130531059885998102) (lf 17114603743) (lf 17114603743)) (node (lf 69826975227999) (lf 828743700665794580) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 6125057705276382412822) (lf 548871)) (node (lf 1351717) (lf 1008918473160097859) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 963865983540789294) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 1071946881670430756) (lf 942183) (lf 942183))) (node (node (lf 79174032212100) (lf 3391797) (lf 972868784883367974) (lf 79174032212100)) (node (lf 92919941079177) (lf 810727102059282448) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 139646433034304) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960348811304) (lf 1044953871208480856) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11745353871) (lf 3342697) (lf 11745353871) (lf 11745353871)) (node (lf 4362444841) (lf 756691603112132638) (lf 4362444841) (lf 4362444841)) (node (lf 102762974726248130400632852) (lf 138554572243056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735727) (lf 7231952413996934955016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 819742003734659206) (lf 1080949679992627228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 9298077839840896450600) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 1130504671069667342) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513849524) (lf 1071933684510752780) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 872488965) (lf 3358987) (lf 8560172038198548529174) (lf 872488965)) (node (lf 8412526040113757855906) (lf 1135030259721961539) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532541) (lf 117659421818926) (lf 532541) (lf 532541)) (node (lf 1876069) (lf 1130537658029604902) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 3547567) (lf 972878680488017976) (lf 24740957921293)) (node (lf 11611234443) (lf 112159850332176) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 15033172032) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 1130537662727225452) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956873) (lf 3277173) (lf 9731956873) (lf 9731956873)) (node (lf 12282405043) (lf 963857187447767070) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 747682759421771784) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211049) (lf 1071931485487497224) (lf 7584211049) (lf 7584211049))) (node (node (lf 1261056277933637652) (lf 774711505823563816) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 3825639465) (lf 783720897457799212) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 738675560972320788) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280365782) (lf 8781388847497343172622) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 8781397866791225835556) (lf 11074183301)) (node (lf 127005875314855) (lf 702640711539064848) (lf 127005875314855) (lf 127005875314855)) (node (lf 125358017388676) (lf 7822338320538517733428) (lf 125358017388676) (lf 125358017388676)) (node (lf 15906676933) (lf 1071957876786708536) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049477) (lf 3244369) (lf 8560262135479863541828) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 6420241642551826022428) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783528078) (lf 16107044936) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057873101) (lf 5534662808028219293704) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704687637) (lf 3441023) (lf 5704687637) (lf 5704687637)) (node (lf 93091568025198314593337364) (lf 6420241649148895789096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967054551) (lf 1098963530357309448) (lf 14967054551) (lf 14967054551)) (node (lf 132507124990184) (lf 639588118269378572) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10478164998020038606860) (lf 95662008434734) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 954857684640202796) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 1130534358286712852) (lf 16980353229) (lf 16980353229)) (node (lf 8389566525) (lf 9076861011850404134926) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 1062939679261327396) (lf 11208351879)) (node (lf 2751782921) (lf 92368640737296) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745161) (lf 12214337590) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908967) (lf 1130534361507938372) (lf 1908967) (lf 1908967))) (node (node (lf 9961448981879765196810) (lf 3318163) (lf 1071986461069115472) (lf 9961448981879765196810)) (node (lf 855780147877691534) (lf 10469507100) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 123159530176596) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 7969669054559328321544) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 10939924496) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7822230227550390878248) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 137998105182220) (lf 53332287332425) (lf 53332287332425)) (node (lf 64329148440629) (lf 738667310071709708) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 15100797073) (lf 116553870237760) (lf 15100797073) (lf 15100797073)) (node (lf 4362575901) (lf 9298113870836938735660) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 1130534358420930582) (lf 14967038111) (lf 14967038111)) (node (lf 1148555360443678910) (lf 9002839851673342902292) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 7969732112650693017622) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 1080980466318344259) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 1144009971319963694) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 1130511269750145062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92368641532036) (lf 3424567) (lf 1098969576328790054) (lf 92368641532036)) (node (lf 128104447402121) (lf 100065222246416) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1135019264605519936) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033582820) (lf 1071975468972752984) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1140973581) (lf 3195245) (lf 1140973581) (lf 1140973581)) (node (lf 7583670289) (lf 94568603549726) (lf 7583670289) (lf 7583670289)) (node (lf 134704738771155) (lf 137999849668635) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040943791) (lf 8781478916191355863048) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870386419851398) (lf 1144000075715338268) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 7010591510958326464662) (lf 9298113868637915480104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 137998239399950) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 6051198666989325418510) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 1062931982679932950) (lf 2483134469)) (node (lf 1368103) (lf 1135039055815114819) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 138550143057966) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1130511270958104632) (lf 7047258149) (lf 7047258149))) (node (node (lf 80999653353768227677749252) (lf 3293509) (lf 1098979471933440056) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 131951059927056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464516) (lf 1144046255204073536) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 1130538762238869612) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3228023) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 1144001175226941470) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 882790748243132424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194665) (lf 8707836055084459556872) (lf 7584194665) (lf 7584194665))) (node (node (lf 237595) (lf 810742495423397932) (lf 237595) (lf 237595)) (node (lf 101717040857256) (lf 8855220876281263800364) (lf 101717040857256) (lf 101717040857256)) (node (lf 6241820749) (lf 828743703551475732) (lf 6241820749) (lf 6241820749)) (node (lf 1144050110474928310) (lf 7231952417295469838350) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1105927) (lf 3522841) (lf 7969822192339821985828) (lf 1105927)) (node (lf 127005338427527) (lf 711647910793822224) (lf 127005338427527) (lf 127005338427527)) (node (lf 1761415) (lf 9371900851529957670964) (lf 1761415) (lf 1761415)) (node (lf 15369543845) (lf 1130538758749208632) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 8707908145663846449220) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 94568469331996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192781) (lf 8855392030659290234956) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 8559928836122088685576) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525670547) (lf 756694357259911184) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 7822194198753371848744) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 698136016963354636) (lf 135804250415255) (lf 135804250415255)) (node (lf 1990771) (lf 6789068428839538032652) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 11678277678) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 11543248940) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1130494776001740822) (lf 6510338135) (lf 6510338135)) (node (lf 139104664527037) (lf 7969669061156398088212) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1368199) (lf 3309861) (lf 8560262117887677497380) (lf 1368199)) (node (lf 57727112241161) (lf 774698305040252944) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098593320968) (lf 7896125297933001785398) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040911015) (lf 1130538759554515012) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3473761) (lf 8707908156658962727000) (lf 9731956875)) (node (lf 1071961176664227982) (lf 954848888547246108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 139652204838996) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 6789140484234552836104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3691241495) (lf 1143993478645571600) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508503) (lf 8855256902879259574312) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622509781) (lf 1062934733606715404) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724936101522781667380) (lf 7231952416195958210572) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 15033680028) (lf 1335360) (lf 15033680028) (lf 15033680028)) (node (lf 4094009373) (lf 9298167914032467279916) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 747687708499165220) (lf 1843297) (lf 1843297)) (node (lf 8523849841) (lf 8707745989688981749780) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 8781397859094644441110) (lf 1138823)) (node (lf 125905692598437) (lf 1144030862041055299) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 112161863598126) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 1130522264866586662) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3277113) (lf 9076861025044543668262) (lf 9597722763)) (node (lf 128105521160329) (lf 1008885487811166224) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947140) (lf 1080980466318344256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957033582760) (lf 1130533264412213352) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5435957263) (lf 3162479) (lf 5435957263) (lf 5435957263)) (node (lf 7583834129) (lf 98966650126366) (lf 7583834129) (lf 7583834129)) (node (lf 134705007239381) (lf 698136016694919176) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718383) (lf 7969876220142187741192) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825393673) (lf 86866250981406) (lf 3825393673) (lf 3825393673)) (node (lf 9076653869361651826838) (lf 8855446054063609479208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1062934733740933134) (lf 2056415) (lf 2056415)) (node (lf 13798700558169410289718) (lf 6051207674188580175886) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630814725) (lf 3260687) (lf 8707908120375079010326) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 16912449603) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943860034904130) (lf 918833285130879028) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 138001057972280) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 3424585) (lf 8781695115361749106744) (lf 95117487743115)) (node (lf 4094009381) (lf 6715326497336932417564) (lf 4094009381) (lf 4094009381)) (node (lf 8707854107422429315212) (lf 954875276826345544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 1130538762373087342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 112160789856286) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856315822162) (lf 972862740790706184) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7584194641) (lf 9003056017858387312648) (lf 7584194641) (lf 7584194641))) (node (node (lf 1286299) (lf 918828892922937388) (lf 1286299) (lf 1286299)) (node (lf 12416614568) (lf 7527082324569524437036) (lf 12416614568) (lf 12416614568)) (node (lf 8389369885) (lf 85222083919892) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 7969876223440722624526) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543626759) (lf 3473693) (lf 9076626836764408348708) (lf 1543626759)) (node (lf 8486322021408760414342) (lf 6420223621556246741008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 9298239976024551850036) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 972885282054144068) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980775231620) (lf 3424599) (lf 1044953867785797712) (lf 7527046286980775231620)) (node (lf 3154436111) (lf 810733699129049116) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091565) (lf 7231790284410349322248) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136348821) (lf 89619861864464) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 9297933724652820332584) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577650839) (lf 738675560435449868) (lf 16577650839) (lf 16577650839)) (node (lf 16443662547) (lf 8559955859918876213260) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777399822) (lf 954862087988478004) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056371) (lf 11543314476) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 85222218137622) (lf 6376054815) (lf 6376054815)) (node (lf 1139548160517701820) (lf 8560027921910960783380) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4899020805) (lf 3227943) (lf 9003056033251550101540) (lf 4899020805)) (node (lf 31338833158153) (lf 94567664025616) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679563) (lf 117659958689846) (lf 1679563) (lf 1679563)) (node (lf 1908841) (lf 138004279394384) (lf 1908841) (lf 1908841))) (node (node (lf 10671497359) (lf 3309923) (lf 9003074085033454960744) (lf 10671497359)) (node (lf 3154485265) (lf 8265096193911231774748) (lf 3154485265) (lf 3154485265)) (node (lf 48933972369477) (lf 9298239994716249522262) (lf 48933972369477) (lf 48933972369477)) (node (lf 13503584177088541540398) (lf 8707601867903835865096) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 47832447049751) (lf 810737553593761820) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 963862685005905960) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15034163412) (lf 1107970729880502284) (lf 15034163412) (lf 15034163412)) (node (lf 139104664576181) (lf 8781478918390379118604) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 303139) (lf 139646432993344) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 139649520484396) (lf 12685058221) (lf 12685058221)) (node (lf 15101321433) (lf 90165322481691) (lf 15101321433) (lf 15101321433)) (node (lf 8523751489) (lf 1044916484390387732) (lf 8523751489) (lf 8523751489)))))) (node (node (node (node (node (lf 286725) (lf 7584096321) (lf 8707908119275567382548) (lf 286725)) (node (lf 1368227) (lf 589891) (lf 1368227) (lf 1368227)) (node (lf 16980091037) (lf 7527091332868290822190) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 1044925283906158628) (lf 942181) (lf 942181))) (node (node (lf 92918464454791) (lf 3211569) (lf 882796791798988838) (lf 92918464454791)) (node (lf 7046766601) (lf 8855220860888101011472) (lf 7046766601) (lf 7046766601)) (node (lf 1679437) (lf 112155286896704) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040680) (lf 138005084799056) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 96217938911367) (lf 3228009) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362461201) (lf 131951865233436) (lf 4362461201) (lf 4362461201)) (node (lf 64327135043605) (lf 9298240000213807661152) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194343) (lf 8560036922513145774088) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532423) (lf 954852741669879836) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 1080956277062434856) (lf 101717107859607) (lf 101717107859607)) (node (lf 778323) (lf 738675560569667598) (lf 778323) (lf 778323)) (node (lf 134705544077493) (lf 972854491232206860) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335443) (lf 3227913) (lf 9076626829067826954262) (lf 1335443)) (node (lf 125906229502117) (lf 1080987063388209219) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 9298113871936450363438) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 1071947981182058534) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3522875) (lf 8781532985775163473976) (lf 1155085)) (node (lf 1044936279962452104) (lf 1080943082922901520) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114897932) (lf 14362001472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133265261412394) (lf 1071986464089030764) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10035389073414974177288) (lf 3342703) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3691421747) (lf 8855256897381701435422) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 1130485978969063432) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211053) (lf 972852292208951304) (lf 7584211053) (lf 7584211053))) (node (node (lf 5973155861) (lf 10603749406) (lf 5973155861) (lf 5973155861)) (node (lf 4362543159) (lf 138549740404776) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 1107970730014720014) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 738668409583337486) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10000375941) (lf 3391763) (lf 7969741127546529169444) (lf 10000375941)) (node (lf 96218610196615) (lf 6346382602065745772560) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 1144013269854847028) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1062950677531951160) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293082253) (lf 3457357) (lf 1071964470836330564) (lf 95118293082253)) (node (lf 130303739125901) (lf 7527028272577902870556) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958111) (lf 1080981565829988424) (lf 1958111) (lf 1958111)) (node (lf 110016382146554406048989228) (lf 630578719991365640) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29139004465171) (lf 3539325) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864341) (lf 131951999451166) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384979) (lf 1130533257969762312) (lf 14564384979) (lf 14564384979)) (node (lf 132507192107241) (lf 5460875833932270125068) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478020865789331144716) (lf 11543273516) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564861) (lf 9371756731943835041836) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1062934734143586324) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 1071934784022380558) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 9076680879959936892964) (lf 11208302727)) (node (lf 22542605918217) (lf 7822176171160722800656) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333810761) (lf 954863182198341686) (lf 57730333810761) (lf 57730333810761)) (node (lf 13208400242012188368934) (lf 1062957274601717828) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 81604190059559036492267526) (lf 3440987) (lf 1062977062656868432) (lf 81604190059559036492267526)) (node (lf 131403384971407) (lf 918820090991345692) (lf 131403384971407) (lf 131403384971407)) (node (lf 101553901350691461164236816) (lf 138552156323916) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9298240007368016167116) (lf 6789077433839769534472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087049461892) (lf 1008885487811190800) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 8855220874082240544808) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 882790748511567884) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 6125057699778824273932) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 100060054945846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 112161729380396) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 1062934734277804054) (lf 15101321375) (lf 15101321375)) (node (lf 69826975227967) (lf 7969822183543728963604) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 286731) (lf 3195139) (lf 6789140491931134230550) (lf 286731)) (node (lf 88253503491431971867082756) (lf 13691543628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 1008901980485582894) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 1107975678689460260) (lf 843843) (lf 843843))) (node (node (lf 756683911430455428) (lf 3424565) (lf 1044926379995037734) (lf 756683911430455428)) (node (lf 128104447402149) (lf 810727102596153360) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 954875276826345536) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960214593576) (lf 1130531064315183192) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 6420178585566483398790) (lf 3506539) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3020234769) (lf 92369580261406) (lf 3020234769) (lf 3020234769)) (node (lf 102762974708232082422267924) (lf 139654083887216) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194287) (lf 828737103596027912) (lf 16175194287) (lf 16175194287))) (node (node (lf 963857191810515078) (lf 10940022812) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968418983) (lf 9371864816135868874792) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 882790748645785614) (lf 1827037) (lf 1827037)) (node (lf 1103514964915290292) (lf 8560262104693537964044) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1409359877) (lf 3490059) (lf 8707745990788493377558) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 1144037459110920259) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 532537) (lf 8855446057362144362542) (lf 532537) (lf 532537)) (node (lf 7315726437) (lf 1107976778201088038) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143965709) (lf 3178821) (lf 1044936275599687736) (lf 42333143965709)) (node (lf 15772000427) (lf 116557896908816) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 1144037459110920256) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1108015258624950299) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940489) (lf 3309941) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 1008893184392560670) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1130494775062216712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211025) (lf 1098953083654373384) (lf 7584211025) (lf 7584211025))) (node (node (lf 1261056277933637640) (lf 1080956277062172707) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362543145) (lf 783720897994670124) (lf 4362543145) (lf 4362543145)) (node (lf 6510321741) (lf 747682760227078164) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280365750) (lf 9002749776382260445198) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 9002758795676143108132) (lf 13221666949)) (node (lf 127004935774343) (lf 9371648630159615164432) (lf 127004935774343) (lf 127004935774343)) (node (lf 125358554259588) (lf 8855355988668131672116) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906676901) (lf 1130534360702631992) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093893) (lf 3293521) (lf 8707836088069808390212) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 774704902646890524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 16912449608) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 6789041405042750504968) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 774711499179786280) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 1130537656016338952) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175186156) (lf 5534689831825006821388) (lf 16175186156) (lf 16175186156))) (node (node (lf 10537312397) (lf 95668450951214) (lf 10537312397) (lf 10537312397)) (node (lf 2056381) (lf 963864884029161516) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 1107970730417373204) (lf 14832738461) (lf 14832738461)) (node (lf 68727329366077) (lf 6789077440436839301140) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1171591) (lf 3195173) (lf 1071946878650286116) (lf 1171591)) (node (lf 7046766631) (lf 6420241635954756255760) (lf 7046766631) (lf 7046766631)) (node (lf 12101532535098593321028) (lf 1144014369366474806) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638257831) (lf 1098986071620747332) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448981879765196806) (lf 3375457) (lf 1099008059235991632) (lf 9961448981879765196806)) (node (lf 1071961176664260774) (lf 1134992876326354972) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 131955623329876) (lf 16309199059) (lf 16309199059)) (node (lf 9298226494919463764140) (lf 8559964864919107715080) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080563219) (lf 9664225296) (lf 2080563219) (lf 2080563219)) (node (lf 65424767508531) (lf 8855247895680004816936) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288981) (lf 972862741059141644) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 7969732107153134878732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15100780689) (lf 123151745310784) (lf 15100780689) (lf 15100780689)) (node (lf 8389140541) (lf 117659287601196) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 1098963531296833558) (lf 2089183) (lf 2089183)) (node (lf 1148555360443547838) (lf 882786896194338836) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8560027923010472411158) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 14228414548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 918829986596061230) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 91269867634726) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3506487) (lf 8560262118987189125158) (lf 1138699)) (node (lf 101716168319113) (lf 79169669562384) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 1144026463994478656) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461608) (lf 1130534362850115672) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44531361898509) (lf 3244397) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362412049) (lf 783713200876404766) (lf 4362412049) (lf 4362412049)) (node (lf 119311307530389) (lf 16844980251) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718439) (lf 9002839845076273135624) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675913) (lf 819741998096760862) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651925158) (lf 9371900844932887904296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 972862741193359374) (lf 1810587) (lf 1810587)) (node (lf 69826975260759) (lf 7231790287708884205582) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 1098960780235767830) (lf 4630618117)) (node (lf 30239724216359) (lf 1144046257687216240) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 139649654702126) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 101160438923291) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 1107986671322398776) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 138548129792016) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 16912449600) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792478797) (lf 1099009161364930670) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308920467) (lf 1080950779504295966) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 1130511267736879112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 8781623031379431981064) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 253979) (lf 94568939257900) (lf 253979) (lf 253979)) (node (lf 101717040857256) (lf 9371729710346070769708) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369941) (lf 1130504671472320532) (lf 8389369941) (lf 8389369941)) (node (lf 9372058511608756486326) (lf 828740402130911246) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1006706695) (lf 3375389) (lf 8560118002699601379364) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 8264852992934283558928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1892487) (lf 117659824472116) (lf 1892487) (lf 1892487)) (node (lf 9003074085041038983332) (lf 107762542051396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7526974222789667537028) (lf 3539285) (lf 8781695121958818873412) (lf 7526974222789667537028)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 116561923440716) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823949) (lf 8707502788712033533960) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136283283) (lf 774708755769425936) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859493557) (lf 8264916056523206393896) (lf 134702859493557) (lf 134702859493557)) (node (lf 16577650899) (lf 698139315498287116) (lf 16577650899) (lf 16577650899)) (node (lf 7986913395) (lf 7231790286609372577804) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551816850382935736334) (lf 11677491246) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056383) (lf 1144008871808335916) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 1130504671606538262) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703836) (lf 6125057704176870785044) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1122313) (lf 3326245) (lf 8707836070477622345764) (lf 1122313)) (node (lf 3825541157) (lf 774698305577123856) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 112162400469046) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 118757658394704) (lf 2023655) (lf 2023655))) (node (node (lf 96216999387271) (lf 3514795) (lf 8781695132953935151192) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 10469572636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 8855446079352376918102) (lf 16309182611) (lf 16309182611)) (node (lf 13503584177088541573222) (lf 738665111048454152) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5838725143) (lf 711654507528044572) (lf 5838725143) (lf 5838725143)) (node (lf 65424633159703) (lf 100066832859176) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687700) (lf 1071941932861472780) (lf 123159866687700) (lf 123159866687700)) (node (lf 13724904574675183108148) (lf 828739302619283468) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 123155906789520) (lf 548928) (lf 123155906789520) (lf 123155906789520)) (node (lf 8389107757) (lf 131952938975276) (lf 8389107757) (lf 8389107757)) (node (lf 6510338137) (lf 1130494776941264932) (lf 6510338137) (lf 6510338137)) (node (lf 8523849825) (lf 8781532965983954173972) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 7231952421693516349462) (lf 1204359)) (node (lf 99517145063557) (lf 1080981565829988419) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292335) (lf 7896161322331974303790) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1044926383417786406) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3359035) (lf 882806687403638840) (lf 11476770955)) (node (lf 828755251310133384) (lf 1080943082922835984) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344237589254090412032012) (lf 14227767360) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957033566376) (lf 1071984265065775208) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1140957193) (lf 3211631) (lf 1140957193) (lf 1140957193)) (node (lf 11216124825265393434640) (lf 819741997895434270) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510599237781) (lf 1130481580922486792) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372026984762366017710) (lf 8560172030501967134728) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972877321) (lf 954849988058832926) (lf 5972877321) (lf 5972877321)) (node (lf 9076653868811560468630) (lf 123156577386536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 1130533258372415502) (lf 1826971) (lf 1826971)) (node (lf 140204310421719) (lf 6124994650483552600078) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 9463472261) (lf 3293455) (lf 9076861016248450646038) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 17046986878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 954862082686713908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 972878684984377400) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787531) (lf 3457353) (lf 9076861034940148318264) (lf 112709673787531)) (node (lf 3020201997) (lf 7895918118056491204636) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472097415308) (lf 1080976068271767624) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722466349) (lf 5239505895649074839560) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 116558836432926) (lf 64325255864371) (lf 64325255864371)) (node (lf 12617996333166656897046) (lf 1130522262853320712) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7584161873) (lf 9076842994153359736840) (lf 7584161873) (lf 7584161873))) (node (node (lf 1302683) (lf 954857684640227372) (lf 1302683) (lf 1302683)) (node (lf 1007677) (lf 7822230229749414133804) (lf 1007677) (lf 1007677)) (node (lf 15101305045) (lf 137998642053140) (lf 15101305045) (lf 15101305045)) (node (lf 1007723) (lf 8560172033800502018062) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 882795692287361060) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 6641584550441164013584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 138550545711156) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 972885279906660420) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582788) (lf 3473751) (lf 1062968266563715152) (lf 7527046286980976582788)) (node (lf 7449468967) (lf 810733699665920028) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078755400) (lf 123158993305676) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057627309) (lf 666607517010395144) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283269) (lf 79169334018064) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322458773) (lf 6715398561528040243240) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 747682759690207244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 8707529812508821061644) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777367054) (lf 1008905279020490804) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1400987) (lf 1144008871808401452) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 137998776270870) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 7231871355800711905300) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2751602697) (lf 3260711) (lf 9076843009546522525732) (lf 2751602697)) (node (lf 57728185999397) (lf 9371720687753653223440) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 123157516910646) (lf 15772262603) (lf 15772262603)) (node (lf 62129454227529) (lf 129752774836304) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11745239183) (lf 3342691) (lf 9076861061328427384936) (lf 11745239183)) (node (lf 7583686701) (lf 8855392004271011168284) (lf 7583686701) (lf 7583686701)) (node (lf 64327135158341) (lf 9372026971011221946454) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203907735787) (lf 9002749773083725561864) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488019) (lf 810733699330375708) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 1008898681950699560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778333) (lf 1130538755796418572) (lf 778333) (lf 778333)) (node (lf 134706483601589) (lf 9076626823570268815372) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 319523) (lf 116553870278723) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 810743594733699118) (lf 12685058205) (lf 12685058205)) (node (lf 15101305049) (lf 90170356006948) (lf 15101305049) (lf 15101305049)) (node (lf 8523620417) (lf 1062930883168305172) (lf 8523620417) (lf 8523620417)))))))
set_option maxRecDepth 524288 in
private def p36061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x190c70182070526097434b83810e8e1fb28e8c66523a14a1635486eaa507414c14992818712097293fc431006611023f6c7ed20de1f8c5d452758e424972935d06b24d641a493a904500b649f441488ed1102016c0ff866d08b249fc839866524f708fc93d82df20dd49fe2ae9250a4fb19b47018dff010a067c0d2802b006648948098fdb20be191c227844d08b213b429484ab0ab616aa93dc4cb24f30b747d352778aba404a93ad26b20d219b493a9253a4a6414a93ad26b24e706a4834527190b22192937c2b307c947268e488b0a4db00cc91e526b8cda11642a98551202641cc02c925b105223b4440926b208a07fc3328377048149ae935905305262e22935c66d08b249a62a99267833a404a932c04f089d498e3379190a4c3251447885faa4bf1cec92ec42f064149660158033005e496292dc085032e00ac01992599fb6417c29192578c8e113a92ac2dd047d494e8c89251833e404a927c1a920a549360e780470fe1492e913823ea4931d5c3ce5227a44e220a923c1cf002a007c2918162a48b005400f852524870d740b352418c4a1c7a2a7c54f0a9616aa91fc2df047d48f6218863d0a02110291dc0ff1f4d48e63ad86510c5548de2818440a46b04cc09a8fdb03a2058a919c6510a4246ea918c65d0eae1e7429d922f80ea48b633d8458a457011c8ecc1cf23b148a61bb9200a44f22ac4868686a44b00c40168f6c869f011c011809f069e0f920f2c1e523d5488e4768828a4430194048521f8cee0e76034845887370e6c1e8839ca43b00fc09487b4a437191434d521980ba026400951a783fa469a90bc0690ce6153422c520183fe480290ac04300d20242909c1930322006407e808ca42307fc1b98273048246fc346520f83fe0b7411f80e7241b21f4905c9371075482631092078aa61162902c019002a0632901c015031d480632f806104810dae14e809286cf0dac1e48366a26701d489951ff8bde1c2c3f55145884e45120cac5950b1e108c3f74191832a007c0c851fd8cba18c43ab8685120624fc498879aa3f70814024822aa3f30ebc6224793827205823c6c76f16011bc63c9861b0f191bb637886190dd947de32a8232a3eb0e2c15051f38a3616aa8f8c09d01a947be3ad878a84bf1084212825ea3db107c1ca51eb8272063a8f4c6170c321c7a162c8ab1219084e0fe8035058a084a8f3c13902cd479635486eea3c7027408747b5813a03623d8c7b10c421ed28f0c20723bf19e412f51dd8b7e170422848a7878a22b4453494d86f6253444ac93d1129476e30d84f708a2172c0aa8532a3b3027406b51d7838606f406b51d589de1d92495c94112550d3e1a78160a3a708241568028a3a30dcc120492d924624b28e7c2070cea18aa8e6c8f91045472e148867500ce096a437c08510de47264a08824a38f241c8e2c9371111470e34491c1847e46fe47c8902919f23b446751bd927e221246ac93d11a946ee022844ea37318ac3e287610b5546de0fe9131042d46d6218843ea367165c2d484b6a36307f410951af80ca02328d4c7c5235146b6218863308ba10fa8d5d13f10e146a63ae85aaa34f0d0c31a80390429469631984610d15468e3c287da8fe304e40b140df8be610a43f840db81b6005c06f51a18f8617ac3d487eea33f06dc20a817503b546763c0877b0c55129e3548164894312842c184a6a33715048ccc81d10cd1f762e687dc82d7120c3e385ef0e221fc41e986b282cb1f043ed87dd0eb6192c315409582ca00640b54093812a00540495197809e112a408c0131022203a427c93d109d465621387f2a327191c2245191840e0e1c149825ca31f1cb432d868ca31b18d4109518b884644b28c4c5250aed461e2a88458a30b1e74303868aa30707e42e281f0a3030cd41f2517f8b8e12ea8bec32d072d45ee0278166a2f3013c2968166a2bb06f48ae51778272064a3f9c7c30fe52276491889ca2eb08140288028a2e719342578448a2e3171c2d5492f9206247649f891c902f205c497516f8ab216aa6d0cda31b4216aa8b6d165120945ae32a8051089945a647688b4a2cf07840c68023021d45964a0886ea2c71d6c3d9516186760ee243bc13b07c9206e40d8876a2bf070c052515d8b560f3c0e9515b8b82453623e84b690c7453443151598f861fc28abc67904b94556103825ea2a704e40c6515188fa13328a7c10d05e545364a588eea297056c0aa8028a29304348a3c2ab05e545163e185ef0e3a1fc28a1c2070cf6097a8a0c8b3227f24dc41a48499246212248bc937122d44f63ad8788a277170c89cc401226f1f043ee5135928222c2899c67b04b9003600680010c721b1c21f8917126e22ca46cc94b11b1237642c88f0903b207446e5131916a23b443a512f911e24f442d512d8f861fb2895c00d000218cc21f868b225322c44a08904a24f1aa4374512585560bba34fc66b0d291a7634e86170d3d2c8620e8b20a2470e7c1ec82f6a243082410583e4a23f0aac1684859928a216288ec21922370ff4165488d928a223288cc4eb0a81445e196911585560ff41f25113836a16f40e54821904223642a051118ca2113a887c86d11f324fc43c480d901a23e430a510d89da14ca885c94b10c521a647b88689293252c4a4510987fa0b3240fc81f10bd210e42c89451085441e7c587271f19441635983df0b55) (ReplayFast.packedGroup 6 0x3ac18f801101320adc0cb8f6d0af23f6c0e7924709f6249406e905f090e110a12ed04524ca41ac3368293243641c403a820704ba0e24839875706da096c16b84590a761a7434d87210e1e190c837906d0cc21a8c37c8921126e24d43ce5265a4ca411495390730cca499c93a8fdb0082414c932904520d619b4933806908b249dc956808ca4eb49d483481a720a54abe16f9286a54f499c835866d24ea41a4829806908b215749705275a4ca4114835926700d24a8c809806123b241cc33290530cda116493b853b24ea41c43ab879d1272248c43f91d104c24aba93ad265208a41ac93380692546404c03091d920e619b4829864524361a54130819923a23f6c43c92bb127e04444429275025a49e2933d0531dee499c77b9053254e41aa958c04f089e113429492dca4cf01cc9335265a0a641ac932906925ca0a5495892e780ea4b42932d06b00ea414c951901324ca4b9c83552afa0d6414c95192aea5cb4b9477b52e780ea4a9a972d06b00ea4a9c82952e38fc61bf2970c1a120254b7e4a08914a5bb11f42d552db852a024296cc63d0a0e1dda96bc04501214b5649f8836a54b24dc490527b858618e424d92a4916b41ac34e87210d36486c316864320e241b4161849b24f622d447689190f961b22969c7ed063d153e2a792730b5546f60ff91bca5a3010404852cf8df2220c4558926a59b191c92d527b8c8e417c316927b0076110a963c1e1031d4b0e16e823f10fa24dc41d92c701d6026496152cb807e3db2964c12d01194ab608892aca58f045496152c585864b0e03c8f6ca583068c7ed52bf84b64ae607f8092a4cb3bdc14a92b8a4b7148c932489f9296227c1e2400fa0d6003c0378fa700d23bdc039901300ea411402a928b03fe19b4136811905ba496c41488ed1102495411d86650cc60db4839906f0aa21ec43d9870b0c361a52946c66d25194af61fe8368a4ab07fc1369254a56f178c30052b38eb61eb293dc6470c8a49ec82f48358c861aa43a386ea801f41ac0078ef7106a04441b5811120a64adc95190692566023295bc11120264adc82952bb8082023295bd2b7011920d60078ef7106a41aa95ac20722654abe95c9012a55b07fc097812d1eda3e9c04c82dd00be090c502d20d01d520d63368835254641a45029053053a486c4b090710122417c28080410a6a3312502c66d08b220d42ae9073140e2aa4502869b0c8a41c43ab92af0121281633684590aba41cc5028dff052a0224822837318e6060c097812d00523e9c24282dd014a0ac460c48358cda4ab414e921b12c21a7434d907120be1c843168643086241b4048802b008200fc7ed8f6d0a0e126c22088b5116623b449b8919106a0b0c36380b90d46026494352ada026414c95690532026476495a92b981224ade02081991fb54ad6809905320e60dd414a839b18e514e6020808a8a6b14d42c88538a5670104958c1a71fb54abe01580450082417c7ed863d068e141c22088170eed4ab60d09068a53719ac34b528987b20bb2935c03f025e022a8dec23f06421fb68de887880f300fc097808c801f41ac0079289254e414c03c87ed20264a8c83481a51fb6011c94d926b20e14a6e31b863d20da4a6c82f47ed82321fb47d346098c12180c955c371048124962918525124a417a954c38b077547460ff91d0a4ef0dcc1b8927720e54a9e0ce81a920264a8c83452a58d461b1a950c35d012910fe3f186f680f301fc03c843f2513047c7b6443f887e4a828c8c1cf03e110fe94490732322411433281ff0222380c6ff87ed202607848f182d70986132411f887b128222c49519069087e069482f8fdb0c8e012c226844f096247ca951c66d240d1fb63368e031bfe067c0cb90691fb61fb422c847d0992151c2d5929f8bfe147c2be5191823e3db4336929f2322414c0d4920720d14a7e94f92a182323e9a94fd0130222065c0ce8fdb20a6011c0e787ed052647c434e84cb253b1b7c3a7529b8c864a6602584b308994a5e25884ab0b554a363238694a51304647d391d920d2493c0cf90130aba0e2c0f08190a4fb17a42d5527b8a0e41c2939c5fd0af510fe0198431023e3db421f8441090e140c3f68fdaa3b319ac8c347ed808e044408c91d91f4d003e835800f0fda4a343f682610c5a19bc34d49258c7a41c23f6c62d0c12180c302927b124a41a493e92730c0a180c316927b124a41a433687ed249d4a0e3af83e4a4e71814301862d24f62494834860924e649f6822805b251149ce336820725061814301862d24f649cc492c66d08b21a542a885530e421d1c839901320de016492d87e31052249437b527b8c5a1824301906d0c6e18e4838905f12c24a5c834927b00b64a64822527ba4fa20a44768881253249ec82252998526493a94bc521089e464c025847d097617042be526b839e0d743c9400fa0d649ac00792958c864a4e13092918cda1a6a947c94111f61852929c20704b9205e40b88b4a47724fc498400fa51a003c834866d0352494a4b0c66d123f191c34d400f8cda41b413084590d361a7490d85530aa218743239071202641cc82f875700b210c4007825b2519003e39082d70e1e41bc35186610df2247c4938941115623ec4208615001e2584075923a924b23b4492528d84da4112945c19f20d14a2693e882911da220493d5287a0de132c7d347eda0e6)) (q (ReplayFast.packedGroup 6 0xb3c1e582d48a4f164c2664519808a19448dd844d0a4e146496e48418e1e1d32407c25d008a37fc0078e030e721cb4836906f0c9a13048dd91710899184e12e929900ce081c809800f25620a44839865d255e19ec899825b06da4b44048809308b20b5c95c8fdb0056011401f81110a763e9c09a905f1eda026421880eb107221044a088ab101e24ec3099218a55f097494c829100ce081c809805d1f4e19ec95f5299a026411494c906903363f6c97092af1f4d4b8612e8041248701a49644441888248f427d924320e14b0e391868491d316341e292e111d14abe007826f04ba0184034865f03fe4b0a94cc25d001e197c48a907306ee09bc90088831156243496092ab001d48de7ed82a125a1470e4828903128224fc40789310026184e309879ca22f02640754e01807648da6fec26f238524562a8921e91131aa4373485f83aa07e2364c64d253102ee20f9116800b0974022808d0222024413092c1001e38046fe81430a46113c225864d090e41b439c8687120a241c4a08937025e04b448a8833111622247b68fa7255e026416182e105b602ec19180b90d921b1c2de83ed07560e9c00380050c22072c195885f078a4b8647b88a4a59707bc04a52c58676059a960c25d001e18c431990712466417a958c0670522491241dc285107520a61398828a55f003c39c825d258a0c7a8e0c26f03fe463c16f91c0a55b11f425d52ab8e821a1a953c25d008a018c046812d04b9470e0ff82df0e5a470a951d1bf0d114a2e0229220a50f00ec8d29129246d4a0613991d124cb46fc3455157840e0e4c8ab525187120eea12cc207071219e412c524f82de03a2922c20724c94906394868691a725144695237886218cc91b51638cf20e248b1413fa35216ac09f84f8a3e749043d651df8a5247ca8c2c1ff05ca08fa77bc4310881249626085aa906f07fc120482983fe197c9554355822602121a7c071040e0e4c8ef425d9dee003c143825d08da249429d9245069e4a2c1aa90450cbe067c80980730aba41cc41481a51fb620dc1b6915303aa07847d38119241e000c04248378cbe07fc12088831156243449d918486ab49a4928434fa48a3bdc12e8925001e11b4143867d1c0637fc151820700ea067c809855d070e41cc8a1865d05ae06947ed813922a607540f181e11f4e015c08c8837010a00ac9128029039e0d3c1aa8792906f003c4158823115624fc4868837234a039c82f8097009e00a28bcc6050d1124960078ef704ba11b41439245124a4a2c0cf901324d2411432f924f110622ac48681a51fb604e48d2868b20be18c4838835d22f149a61039280a49f003c32f81ff050e08fc93c92ae924b49140078ef704ba19f41518075033e404c1c391771249491e08280289053003c143882b105222ac476890d1102463c93c9286a48b3bdc927825ca47f19ec339904520de153e0ff923e84bb41a477b800f1c0637fc951846520be153c2a685530a8e404c0cb825d1fb5153e9348ef7001e4a8c232905f20d2491c7018dff254e3f6c0cb857b0af2404c2fe85ff0a264aa4922854ea4d33bdc834905324d2414c77b92c11dee003c951846520be41a4953c5230af14a2e02d928b040e4112951d069248e3bdc007828717114a2e02d8059208a404c940c387226549e632f9254a4ef01bc22c52758c66196c3968688a4cf047c0425261a4c2234a932c6792501491e007867d0546491c8098071240f19ec9035247801e19f41518ef7032e3f6c03a867b001e380c6ff929f08b217a42a885470b564916260906f0e5a41bc839800f0cfa380c3a887eb20d71f8c68748ff8f963432162c2c5105522d638e919490771ce4344425d8a46465c2be85c125b90046385874e801f49940078ef700d241ac14e92d11fb6258482f84310cda22d49658090801f0974136906b0cda003c7018dff0022404c0398459254617a42ac906908c6417c3239244802320ec12e837720e64a2c41d836d04ba016c0ff906b0cda47642a8806f0f661ec47d3861b0d2a1c84385801120de0b74331823e91f7220c30a88ab11fd20ee007906b1076191c82f846320d223ec809892180e64a8a47dc00f20d620ec323905f08c641a4218864320da1914838862d04ba016c0ff8e031bfe491c0378fa705ba08ec43d894111f6065c7ed929f124241cc33287570c2a1a8c83784550af2131c26092598a2e16aa490d06b1076191c82f800f08c641a4321906d0e762482923c00f20d620ec323905f08c641a4218864320da1914838862d04ba016c0ff866d1c0637fc22c91d90bd2151c83986650eae090443d8941032e23ec7ed8615253e1a8c2d584c120dd20ee835866d001e380c6ff883b20d2118c82f819f202601cc22c85e90ab249169588925834a3f6a264c4c90b5520ee12e81ff00b624948398665048221f449b883b110622ac49d9265248e01cc03790131f4e046416e81971fb6491483887570f3a05dc077524784ba07fc02d892520e6199412088831156249c835866d0d2a1c847018dff08b24a8c2f485472026065c7ed929f0b56130c2608fa720de0b749714925a0d619b434a872110f2404c945892184ba016c0ff906b23b200440379279047521e6039855d08b1004643e8937107621e449f888510f62504458825d00b641ac8ec92590aa2007400a807300de404c7d3811905ba) (q (ReplayFast.packedGroup 6 0x3dae032826106da3ea47eb81171ee23d9c7b98f6b00be20dc3959069a37e41127ebc06504c20db45548fa99fb63e5408b809908b248b432c8fa700be20dc43e920b01d13e567b8845d1ed53db6233845b20c524e682286330076241489a8ef683cb0194488893900ca01dc04680911eda04440b6800308b248b480986590c46185c6ff81e51f2a15842bd81ed0ea22cdc6638c89035e1774207884b2216076a7cac2611bfe0a847eb90691f523eac7ca868d1276241c8368fa49faf411c8248fd70d1a24ec483904320db2294226848709c141a613082dd1c0207540c8838305ea30620f2c13903ca00a482fc48509993db60018065011a0444097809104c248b422c86591c060a8430b90131bfe15ec2fe81ed0ea213340c8847d0706113417a8fa718660b747ed4e039eda380c02f82dd047e21f490580eb01323dc42338f6ea0a7017c16e865f047d41163198688a02719cc22c4fdb9f5611747d24fa7a09211748214f6d9f52119c7d54e03a08e119c8244e0180be0b7411f920d01dd37fe3a1873320f537f621791bc940b19948de494b892a46b249cc065127202424a2c6310d1d2506326844c927f1d0c39e907892730e840328911127124f63a38694927348b4150493781d6483411f4933850a09ac82449318cea096a494ca050485248e95286f8922319b422c490f80d6484a486c65f2421240632f8dfc907718bc41d48fd8cbe470247bc65f250123b633891f291d700648ed48e780d6459a472c7c72209238e02b9278919b1c9c93d48c980b64952304c0610c11231e0fe918c91871f048d141cb836a072a0ebc1b703ad07760db81dc8fa31eec3e8421183fa084210bc1fd042d083e0fe820e842b07f410a41cd836a07320e3c1b5038d07260da81c8887b10c421e44438862110a0edc1b703b507660db81d8848707fc121423b83fe08ea11fc1ff047d08f60ff823c8fd31ef43f448ad88c23802435c8ad10d52186456886090ab22b442a481391ee204a455c8f71191214e47b8852903322ac40c482b915620aa40ac8ed102920fe476883e917f24a446348bd925222fa45ac93d1179223e49e888e908f2514423482f928a20ba416c945105922c64a288c29117252c4454137929604da04dc94b013522464a5889087f7248c1fd48a9924624e2452c93711990cae4a0832a90672504419480b927e202a353c9110d4d228e48786a68ccf2404333461591fa18522c6c8eb0b192286473858c9117238c2c6484791ca16321fdc8a907f50f1645283c4908b228c1e2482f91420f12195c88b065504de4228136905b211c09b409b905a026a409c82f0135004e40980129017202c0094815902a004a40cc8190025220e039920884bf081c12f4879840a47da407c20723951fbe3e291d4842718ec10947eb8f8647fa3eec7c10fb91f7e13f91a6828307040a047658f8a1d9215ac20905691f6e3e187ea8fb31f0c3f7425b840e096a0e9c1bd03a508ce102823284630814118422d840a08b2117c205045d095e10382568d671f1c35947d78f821f6a309c7c10fb114ae3e087d68673082c19c422b840a08aa0f3c1bf03cd14663e087de85ab01c48ab42418bde22d20e8c67710f1037e0389262816b108c8d040a58f86037a007c075228500161ec83d3072d000e001825d000a1104829867b040e01946ff8e0308b2154c2ac855b20d2069c7ed804102720234014812d025e12142d580a503a20f641e587930fe214ac1b14003a08a003c28c905304de003c32f81ff04ba0014032800320d24b042a984591262484c339836d126641ba001c00f0cbe000c265906f254e417c23091a5250e24147ed894111620b5400091c08007003c32f825d000a01947d3805f0c2614ec2ac855d0ab641cc12080b520be0db423091a5250e24147ed89410082454c458808d03aa0b540888003241d184e7d3805f001e197c12e800500ca116449886730c0a41bc16e872d259e48fa28cd04504ba0014032800f0cfa0e847b6921f08b241cc339906f0a3241a4960890d1f4e220c00c92c68a330e8412e800500ca003c33e81a7246d03c607880288483017c309800f0cbe07fc16e880f249502d6309800f0cbe07fc6ff825d1c0602d428c82409edb00142a99069001e411432f825d00ca19f41d0827311060114020905f1fb624ee230928691070a84048451988c2220c82f88ab0a3224ec924907092670b7c3969227047924c612e800500ca1164339906f001e197c7d3805f04de1cb4913923e921b003c139865f00be474444188ab121a490244cc687107b181437c46139bfe09740078e030c6218cc838851920bd1106148926885ab001409c825d0082003c3198431088102d632f81ff24ca0902002c25d001e404c94c80670c26414c0cc81a11fb641a402092c125764b4403c812d04c23db47d3809900ba19ec48a845920e614ec32e8375000a417c2188037016a48c4838852505aa470c95540b584ba4a64033861320a6404c0d0906900f23db40cc8fdb2576003c0968fa700ba2454839865d000a417c01b83750cf611642a3854d01324b441308111258237fc7018933127224c44a08923127e20cc484883d11321a1c075872d06120bfc83783b1016a130419d81c50b56147c04a42d5a53219ec12e806708b2151c2f48207202637fc7018133246a00a424285aa859f) (ReplayFast.packedGroup 6 0x499484052fb80ce3ad4758829525f619bc96892d72102486c929900b21b609dc320803d22060db41a4821510e64bfe44e91c7885e0ec28b6d16d238e43fc14a866f2435471e59b916d2466436c19d83a1050a49948e39080a4cb18cc01e821522ca4afc48292650d1d45b619d806707422cdc88192ff21020d9c13b863f25a20a5487f867b257e48b42a3854d0aa643c498090db007a117410a916d0d1d4c060338b3706ce4aec08880412206420431f833b1d6a3ac4291919708fa16ac25885cf1f26058c01a82bf027608541b18871078e47141cc831f05ae455297fc3a1238f0a3402180670cf64ad4910825b065a107c1cc51af863e471c3474b37a35e01a459b908125e3010c04851af966e420487c829b21fe46bc23390f0a35f46bc59b9081053643fc95f828d213a0984347890311f2414c97852fd80ce024297dc29b0086019c95852f98cd21a6a97ac649045d4bc60968fcca28345944828688966f46bc09690f125e240fc94c9141041a46bc59b812f1f260b3c15f90f90ae62f7259bcb3725ea43fa59bd1af022243e42338743166d4bde485868ea5eb01148d786471f4e113c2e3847d025e12ea979c4ed24f94bc67e6914121e201a402290f9034242fc048829d052243fc84e84672019450686d803d0c8246bc08890f9025a04bc7e690f11f26116c15f849501324502977c12f1f254b0601e864125820d0c45b881b04294bb614e8090a5c70afc96252c18a063bda94cc27b04c609dc87f909d01be42fa8d7d0f9235e00ac0228043008200fc86d908120163e4c28192e3057e4b0496251afa35e4a62975c05f05ba197c8de52e981323e4a972c06901194b8e1308092a5c300fc046525985be4962962c641236244c477b52c188b643c295fc74321e14ac6337864924a6096c11880bb045d4abe32a8230a54f05bc4055299a07e43e4034808d0082066c80552878caa08ba940c043045549ee2f49150a4f34b3486d526588ba43c2931c063011949662659100a4ab04a4045524b807a3bdc10a84fb2589405e32f9016a493197c13a823e897f224c1bd44b98972164c25f523f8cf603fc12d52378dbe1d3291ac2eb246319d48aa40f1827203c48f5493185d624c27b9cf731295489e27b87630281147e28f9258a43f13ec90cc33b0129484e0ea81f483cb12540f2894aa4231d14270409f858e1ab404f51db8c0a476a907c32d06c1483633c825aa4130cd43f751ff856618aa8fbc5990b42133212fc25f238503be894868e81db03bc00480eca3e7241434251db85c61be28eac52d08a1472e30f86e6a38717c40f351c18d62027e04f82b4a37f252c24a9166a28302e48a091b4a34f197c1379156a34b07548d1c5f503e946862978166a31b19a432187470d2d4036137900ca2f3124c8d65167a0de13828a1c5c10c0141fe2e3907b88fa12d2836c42307c941a62e1852aa0cf18bc39b8684905301844145065a30618040fc501b8b7e14c280cc1750475405e829874320d14036829874311f241b27d8c1cf01293eb639f80029f57073c8af4fa38b8e453259bcb3709c903a68a180e89f3b1c3c3a74e0382ae0502663c6310d15252e01b894a966f2294483868e92531c8427049238c7a3bda074cfa9125203a40018b371f3a3e8c7d5874300d209bc32f8061243e404c7d88fad24520b7c480887d0c0a248a638c523089d2cde49480e9000601a480984590cb22cdc80b900d04de380a59bcdff0ea2331c0bc817718e22cdc7edc5f10842079a7d7c2dd047d380e80b900d2032017c172872b047e21f447c92a5120645e437c49299252380c8a18fa29c0703a44948f9d1c06000c7d48fab1fb601a490f90130cbe01149198fb11f5a02447d783770e5609843189227240124a68a18928a0230f1c1cf4013802603aa7d3c0451f2b191c22649299c0603a40018069243e244480984590cb2404402e901b0122024c022803f02223e9c7ca809920ca0b94494907f08ba419a832d07b08ba419280dc00301d2380c03489112026116432c901100ba185c130807920363e5408e80991f4e455e16e8936a0370114226847d24e61332808d011202e403480c80452466017c39582e50122406c1308631244e08fa701ce032287019c9164e039c06000a494c37712513db6335869a9c073db402280691222116404680910cb20444130812f1c0544ce266847d0142035a891c66b256544161038028a0e70ccc0a049339266415c1379040a0e3180c8da4013a416004a808d01708ba4042837c8a511653db603489111eda418422e9074a0db240c347c68f0c061a32826c64d2559410e29691109faf33240be8c729f5301a44884fa58be6079a7b8c5e50c013dae20f91229ecf0f641cf4f49902a2202121c495236903a6032891101d1079645988a50e861382074c00303ca0064022803f1ed603a40328459245a404c32c818f0326024c0ea84210be2044426682f508fa090c7d58f491f4a3e8c24a826f1709090e1218f711ece41341718c169ee309bc16e90631ee2380624a8c1684872e147008f6681d301947ed8f95022e026422c922d0cb23e9c02f818f032607541b680e924160b7443e82429ecf3d9c24a90429ed7000c03281e5008a00fc1308019031e07540c9836d1f5202240158459245a404c32c8f6b1f563d247d68fa50e56252c7b9d1292089)))) (q (q (ReplayFast.packedGroup 6 0x49a2296d319207e04f47a2852d00aa016c02b909d1f9a481c87c81e1027a3d140d281a9201642fc1c391528a5b4c5409e8f450a5a3e4c016916d24cd4c6698a813d1e8a14b47c9802d22da0164933931522020e0487f865b22da488c48590f10e561a3298bc051089d4c561c090ff262704f49848f44a62315342a385aa8a5b0e0487f813d1e8a14b4984c46b21e1476e24391b48a5b14b48b6813d1e8a4c247e6805723b60214987c11b21e1476e9848fcd22020e0487f865b22da208c911891d12161cb48ed8688a61304ac880838121fe43c4395813d1e8a0494984530d851642fa97dc2e5249114b6878852d25f644041c090ff21e21cac984c74d154d4bee09e81251e8914b6878838121fe00ac09e8f450062420401990db005e402c29691030c620444880865b22da1cac3448907114a1384243916aa5a3073c09c835902c114b632a852d06be11440658232a563148c8cb4381827a3d141c0812521e149e60279042870304f47a2838100b2016c81f92d121390e061c092fa8dfb0afc18f4381870243c4037813d1e8a3ad47588b370dfa00ac0188033005a420486d8f930c92113c8b589110a5212ac9794b37827a3d14234845f24f243e237ed101070243c4399806f22da04f47a28085104a208c413913511f24714452854f213a081c59b8f93013a011c37e8029027240fa59bcb37009a013c840824321b52cde59b84e0a5170a3c9584b37890e12547ca90da8dfb05b4880916d0a9e4274103838121e21ccc037866d013a011c37e915504b600a414783330526073c1cc83c707a60b34270848701b9132626184c88a9f198c2a746fd808e44041c090f10e6645b416b831f056e073c09591f0870345b4880813d1e8a3f3402b82e302321bf485f930d261e23e496a9309213a19bc14980eb012e02647c98075256a096c1c082f305562cdc0e7804701ba121c87887332516021427088a5104d2cde7e686fd217e04f47a29101261e23e4984909d01be2cda987c6fd217e4c3409e8f450232015c8b68823010a04f47a292e92016499486d92cd21f211a48785265827a49947a2530d827a3d140158031005e4204805930b8532192494cc35904611bf609e8f450dfa00cc01790db20164b3494c53098cc6232292ec34526111bf6880916d05c604f47a2811900ae227441391c50e62497237dc6fb0c161bf244ec13d1e8a0214878845f08d2436c87c92cd12422272984c63f04292dae1a18b6a84871904121530788fe1aca981c32d07314c060d1900aa5ff19b490d52fba5d2402a919c085239a08fa8b6d16d246643fc09e8f4504da0a0c13c909d217e420406f804d166f2cdc81f52e9827a3d140cb81a5207e248487c52d1827a3d1406f8921217e4a660d490f8a51704f47a2896121b6499622f90f0a4b301c49585233827a0a1c7a252218cf6096a8b6c13d1e8a45b413c9080a2f717d40fd516d827a3d148bd90bf22da09b484e517b827a0a0c7a2516d84c204f47a2828721fe192406f8231207e0d6459bc197201504f609e883180d201e209ec83104c204f485f8291213a2cdc81f8061053a43fc32f829721023e4c01a82bf118e21b447c8faf22f520c68788069012220c47c980450086436c84082cf057e45b2418c831008a0244033909d04c609bc84090ff0c921a7434d86690e9d20c67c98123166e40fc86d8431006e12549108fcd013201740348b37207e3e4c96880912016010c09a908103fa0afc405883101714886096809283cb048c0f25217914a138259bcf93166e4a2c86d9221008642041679299057e43c48b6c49509722d4a59bc13d217e098414b829d0522420487f909d0c6a0afc8e3886d10e223e48e290531f9a43c43a1812324b20c7a44ed03f0332402a1a3c05f22d904f659b813d213a09ac90b90ff068e198c88080691242132c81f8fcd00c20dc487882dd023a08ec43e920b01d601e49744347913a0d1a8e3c035057e46c244ecb370c5a2274840863f0c82499244ed21721fe04f484e826b00860a6c9808231207e0cec1b892ef25fe21fa1a3d21721fe04f484e826b260e40fc1b892ef10f621fc8b2889d068e4204021829b0c9208c419d91c6868f485c87f813d213a09ac59b930321b648cc966910320160d1c97d5303827a42741358b37007a4c0c10a91b120160cec1a282bf22063e4c2928fb0a60f485c87f8921166d4c0e01d834304294c06021829b24414bee01c8214a5df01841b88836a42f04f484e826b166e197c95f92ef0d0e240c47c9053242e3f3403084cb207e44042a982df047a0db448752ef966e18cc3189265a1b648cc88152178cbe414c8bdc23f24b23f328b6c099022a455a258c8d5114104f6981828d210204f41a1900b166e0d14881923321b6019c95d92fb21fe0a1495f90f108ba1a3c482913512964bba09ed2fb21fe4c0c1469081050a45b40338b371d6a3ac493290db0962402c291917b012a465c09e922d0b9e11f42a685aa89632cdc981828d21024bec87f828524ca436c9199103260218d40fe80671d6a3ac401c87df10da21cc8b2892d120a43c43a186870c1a183c32d8777220213ec90b90130996112c2a385531f9a130481f805d0b5604d440584b125d14c0e8b6806725a2402c98183470686440c8408043260b194c118530380ce4bec87f828501224c06022804321b6) (ReplayFast.packedGroup 6 0xb046ae536f838607048ba8d670086013468c8d5708ca24e42838d7b0ca6068c6b1828b045907660bb81d89187172420088c2845b0d6c116536d816607329b5c6cd0dae18aa9b4c7c726cf1abc2d541878b6642720c0c181030e00a29b2c24d05454d8e15882f2a6c31b54365862aa6bf1df43c1862aa6bb17542eb8ca8a6b7188430b878ea4f3194493c844f019f033c0e953598b42166c2af535787ea02b40e65355848a0bc29a9c4070fad4d4627585650a194cc62e89330a69f3bf483c827520951226329823285eb162c244850a85e30bd41e982f0a69b03fc38782f2a6971c349a2534988461eca9a3c5e5268b109c8ac534389ea05029a0c5910abd4cfe0e8922d072d4cf6242915ea677193c117533985720d2a99bc38700e2454a449c82f11260de299ac24505dd4cce329864f0a314cc62039136a65f1c3c07f84cca50b192c942532d890a03d48af532b8f421e9c994c6d90d9e18aa993c219065e0d82984c40526114c860619320a64b0aac07f871d084e0bca991c21906c14c8605e8028a63f086414f531d865a0d9298bc59b09754c56326844ea61f170c3eb530b912a219a984c5c321fd4c0603682f2a5e319c40b252d18712157a932c33309e20502925c25101ee0bb291ac86111ad487e165864f0461486610c8362a283114c315510380da00a287fc6dd226d43e614b92f0a1e31b7c06582d09633106c20e8b18a1b746a43c750bf8f3233ea84ec149039542061b4904387b20b3281fcccd0ae233ba805c5150b553f36193889e9e8b3d1424f4f9381f60bca7a2c8bf10b93ad6329822c98e321644264b3785960abc373422b809a08aa498c24505d9248e32091c691d31924021822e913b13ac474463da38e047c437460980da48d21c0c031023e21bc30a40b7816e132c1c045298cbe18d4263c7430d110b862f287d8857b141c491413d80da24c205bc13d1e8a0af484e900b016e099c294804d210102de44e813d1e8a3f3402b84c721b600cc59b8085104623e415e909d1f5e02dc44e813d1e8a3f3402b84c721b600cc59b8085104a459489a900b057a4274301865f1dee43fc27d82e12102085419d8095238e073c7c940b7a17e182444e813d1e8a3f3402b84c721b600cc59b8085104a20cc80581c5039e3e4c04c80b7092a43c2304c89d027a3d147e68057098e436c0198b37010a20948b291352016182402690810c823bdc90f82148c13227409e8f451f9a015c26390db00662cdc042882522ca44d48058609033a40fc09c87f1249613ec8408ef706be18f48814609913a04f47a28fcd00ae131c86d8033166e021441188f9104a44d480582bd213a02543c984fb207e182477b4b37966e3f3244ec4c724ca436a263d00b057a427409e8f451f9a015c0278529098e43e496690ff113a42040189140966f04f49878f44913b402c0278529098e43e432a8c708a53402c15e909d027a3d14133827104ea420485f930b21fd131e8058fcd027a3d1429490ff21e2046c59b84c68a5304f47a28fcd08da4c3c263c4c70a523e4c805804f027a3d147e68057010a067c0d48031207e42fc9689080898f0af484e813d1e8a3f3441188f9098e238c87f44c78a523e4c805804f07023ad47588647089a113c25584c723bd14a6805804f057a42747e6813d1e8a14a487f82750cbe410c8818631113a43e42368355058a1a2a44ec52921fe402c0279043220618c415e909d027a3d1413a8fcd0226026401680570a46113c2258655090e420490c88251139486609e8f45005a20cc8b280b7042a071490c45298c8e402c027844d08fa402c323804f089e14a422680a709754ba6024822ea49b0d0c107500ba0164ba492690fea4b3195498b524d857a427409e8f4504ea00bc7e6805722830464829888124462276984808485c3013498542bd85c243fc44e90bf05260af434e489d827a3d148a0813d1e8a0a0c92c908100620b8487f8fcd00ae046444e882522ca497488181a9034643e480592cd0a4a436c9268641238e3e4a925c6412495496609e8f4505c243fc75a8eb1051e4c5492c804d26014c5609e91411e894c4e1478230a61b1d7c19c52bf8bde1f62759c7410d1d3abe038838724a50b8615e82e1262604f47a2828721e21d0c5c34667809a194c1af823085c34c4c09e8f451f9a015c143811905c2436c0198666914f1d0c34742e1827a3d147e6811900ae0b82353c04b08950b86989813d1e8a0a1c1708667810a488c48592bf0d1d0b86989813d1e8a0a1c0158031005e4204805865521e21d0c6388666857b3f3498a82e10579199e87c92f704c204f47a28085006206a498690808c2b18d48e3433d8caa014422842e18cfa1d4a15ec2610e4204f47a28119046a015c1c086f31d5e3acc87f8693051e0a4c8789081217e07f4018842f113a20944139223226a45948e2925d06460c8488182b9057e0af41708f93263a436c218845f0c823bdc10a91b509f60cec19e84890f1e229c3aa86a70cce185298ec13d1e8a012c8219300a5ef488c97b531587021c3c98a531ba38a0c7a98ac3810cea01d412d46b18d620ad28b6c5ef220145060ce903ea203108c3ec468d8c4a18643c7452d8c6a196c3969141238d0d56016805706a90e061c090ff22024c6c296922312164c54880838121fe196c8b6868ca6371cac87853198516)) (q (ReplayFast.packedGroup 6 0x126c5a9808914f100261ef83d501ca0bbc16b89bd005600249b88b130c7646c443891c5001a1cec18f400987be0f5407282ef137a0f3416885a90382165c0e19175097a0024006c125023e35aa004c04d038607048ba82d7005606fc004800d0e4e20cc5d582c3063e221c96f88cd1b72065c0d191059bb238cc6d0c387240920ce39381c3038245d40428825104e44d48e2831f0586359c31c93812369003616b8d771cd60b0c24d8b53051e3a7c39c8465235d00260e181c122ea002402c81c3038245d40df8833001a063c02c800d263236842a981a303523702006c7270d46356c0068dd89b431c9c3518d631c660036161849b001920ce02c8dcb1bd6068c98c8e4c801300245d5883317b74de47354bab9ace117c6b548338e4e0b0c18f888710664e0405c4b13a6e23574706811f0e4e0c7c44392df119a37ec569c04f138736b43f6c1c1037e068c0cb8df91ba21bd61c3818c81cb26f41e683df05a244149b880e50e4e2c4c37a89c31a52047c5698bab0fda37d25d5d1051626270c56986f51a520f341ef82d1137a03943939371175619ec8aa8bdb052636846fc537ba38a10bc1914da18352067470289211ba12f6e0158d29023e0a9c70383871ba201645ed808508ca065c6fd804f1b592f6e31787270d46209496f86c7092e000a5e1c2c501092eae9bd8b5895a734a4130937f050e096c3378e0693872c4c88289c304c24dfc13c827b04b619bc6a049c38c761bd458983cd07be0b444de910501ca1c9c3519371042621c448b86c7092e34e437a83cd07be0b444de910501ca1a8c9b887270c76084c43889170d8e125c8e28875023e0c7c16f8e17270207f49b889bd00560f341ef82d1037a013c6de867b04b62eac56980ab138606f45698bdb028a01ec40a4bab9b7a1d341498755834638e237acb13079a0f7c16889bd220a039439393710b2e167c2d485a511ca00ac6ae8d190c7609e48d8886d11f2368437a8d5f00b6153a37ac6a30e4e357431d802b04f246c48b2890510da07f400d83cd07b64e3c6b8866f052645546b186f51ace10c45d5880d0eaa18ac32286931af60d8c1a28bc2975719846be91d9136b06a46b746f59ac635740fe801b079a0f6c02786471aae0d8431583430eaa26d45d5880d0cc21bd46be87a1178d4e3e32d868908ca11b46b38d6f009e481c9bacd5726df065c6ad4da1879a0f7c168937516b24dec6af4b13879a0f7c16889bd220a03949b88b131aba3684130827b04c635c49678d5e9b4318ec02287270d4600ac9b791b09627165c2d489bd008a12f41e683df05a2441407287270d464dc45898da10c76084c9b7c871122e4b1e9c086c69b4301140e181bf1bf6126c5d88b5305c602240878d86962701143938261162637ec24d8bb117ca0b7c9bd8df496270984022827b04c62c4c24d8e63259e384a589c2630c76098402087270d4600ac0de8ad10d8e2f9448d881b26f6085c0a48dae81cb4dc42d485971aee383458980e51a92011425e8e6b09362d4c13d826326dd03965898d77005616a42cb8279042621c489f80e51b96013c25e8e6b09362d4a072cd77023e35dc2d4859701c92c4e31d8d77005616a42cb8261042621c443a913f22d24e3c022804f1a92372c08f80e589763a0c24b85a90382167c2cb85a5037e2ec458980b901ca36840d281971d2a37ac2a992c6a71f35dc01585a9037a165c25e8e6b09362b448da844326f23524020938d8296372a9bcc45f1d0544164de83cd07be0b442d481c1037a165c0e191750086013425e91051cd635dc6a48dcb09360b0c5689379043e4e260a48bbca6f32d4c136828726df389c74f92cf8cde096a882c5970b52070c0e09175097a26f4021802b079a0f7c16886a30e4e4b3c9bc8d19220a357c12d86590cde35c4143936ea20b09b488253798e4e0b0c9bc849b0c7223345d88be512320b7c8b491b526f634b422f8e16a6f7096c337874ca6f30b0c69a93752442384a9bac2df04da2d32967c727009a010c0e181c122ea00ac130821f259e0b0c9ba8d351b72047c9bc8e130fdb0b7c331805b063e1fb411f5379838607048ba828b034638ca9bac2c3037a126c31c88cd17622b445de891905be45a48da8443029e36bc690828f08ca370a967c2610e4e1a8c0218d19220a357c1478d710cb64dba882c2df0cc6016c967823e937b4e1c9ba83cd07be0b440e083d503864dec4de910505dd26f69b881c103864dcc9bc89bd1d4e0b7c8828e22937b4dcc4de81c10386125c74182df220a385a9bcd3730382070c6bb82df220a357a9b8d37926e235d29bcc2bf0586382a9bbd37705c60b7471353778b52167c2cb85a51b120b7c6d05375a70e0f541e683df05a24ddc26582ed26ea07040e1938926f200a29c5ce1305ba363a9c4cd5f1aaa357416e82c126e54de69ba82c3079a0f7c16893750c3a16a42cb84bb137a4de49c053878382070c9c15385a39a02129c1c205005126f60e081c3137a00a29c0d381092e124c6b353819ad6126c72b537fa6fe098c13c8d2ca6ff37d41368d28a6fb4df413d826f1be94df670382631c3d4dd60e081c3005218749ba93791ccd4dee2d4859709754de62d48597097611329bac3cd07be0b441028e0b1aea0afc2d48597086e12f49ba89bca6ef07040e19104a6eb125473f53738382070c4d98028a6e3) (q (ReplayFast.packedGroup 6 0x383432d8f731bf628045c3802915a60a8a579c0030e860794006852d06d62a9a296c1e50426458c2d481c1037a165c2d281c3254239dc1c08e05040a45d40148e5d096e013424a85311b822bcc0a58cbc87030a1c1c0852d00ae3a542658d96a543084c0f291630cfa4a843a853938c4a1bba97bc28725ee241489a93931296065c9638ddca5ef49d48df8e82a5431c84006828725ee4a829c9c1c1038608148ba8029009a36f44a58db8a54300b41aa808500b24b1c9505337850e0e04296805700b24b1c6f592a18996360a8b1c00d050e35bc7d68d5d00622f0c911890b0e420a1c3474bc3810a01645e14fad8382070c1028029009a355c0cb8bc3a58e356a37acbc32089079668c86f51a6a079469c4eb384f6185237acd190382070c37a4d4d8aa2458a109c1c1038635341098d191a6a1bd68ba8d2904f618548b28905038607048ba8d2904f64e5a109c2870426359c759811f005a0a1c482890b22ca488c30a80851bf606a40cf805b1c66376498c8e1284270a1c0e081bd038645d41098d5d0c6a00c437a890522ca085419d819f034a356c6ab804f0f251bd634787431ad5084e109811f038607048ba82870dea488c4858fad0d1d1bd601681c1037e02140d4819f00b637e46e886f51be9084e14386150a5a21d48b29223120a084c3474d7b850e35f470783810a5a015c75d84cb1b4d35366a682871af6488c4858eb29af7353414393931af644d4482868f24ea084e3a18d6b1d060d541094d7b850e00cc3198437115a3bdc91e84fb1af6358c4a58e389af735ec08f8085266e016c0de8e2b254236ba99bc19f0382070c103939505164cdc0298028a66f06f40df93369af706f46ab92a11af54e560de81bf033e4e5499bd337012a0d746f75395a4d236aa6a6d3930c66346469880372732098413d826f1a5234b49ca88ad247a34843338d4ca72b49146a8865d226a24149ca8684a7334e6432c865b0cba197c6a48d511a5a0e2492291550c120a2c16b8d1d1a52045415f8741235d4e6601b8633038206f4345893b120a348489a91651dee48f449184fb1a9a34a41ae804d02d14e4e31981c1037a0a149c9868b1276241489a916503523464690803712463bdc91e8d2909f63534026835f02d14e4e1429393120a06a49cbc68f272b1d0c69c53938cbe0a140e081c3226a459445681a91a3234b46908923040e34a40268028a7231aa48e7538f8cba1a2a9c6c22505954e066e787d6a6e3187c37752ff896e1baa753cc5f15a31fe463049bd8c8624f225ec123092a29e2004c009079a0f7c16889bd25fe399c5688d4500864dc42cb85a9097a35d473f849517cd2b4600489bd25fe399c6ba802b2702382c0268ad11d360a1c232938d09963a9c396865b1ee639fa9c6c009137a4bfc733802b1aea4e04705804d15a23a6c23282871b3a0d544129135129639fa568cdc7034a065c5688e90a70309e4491887522d24e041218e7ea703117c73f52ff808a013c6a28dc7034a3a440cb8de7258f07040df8553031d2b464908de692372f840a58ad09227026408a80b880130f341ef82d1137a002448d92c7058616a42cb92ff097634e424b812312254bfe96385a90b2e011425e938f162601140208db905864e049c68b5304f64bfc731538f8b2e16a402284bd0586126c5f3538d837a06fc9c4c08903e14bfe022804300824e2433492ff24354e260de8ad1079a165c1ed85a506d214dc5de814f17c14bfe0de8ad10082010c1e683db053a0d849c452c78b52165c68c8045008612f49b8938117cd373e3228694923701dc00481bd037e132c48cc13103e1244e53c836b899604c210bc1a51ced084e2658d9281cb46d48e48084801326f400d83cd07be0b442d4859f07aa165c2d288e501ca0bbc0048261042609e41438283042e0f6c2d28d5d1ae2358c324866f248a0daa10bc5970b5226f41ef83d501ca0bbc004821304f2085c25e82f3079a0b4408f9381058603fc53c4833923245a48da436b8c5608b43b2421780a22b4a109c00904c20f7c1ea80e505de165c2cf85a90b4a23944de801b07b6084c10b8437162609ec13b8d411a6219bc32392450c564bfc3b242178426346416183cd07be0b441ea80e505e616a42cb84bd1a6a126c07f939114f1084e1ef83d501ca0bcc09689bd008a0f7c1ea80e505e600241098217162609ec13b8e6306d638ca10bc3df07aa03944de804326e2165c2d48045097a010400482ef05ae00ac1e682d1042e357424d938d14f1085e393826104ee4e0431c86a3037a2b4436389131232246c48e916910361be422182170cb219840a792531b660e246e742139a924b1c13d82771d3e3934096836a80130f7c07282d7137a00ac1e682d10012084c4198b13058218ec8d88871122e4e3c6a480451cd54e3e589863b05821a8c39386c7272201149c04833879a0f7c16882d7042616a42cb8437097a20cc9c793919a32048c69c538f808635749c6c12300054b1e6a480431c1920ce31c802b037a0b048d8887110ea245c8b488331aee352424d804115a24e3422148338c7210dc3518727258d084e01588330e4e084c68c80450086359c9b88d5d0c720c7c8d89379a2ca221a109c72705860c7c44392df22ca23341098b13962601440228d28962734d40218dfa906716a42cb8d771a920b0c02284bd1cd6) (ReplayFast.packedGroup 6 0xf6c1b086a122aa03fc52a8a4d14ee2a3c5558a9307e60c9c3de841d0bbe0774432882f05720aec6ae421781560f341ef81c3038245d41658147001a081c014804f042e35ac6ab84691ade24849b742178b3e16a426681c30382081c014804f070236f410b86fd92421be60cb8ddc8703070c0e082070052013c2348381001e488414986a11b821bde0d18e3e8d430f541ed91d912420e621c0c0ff07020b5c0e181c1040e00a40279175005606f42cf83d50e6629f415f8e051b5a476449087f31c1e374402c81350fc625d437d8a4f12e6249c0548818828f070c0e082070052013c21b802b1a3234e46a48b1302461ccc15f814712c10dae3f18d50828f348413082931a6249349bd887081570f7c0e083d503860dac0558d191a7234b409186a10dee051c1778d4905be198c39986f922ea34a401a82bf063e221c4429165123a20f48d846f99a5a34e468c85a907aa165c1ed84b71a6a116c24a8d3d23b224846a8839f1a4a0ddc603414786d619b40a386f923651bde1b5866d0b5207042cb81c30dee1bf48ba84b7028d1bf6004836b0dee1d1c35486430b520f7c1e6859705963a3497f46f7815634b468c83df03820f341ea81c305de352416f86f722ea0b2c69482bf175d1bde69c8d190b52165c25b8e011a691a861b59295001102ae004836b0c864a4c05544e3834a386a055c00d06d6002432185a907be07041e68597038602ac6af805b09c61a8425b8cbd010a208c47c854f0dee35da350c4e30156357c02d800d0382070c8ba86f9122635dc04291cd0a9d138e0558d6b06d6117c2348d671ade4b34490937481570dac33680ab0d42138c70b84691c364b344908daf032e374a271c0ab06d619b435086f908b2002432184e31d0611a41c046f986d63a3400443819d2a4b34490838089c7016c1e683df038607048ba82cb005a00340de83d5037e1bcc16f854f05de21ec43e9165238a229437c84690e660c7c15f81f51c0a17d42ba84e3090e112237cc1c3038245d40de8003057e083c56693730292013c6de46a1801a00242d48597096e051c5ed892900b60b7c2a7887b10fa45948e286a10dda117c30a80028ddb395c6fd87330df91a8602d854f10fa4a948e2866305be190c0e083cd0b2e070c1028029009a1bb439091bd0df20c7c35082b70dde1f5c90d82990eaa117c2178e328eab1d546de46ed8c861a6410d89590dd924a670b845f1c25051e004864307be07041e681c30d521d1c37586990596086c9c140ab801a0dac00486430b520f7c0e083cd0b2e070c05584b7028e1bde35487470dd60b2c1028029043646320a3c02d0cda07040e18147040a00a402686f700b602144128823104e44d447c88a50a9e3a0c7358dcb092a0af475b89291b9d1bde0a381c303820814014804d0c7b36bc0cb81a51ba6248470d4147805a051c70b8e131bea248c121d1310485051e016805b010a2094411916511f2153c70689231cd502ae006836b0cda00241ef81c1079a167c1ea81c322ea0b2c74680ab00b601647138df51ba60afc0e887f31c5e1f8c5ef40ab838607048ba802d0c8602144118827123a471445280ab1c2e389c6fa8733057e18f427283230c0a180c3ff86f6815700b40428827114a208c47c882522ca070c0e09175037a07fc2a78e0d057e083c4dd89b9159e00a40278dcb0d2a051c3908811015613847414e8d8e8e4a321b5c1e507be07041e681c31ae2350473d8e1f023e09b47468e9f1f5a398c8ba82cb1c0e0a8c15f836b14b53eb67468e9f00b609b408f802d092a117c0428825104644d447c91b50c0614b6464852c9d1b016c136811f005a07040e1873305be153c43e8881238a488c18f8085057e117c70391751cc537ae0d18e429bb300b413c92e29b2f06947464d7b9b42378a65ec02d0066359a543ca8714f629d417f8a9e94f70bec1848a7a950f29bc543831315012f0e13c82831bf1294632186eb0c3e1a5205cd1ab017125661e685972701244e018802d1ab9185613c89228a5b132c6cc41e5801214b435481e507be07041e683db0b4a070c579864d22ea0b2c4ac8d191a5234e415f803504f61854233812310e234f489f86730996404c68e81310aa2244c4ab84870c561124377877b0ec925661e683df038607040f28af322ea0b2c29681bf08da0a1c235800d1cee35ac912800303fa0afc30a84cb202621b40988d930aa62564528809900ae4a9c6ee452d83ca07040e1852d22ea2bce579846508d6395a579cd3908ba34d2296c1e50a5a34646a48d290e5a196c31a827b0c2a28068b289050d0d14b60e081c308da0a1c232846b001a395c73b8d6b1d06000c39682bf0c2a21c48e2831f05be385c10392070052377402781971b790e066e581971bd5084e74a92751cb907960f28287042600341c08d6f1ad61d0c7d68d5d0c6a00c45e1922312161a2432d865d1aee35ec2a89012870316a42cb81c303820e048ba84b70012193c10281e5001a14b4143802914021aa4375821b0e820dac5354a018b52165c0e181c1070245d425b81e5001a14b41098a010e862bcc72e8495197d2bce10981e5001a0e045008743038607041028029009a45d497b8db915a7065c9638dd89403070c0e091751cee3a0c72b872d25ed0e060f2821314024cdc1c04a0183ca14b4143867d0382070c001874315e6))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc1ef81c1079a06f41ed81c30dda048c40c829505220a341658029008202241b08927122611740a38db9148e052453849139cc6381c25ec2bf0979206640c8743001202a40558207135a05a433a918d04b61bb409183df03820f340e1802900860b2c48991bf0086051c4ac8b5092271d0c22e870f028e25645ac4819801202a42d485970156081c4d684b702d2463437683df03820f340e18e63092a00a402182cb1c0e0afc5f346ed82d200241c086ed231a35c2376c0a9070202ac10381c103861d5410389ad1ace11743a181c1038600a46ae827b040e26b46b3803d0c661bb49228d7d0cba41144829165042a0cec1de46ed8082355c6ae83cd07b6358c1b08b6a870302ac0548207037a06fc9c4892882d302ac0548207135a07040de881907020984148828d12261bb46ae8d711aee359c6b1803d0c6a117493a8905226a459477b82150fbe13ec19d8d57008205a2376c0ab0152081c4d68819070209841468913079a0f7c16585a90b2e12dc091828d040e26b42d481c1037a167c0e181bf0052022449384cd021e0b5c37684bd08ba252a489cd6b1cae3a0c73d80031246196c396863314010e0640c85a90b2e02ac0548207135a12dc1ef81c1079a06f40e18381122635ac7418e7b0e5a488401482d700860b2c001827b1d662b045a98871015e4c6a489c0ab0152081c0e081c30eaa02ac0548819070216a42cb8207135a12dc1ef83cd07aa0b2c494802b0082488416b82f31226048c37680ff09791bb67318dfb1cd6256437693791d65244e6b88d6708ba244a4acce6304f637ea494c1c1038600a21c0c38106d6081c4d68147125211746b8894b857e381a494c207135a051c0e081c3005200ac020891302460afc24a8e071bfe459c8d64913837a35746b88d771aae190413d87430cb624e493a890522ca08540a78ac4903302ac05483df07aa0a54337825b25720bca1b5cd6b05770afc00141479226359a054c0a90dd202a409680aa81530f341ef881905960dac0558009125202a49bb82bb26fa256415f89731d6621c443a91c522d2051c4a5938a828f1934022844d024626b40a387210e161b6c4e589c90ff20c8a4b9cd9905ba387a4accdf505ba361a15dc8350e8e0aea054c36b1252048c1ea83df05da0f3440c82cb001216a40de859f12b226cc4bd82bf016602a46fa8d8713a2017c8d984cd01d620fc4408e8d1bea4df48298e0692b30dac494812307aa0f7c17683cd10320b2c05580090b5207042cb81c3135a12dc4ac802912e64df44da82bf1bf6117470349b594de02245a649738b52167c4b949ad8382070c022802892b30dac494812307aa0f7c17683cd10320b2c05580090b5207040de859f0b2e070c25b802912b24df44b9c83509992566493808916c524a61ef83cd10320b2c1b580ab001216a40e0859f0b2e070c6af8d551aba098c26689590052011425b8d67125220d480b8d7092b300242cf85a901560dac1ea83df05da20646af8d5505ba13341e682cb0c3a404c4e78929237625647468d7092b306f40df84671ade15d40fa49298b52165c25b8d67106a11746b84927954a29340598a76923b1c3c1774913857e37ea40cc38101550dae05581c103860dac1028755808600a21b5c36b1c2e35ac05583df079a0f541658003057e098c09682ed1b260b745a6808926e50dae6b586e91b2604541b546e987be0f540e181bf021e132c17746158382070c4d6802889fb1c8418f82bf00060e06021938686d7385c6b580ab07be07041e683d503860bb46c982dd12b600a402182cb00060afc537424381fe04c20f2c6430d521d1c33489590dd1051e3a289c08157079405581471a82090c0e181c1040e00a40278dc3032e378c9038d96848707940a38e7b1a8235c40e181c10156081c014802b1cc6090c703804d1b860dac0cb8de286d7070c0e08207005200ac6b88e7b0486381c0268dc3263237aa121c45f048618520a3c0ab00120f7c1e68643028e1aa43a3918d051e0b2c37582bba51a46ca0fbc2932319051e00486430156051c0d9c2932521051e05581470366167c2d481f70b2e12dc1ea9159057634e46a48d351a62116c24a842f1a7a325c8ec836a85770f542cf91590b52133433d800d17b6085c8ec86a122aa03fc1c0845f1c720aec74443819c6639cc15dc42f0fc62a8a10bc2171cba117c73b421788c611a472b41f7975634620efc5970b3e18040de81bf03e906ce2d48597028e12dc0d98d191a7234d46988495085e321a0d9c59f0b5213340df80ab037a165c0d9828f24424ad407f86a10c0207da0d9c00d0b3e16a426680e1037e02ac2cb8147096e07041ef81b3079a06f41ea82cb17861d5410b816d124207443f982bb031a09141c082bf159e2c445ec8bdf0b761ef458c85df03be206424788651bb2125442384fd1ced206671981a91cb90e066fc81a91c090aee4da8d62842f2f7410b8d5b033a358a10bc2bf1bf206746e841478012190c0e181c10156081c01485a907be0f342cf83db22ea013c165922d099a051c006821705760e041b0881912260afc4e14913837a2b3c5dd8149107b37040d48db29033355c0d18d628eab488407f8a648703167c2d2829324d23db42af42bb838607041038029009e45d433d859f07aa47643f982bb05261a6a15dc1bf01c219ec0d983cd037a) (ReplayFast.packedGroup 6 0x18d4735865b0d1224148b287df032e4412294c74300960494024804706aa00244158dfb1b72363c31a8057010a209491191651216085434483490cba196c7378e730a5239aa415c743024a0124023835512aa06fc45b913510562414042904500ae016432e8d831b4e0e4c90249558e860d544aa89050d1d25563198ef706aa45944aa890b2446021402b8d87152636024aac3550d1d14a6354875b0c96473a271c125124e231c023801500020d54294808500b601646d78dd3258e138a294c927118e0124023804b003600041aa92231216255429492231216209489a83550012384c5008daf0e861aa433982bd208a38ac32e864b1c5e1d6c315452986aa488c485852892ab37ec6fa86330e86197c34448c78002249c1aa80090382070c4dd88c7090e12cc092895514ca02144128823226a23e48d68dfb1c260814471802900de29a2532c1c10386015402d8029040a37d24aac9270002231c09289bb00ee0d5410682a314ca021402b89550109299600484b3090e0d544129223226a242c8d685291c2525560e081c300aa016c0148d8902562552463c9bb0002249c1aa81bd038603748eb82b70222299446388752446021402d805702563622532d1d7022200240e181bd01ba0b2415b89bb06aa37d43a1805b0cbe13f40428e0d1046488c47c890b11c641145624001924e01dc1aa8009037a070c000802b006600c401789bb024a1d0c55284b301ba0adc1648df509fa29948068ac5899629a2552cdfb1b72193c4e782c904660d64152425d81ba0b2412e4a93829a085253bc2b701b929c62598e5694cb06f40e18e6b14ca3832534c1bd0386363c6c38a6589660b2406e4a4f8b3e0f543ec4a478c6646d2500ce1f1c4e49d4709492780ee02a4037891886ab002413092951402249c52389cf06a9291e14382791c0d280694a89cb04c200346a089cf04f634a248cc1bd037e24624e8c6430d35273e02489ce84b30f7c1ea82592602491240bc81725b1273e32782c9045d272e4e58015007e02a24e5c06904c2022c09780a88013002473f49c98082058a413c1711021202e88791b08c1f0f7c1e681bd0386035c06d80490599002640580091aea183c1ef83cd059a04bc49b480b9a8a202c41349bb8382070c10380750051209e3078e0b006209e44dd8d9d0236015c0428827114a070c0048d751392012c0de83df079a0b3406e8487242127263078e0b1cce190401e85970b5212d44dd8d9d001235d41e681bd0386272408889cf1a8a117c02b89cb010a21bc41282b7226a459406e8ef7042a011c27d833b1b8e0af475591370de1273e1ef83cd037a070c01f82cd01b9272e30782791c15272630780091aea0f7c1e689c3859a24da437c641007a21bc8d849bb8c1e00246ba83df079a0b3409589378b5206f42cb81c301b6035402584b48c1f00246ba81c103860814024802900aa183c4dd8e23001235d402485a9037a165c0e1806900de01cc6a28d9d1bce046c49b8e67096a00cc06e82b705ba09b480b80851d36208c41386490cda23e48e2823b063e0dc43908e4705321a5a49bc07300de36740348d4500aa183c4dd8e2307be0f5449b82ed05ba09b45b149379b3a046c6f3860f1376388c0048d750092098449b8e9b033a391c16e88e30e8621f444091c524460c7c04282b7005e21e41ac8dc6926f379c6ce8e2307be0f541ed829905da391c1ca82dd06e23012307c60f1a8a202e235845f08d2202c74d8e671d22379c96689368c1f01a430749bb80ea183a49bc1971b8d183e0048d7502f701249c3400982f63674053806f001105ee0bd8d45014e01a4004417b814e05ec1aac075015105ee711826d014e05ec2d48597097611ac22f8e9b1cce191c2268015001105ee04c811700ae388c0bd8de7005a0d5441182dd01cd05ee711805702f6202c1aa8823126e23e441b836d0c1d24de33281d11d61202e23584691d362484748460f838206fc039818c85cb0b94331893682f709b471140e783fe4b5447c823f0476039c307817b101526e62ef81dc936b41bc8da49ad8c5e09d434446f595e61bd472b497b8bf229a24b9cab315721ffc550495980ea48824a5c0a9129624f40348130929702a407c893d837a24a60df81f0924f09b41438e1e922716a42cf84cc90333acc3aad379063d1bb66968d4905be37f227ec2df25a6153a247c6430cd224f2006c0a9001a01bc68e400d9a3200340548055013201d4696848f234e3502247c48f09fa1856321929089fb123c05480751a5a0b741ea80e107be0bb468c8015079a0b446a292f505864dfc5a6448f815201d469682dd07aa03841ef82ed1a3200341e6848f05a23514161813114dd123e24780e10b52167c27e8747099913f624786430cda1a52247c261015201d46968d190132003402a8d410cbe455a1c0c48f11150dae3218698801b0dac1c0800d1a310e061b58123023e34e21b5c0a900c60dac6aa81231b250dae08a811d1ad505a632f8346828f0264055c05f22ad02a60558009015205a40a3836b1cf60a548c6436b815602a410381c103861d540a38d6b015205a41c0813d1b26045433a825b05ae02ac10389ad1cae002435485a90b2e12dc1ef83cd0b4a0b2c1b5800304f63acc30a8b5310e201048e28b5109fa10e43758b550c9614da0a3c5a90b2e02ac0548207135a)) (q (ReplayFast.packedGroup 6 0x1d3a37bc4270e1a44b2376c4291f4912be02482c904650f0625484af0b550dfe095922a86fb0dfc1e0837c8dd304ec986452d80b64922281c04f23a9138e31792c289bf171c23e92f2891f01948bb434382ee05e459442eb96d20c1c5c1425d8aa21ec20fbc3490429079633b918680ab01cc963400da54608fa000c0090b52167c0fb852d00aa00040f28d3d1a723504233874303ee347408e800d06aa00240de81c304ba26ec69682dd202e414c69a887d0966471406e82b7063d097669e8d391a82119c3a1800d0b2e169400a804b008e34d46908531202e1fb42818d2d198624e432e865b1aa23524387838923c107de03781f70dd207dc12e81e50002352402a8d3d001a0d540de8d390e6626ec015804b008e012469a8d211a52116c2818641258a3bdc15b88b301b6229424385f909bd07de00081e50256003202ac05503cb01a437e4055800200341aa80090382070c0fb8111068635042478d29040a012417589cf05920a640148d2d03ca34c402a8d491a721ccc33186ec891f00040fb800d0256000400481f70686350400685a90b3e347424781e50999123e4908d2500ba00243648d35007a19041aa82b7018646c44dd886d1a5a23e42a7848f1a910d0e000800d00121b24579834283ef0d0c000800d00121b240fb8af31a8107de00686430cda138c0fb869489c7190c0068015091e011c69089211a4a16a42cf84cd0dd206cc0cc8d30868700040068009079a0f6c37b8d410c86248469284e300de04ac8ec86e91aa226ec0d982eb008e34c43508d291a420d841a146f7800200240068d390d9234d41aa867d0e861f7c4dd86f71a5a04ac80b8d1c8fbf18cc00a87df120a49d43448d490cba404c2a88d508def00040068355001226ec37b47ed9a6200341e683db008e012469083611a520a9c5b547dfa2ca44d4319802b008e012477b8d21152634a237bc1f70dee0a8c5c346fd80f202a237bc1bd03860b2406a4635807a19048d841f7837a070c06a86df01ad000600080090b52167c0fb80a900de14b624784cc842701bc37441f783ee26ec296806f042514b6004800109c7123c48942eb851e273a12ec1c3037e0bac036810e84b3132c17642178b3e0f548ac41f7802a02a400080090b52167c33681f7046a26f4266821382561ba20fbc2170426000400a80a90092011c02580a706aa00242cf83d50b2e169412e85310a5a049472b8dbd1cee138c281829303ee09648ac8e831d121f8c5cb452d8012000400a80a9014e011c0248213042e09742968635034a1bda31ec14d0296292231ac5a50b2e0054054804b008e14c41aa800907be06f41ea829303ee2564179923f14ce052c522452d800200540548213042e00240538047009209741aa83df0b3e0f542cb8dbd1b8206a46d9829303ee25641798601247e25ea271ce571b7a000c71c92c11ced097633680150c8616a41e6859f07aa0f6c8ec8921137a06cc3f984cd06c21a84070800f01fe09740928dbd00063a246ee8e3906870d0c1ba8c3884bb06fc0de8aab149a295454785df083a0fcc0ee886510b205240e342178002005405480470c79084e1098001002a02a4023804b08be085c37e8dbc842700540548047009636e40d28ad31cb9000603b8009124e00043648af30002249c00486c91cc6117c73d4001800214b470f805b124e084c731803306aa00240de81c30c6a0054037825d09c636640428e07104a208c164913511f203747d7848720e118d600089270382070c31a8e070deb081402480288c6b249c29680011c3e0d5402d82131cc600cc12e8085104a459489a864109c63bdc10a8047029a370a296c001124e06fc4dd80471b8609740d1852d1c8601646bd452d8002249c1098e63137601247038641008e370c03a803306aa0214412913522ca1fb477b44e38426398c320803306aa06f40e1825d010a21bc41282b7226a476c06e425d824a39ea109c355001206f40e1804b096603748eb82b70592381c10989bb1c3d084e018811100b60214412882322ca23e48d8854f0c0614b474f4001924e01dc00481bd03860004109802b006600c4538825c84270004493821309c620f44dd804b1cad138e493821306aa138c4dd804b008e0124735872d0fbd138e00082130dea0d540e081c309c645d40018e831c2e18d429444e39c26138c02d8d8f023202149bb881a8deb0d5402a80751055084e000835504261bd402a882b80de20ac70b46f58426000437a883d9c2e016c1aa84cb1057364c08c938511c51bd61098633086e00041aa84e326ee1bd402b881b0232021240dc823244623e4485924914011bd66c48e830a53016c48044e380ee1ba474181110cb61cb470b805b0de9084e00089271376011c1098dbd0a5226ec02480750c660d5474184e30cb61cb4482893922ca1fb2294c4cb0232364a109c9271376011c0008dbd06aa249c31980010426209489a91651dee01d44dd80490c661fb2109c9bb008e0124319882b010a084c26584e3a4ea3a0a109c0571b25000649383550002231c02580470092138c09287430a52132c3ef8633105649d48228e0d1b9619740d18ebb1c9a0e2410988b71036458410a4213a4ea0af44568eb71a9a084a415c015037e2414485913522ca488c77b808500b21fb46d58da1258e20f23f6ca930fd91f7e0df8dfb1b72) (q (ReplayFast.packedGroup 6 0x49b620087850b9214624dcc41d137147c68f8804306c138367068cca9ad735ac656524d8e1e4542924cd4f0f96351a66ec6c119b9491e8b28838a47f44fc8a291b2a46304349184b4182f205d45a052318e1e0bc2916c70f24574ad417852258c4a187c3d9509da13a0c3c5cf5221861e2dfa90cd345225a17ac33c87b282b3481c0ac815302024d8c178825500514846158933ca40f082410382eea3ff120c97951f186c2461c11751ed84920bc28f0c7990fd1477e3e3926e8e2b1c5438d862aa3b706140bf80289a9b1f146a64d2585e60bb433a92528d63349465640a381461ac28d9d1b31a11475689091d4a3af157437651d58ba24cc47d686a9014947362e687dd0da23eb2067c5cf07fe033a8dfc47d0e1613328d9cd0b0ff232b28d6c4ed23571b2429b51a789ea16aa8cdc867231b213c0d65141899a120c8a0518786c2194c1b251778bde1c2c23e87dea2c7120c377513180e6064a826c47d099a1c048264bdb865a2f6a5d9cbb32262303a74ac5dd0aca3a528b0c94f0fd1455e2b884390a12162c24e514f85420a9c0339154a27f30c46c19130915722ac2515131860e0bf45e851198c9e449a88ad2ad096a012c8f851138bda079a882d06f1959386e1968e1aa207171c25a51018cee1eba84ecd8317e541c633c87ae9cff218473f50538c9619143a4427f9e023bcc13f8f06a09b1334383862b26d6194425a46cd8dfe1b32090c1211d9d36060608d810051360e6c18e010ba206f43e083fd0222414c369904d03f210a48908faca09b32b4826906f9bba342a829cd8326623802826cd831b8238024bdc5dd12f53aee3888eba98e331c40d8500d8b724032821c18502fe474a80bc5b907da40360a581ca9f5f4cf438d802904aa0bda1a8c3d906a20b327d6c8c725e202927d2c6dd0e9d39761fe82251cb93dce2f791590fb21c4465e4ebb8e2e4d7a75bc3fd0f061b8c3094eb18182457a755c3f90fd93a7e141828704da4212744ce8910cd3a6e1fc91129abf4ca46af862a9d2b13ac4bd4e918bd64d12746c32d07293a2642781ae9b07360c6564e838872430273fc9470fa139de6b391c29ce734cc1428d429cd70ff47354e6f87b20b2a735c2270c8a0d8a733c89110ad397601f82ca907b089c41e4e4d80ce48c2723c14306d1360e6c18d249c7f22444254e39886e142a717c16d0dd938ae08881f89c4f0aac6f5c4251bd5388e06682ca9c3f159488c4e1b83120e6270bc17506f5383e38587509b07360c6844e0d8ae233b268cc5cb1a31382e2f484230f5237d26c1c7f91b05381e2ef919e9c0b034c2e792ac9b0704446c14e01822207ea692cd251a1137fe1ec83689bfb1ea43f94df58e161fca6f5c70f229d379e2008dac9bbb1ff46824dd98dba22b26e9c5e9245d1b3636693069b971e5437987e89b8f08641674dc38dbe0b3a6e0c6dd266136be2f791509b5b1b6c3ee4dab87da1fb26d3c5ef0e161f7a6d0c5f10e1e04348a84d9d8936427a6ccc7c7055e0f926aec0d31ab9365e2118d938bde45626b3c1091acd362620c81dc9b0f042c923410783820cbc88a4101820e04026c1cc871a15033e0ac80ce9b030a8403382a69afb108c6bdc5ef0e1645626bbc56519d935d63c483649ae3054c0ac80289adf1e241b34d6b874e31fa49cc5071271359e081802898f70f641e583df1aad04060808028964b31ec0bb8b249ac70cc43b24817902e00ea5f1c6bd17c5357e24186b29abb173c0e94cbd8f4e32f26adc247020e0bc25abc31706222d5a49bc5970b5224dc25d4d57a24247fc1f24bb3860e0c445d94d55877608641514d51884e451a6a6c33107c9352630d86170f652eee5dd83689a8b089c1674d4180961142698c02303251d863b0862a9a5b17bc3ed4d2981460ad2692c8031a0934762f984290fe534660ae81d299871c643154cbd8f4218aa643c8b703f130e620180d305a12f7e389930697b710841f24bd982fa17740ed4bc387fa086445683688e972e1c3a54bbb87b20b4a5d7c7010e0e18aa5d5c5e909992e5e15582cc970f1c0c384862a935b178c49842e580be0b922c1c65f13590bd62c182f496d709bc9754b6988ba3dca5aac45d202d29563288a54949311f452444e38cb6138a5a8c631271d07de31f81f694f70c1c53d41d98bba0762590c3f321392c661fe92189627016c97d4b11807a4b12451c05f1f5d04de0dc81368f7f1efc451482d837220b2409c1bb1025026e0dd809a8657080c1954a9387ea2a4a579c5e322a12b4e2f1914290570fe44154acf8b824ab2116c65304590af6231926c807700ec15e4acd8c924c4a526c26f20a51ba62f88a4c895f193c257435386a61ba2281c6510a052b160289286955717449a948e9853623a243cc05110f12a96213871904924492549c5bb26d92a3e8b586c9059529c60ad81d294d316dc0a583f90395299e12291ec94cb17948804a558892173c93c47ed8b761fb2526c425021a079a524d04d096d280638680a4937b06247ed497ba336076a4aac3d3078e0b32498c4cd0b261802493c5dd02ee076a489c4171641238e20f8930918f17cc21487d8916f1c2c05248ad87b20f2410c82cc90df0bbc179809d220520f61fe904306c520ae2de81cc8fbf1f7c2664825809e477c98a48238dca1f7240dc5f503f11fb605781cc8fbf01bc8f146fd8d6a) (ReplayFast.packedGroup 6 0x50160118162839b0fd40e65403850a0a0c13b8efaa803007400a80dca7b7191c9ed53ff8a420d929fec40f124d36260718d88a7f7046408a811d1d8d4fe62ce85a709993afe09281231d7d4fde0398458a7eb007400a80d4a7e719ec31553f1809611329f7c57319a135062598d4094eb29d49f681251da524be4978686969f2d3c2254d5f8c560abc6af53ed94ea3f029dcd3b90a6d4fae30b8458a7d3100428c53e785fa2f5a5dbc30706222eda1b1c3d1078e0d8a9f2c00f137a48ba9f1c05b12190366011801901b14f8613182791e054f5e10293d6a7bf174428c4d1987fe3462701c4f11c054ec619893b0a7bb11948604bdb837e2f6a739ce7305060a1c72253c985be4f229edc04b089d4f661f681cca7af082416653d58c9e1bba9e9c6b500012ec61838bb0a7a30b0415f8f8aa79f45ac22491970ca20d9a9e6d3a70e994f2e5318a98a76f4edc55453c98cc646f29e3c5b10b5a32829e2c799194d4f0e46e93ac99330fb41f58ad4951715bc2b48c9894ff29fc54582fb15452d3e0288b4ea7833b140918f0e86a30ff41a845639a06158c67a53bf88024d7c28c53bd86e62dda74fce9f277a09bc1428f00a77b3a7c783826b1e254eee2e684b4a727186c9c953ab840a4eaa9dcd16b06cd4ede2678aac843f087c02953b59366256c17d895693670c4418389b29987330c06e53b3818a00a2701c32f1c054dc630b9370a7631dfc3f753af8ad215cc664500b802e0054087451d8a3a402a6cecd9d21614eb66498bd515262bb29d5c207053d42061fe9080a74f19342244d418c9a3502836c3d1078e0da2824c04106d12b5e1f683eb07de2b5a047c0690086023a5ddc86303b509fe3e1832d20d909c61389049177609a4140827ea09309c4144827304fd2eee77a8275208109c61388bbb04ca09f413f4bbba10a099c7894271a0ae41241388efa96c32d845dd826905023c125ddcef904ea411a5b0d0751e66099c84b4b4f87fa012c0278bba969b0f641e583689507116431084f88aaf155c2644a798ade15cc6624a6395060bec53c4a5d94ba298a540c5b10b5e325253ac119023a3c9a531ca8114ea298c5a74a81975a2d841878a8094bb2d3452e51878c42185c3c44e058dbe38126bac56f193d298e17c82fd14c529861d783a714c133ae1b2875b230e35d2537c5690ade33aa52ed3a714de0c3452e4b4d86220c1c18b8b4c8a7b175429e53a98ad2329a698c01d1a614e9e17d830114b529d618182f914e9473623e80cb22fd417621491cc82d717242f7816b0a5644dc8ce83c70e2e456282dd05b0fc64172969c1b5029e4b4c953539fa28a4e7c68253a58832249a942caab250a4cc29d1c5c9233a1f5a9d0c2530e360bc29cfcc3105fe2fca9cbc1772336249a715c24501fe0bb25a0d3971c552c965a08b24a73b17440b24e17882a385a893c643224d4e6e329878a8f23194c3c853998c9e08ca9cbce01220a47543584e238436388a8eac429037a1f0c20391d4867308c400f861b06714e562f591588ec31d842d5538b878e1f5a8e6c1bf0f8644848e65389864e4a5620a92949abb100c6ae4a718b96100c0668a70a70f074c33382caa3c3105c8f04afd82922bf290ec32724390d361f4834ca70b0134165538383121ba247dc1ff11f608f25fac86502862fd29c0c4f30b554df61248488a6f749d4970537785b20de273bc5ed037a39dc0e784f502820f742d551b98cee46e29bac2452461385e433889519c1341e36f8c3899c30c9c1d28e1699bb185c327914e97eb22341a64bf1874a0d325f1cbe319c22fd435f8d0697c72fc435d8be297e333745f85373880a0f929b7c2cb0d524db632786e6a43b0fcc90e92a6908b10a43e181bf2242211489b53638e3a4cda7d6c3a506f521163698fac8b0b05241f981b525420d2c2c28844a25f44bc59052a187e605249508b20a6a7011c0b045278b1e149a99bc245083e449298dc4f70ec9253620b91e10f3205e44a647798ef231fa989c7c5066e0f92986c0230032035a985c02301ad47862ed91e095fb053457e53058dbe1d4a411c40510454c063b5928ea43b053c90e40d18436034416752ff807e035a97dc6db0a554bde42c81c689130a8424482a4a5eb1d6c3d752f185261d426fec4231bf94bae336862aa5c7173436d92aca22b173436d847d2229211644788449ed709147b552d991c60f64533518d8e1e4d52173d18d10b5028e17380a2a5a7215c42d889f111e4ce2244c04309114b1e15c83c4a58b0b2c960c64f25810e361c682eca5870ccc1f252c1808608c295cd27113714abe32482cea54f0fcc2dc814f03952f6620a8bd8a547014495752a190b6223c1a5529582fa17741bd930b03b54a4e4478866a50f19143c5523f814e12e290ed12f069944fe00c801f011539fe2de83f91cfe20aa84ec2d1059a01249824d83804a006c06b4cc38092011c1b047798f3233e23bac7790c0e1dd2089cf771e1e044c7db41598e26330a09fcd83227e48fc700811103f242740ac81bd08021f04212912115564cc42e888c30efa1e0c08685f10e2a04fc37587b58d5613320accaab0f061df42009331022236b40de84010f82109489085d126c22e1c124869102b20bc40e9921d0f6a087c1515279802a058a93ac01d002a036209fc6e90be211f42d58559027d49be2ef841d03b5)))) (q (q (ReplayFast.packedGroup 6 0x8e63fc8c84828f081403082a50c921f1c3e2862a80c31f141eb87c307ba0a3414b8637072a440403041338a4a1e22030c637008616742d1806900c2157c80992c927f1018631b832104720a5c146826100d2010c1f085a707ba168c1028079011a0444096915f005204cc0a088af00c239d470a8d691b2219740a34061886211746ef8e191c7a35b46ca8061105207fc01b80991e9122be32a925a91330e9c6584637852e0a341eb83dd00ca07441cb86370aa622bc80993f88c6f08e419086371132398422e8e78913311842338e588c6f0a3414b81d10642098447d86590ce618dc70e8e411d323a5c1b9872d05be08f443e88f9254a240c44c4637851a23ec3398239052e074419084670c6d21fe5fb8c3305f632c231bc3e107ae0bbc1ee83971d16386471e8e8506e60b7c60443718c623a1a190c29b051a388414b8637064201a402192c91c4239146f2837107ba0f5c1ca83e105da4fe43e387c50b2a081433988fb0c5639f4732864f20f63a742498c068c6f01a414d828d1c42010c31b887d241621fc4738d9b00be0234088812f222e35ca473c28d052e07441ee83d7072e0f84473487f85360a34710832185be0c8231bc29b051a388414b8e4503a23a941b9866504c2228c11e8d9b05be123e2658ea084730a5c146829b04c20f5c1ee887f11f208e47228e21091e379431b89151d4a0e5c8c794088c6f08e414d826110fe23e414b8e45051a38842478de50f8a1f0c31b8d9b05ba017c451823b23a219641b68da91d4918de14d828d052e08e4a1a826110fe23e47228e210f8e0f842d383e30b3a0f5c2ca820509960bbc750866305be08f431b837323723a9231bcea11cca3a3c2ca85a30c9e194c74e8ea30a5e1404393874d1845123e03083710a9e08ec190d43b1d4108e643f88f9052e0a341309045120a44d411c83210cbe2934247863700c24bbc2a78d8d0996393a31bcdd71b0a37844878df30f8e169c1f1859d0b2a081433b91b911f6193c3298ddb1bd237c431b8dde891f293432f848f1bae361448a8df3121f0dcc11e82df099637b2247c65f25de48a448a8e54864308e41468dd5052e38441ee83d7072a21fc91d804307c20c8433b86731c620bbc714837500d2301417192c91b150c8624780690f8e1f14102862b0ca638b41908e3106ea1d5c3ce853b08b1123e32e8e31064324540d08e1c847309841468297208a241489a82390cb2197c247423984c221fc47c87c50f8608e44878a4d047e20dc16b836d064219dc6d4c55d0f6d0c861b682971b520c846c64da984c221fc47c91d1064236a2487c28d052e09848228905226a0f5c1ee943d072e123c33985a70b3a243c266448f87ba0f5c1468297287a0e5c02187c70f8a16542d1820511f618ac70a8653044238b401d8db1091e04e42a991a0a87b1f1c2d383e30b3a16541028677122a46e447d8e1d0c9e194c70a8e191c4a18dc716423983a20f741eb828d052e0e5c1f0823911cf132c1778321825a239a11cd43d04c20a3414b887f208a241c8e288f904720c845268da906e63632190ce111b1638641308743023a0e9c190423984721f1c3e282051b160b8c714867311f618ac70a864f225638942498e18a87b0f741eb828d052e0e5c639490f88a6243a457c553121d21fe48188af052e0a34130904510fd23ee3e387c5040a195431546378c6e1404249843c90ff0a6c14682970f8e169c1f1859d0b2a0814a1a8e6510fe3a948dc89150c5a193c3298e8f1d3a3a8c280843d092639f243fc29b051a0a5ca1a8e650862388472282610f8e1f141eb83dd040a1e543328373072e463c315862d0c9e194c74e8ea30eae23ec750887f28770b742658d9a90ff38841b9866500d2098411e887f115250de3ce853b202523ee16f86a311f5463e710837307c20f5c339918ea86b388472287c707c2169c3e283e30b3a0f5c2ca83dd040a19548dc862b1d4a0e5c3398373231f0bbc75082df180941163e387c5040a251432a862b0ce650ca4a2c9451c2238d432f9435208925163e387c5040a251431586590ce650dc8c78e6c928b193c32994390cbe38947168739128950e641d8cc71d5950de3a09044a86b1d0c71e5433a31e229c74249b58c6618c473844e7892618e44da84e6a8630b048d8400d80be09bc16e800c9edf0b047b7542f8ca24432a16c6690cea0a8a345c65f0d15003632f800c871b0f641c6542b82960b9c806542982ea467c1d2919aa2e311f48b851b78c8246da933c02d04da499a466c05b04da0212419c49b006e20cc4665427833a40c2a12c3452191508e00190b528430d247f250a9a1521f2c852426584ca3c0a66acbe90d823352a0fc5bf0a5e16662cc8600a36f46dc221425b80ce096a93cc01f24f1507686987cb219d506e79a87cb1e712d7635f8b5ca83323742fd52618b5a17549309350a82f17140e9510d8b7e15d488654159d3649c40ed5413964249c44935411884e44b2983c6d1260d503e37087810a31377603692ce97bf1ffc6ee4b5584de2d520fbc2b317bd00e601c81f6830f0fcc0c35211820a484298dc337263550361ef80010d6a0f3416852078062000a437d20710dd039e02e80e681e301ac07848998cb6226299fc073267d502e13d8263211d4c4e0e09312907b191441e54098aa64fdaa02d40501b9501e78e845d1e65) (ReplayFast.packedGroup 6 0x376a02cce651bca0494019849300b20392296c7370d12241489a84c71b76065c6ed450580ea098427f85051c8a38d47298db70e6e24e2282c1250e7a1414467890b10763612282c4e10926068c6dd44ff8b2a168c09c802923420f842d3855323d61e4c0818faa898f00cc8bc42bd8136081415e84bf8caa12ba15ec2bd091e11ec04d828b04c212fc32782230442392c7348ead2872241489a83290076067427d8dc923ce37a225fc09b040a12be3e387c527e50af604d828f0f8e1f141028e9d0cf60af2247c47b01360a2c14787c70f8a081432c88fb091e12bc15e8e9c895f098404d828f051611ec32c88fb040a123c257838b0f8e1f1432e8147057b193c31541479c9602dc756868f120a44d415e819d1d26051c6f444af8e86026c14787c51d3a1ccc32793911d41123e39e848f071738d4732865d1cea06746ed855d0715123e3018033092646d445988a5024a138223dc09b051e018413087c70b4e1f142ca82051a8619ec47d862b1a6e18b43278653043a08846a38d4f0e721a3c48292df226a34ec25a8493087a11ec92486c288f71f04673876f0d722ef21fdc6b7000e4a3a1c9c52327fd051e2aa814687171f143e1867907261eda0a3c7c50f8619e43d6409b80c209840a3848f013634bc1c58e1501df11940778e1d09ca38b41bd8e3116a22414485913524460ca427d83fa86f71f143e1837a81df11943e385a707c616742ca820508f638c48dc864f0ca63894716873901de0af223dc4650c6600cc3e287c10cba4e3c49d89051b6244d41ac8329247a13ec3c88e2c87f700cc01d8db1009a0d6404a81670272375402c81cf010a047c6b0438b80c2026c6978147091e098470c823d91f619cc714872d0b3a081432a85950f8e169c1f191b91c6211ac09284e51c5a45ac5a88487242e241a04dc26100c2123c32f809b028e0fec48188f9149a347c11e890509ca353c318838b1a7e11ec2338d3a88f7353c1b6847b1aa61d5c69f913503fe1f1c3e285950f82168c10284af11f618ac69b852f0c9e10c42808d47251e33cc35b843c895f0f841eb867305de352c16f8c1888f71f143e191008717123c030809b028e098432f83fb120623e45268d1f047a0e2c6a992291a4e154c26583e107ae1f0c1778d4b05be30dc3cc8c2c847b08f416f8c22871711ec1b6838b2402349a23dc7c304b90fee04d8061028e123c32f826107f61a1c31884e51a9d11e669d84671a7d0fee3a18d3a86f719dc0b8c5510f59026e04d88f912062204911887b226a123c32f814704c21f143e081710df60b6647d82d906e211ac453417189ca05c2194c63308ca49fa16cc2d908d6131a16cc67324823a120b8c9b502e211ac2328e5882e3197c34481710e8639620b8c65f0d12016c0198a47010a1364480811902e1026e02d848f04c2026c23581bb949a153c0b8ce850996365204dc1470f8a1f0437d826100b6123c2a78a4d02e2026c75c84cb1b4905c602d8261091e12bc2a78a4d1cda132c6c8409b80b609840a3848f095e18dc485922324ce241489a92df121226d429682d9149a197c41b841303fe0e843dc84310066291c93f803b0a0a13fc91e88cd03760494185830705fa026c94783290eae1da43b686c506f611ec4088171105a12fa1bdc81309460f1446583fb026f21840e4409b84c2051c24784af0c6e242c9118033119a04944829135247a016c4da927f09fe141401d8a470862499c495852d05b2153c526865f106e07fc1d0861108f21efc40986b50d6e225c3b9832706f648a40d6884b013604dc408437b841a123c2968261028e0b641d0865f00b620dc209890b244600cc46683270b0a0bf4670837b02da05e41f085a7079e0f5c2ca87c1040a2fec5848b491a02086c73b82d09027214c409882703591efe23c88ab0f7d18de4da82610d1513963e287c10df512be02d848f0cbe051c130854f0c6e3a143a18125095e0d6c1ac8eb91b9a18c401782c58d120b1446644af80b6153c32a87c70b4e0f8c2ce8595040a12bc8dc8ebc895f016c2a78a4d1b461f143e092291bda01bc2578d7924ce488c4858b5109c912be02d84af013a3aa48ba85830272242c6e69223005e021237dc35b273513969cd8eb8891f21e40a3829900c2350c710805b04c239f40928dd7091e198c16f854f0e6646f443e88a5254a13943ff86fa9baf051c14c8e211cfa1f1c1f087c507ae165410282ed1b364fe416e867311f618ac732864f1d3a41ec2498c1c90f3051c14c80611a8621e47328da988be39f243cc8791b51371639384fc90f345ac92c88fb028e0a6471080611a8609842ca85a31b1a19cc43c835b07660d642998553032215ec0f08af29b53051c14c8e2100c2350c1308de51b1a21e41ac81971b89363615b88fb00b619cc7508d8d1ae60b2474e8e7d0e4e049427e4d8d91f619cc75082b700b6047c27e87331cf936160d18dc49ab308143248d158f8e1f149754c238996352a0ddc1b9037634540ff8814981311ac72c4c07805a00bc6ac482991f619543e385a707c616742ca8205237219cc4148ebd0e4602da414c8fb0ce610dc6038ea91c5218bc02d88f708da20a445781a31b99301e39181a91d2622bc0d18dc8980b126c8da490f8a421e22473c19d1bbd20a67308e970c6f19cc47d432188ba34ea0a3c061054a19b40a342979906)) (q (ReplayFast.packedGroup 6 0x18ac3298ead040639a40198d591d3a001c04d8059027a08a46cf81250e86015c042922312162d4405b9251028d08be1168d591d3a080c003805907c20f5c379872b045e38944ac82290e9a0bcc09280ff14d508be1168e691ab23a743198203013614a2116c22f1ab2080c00380e5013601643e28205139e193c25884bf265212bc339822d092a35cc6bc8d610c6614a2116c2050c9e12bc6ac8203013639941168e1500b623f201dc2df007508be072809b00b22e14114cd59040603943e28205050e09b474e8e21096212fc33d93288407356400380e500b2081410182290376351c69b89cf0c9e12c41398d1b095e1c8432d822f1a5d09ce00380e500b21f1c3e28205139e193c25884af0c561c8432c86731af238a4117c26f16d108b63e387c5040a39a4736864f045719cc31542298406001c072809b00b21f1c1f087c507ae081474e8e65139e193c6b984af0c56125471086731d420bbc16f8c16840706ec10186b5000e039404d80591a86352c69b8737092608a48338907114a08ac6978b550996347a115c13d1a3e047427042299a86197c32e8d2f1aa601d49228e730ea62e2a101c007040634dc24984311a86196c31787250de61ad4072809b00b20f841eb87c107ba168c0ff88330e9a306c68d8b8b19ca08ac17780491ce601bc98c924510de13940a08d531a9e0d64194876f189d080e00387250de61ad4072809b00b2010c101874d0452124c65f422b97161bcc1f083d705e6256460d82e3096908a631780690e4a1bcc1f083d7045249541798d9112b2003470a42298d6a0f841e782d11ad2125c1618be48407001c39286b51cca124c37980e501361d3465f420186b208aa0ffc2d705be25646974171a392233201dc26d023e016c9194007813601643e383e10f8a0f5c3e0820501ca356473e822d000e3a0432786e7265212bc3398e1905de3a1413782df16c5001e11682b71cb2356473e86330862026c02c87c70b4e0f8c2ce8595040a1ad41178e87040238f40038e850d461c8c32d84e3120a240c96f86c50e9a0a144d7880d0eae1dac7458b6f044e46e2003cd591cfa1ce411682050f8a1f1c339862b0452089c6ac8e7d040238f4142822f1d0e0adc72c809b00b21a3c4828903226a00ec6df80070cbe197470c8e8b12b201d416a82d71bbe46bc0ce81110a7234ea003ce871cb244d401d8dbf1cfa18cc21885950f82168c0ff81711cf214bc91e8501000e10f45ca8b6d0d6e4c020ffce3d1cfa3a1c72c863308621f04745875704064ad470c81ff11ee0dcc406912b0d6e2de2101c3d707ba0e5c1cc807509fd08066ac8e7d045e3a1c11682b71cb218cc68b809b00b21ee41398e19256a01d41b683891d161d5c32e82011d0a1ce43428903247650da100c65d0eae18cc21886a30e46138c8fe890512061f9c3f292df226a4a3c91d82bd0d8a080400382030f3a123424c87cf113a3bda139c22f1d0e396407282731ab239f4319809b0512241489a848f1ada1ce4006837f1b290a2632f83fa84e7356473e865f0c66026c6df8505007508be6ac8e7d013601643e385a707c616742ca82050ca612bc8dc84e51d1638641eb83dd1c7a0e5c139837316e508b672c8d591cfa18cc072809b00b20f3c3e083dd040a08bc6b684bf1d02126c2479135120a0dec74386530cce0a241168eb5095e2e345a991f11c321af42c18d3a897f1f1c3e093d486f73964319849b091e44d448287cb097e0dec745865d07f512fe3b38e590b2a1f042d18e790a5e140466c422f9ab239f472c809b00b2273c02491fb1d0208bc19d86531d0e12fc1ac8dbf0e6a155225fcd591cfa0164024822f0ca63a1c4e78e810f8212fc3e58ba682e31f143e181708aab18cc01d8817226a18348f94505a26a24141fd44bf850a38f2144c65300b208bc11680431c7a0a2469d44b59b3609bc6c544b18f8e1f049b6448f806e301223dc4eb09624d421fdc7350d090ca631987570d0a241489a892b06523bdc21e877107f6351a1b8c04d2531039602c85a70b2a12dc4e784b48137026c0dd80e486430b7c5b341bb80b2485204dc09b1ab206ec73282219ab2081432a84af1c420164562826d1b1906ee04d846b08da08840dd82751cb2081432a84af1c3106ee1028e590caa23ec25786731c323a1447d86592482016c48188f903750af635187230d8d088604d87c70b4e0f8c2ce8595040a18b434084af2372386472c805907ae0f74951925906e20d6c29083971c824ef474c40e58136356402c8d431a6e2b148b580e50d0218bc33f8d470dbe2e82072c205013634dc32a84af1a5e23ec3398d4b0b3a16543e385a707c646e46a98d591a8634ec92c84fb11f6196402c92a30676119c3958d3f0a42353c3ab877712562414137868680c3352c69783e107ae0bbc13780608137026c22e846500b2485469d409b80b235646d492151a85018616f8b5e80b3018404d828f00b219ec47d80e5044236a46a1422188ca0c82072cd371812399202cc205013612bc11082230ca6193c03a82bd01ca016423d828b051e098424788e71c79123e73e8e871d0213fc39c8dbf0d1e44a401d42bd81ca016472c40e58136081425f40598136081402c8653095d016623d809b05160a3c1308205091e0af433d84af11f618b411182210a0a016439b8689120a44d42638e35033a) (q (ReplayFast.packedGroup 6 0x194c165410585560304082933c8eef17ac3ed4773a336076a3b8c4010fad1db62f285c30fb2129c8ac43298b72053c194476b82ee3a523b4c7170e2218aa018c03104ce016c40588368eaf19ac3b1862a8e6f2d044b2473584da153a253c671094e44da115c6a904551cae2ec8bbb0bf51c962f784830e221332391c7b304fe1eb237dc04b1a821144363c6510a311b0e026928a8d73459475946b7808a112a12bd20d0732095a075c11d01d51a8e046804103a51a3e003827b050e34aa345c7c50f821944487447988f211ac2368e788aab155474044e5800e0f841e782cb0d921392344c26304f234ba342c1150cb504ce00387c5079e1f041ee864502664a1a340c6170f5914be27685750a5d12ae0e985310a66012c32884ab089919fe0a581c88cf30f641e583608cb709ec15f88188cb302fc9d9406196e20eac5c1405980c20162329c64f272105ee0bd80a88c7f0064901463999d21ffc64946378c6e18e47c384931f0518e624b849b218118de86f8f91092a433a319c8d5118918c62128f928c5f1494555460d88464562305c0c70595180e1fa900c8b4f1074493459d9266161613b827b04c642122c1c0ff05e1155600382c1000513961f084e48a734f84001452d84f2098c13d8f068a5341041368ef48a1b22dc0f842f589d6052c17a888a826704cc1b04505825602a227fc0cb22b5139600382cc89c7001c1f083cf059913860d18fd487f716cc1fd44c787da50aa25fd419254d12d6806814b18e112c645f88f4891f15a41cb93fc891b101489b443d829a50a21fdc5fb11ba061a1cbc8630bf50e2e20c941286ff05240d6437b8a4a074a1b9c6db26610dc620286dd0c250cf620290fe86534a9c91a850c86474ff40bb919a8643032468c42d98dba2e5a16ac5cf0192074a162c40703a50af67b0901f092a408215dc8ad16310a262e192b6850b16eca0942738b863dc211ec27b04c6425a117c63b286108b62e182298bc21802110d24701d5080e15f8f90840317ac2d541ff807a46da0ddc12f1f0505c61fe82191bfe44720a3c32d07fa4c8a078c0af1e8903be42d88d50a15026e09782bb1f0d023e30b861f0dd50216451860b0d8d01860a68149159101665b6814b158500be1618dc4805b18fc15f8755238d003689b93310b8607d2003c0070caa00340178e79005a38f402c84fb237606a469d4059801a01646ac8e7c80b300340168e3d005e39e402c80610cce069c6df4061801a00b471e800711f6196404d8e8700c20a146634061801a001c47d805925460cec7438631120a24ac3bb87570cee3a2a02bc73511fd00be0068057005e3a1a02bc0070caa1f143e0890e805f00b4003805925460f3c1ee8767115e0d92016c00d00b2001c951835b1d0e00bc47d802d0cf23a2c31887570f8e1f1432a91cf1d0a19bc32c833b158a026c3e187290fc61a14482892b0eee13ec19e91bb246e34ec1438ba4805f001c47d802d0cde00ba016c00d000e23ec02c8ac5005a39f4334916b253a1a72016c02d001a01640038e8b25460d6c74387571c320cec04d863104de1a2c482892b0eee13ec92c402f801a39f2016c0070cee23ea006c1bb000e015c1108205000e19542578057005a0a1c11e800711f61d0c02c92a300ae081432a84af050e04942ce85950f8e169c1f191b9005a0d6c00686590136016c01780852446242c16c405780b2001c0068ac5056e23ec32a809b040a351c4e78d59095e19cc68d8d431a5e1d0c6a5812304de07fc8d7402d800e23ec32a80590f8e169c1f1859d07ae16541ee8205005a34cc6ac84af237219cc6a18d2f072e354c1b98060805b001c47d867b005900ee0e281f4805b001c1108125001a016433e8e73011e273c33e8125000e23ec32c8059158a0adc32a805101361f1c2d383e30b3a0f5c2ca83dd040a46e433983970e86015c01680ef1c9e00ec70840ef81de38a4a1991af120e0b8c8e28d8b064606740d18a61035237546d88e1d0aa603c2077c05b121a13f475e408f80b2001c56282b711f6392c71286731052016c27e8ea8805f19f4003865501360164017802d139e02dc6e4890d06e2392a016c0070caa026c02c802d180e0dc402b400d800e23ec32a8059040a1ad40068d59011e350c39b8d4307c20f5c25786731a5e1d346a582ef04de0c82047c059000e2b1435a83e1079e0b4402c8007158a023c065916a81cb135c67140579ae635846bf93e31ac900ce02d826d1b89003635a800711f60164562809b0b4e16548b584bb01963564339874d024a1cf45534007840a0034257862d00ae35641018007013603947328033092646d4092873d22cd039602c80570406001c072809b0f821f0c077849300661cdc1438125171e2e343fb84e681df001c02b8737040a0034257862d00b2256416b8d590406026c143812501de38d41c58689120e471492f40ef800e080c092828700ae1cdc102800d095e18b402c895905ae4ad404d9319071239d432e91af0a5a0adc100400d80ae356410180070136051c39b862f01de3854006805b1b2224042658e6c81df001c02b809b040635640a38737098e44d44828583050e03bc4a241479cca38840198639092604940b891b480af35641018007013608b47348e9d006618cc02b8e2504ea197c09287430589015e11682050f8a1f1c1178ea90ce6) (ReplayFast.packedGroup 6 0xa041348f08948f10043c74a2983de009a480c9f5120228a201ac099006928fe311861d0d2928ee3e184232241243648689f490a7214c4fa4a378e1636ba518c4250c15288610e8b96942f16fc95b4a0f848e042c17849fb8ea21aa43a949f1854a010c150401380ba026400949e986664d0a4f2c22f05821d524f0c4df245d039e073886c93bb13bc8b849dba3064ada4ecc5e703e127560e888c693a717244db49c1880e4f7a4dbc6450c8614aa0c9c019002a064a4dac04325f926ce0e09321281926be95184b8934b2e9c5c1880317411e4620f82ab05da09443e084050f224c840e092c28f2310143e0841f055650348c08790931f3f9c0cb8f108cff16e433f46c3800e1b0a1c6c3d107191cd620f8e2a80b7016c39a475784161d5a4c3c747224d14be2df852e92fb0a44973496d8b9a503a4b4c64523dd0f861e983e0895f081c2574965800e37da4adc0071a5525160038e0892770fd49694939819a3602494c6231f5d24762019386921f109c90c490b8bd24502483d3a7169d240e5d78d5e919b190c66e483d8c8620f2422c4051089232e2118f7287c30f8463d47cf8bd646543e787b6916717ac3db87d8915f0cd43b246678cce0b3a44ec5e924991c76120871d0f9e32f244bc2ab1a0d0b6620282d890f3032c6e1483392b60c1c18489688c171f049b940b98806182a01ac035017246c239bc207040a14a6294826304f23c021a6c3a3064e0d3216cc6dd27ad0b4e20282d881ab21e445984051066044410482050e6e1b74169933101a921e64598405120e044441981f88e6f21e4088873690f324744fd87fb13e120ce4199309116520ce4fa883310f2225c213878a912f27d418e830713a521be1ae83b8906727d44199309112e0f1c088886e912f20cc98481110f8224a4890811103e210944d9487d82923d52419c111004b006c0128833115e232c06b483384120814457840505951e2e51f87fd14610e2e1f685bb0395009e1c588970f16009c4198852804f187400d80270c5208140b18d6e8f17225c1c5878b10fa02d4429478b8c3a006c01386290f16058488688cd113923d69a08600912f0e2c42980b507720e2c42980b50036009c48188a502c623d444b83ba9207187431488a50f1123fe311862911fb1fac9a48d7a8717263c4298a3b071622dc486438b921a218c2de8209040a28844d289d527fa0e2c43289e110b220ac05382fb2236271244ec89d1fd923d6105820525790ca6275832890270ecc409486f91fe4ed2429c853147d20ce2df85751ee10d5e1348d2e83c724ec44b81ef1452225c1ab88330c3a18a43c581e3077221e4211890f13e90d5e4fa893b112e07bc1ab89028c4f17648cf4357938a081c102893b03c620cc1ab889706ba17440e9812f054604ac0f482d50c4e187499886eb11fa21ba44bc93b1066078c00d8021004e009448589f5138a263c44b83b306ba0d5c3c289e9142e052c18982fb146227546d688f501ba283c4d2818d016605d47a7489793ea0e841dc8939131e27840a489f5041226940fa840f128a288418982fb28260c8c51889d50b76158450788e30256225a485c9f5138a28ec402890b1451241e0df890692af05d4a1549458c3a18a4452878e927722cc4b64833906627d445989c512da24e647a886e9267173497d483393ea22cc0f189c512da20cc4858a3b0b86081c10482050a561f5c1e3840107720c4c17d8a3113aa238c177812d0e8e0a8a452c5751149242e48587f9147e218c4374833945207d4555883292574bdc42648f5840e082421288f4923b201c3ff8a36921f1ffc51f490d9476242e4018a30920f1f0c2149120920720cc5144901900e28c2459c90113e9227644e88b313b9240618889c4906f20dc51448ff840e082448e47af8036008404641e3938a4eac00d8021011a04b410382090f5e27d447f81e305da21ba47fd3ab00360084046812d0412009c0c688e310df0bec4ea47afa756006c010808d025a04bc3d7886f13e90b162e882c491fb081c10482f105da1d1c1e3800c90df081c1cd8209040a27a41d382fb11fa27540ba82ed084a26923d7d3ab00360084046812d025e1ebc43787a913ea28fc2f487ff0ff228a451d85c30aa218023d7c6230c521ebc37689f5040a26944f483a702ea23f680782bf1ec122be47e88af12ae0c4c4b448fd92ba27c418a89b690fb21f44ec83ab13c923ee2899296919b28ec46689e091ef09bc77d48f581f60bb2473d04704de41d2467d059057e3dea466c76f142d232e372840527ad22ce0a48986915f0c4418e89c091571e6494a48a78f3220b2452c5bf045122760a5814d12f9035600d802501aa208c6c148978b86450c36d931690fb0e941d389da90f306f43e08407224121be31182070c52082c1ca839b08461eb2431c5e52695214e3fc8a3a90771ea4120483793ea20ce4028a3a905b0c9c7d6482987464e22359c6cb105245642c7859b226e0f2c3594829878e0f4c89b85930d65209e65e918a90331e943bb481787464872409c24522f920469fd8ebf1da2047c7a6480d901a3bac81081a31fa520364068edf033a3f92406c199032e3c3a405c01d002a035a3f3c2e71d351f963728c388f9f0acc98347bf8b6a455a3dcc64522791ede3d2879f0c551e762ec8d888ca70aac32947918556451c329c2ed223e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c651180f117290f9e0778a11093a127c2b08a0712de163451e86db261236b499889c707ce10044c880ad13c60eac0a48081125606c22c6c58d093a1fe45b6458d893a170424f85610b1a15d45b981bd08fa136451e85d308a64c443e287c70c3a081483d86470e91174e38587f91481163624f856114462e544d344d988fa170436d92e3277614ac0259110893f03bc4ed85e72286284224ec96f063a28ca238c6e9021a2bcc38d940915a50e2e42a88c081df275c077838b0b8a3dc21c5c38b0b7e287a1c5c4d90716280c50a857117490e2e07789d70bca18042e2838b114a286445c8b72871703bc4eb85e50e161fac498867724ed03be4eb8a1701dd03c62b58a2281df03bc23889d7090e10c421a843303d607b41c589530b6a2ebc07884d301022eec45d88b111a6127424f85090a161ad40588767028605344bc897f1786241c0498f1c88e303bc4eb847103d607b42b88a0b13b2170c3fc8a0888e303bc1c5c9ff03d607b44c480f112c503be07787bd082211c42e9899f0bbe0e2c4b58962871706dc21a843303de26242dd888b0b1a215c0cd838a92d727fc4eb80f101aa26222e9ca250ba522e62b88a068ba722e42ef85d30ae2260a45cc5711339174e1f681b50b6a1ef421a84331116215c806447181de10443de84d90ba628544d185df174a10c42da8435086606dc44588d10a1622e450181ef0b1a065c4b584d308e1174e07789d70ba6267c4df898913fe07bc4b184d312c627fc21890c1170e020479349bf8bbe06dc3de8435086616ec4458857152626fc98487f91435287638789ac8ba716d407789d7134e2dcc2e987f9147903be50e8a25132a03bc2b88a0a944b171450fc9d7256d174e2e281b7086210d4219840715561d9c52a85091cbe234444585d30c01275e2b08b6713ae287c5128b69172a26aa5b4ca1f16ce2e144eb8b67143e2894505856101e225d45ca81ed1355287e4eb856114462e5450f88b7134d287e26c856113ae287c5018b69131a03c44b581ed172a268a078c4d301e12eee218808108e12da60e289d70ac2288c5ca8b6893af2d9c5208bbd0bc24d2c5dd896f060e275a5f2caab2662192c36587b70fd52ef626c8a32977715d450c8bbb03de26425ddc56101dd2dce5b98990974b2eec4c64b6f8896112400a93ea92a72dbc4a94b67974a2d9a5ddc0ef14292ebe077898296cf269c50381ed12de134c0788b66974b1ef42b085df0ff22e9450c8575172a288a5d2c1b70ac213642188435086616d4445885711a214243b38a33147a4c2455589c71526264226cc7fd09b12e1e02292e489b3200c51e8a4109b2101c5c5830913ad136626c8991170e15845ca8a230aea2dca5cac5dd0a2246649fe44d989b2269c0f581ed063a254a26cc9a709b207b44b74b8790061ff45c38a40971f02cc7a28a92970f17941398a090c0216fc50d8571170d2e2e213876c970f264c0778a1a970b07ac4ca4b798b86180226cc4d901e127664ec860096e72864077c431086a03ba5b7c431086a258c077c5b9029603bc80b4b6d916e29025b4c9a716cf07ac4c84847908e236c29f4b63917e12925afc4070ed903c621884331b5616ec078458d836e10d4219858d10d6076a288c43502ee14fa287c50f0b021442018c37700612d560e7938502cd2d462f78df491cf46cc4738b4f900a1ffc68948e7a3662d3c65b423d847a239a080c10103cd2d3e3fb8cb895eb0cb498e836907664ba237ac2ab07920ccc16686f5223d20b65908e671059211e2198435108d2b7e1d283a718892b2603789109587170c28c4a3f98b233b43b78d089477011c985816294531c2c7d249f5884e44924e5c9cb0292053457a49cb95be052c624423b85ba017c11d49b5851a26d23c8c64b0d56081200dc01b0f2126ce00d89b29167006c45947cf80361f3a38ec01b0e39209e00d88268457006c115476980361da23dbc01b0f6d129e00d84a68edb006c3b64659803619624e2c01b1a29240e00d89029363006c9df476180361d824aec01b274524e600d8d70921b006c9ce416b803605aa485c01b2371240600d91da8e2b006c38a41598036056247fc01b1d75232e00d904c90a7006c485483780362eba419c01b12711f5600d88ca8f5f006c6c3478b8036359a080c01b02011d2e00d8cbc8e6f006c995469780364ca2315c01b170d18a600d874a8303006c0c0462380364d8230ec01b26d50b6600d935e84d7006c8a5420b80364c82104c01b2471081e00d919c82cb006c0b24205803618aa014c01b0051078e94187d6804f0f243ea8764804b04bc165401b93ea009c00d802504c2188c30e82070412081434b859d077a0eec3c5840104fe272c9bf402780360b644e28025061a27d2010c26b04ee3bca00dc1e3106e27d4012826100360084013842f0e6e07bc04541e3804a0984429890d077602d447f40d58b8a4ada012c9b103c6082c3e080d505b2101448093d70d6a00048908629084e00940f7883312b900964d881e30416101416c820504120b2c1038025025e28fc15146298f1627d2105c83710a624344fa85e51362078c1048205004e28a40de84030b8a4f5c1658601039e1ebc51d85e50c46187410382090c52082c102829f05460ee43a383690fb61e242ba8722954f147c2bc4a6b816a0eea530d34f14c242641338f3a94c3) (ReplayFast.packedGroup 6 0x236e2b788da944b28945508a31900e2ad2514ca29145f201c4028d0c8fef1fdc40387ff100a3442516c717103128965128a27228a28ae658830b182528a66588801196d1fde51487f70ff632ca514ccb5100232ea513ccb90ff632c2512c81b100a1ffc40385f503f634348ea8d0e94470294463879f0ed1287e6338c650872318a50dc5eb2695286690287f0942f0abc3664a158f6e1dda509c41108162caa4d8c5cd136128460ac87ce8b6316c42d98aee941b49641674a0b880a164427987d7137e44da504c6490d29281e1558a309407324c0578aec93ff01144a049d993b22aba4fec4c1262127e60e091a693ef0abc168458d840e16324f9c337268527be369868d1381279e4f38adf18d9267e4cf8b3e81cb137407249ed863a27ae1838c3293cf2b7c1d58c3a93c70e9c64149df827a275a4edcc45196e1dbc64f49d9956e1dbc54849d7865a0e7a412c47d262112ee25b882509750406212810093230aac4c849cd80820b124e3c4f30ec926462018e22818303044c849bf8dc61e3a4d5c6dd223d26a62b78cf4934f0ccc30549a3999e10e467949a185560b2a4cfc76f1639240e34b8a21120526765a48801168d266e55c87f7156d265e55684d51569265600f801502cd25c63838750896329bc67c40ef994e03bc4b884b126122ac41888bee92f319ac3a8497199f6329c4bc87fd12e1264e1d987b093031ff4681497992f22ac2465c01f08b112c62588cf8908711f48d488ca896326040fd80ef1562329c3ff8971108512862d7856d087217ec25884a09087174419e884293230334014498d866600a24c5d145181926260a681ac930b1b8c3698204930747540fc498195622d044c08907920e201c3ff8cfe930307e40fd91d501dd25fe20f933492f325e4606831d185525e6183830b194924c6070893084531f0c2f989dd045125de2138d7a81df03bc6804975812609c24b8d1451a0525b63e2918081df03bc653914512dd03be4b68ca6802703bc009481581de20524b7c7f91a0525b66168307156125ae4018cfa9087210c5f749678a2645c24b1cacf262a456a421c2fd1859049e421812692bf10540ba814b2829254e86f93a7218124ae21091c31202410c2428eb0920f32a43fd8ca48e47353439148f3a4e2061a46dc1750e5523460ba8c7c8deb1a5c37a48c190ca219c417889526ed1db6202876c9177385c8cf48b9884a45223f2c2ab0fc914262f583c7079a45649b488b28a0717ac27685c90f8214ac89b8781078e0f34459936722b1127e202882308924e9c32886128867194422440ef93ee03bc28185090ffe35ec52044318b92081c29540ef8a06142439083c713ee201451e849f142203bc2678a0681df140c3ff8a41100a28f407785b3086210cc5148b8f138d22865b1885c90d7372c2af48478c461d3a3f9d38b1af51bee21187a10fe51ace2798d628a7b1f0c8ac8217078e05942d586ab226d0f0e37f86b284531114223876907864542077c0ef045228aa0e9c403018e074a0c0c5ed0302079a114c991045214f442345d38c8a190c4e0453d845214f42e98569147a290437d8a22908f15bc50c4785837a4bcc22a848504d508a611485d30a051c7627685cb0f0a49b40ae91ab1a3108a611485028b1b0b142e891ad138108a64c8858d045228f452089f7100e2f9451946fb8a124cc455586cb040e179e3828818845308a4511458d8a0614f640289f68a2310a43d48e1a8a1327dc4038a32886b0b540fc42299322140c21a822887870f0c8b8449f9b5a28ca114c503045205dc07781f90222266c4028509135108a624f8503132203bc114811103f210d64fb8805100e1ffc21a91d5148110d651a88b7148508a61148991086a142629e87ff134e07a48ea8974886b10d4402853c886b26a40f48970878713c43c54229886a175429f88e110d606dc5ca81db17b20f0c11485af0b6226044f681db083249bc52089f913ce27344f5840712da1c72281c0ef1455127e07785110a12179c4c589a1093e140c51680ef0ff227ba281c4fb0b1a114620385d10df60b14027850308a219344e0449f81de14442f389a11316142427d853b108e127c2da85b7141a28b42c6c0ef03d2259c1b98b40893f03bc2188435093e2344285814d0b19211e07784310aee396a38dc0692025179e28485d38ffe27da29ec5e7133514262888509132a03bc4c585ad0baa14444bb8431086a231c3ca853d11b6207446988f30a1617ec0a6897f0e36264c200905d130a13542e9471b81de262c40085d3916e2632284c0ef0a1228f42e98a2f100a27f22e9c5d301de2684402899a8ba7174c4008805116e27ca2f3c1e912bd174e07788b7144e200c4f7458d93be03bc09f81e912cd08de11b837c8a1310c421a858d0baa16b42e989ab0bce14243b38aaa8bcf234c47885fb0bce284c1b98a39100e27f22f3c4d703d225d22e9c5ad0baa10c421a8aab266247543b3864b0a12234446c853f02f21f544cb458d81de28bc8ea89a08a2303bc21a8433036e2e542ee81770a22238440e886b03b60f0c45085ad13dd127e21a84330f7a176c445449d88aa0232077c0ef13ed0f9e0cd8edc845310d442340f188fa17048a28a371b4e402c8ad8a49089d03be077856107ce281c0f681ef134e03c44528b7281df0f9c0778a110b82281c0f689a70452)) (q (ReplayFast.packedGroup 6 0x3a443ec86b10e261c644864b519a3633fc2ec8b510ffe16bc9f785fb1a3f133c6684b518bb216bc5a885738ae617ea68dca2719fe23bc885841b0bb2467c68d87ff19ba321268dc8ef221617648cf8c6d19ba106a12ac25505e1345e15580b89a2b03fc91548e3848a3d9c4714d118ba24cc40478508931b03cc07b898c84a3001c1284bdf818e26aa513c5f5144e2f7c4038d0e99ff2d2c3ff8b329033206457843ad81fe4632030c061075a47e25d7c5d9175d339607f922c99c303fc3878ce125e20bc2670c70f1835006e00d812b1355337607f870f26aa306a66ccbbb198f114c2844cbd9526133ca0c4c6f906e1d3a5ebc3f509692ebe2b7843c9467133c5194a7b816202bc56a4a0b8db235124cbc12d10a512fe25f82e305be3eca2fbd401026112fe84982dd1f8d106e20d85f7097e1efa2d0c4ed14150396072899689571684255441b890e106a185c30b022229ea595c73d165528e61f98a38845306fc11449dd87fa4c9a453c7c513b9105e20b88a68d6328a43584a13881e284a4d5c40513552a0615588e29027107c40944ab8b2612aa51ec56924c124a63d7892890670b2441948a782f2229a247c5dd091d10fe330843e921b101c48649a9818e0b1225fc41b0bea26a425f86389353106c2fb88dd900e338a20dc41b09aa133c2fb85f50ffe20146688ccf199a12fe45b84be91b70f0c200850905b2164430986d50c461edc6b147bf900a339a2fbc5f719251e1651485f50e3b22dc47345f7883615ce2678c8a8a13100416c87d6883714242b98805186a15cc3ff8509186e15cc4038509083617d425f8c328ae7304c284c41b0bea1c7428488e70a1220145a480b5081a20146738c830b5e05d43958573199d142640387ff0a122d2c40387ff0c72343c3c285c9067a17da3c2c5af0ffe176467a89a90bf623c442c88b111a6405c5858aab26621d9c35a87bf19a114263c2840d11b613b42e4850311ba0f0c36a8509147a18844ae48dd816a338c64085af02ea1cac2b98ccc91b717d43c280b5081a2ebc25f8c8111b633ba3c2c5f5097e2d1a38ec71d1502106c2fa8b3311ce106405a8c6d02ea2d44395471d88361e1438e8639234623745a8c5731915237699886b515561d9c2d785d90bf623c445888d319161efc2c68c9e90332a4c5eb471d99261e1420c85af11ba06f42e88aab2662192c38e80b50bb231b462288bb17761e5426087768e3b02d438e8d751031237605a85d911ba35d46368aed1186467c4798c4491bb16bc05a841910331cac0ba8c6c8f0b106c599458d837a174461c87c10f0a114c2c6456d8f061df441b8852897f1c2c1e18777272a20641e3890d03e9106e2fa841b11ce22dc514449f885203f48eb8b508837106c2b6849f0ffe30da24fc41b0ada17d431c84bf0ffe07a424f85f785f62ff224fc5af0ffe201c68785f5067a23742e485f719ea15f424f8e8319a115b620d88b70ada20b64038c328adb331c07e86ed02da26f40f488b7083610344038a23118e2c1c64087950b6621fc4168eb718b5106e609841b198e17d425fc56d12e5106e25f80fd03d226f466c86390b5e2bb40da8cbd1186279c1dc8bb91c76215c637841b18da2f5466e8c4498df06d46378bd7188e104c66ec2a907ea3f3265ec6390b5e35d465c85d7278617ea25fccbd19ba289c36e8371067a1d3c2e487070e020b6425f4cdd944a336607e91d7118d331e8ea917a97732a4c5908bb891bb2c2c687833d0b9226a467a85fb11ba405a65fc4010f06184a61fc14b187d32f60f48a2499771fac3cf8a3c8adb28942b68bd5196b0bf46094c7d8bea239a2b6c56d0ffe0c1c61b4bad900e1ffc68749838bea28a44c181fa86170c2c608831517590c2e18582fd17a52ed69f38c1494f70c7453d8311176931ee4e692e498cf24e41624c658466013402482c4939b00fc4e64bbb8bd22eec86d42238446195c02282a284a30aac1284339867234925dec001177a5032631cba50ea5313e02180410cf23972624d40b000530e63e391fe9847149c29b49f7840a26144fb4a8fa2d62a3c16645d38ba61a52018c6650061305e3e093310ba2305a60dc7510e9e190c229869a982f078c4c24c0d8d260812604c6a90cd21d1c38f4c078c960da2602cfef032e40a25f8c3f309692fbe2be93ec978702bc7c046f5868a5082128c2510dea05ec1f24bbd8d6a183a37ac33504a61bd25ddc7c10b924bca100c7c304012ebe2d785ad19ad2e9632192ae972b3edc08a8f76971f17ac6fe4b8589e60f025b9cfb702323c3a5b6c2190cf244725b4c045008214c2457c4f3115d27a606081cf0307060c4f448af8f4622ba504c2a514120a7a5b3c2a3285a4552588c46316212d8e10e82a284fb1aa442942658006099478782672105099613e826480c701b403182a4966f185c8e5472d9656439c39690ec96571c9c39c90e890ef070443b4aef966e0b3a47bc6ab175514b640592e080ff01fc29643978bb20e5c3ce468f8d1e350a296c52d11ee3bca56fc1cf101929567fd8f27032e40c2521c6690c42214a520c2d10c9e0b2a51ec3c30f6e08143828776944b28f451286dd266245ea25fcc4515da327c65c8c8b0bae12fa0a7cc03184a053c56d4a3d8bea239c2b6ca25116e206a25fc5b30ada12fa51cc32702922fc251ac46d08c23c6a519c5730e55) (q (ReplayFast.packedGroup 6 0x188c89b47fb88021f5c89b87830efa18ac31187510cde0bc23dfc5c30a111ed63cc88288e570cb41b446a98fae44dc32586eb0d521ed21a8c35121390ba6155824705d24c4c10545fba18643742318f288ae710142b945af898245ba2b9c6e314411506155841f134d0f6657783d9180d13a654089910f5d0efe1fe83be89af135409b87f3099f039426744d581ca149c8d188b7026d133e3df8c92894305dc173448f918e15cc3d942e785ce2c82245c58110410f960bc817716450e3e1e1850905f3185c17c43818f421d2c3118cbe869f0d3c570814d15f10d3e0a4814b18990be6382882683b349c4301416b81ca0acc64841378c7203962fa813703b22eb40b580e523aa1ac2072c16b056604dc0ec8bad100e33ec2b488070b5e17d43588b4726622aac247864b01ca12843ea8c3319020e9c19182fb028626a45fb416b826e07645d688070b5e468c17c834f02d50d4e0bc8e1e869f15a42ea88c70f2a201c2fa86b1160e230c67784eb202e215c42c88d911e215042fd816d11ba03920b5c5690baa2c1c62d818707f6216c072884f01fa38bc0b542f9856604dc0ec880719f5076617c834f0fe607641a7c2f906a64cc435a85d1067a0d3c09b87ff056617d46818d1b0ad20e3c1f284d707010f962ea87ff0b5e17ec47788f111b222c417d84a3186e162c374816d0a7d0e3e058838183d225ca1a9c2f9026e1ffc2d782b31616340c2ea85691a3e0d4a1bfc04728090d4e2fd83fb11e2318442c88c3202e33d21a7c137069e133c3ff8cd0869f0acc09b87ff0b5e340c2478b4a85f30be445b82b3026e20141a784cf100a333a1a7c5af1a02123c5a442f9969e04da0ecc8b7234505ae1d5837e826f04dc0ec816b13124754513416b826e0acc4c4835302d61fec26a82f915da13542d789790baa15a42fd88ef11e221644698bb915260e044618bcc85f316bc245935d283220620b5c3531312076409b85af05662bac6528bd30baa15a4549885710b2236447885fb09ae2a7c07e8a27014a231c8a287250dda1e541a78c1102da387c64e816b106a1bac17c8d490c9e47d45c043539312076409b82b31316135457685af144e21142e48a8b194e17542fd88ef11e221644698381193d0bde3f8836885eb215c17a885a83b32ccc09b8907234626249988aab0c961ad420385d1037a1f0c2d782b30bb228cc37586ad0d561aa427484d5194e15a40bb85fb0e5623bc47884090832442c46c88b1225a0f940ec879501c215042c584a3014e0b141a9838f05ee304a274c7c3194a15a40bb85ef1b261f6c2d584090f2a13a44bd4a33920e468c4c485af0566262c26a93310da62aac3258407037a4ea465381770e56102420c8415182631b415588270e32305a4c5c1371961262609b8a2892f32f3c17f898a9273230c5f54907826e289a173c14905cd122e2b48906826f04dc45b848a91af08647234573814a1bfc50088c7085206fc3e1875b0ec60dc42b983e48baf147c0b14573856a34a449c448b826e45141598137194e15a42ea8b33182605dc3f584190f2a249c433881d0a8911ee0bc8177163d0bd646a81b505e909ae71f8988826f04dc1598c7d08f6122c9ae8d1b27524cc435a8aab0ba206f42d785f504d607a44b984d7016217ec478830f11622ea425184770be246a43118bb5049248c2135cd1b194e4ea499886b5155617440de87c10b5e17d42eb81e912e6135c05885fb11de23c444888b1094611dc2f885ab235209ac46184f90046007c06c8c6684d7311420b8c6d04d632d2245ccb9056616bc67f8ca702ee10745198c8a88f732e415981370b5e175c6538569275a21644788572826f0acc6538c7d067a17241b887670dba4cc409b8af11946052c51e84cf191904de2ea85af0f7a2bb464f81b5029611ec51e9351091604dc46b494f90d2253c8f0437d874e0df23f9c4070ba21c2c3f991370fd61d6c4bc862286170c2c5434a5387663a324efd2252821272e1fe8bda862b0c545ea49399a621bb2066c017002a0334633492b82f205dc52948dd81fa1bb233fc2190f860ff45ed82ad08460cb40df8d99044e08943a589011a3a277c3764381836a13ac806867f02960e0243bc6710e451e2e06383b30432447433c82ad1272021c125931e8bf30f641e58364877f08644d0426b97aa0c3c9ba8b82821321dc0b3410394e224ac0f0810902061e2c13592648703142c1df83808bdb125c764441ba78a31b2159c2b3083618e42f5934b0a4f237464942b3883612845f7841b056617e42678b51084a03ec8898d150bda07a44de870f265e4d346728ce10a4e120c1e587090a12154c4ae89e7012a272c7f34d15943631f25f7cd2505670acc20d84a1a28a289a159c41b16a20acc25085f503f604345128a1b084a06fc47389731a364fbc55593310ba2192c3658cd9090a0c3c0c08ba9139a1c241038bee89432d44159841b0bae1ffc2fa81fb021a289450d88e712e6346c6458aab266202c418786b50d962e0c2508709040e327a159cb510bda106c21280fb137a444c713870f265e4d349188d150b26120c1e587510566092428482930aa625744f38a792159349e381843093130e944c44d2589ae4eda159cdeb0e1e345415987510e9e1a4c3774b5196a2206a384c70923d9346e5fe87ff17a92d4620d85f523462d442f584271436) (ReplayFast.packedGroup 6 0x4f21cccb4f06e3289c2008dad06610d464028c5e8673100482e433189aa475409b42f78f0a45ec8ea82f5944e0ba61b9813685b7201458442d9836e05d446081d705ba0b6c44942d381961b7c4d788788503177c3de841905520fc454988572216252444f926f13720c940b683990f2a0b8c3f4427587c20bba134c3270f7a381c417886484cf108c6bd86b0849f173c25d4107820e3bfc83e8275209d03ee08080fa8327006c473415387924042083c10704d20a047854107a136099c79e4101820228d42fd410188b6119c2348f1e81f7501c79340b980e6063a052c1971ffd028e8fb8c228037028c20287c1003602e40df80a5055618c407d8425140e353432982ed020e030c1058675048e01c44c2810106a2163c9f440a5814a028c00d8eb702a61b743a792f90ea5054e16980a58146006c10c80b9037e101475b80a50dba0dc46ec8dc712aa1df46cc824f0409029600d80a3017244144618eb7043207a4202815308522114052848b0faa288c3e9876903260cc417b424f8d2204bca1687508173028c00d80b9055607d406385d11556447448e40b9817207d20cac3d3055e22ca05cc0b90146174419e82d282a73adc10c8405226e184c45689550b1e165c3be8d9922b21f64066c671040902e6051801b032a07d410c80c7058a03349988aab02a602e4369886f05b2474c043824f263d0b4e1748989185e0c045ce4195832a0b4c0fa42e9981e32ac1828b7e85a7006c05191050dba031c162878b0cce2aaa0cac2f503e906162cb859f1466085a0b2c5bb2541012600a81608037028c0b2818517be07d44d582d30092006c1558405037e18c407d8425140e1c0c176833905d215cc8e7418582ca441499280a282cb32b462c8185014605946e08371067a1d9c2e488db160905960c283b90756028c0b2819520de2d1442285c9012a2bf40fa8429118e105c2ae848a882f15dc7f383819aee12c20cad21302cb07a45a280a3030a0594837933115561b4c1038a2d0bde1c5c0ca87db0bba1e5445d8c7e86a71b8c3c089c0832b30a41848cf682cb4cc405189ef0ba21014371906f15564d6c3c78165155617440de85ef235213043ed4185832a0d4c05186dd080a2d1421080fd091606140bf820b059e0b44098804323a50d4e0ca92131b82028a0cac19519590bd605184050f9d06566828309186103fe06586e50b9a4ab2051c97b082e10046d68bf3195a03fc20b83eb118606540518d6b19da07a458289b110ae0bec46c8c3101f6109417a911302da3834a1542f598fe1de467c85db06a5028e0ca80ff082e10044bd87c103d22f6c66f8b05152602cc17a89bd01f634a405186cb0e9d0bd642d88d510ae105c4618ced029616ec0da87bd080225ec67c85770bb613ac2b2935105ea222c3b384770c2617c4997809f1f0d065620b80ff12f606546858401014a0e04382848e832b105c4bd81951a1503fe65684170f4e03fc3fd8c7f1186211a3fdc2fb1862451468540ff85f6174420b897b186203fc3fd47a783ea0bec20b897b15561df461880ff0f4d160e387858287871b6c1e18dad08620f1c382912d0cd61d22500c5c90a561d3c3c0877b0c5525e62f489f90cb12236938926e908f2c144d888572216381c5a247098d2225c220bcbf318b232b4446884712f21c244bd426b882e05e42b2826a8e130ee451e8c7f0816293c07d8b05061a28043de834b19be2e7c36d8709149128065278a011a15293e17d8c30947b0eac04a8afd1b6a31fc2058327160a24ec676488d908e07d2417c3f1111a4ce4417484797e6211c5278cac908f31644bd8979077207a451e884715564cc43c0877b0d960814348937c908f211c55587671a1632b45a28ced18fe0d360a68e0725260d32423c407108d28f651e8c4305f6300251ec97b12f20ee45458aab26621e043bd86cb040a1a4451e84891c9a1d42545c97b134e25e46b583b915564cc49ad914f0e8e38342be905521760afc7bc81cf02563f9c7dc814d05c630824bcccad17e625e4527438f87860be41c74a4f861a2e7a471c41d221625244dc926f01c205b49aa8dcb11c52926693874e92f325e41d6897a891703f48e141ad829206b424582e692f325e46564a1188fa4eea245c48b109526c63018a9319a512ee25d82d48f9f174454346b3888e12da253c401094e44dc9c8917c83ef07dc36886e114221edc3be86b283ef17349f481f713621e0c38c87ce91ff17ac2e687c108fa293c4fc80f90cb24ab452486d111fe2852527c5eb0b9a1f0423e915113f21c9422a865914921da43db84f3149e0802543c7d7226e192c3ea44bb8bd203240de847d09750d2e0da83eb02920d2a51ec3b9134e0a9a519c4a70fb1238e20f88e293534a241cf49a7880e17449998c6492f330c417d8bf291b731fc40b8cec908f2aac9ad83c30dee4d2c2c781648f4f4e8438788468bcf1c2c65d90530daa184a1c7c3c30862081c36a89790c450e062f388da832b0f0c1c781950f4e0e02447c0f900510d2e2dd80b3039a216c447881f07460c9c963834a91ff1c4447f876913171edc359498986320c245b242ad855a4cb2472c48311c925ee9cf910492f31d2c90446338c66143a4a7c6c90a4214aa483c6690ba523c656484cc91df253c5ec48dd8e962992458c77d0c4522ae9d391930ea5208619388aa9033)))) (q (q (ReplayFast.packedGroup 6 0x1f0c12740e582d6039210ec4dd194905ae04f816b100a08741698435017e315a169c35105ee340210ec21d0732135a10ec16b0676201404f8d011436122c16d85c7142e15bc1698879043a22ca16dc16b100a027c1598d0082d7027c0b583fb086a0bd20b5c09f05b60e640b542db813e329c05a8c6d09be0b6c0c388572216189c2d844df89aa027c65380b518da1f0c0de81e90aca2ebc26f8c9e89ab027c0b543fb86a2329c17bca1b0329093e203824e85eb310405fd1450329027e2fa80bf09c2451417a82f7100e2bb404f85d50ad231143a283fa85ef0bdc05f832981ca208c43f42f7945202fe05f861f06520bdc36d865312650bde194861f05ee135417a87ff161618e42ea85630ace33422b1c5c9067a346c3ff863119a10ca626a82f505ee1ffc5858c610c3e14ec67a85630651135630f82f705ea17542b48aed09aa199c64544d5988a0bd4576861f193e15a4194c3290ece24cc26a46ad882630fa333c5c9067a346c31886390db614ac329c77b0f0231ba318c5b3197914f629e8cb88c3f0bdc63e4613a45e160a209c149029a2ba20becbd902fa06dc1f483a3064e104a1a8c351188917ce30e874e85ef0bdc17a91a485ef0bd42d885f509aa0bdc0fa45b1916e159217ac5f30bea138417a809f0be616c455584070ba214ec2fa91d5150e167c072819113ce0ee42b4817705aa462481145f38b620dcc09b87f30b61179e38287508b6317d42d888e68b8f0bec5fd45b183d2159417a853b0bea027c2bd93af02ee099c0c889e70772408a17ad1450bea0bd447345ad9d221c4c4594573817a223a19cc261067115062e4894e85b70b6c576453d8a76106a258c4030961149e5db8bb485ef379c17b438194de0e02080c5610201144630d898a89d729e470644e1944e4412158c5c705611066207841886bb030c1ae42f98c3e0be2156c1c10a81027e19d809e832b0cec0ca40bd817a0ab2209c4131181133e5aa8094896306f460b44a78a7a1f6a0f1c7c503c5123e9e880028407080c1618f6e8407080c83b4481993e10e464543998e160e6220cc41d0832305221acd7b078e179a1ccc6db0e9d0dbe0598a7286630b0485842b1838213c407e42558d6a00041e041858ba24cc4365850881ef144c1e040c98a420dba05fc0bf0676027c06484d701c903262fa882311ce25dc35840bf817e135c05f8de70676027c2fa897711cd02fe05f84cf017e0cec04f8401026e03241968427030a477c68884d4819302fc09b82b30676027c26a8d11250a277a05fc5f50d620cec04f84010fba17343688509056202fc19880c9144e319c38c80f704a90cc619891a2856317d419881f881e703dc28240bf856203cc24080bf22bd0dbe562852306cd0d7e021904882af055c014435d85560ff49c640f98b8e11f407c80f50cb21acc014427f89c23bb207ec7c30bde4b7204fc09f032a123c07e835d0bea07d413f84d71bce15a42fa835f02860c8c40285f511ce099c4f1435d86ba13ac26b435d84fe106426b8de7193e1dac3ca835c86bf0ffc21a435d8bea1fac473427f8ae6135a04fca29013e208c072409f832a123c07e809f23461fdc4ce841907fe17d426784b104ce09fc40388050a22320213fc4cf0bea07e40bb85690832249c43288d310d2173c0db85d505aa03240a1877304fe32cc6408c9d17a61eec1fb876b05520dbc1e2427fa78e200465083992299027e51380fd0bea07d42008195091e03f40de85d10b3e2aac99887830efa0d7c211827f013e1ab4162882706ba129a1afc53b11862aac40d8401032210641af80e581ca149a1afc2d50192050c1af853b0bea15dc53785d502ee1dcc7b29015085e0afc5ea459f968e201c5994397938a1d420eec6d70ea506560ca80e503ba065466d41dd832a0aca0e6c70b0fd628b43a7879f0d2d06560ca8397039a20146f38d00839b329c0cac59f072e123c2d68de70bea239c0ca81cd100a1c2c3f58d7b145a1e7c1e9861d06021b343a48ba70d261eda0e6c5f51bce239c20c85d90b622bb45ea8a370e161fac6bd8a2d01c21e7c1e9861d03ba1b343a488650f6e2164323923f039906561fe8a2521e2032c50581948b5b379c2fa88e70f86173c0de8a370aae1faa2cfc39701fa15ce6f385648adf0f4c1e390f1144915965998805169113ae2fa84ea8a23176428883a702ea1dcc0a18d5d05f62fe2288c56f19e113ae25881f4872f123c07e839719f613764038ca6872f0e5c15985f50d6223fc5134397872e28945fb84dd05fa28c226eca2517ee0bf454f43978bea1ac44618a27100e2ccc1cb88ff05650e5e64f85ad154213746ba83968977032c167448f891e300a258c32103f1123e247882d1825123e26b8de70917304c4028c3481fb0cc407e8c448787208c09b43398b3a4a0474f42a1854227c49cc433186620f0c0f485f509aa22dc19c86b087870cc445b8982873313ac71c43718f322a52198c37118f903f61cc80fd100a0cc40728c5081fb122c1cc80fd100e316c17bc8c70b9a24cc1e186db0eb61e3c4db875281fb122c1cc82f7100e201462e85f301fa46fa245c3990ffe3182214c70708fa229c41b861d07c31114881439987c20e6220bc30906022e821f0c3e10802417419843f190062c1a1f0c8b7145d05fe0bf8e02827b10a44de8b8f0a221ea40c489d70766) (ReplayFast.packedGroup 6 0x322a363c449274e1b1a437c5bf25e5211e645882f999e1fe4668481f8ffa2ae2404c7310e824022358c69118191a363a882e88b1b3a9c4ed457d84c225d2275caa1074e2a520f1c7d7226e078c4df449f89d6127c2c686b0893f127c38e821c89d7127c40486b111ce174424f821d04ce044440f81bf0afa13ac1e18aab266202049ad868d0daa24345dd9359031231ec1dc8f10905b114c30e46b19c02127e12788270d62127c47348278036093a40fc81f1047006c31c481f8d6222dc0c986388303109490881809037323c0578ae8901322dc10e43d987fa0b3c1ec82ca828f0ecc0a348078e421dca25dd1cd0975201624581ef15d9200668088a519e51ffe3fe8ba88ff7200c67347f79706200c5d347f5875e32c23f9d0211e1e067c85647e98fd21fcc769846b1f911fce23484671da91fa67688fc308da3f023eec7c305d11f4e3fe8b0a8f9f1da4666479b8f362e0a395c3fd0e551f1e1b4832d07751ede22a85788f5f39ac94d47a99dba3b7c22e8ee287530ebc1d48c6c8f4f429485884951ef51e969888a828f3f0f940ba8b3a8f3b0d2462d479b875e0e9c5bb479987760d823c7d0b71efe1254855478b8ca22b0a3c2cb4710062d220fbc1f704091e0e0888ab50ee62ad43c0c1ef160d1df662d814d15fd06b60d6857f05cd0e8e1d18327127513b627684f502cd1dc62e187708ef3082c5d2477380361ac220dc41b0a7a32a23b5c803199d1da63fe8cd08e6b4e9c506472d8ffa30da0edc5df083a3a240ed471997ee2ff43fa8bfa85670acc5f647178b8241ea13fc71704fe06a40d38ed88e2f3b9c81181a51f9d1c4e5a38b490d762cf2381c2951bb903ce0e080f30e061eba382c17702f22c9a37cc6f91b791c0e00a86d0887f00046908dbd1b721cf421f46e59bde015c6f146d1815205ec1ef83cd00021ad44e146cd87ba001c1b04639827e093a158c2b101f228da133c48b0c720eac15c813f049e006c13381928d0f191c32687528cc3461c90d461187a635ea303cb2b0e5a1ccc3a190fa8c0b132c3a844e7879239ba25dc0cb0972496425d443f88be139a04fc7e30cc2027c3cd86110c0e24bc21f409f8cc224d445492a5121210fc30286868037027c00d46b3813e28fa273c09f09cd199e04f8b248ca7027c5f14639813e35aa318c09f1a11189e04f88088c3f027c63545fb813e31fa2fac09f193517c604f8cf88bb3027c59745d5813e295a2e6c09f1781172604f8c428b8f027c5e445b3813e2fca2d8c09f1609167e04f8d048ad3027c6574567988a317c4018c5a8ac709ec13c8d42813b027499b85670ac62a0420182ab021a1cd40f845659612061e3fc8b0a813b2a0404e8569037a100c2cf85651442061a2cfd36305d115a6540812b0ad115be8a282e887e30fc45844569950204340f84129813a04a497f45678e1e4cda2b2c6b50db200040c3456385564dbc88f4503a32e013c4b144e190d2177c8b044df8c86222226ec7c50f8e0812056c0ad158202c456340ad815a02bc5a944d7884e0b82161c8cf05820b0c7b444d5a2d6278492c431589864c420c9c09f03250b6e16d831519610ede14e83b68203027c5ab40fb81f6040426a85fb08be433226ac46b27b9122e04f8cac886b027c5d943fb813e2f449108a9c8787027c665439996e604740928ece86e3100c8e980c105950d4604f8b9e8653267c5a442f7813e30c217ac09f16890b4e2e8810b813e0b4a082c1050e1e042c507922a85d30ba417a88030ff2343a17accb10fea32e2174cd0d1a261ff465b42db863a0c445fb42d58bc616aa169c33d16810ae604f8c58827f027c09f42b399aa1af435d8be084a71fe467a425186e22ae2127c09f1565087604f8b4084131d7427c41f7840e48220cac47d24f9041620181bd0209061e155841f12da18ac0c34105820a1c3c0c3c2ab083e25b4892825304a21a5c166409f830e289c0fb818705d2027a09bc89d0e1e3e743a886b50dae00044e284c8813f061c09b8195013e17d46d081f2832b06540c383c303ef061c63e4195830e065461b87ff182506560c385f511ce0ba40c38d1b032a07dc2d9935710ae442c3ce81370bea239c04f8dad1266173410483cd0ffe2ccc2f89115108508262fa88e71b5a0f342e68933013e445442185f1169507de57687ff161507a69fa92e0832b061c09b8195013e17d41b981fa83bb20dc93d4195830e027c4cd4187832a17d4358818723aa027c0fd4195916e061e04f881a82d71ef43dd8d1281d31a4c0ee40e5898a16aa05fc12d01d1027e04f85f5017e1384473816b0ffe340c072816b0ffe02fc04f82b31a0505ae05f85f509c2239c04f8ca709aa03962e687c125c611f422a8978817f027c2fa816b0d6202fc4038cfb01ca061c0ca8c5a830f02fc0b588070bea1ac4072882317ee0fac04f8cfb016a320420585eb06760c9c1d181e9160e06d42d983b90652061c9508427103e0b0415c87d9078a0b4c72441e982d602fc403809f19f602d464083a3064e17d435880e510462fdc1f581e9080e2aac2cf82d50ece17645fa919e832b07dc0ca40bf8412027c05f8c448413027c0b5821d016a093c104859f0bb231b457688f3233d08262fa816b0d6203942e6833b013e087446387a505a6140c295868d04122842169c6e10da21eda127c0e50bea05ac358809f043a)) (q (ReplayFast.packedGroup 6 0xcce24b8d9c865f3f9422e8fe282c722ec202913702c61b4c00d85e303de22ec20286010fae149404a850908a617520b1c2c902c61b4c00d85e311761014300812f02560ccc197857511862574336922f05460ef403084578e8a1d04857432f8036101445d87d70bc6180422b86e3080a4d6c2bc832f0c42060c429942d0f31115e00d840511761f5c2f18601130a1d743af81410aa615e20b1c1630667082c00d84051176178c30086d30f6e115c4ae416382c6173c19941f381be24440f943b590a6220c4f943338d6a000416382c90dc61b4c00d81ef261222ec20287d703da04bc09580df066622941c181f308a614243be43839486373a199c01f1222037c00f801b03de4c240f99013245e47dc151838306660cbc1da85d887070a8c00d81ef261210140a0860b03220e0c90785d99d3e316c0a48aca82c7006c45d840502c6178c2eac6010fae14942bc41638286006c2f181ef11761f04452816313f211dc00d88a501fe4c246718cef07d2006c07f930919c61ad405381ef03922c1a2e7c01b01fe10142e541c98b7622840e445cd9e4e068477545cb92821e2c22645c99176170c31c43c3a6620f0a2ccc64d23751636466888886f7172c1bd4587885245422b6c14902962efa02cc6f100b21b047f6456991163a9a2a2c6d70a8a18722b3c31706222d6a2a2c4dd2701150e5c2861c8a672c840a48c708a632c2c24fc4b519e911e655b8ab90ff22a82238c125023e3dda1d4c3a90f35046e08d81171d8910d65ca811d02463d2a041c08301bd103e343844e87f71e9c7ba84931eed0fa621c80de864f15142c3854285b30c9c20783ab07d20b621e1d13901290cf62b6877083034c349a9417da6622aac3258b5f0846170c2f286eb011e4a1425387db0a924892076c6cf0dfe1d3a06fc0df19a2060464540df991605f455480df07860cf466785c3108a03b219ec33d1006333219ec8b701bd05f61fd80df99160cf466780df17ba0f0c401847081bf0f0c06f8af7086a33344318c1919160cf466787bb1672103c3858d7d1af61fac00881cd0ea231cc6a483d1078e1b3c6648fd70cd61a6c0be82050bba5054625875b11ad037e1e181ef01be322a21acc8b0ed60cf61e185c3086a2f7419e876d199a109c1848c18886b0f0c21a8471999a218c17d8c18886b0bfc21a40f195a645142e085e50f861c2c0789177229a085c4b34435a28a3062206c3ed12ad0fee0f683c283030fec0c08c1887f70f0c3f087cf105e4c2417d8bdc83030f0c3f087cf105e4c245ee8181167207b41888aa883030f0c3f087cf105e4c245ee840d10ae037c1fd8cc1152606021fdc3fb06e61b6c6258af714024a9c662440da216177c206919f18e510361e187e10f9e177c417930917ba238c1868b8881bf037c55443fb9bce211a1c3c5910b310de62f088f4841f3fdc3f18ff883e71ea40f98fef08d63fca0f9c46508be3ff20eac8a71eb506060f78af6821b4cc4834861e81bf037c086914519a104363f087cf0786211c98480ed86222f7206fc307183101c633d838700e24554220922f01be0de407d8dd30ab203b424f920522a626ec0868181089a112c32885330b9607d20c0c49f032a4a5c2e7824303e5043623c8e7d1d1e11a46a140ed8882037c1bc922f01f60e1c03880ed240a454c569844d285e112a076c44101be0de491785590aba03ec1c380710cf6494c145826122aa0b5c0ea810d03da07ac23887e907f620440c080ed0056013c41c9165081a4e9c4208ab50772227419d8203041e24fc001440d837e10341dc43fb88e206fc06d86a711721394260886e86f319ec1c3807122aa11041fd83c306f207ac21a847103da043454b881101b6389c3b48c88886b0e1c0389155021a28741fd87ce86f305b411a838707f619ec06f837919a110362df8c3927624434298865104090de61e183a1122631cc2068b3924de219c44a8379064e312a206cc8b108e1f3c4fd87be87f70e1c007922f0aba0902194c59f043a201c12742d399e60ca416943a584a633ca194c6b310c6309418389da85a7094c4ed427598be1acc13a81ef13b62a441698ad084eb2b8c2b38095074a0ca462f87cd18a6403442b910b02961acc2f1856713b62b4413a91451afa1c2c6018c3b0772279c7f5817505c6075a1d2c8b70b190b4e8a28307180509d6208840d18c24d2c601426b98b634343b78cee820309d4318801b020217540fd801b23aa25ca080c631003609d42cf81fb05a6040409fc3110b65040609f8aab2662176421a86cb07f6006c08089a70b9222a419383a523aa15a400d826b129a17d437982071ab60ee412488ce8b93172418885cc8c3f006c0fd45c780be23e440f43fb8c3e0c442e3410182020fea467c29f139a023242fd12f147109d6467885e82b3109c0ac82748f3f343c85f8c808d831b045d343e58f3e0f9463a46818c361a02469c4dd1aad233e00d863091832594136895a9177170c00d46c197261dbc5b842d58b8211f416a46bd8d821af45ae8b8c8d7b1af435d8b528d83338c5ac86c1174522ce20f924a915b107c4d448a9893e03ba453c8a7034a066c76148a79e9e067c760489d8ae22aba449d19327991f763e087dc903f198c8c246ad956a207c55044138d5a104c56e488f94fa0bec544488b82920534580477d98b605243be47698ed2) (q (ReplayFast.packedGroup 6 0x118e23180de89bf1a0c06f446588ca037a230c46101bd134e26980de89b7136c06f445f88be037a22ec45d01bd10ee21d80de80f701ec06f446988d2037a26ac56b01bd11b623680de88d711ac06f446788ce037a1aec69106b9083e1078a6289a31a9c39a44bd80be207a238c74709bd116e3128510887317242844431879e1b3220ac7711045102e2e493e8872f013c226844f0a3645c42918ad3065213743838396850306d4140434b88160d2a1f5c5df11c50f6626e876085cf33a43fc8ce684d330dc3fc8c34846f0b9c67d4049803e012210cc6650155075e22d80de81ff03fc3f941718ae2037a040c43910fe167c65880811a1a09a421c8c3308622c1c3dd83eb18b608dc0b8885710b2224410c81d70f2a0b8211bcc33082e32c210cc3d30b3e34341838ab50b7a1eec1f58c5b07de0e9c0ba8865233e4ff42c48cfb082e08640b88955223a229442e88610d6a029c0658cef117e251c3e88ce3098e140425241d79a1a1eec1f58c5b074e05d420a823706fa2e840b8885722160b740eb4171843234342de859f0bca1f0c80b93d91d3633bc0538143281a0f640b8847d0a3a2b4a21cd14504d110c665882690512167c18381ef15690fae16c8289a28a30ca134c2e9010332c413484311a1e0fac5fb8005156a1004040828887d7381c43288590b3e0c441f58ab5118633bc8068780886309a42008cb10b3e2e2c218843884d332c41348d0f228a27b421cc87f000a2ad2134cc5b19620e9c2cf8415036e10e455a800503de2fdc583814904d110e662d8cb1074e208467d859f0bc2170c16d840501021802144c2890b3d10c6218859e81030e9c2cf81750ac2037c04081db1a1e10c65c589ea876b316c15d8bd2870744dc523852a810b0b0431d82dd063e221c44292df11f202121aecaa505d10d3604080de865f35541dc405180a2001c4dd84d484ff07b43b9419f8ab2156c1e041998332067a121c11d1d99089628d84c8837311c49e04199833209fa0d9c5ff062906163368121862a116208dc6690b8626dc2fe86950e8e14ac218851526d1044e089811b02423d2a03ec5c3136e1f040f7840703d64cc45558767044a11443368c7b01be15e412186952436154436e8be5030a269c03e81cf062a06e404081b3085e0e6414982f1065e134c7988f2d0fc6149a197c2f1041f0c445d841b381be02041078921065e06cc40684d319250cbe178834d029a2ffc1978c3c869b0bc46058c8f065f134c25f420f9dbe047476541b981be06e44478a8d15322a8c54d8439029a083a0dcd35515422a545488aaf15720d3452c407d8af21544a0b8143062a20441ae807d03720e0c0d9832f26aa2a845098a9515222ae452c826914f90e0e178838280fb204403e8383911e2a821aecaa107562a42197ca7f27961e3c82d87e31efa42cc25e90a680fb204406f892105ae0bc49aa81b313ce0cbc03e838308be000c7bb8fb706ba40821c1cf7520a23ed480f835d83fa004a197cf0f1dea3c3425e8ec484af2e0c5d487fd1741090e3a38906844b2aac99885fd0f8214743bd866d0f2108260448087005106a60118160834b006400f8090833f09fc4c7819b033e3b6a0b2c19f04f22c4481440ff8b9a06a4a1340bf94aa02fc0cd81a51dd503ee78a9025032e3faa061c1ed003502fe7fd8fd3033e3b7a05ec0fb01bd00163e088bb017a00640618015015202fc00280890262006c2f182090c0102fe20288bb0fad001607f80bf00c202f400a840502ca4b3c05f83a10036030c98482250596139c1d487af000903fe05e80c304ae04c405f80ff002a02a445d8061044a090a12bc0bf074202f46278060817f101400d85e31176180489b86d3017e0ef4461850908a615e205fc01b080a02f4061832f00860b2c1e984e7117604b43eb8767226e1b8c2f1860102ca03fc0f6801503de4c24627835d114a1a7431f80bf08ae095c2c28ce318b61e0c1ca8b750b76217a1aec767122a2564002835d08ae167462d8b8115962e4440b8b7486bb0e0c488432f880a22ec3eb801b0bc6180405e80c3002a02a400c87c10262082626483150a2a0822192cb330ffa2d2a173c981194d090e20287c10486230c363424381be005400c805301f6057c264831515050596061835d223e0aac962824282c7134406f40bd82c615cc098801b261222ec20280bd174a1f5c1c18fa8817b006c2f188bb0c02037c00d88bb080a44dc3eb86e3076a15d446185150a4a1dec115801b02c615cc2b080ff0262173c2f180bd03de4c24034891500521f6c0b2816d041a1acc00d930901fe058c2b9820d026201dc30e81490356212c42688d910b22c842bf85810b7614fc66d420d99c61e0c62d85bb0baa0b9a0b2c14120e60c9427389e7077208341978ce30f06059462d432f8c3e18743598149065d187e857872f21790ed645d84050036058c2b991370dc604c4a0680bd03de1f042bc93110c3e02541da461f917615e420291370da6331a1dac06909820ed40144573825a15cc0b1940d0b9e22ec3e0861f099213d427880df0af203ea30fc66d0c3d106600d85e311761802142cb351952311c64b841905091ace3e988048c3f058c5d28573281a22ec20287c113ee13dc264461d988a17d63fe8c608bbb2cc40bb8ca4833b1fd45d04199833206840ce8ee08bb3316c2eac3ab1961) (ReplayFast.packedGroup 6 0x2ad42e281bd0fba190c30b861b156e1aec8488f2b1f8a016c23188c9047643b486f866506da27f43d980b683074c3484091091476057c8e9416184d6276200dc01b0c92020413f83b30c8a190c2058161053a1a4c0c189550e763cac174846305c2437c2a88d48830710ec00d833b04c218b4324808100060854439892d0c8a190c205816107d21a4c0c190ef0e061dd20c1c6bb0d7e2fea00dc27f0c8a006c323852f010205841f48293053a190c349861707e2126c35d86bf0306132c0959106830704c40f780950772060c0c584a105e212fc8348c268317062c1058bea8943186430b80bf0aa222b4532871e87e30a7479584630312065c9658ffe8037190c32283f120d2006a1f8c0810c86185c13f83f1053a07bc48893f7009240d40528f2a87e31a4c0b0827f03da121c14e83a10102185c24c86bb196e07bc48893f7009202fc2b083f118be1c4c2508d0084ff1a4c19441618d260fa42438cef0c92020400186930b3e190c322906905260a7432382610a5e2b2448881ef0262007c00a9401160e0ba415b89550c6a0b844368d4911f20db41d98c5b02c205247f0823b1f3100ce793908d0582279401982dd21c2132c7e040818d260ca4321864520d2191c0408d0d06521c5c0b187fb196d020634986430c8e0ca438b808102c6200c64940818d26190c32383290c8a1c5c67184d3156a41a413f81ef05d245143f087e919de05c45a3878f01011fa6194852f283e1584040cb47196202042178c8121520ecc19147e189a62ad4194849507d233bc29787831056215c8858b4718664e9467d47cf965a05d463447cd92d633f23dfc46b0f7d1f1e2358591232643d23dfd005032e40e23d7c7c707791c0e401870317a916062c08aec8f571d2417447a78f561e9c22f845d1e251eae84f8f0f08ca42ba3d3cf0d08d6428a328d03308be40b22b5cc9f0e424f3c649865102c615aa3ccc08309be3ca23c7c081016a32022b5c3e90ad51dae04181ae8e070bfc17491451825198649c8bc48ca332c45ea86bf192517b63408f6c8b93439c22f8f3a8b2b11742328f2a8b23117c23490ce8acf188430b808f0705149e9ad921a87f7000c903803d1e350cce209809513b63fb2187c7a706660fea185c3a71795094e29387d8841f15b456a4189a1be502481a413d9f1e43d424b90dc824f3c9c2f68f3481ff17243cc878f0b8216fc083812703e217fc210813d031226f41bc84cb0f561e8c9c1830f04a61ee4185874f0c861a5c34d820f076603fc298c4d308f10c2e196869d07662c64185430f8996024c93183b314a6313c38187510615049e09381070f1e17042df87990b92094c8c985710bfe02d423c81f1069a10840c48f1d01260a545294253816a041c3cc85c903e226f4265868c824f1e3c2e08c930f1e16fc3cc85c10ed2041c2e485970b2a0fa454d8ca1069a3aac269812710ae03844de8b3f01c6302c05d883b061e0fac651423d89021ea2083c5c90f1e041c65b87990b7e17fc11e81ed0b1e164464f8aed1666052c53485df083a215ca0a89490ace05b4435423d816a32e2083c6510ff20fbc129823d020e1e3c05a85ff0b7e1e6421790ad2142117c298465184a608f4083878f016a17fc2e085bf0b920b9c4d1842f2141094e3c785c90a7605c440086510f1e05c405a85bf04a519463c785bf0ae108f63c780b50b7e172429d87af0b921e643c785c10bfe02d408383b30caa01a487c812f0b7e0e841748651060608f4336869b0c8618dc173876a8cab16fc2e0853b017a19b4330869b0c860c0c32a87af82e215c412988008cab020c78e941b0f520fa440046518b26163c9978958820f1e3c05a85ff0b8216fc2e4858f0b2214ec8c984490caa45cc35b93cf0ca20ecc181810724d24b42083cb61020e29840b887cb10011ea61738c928f4339fc0c38aec8f3702f487c84748f1f02d43c74799816a17143c7c5c911cd1e2e17b85f385f616ca17cc2f923161e842f94781884635ec19446898d1223023bed3d3126d1dce0df81bd0a0a07c2084c2ab083e02ec08447718e7600023b7c4cb03a21bb23b6c8b70651159e2f0910b126226e2187c56717060c3c5ea455b8eda0c5c187855b17a91db65c1831116b6156e2ad8e2705d5016604a8058862b0c54564476b991e2dec64a8ae707f21602093cca115d2206c1fc81270fd91da657483e915cd1d8634393f08ab7156c5d083171961156e18e831b17050c0e2ad8b828487090c77542eb85d60c5c1818c128ebf3e1c763846d1f111d767e184611f751cd67c08f8908c23e1a397c8b108291b7646e86ff0c191b3e5ea930919611b362f1901322651b1e4f68a2a84d709ac18e89da8d8322941c385e107824e9a359c66b0eb6448c6cb87b28303073c0c04683839e49e231cd22f053d187e30f82e305ba407230fcf9f05be3e8230ec49509363caa2fec5df12bd173e31c82b88b9b024c2698ec68b1329642698b3c8b0b075c788458182e2020c25a457f8ce64fda2b9c3f907ee2b52066c75b019915c60b88c9e8ad7430c52890c486472c1c6588c5b19f60524191455b97521fe45d3453f99f6137c5cd45118a222ad2284c509161d149e43b91588a372614167451189be29b2168c3fd05a1142626f8b4688eb08f4624846703ae422c131906281bf11d406f447388e6037a237c46f01bd))))) (q (q (q (ReplayFast.packedGroup 6 0xab606a803a850700ec4e681ef080606f42ba808d003e2654a0b807d10664cc2045c03b139a07bc034808a84db00ec0f783b913ce100c5c5930903d603bc0c887b104a21ec40c8826d204e11ec18e870484db106c18e879e84a30944495902683c700ec03583b913ce1f9498481e304da174c3d3426d83c60ee44f3866d0f4d078e01d840308a229c42e5406b84da01ac15684e880d700ec13682ad083e06f4155860b08060a0c0f19417018201ac1c641e3807607bc13682ad037a0aac20f840312da07ac0f18a7106a608c415591910569078e01d84030b8a06f40f142b59252146a141c26d077a0e6c155841f0cee12c2136c41f04da15ba133c05b04ce2ab2136c70f2249096612c82ee849f256c1ab8d4283f3456c01d41f58556487c88f41d38d3a002c34a403b80760ca20e6c4270b5900862948283004105662ce92c11d3d0496533898d25b101b677e826d209500ee245803b03f21e2c0e6806c81871a442f3406d807607e43f5812505ea17c49fe8867112a05dc17b878b03f21c2c3ca85f103f204943a787370bf6064426a857b06fa0b7c81d403b824a07d40fc86f70186093c38687510cd61d3c32187951d2217c49a2858f042e049417a803b00da056419082f9057220a42fd406d93ea354468b81d300da1b0a0acc0c3104e16cc9c9830d02b21ecc1228350856711f42f4854484ff244400a8f9484d74ec441b412581861db4092421d8f0e03320fcc0c3024b209c473410184561d42061c11103f2087439080c302021f2438e4063854e04441cc81b900c60b2442091e2823f01dc08f812515be3d8a133c16300b62ad210ac215014908ee101863717cd08be34e800b0d3d085623481d71e4507fe3fe8ab483f749e495d4193832e3d920c5c36f1495061652d80b3148904fe2e188188207466419340c38f02064c0fd848b018604fc17b81030be504fe0c9824f027e4dd410e41658f822aac998877b0f22147209fc19302c9042e97086a281870ca40c5810b049e030c318410b8222122c0fd8185049e239c2e8810b027e093a0c5c7c911ce061601d8c86830719243d7403b8fd600ec6bd40c7856a34a482f403b830a1f2401d870b0bde060c21192251a92383c00886ef1592454201dc183116e1e04333857707020644133902307720eec01d85b1018e184488e403b916e00ea0c2c7210f0204020c1c5eb09164d2c0e6878a830316fc29185130a424ee20b2c55b049d02061488eae80b7136c2698ce28017002c04086490c8e190c32286930c5a0984001827f20d21c5c0b290b1216a38dc84f8e3b0662016c39d87cb10e2338c5fc8917061e126415d86c51966316c352842d08561bd41a0889f0302215c590878282cb1a4c32286430c920204005827f20d2000c21782e9228a0594877834519623114609883d05fe2f520b2c42f05821cec2ea83b480b70b0402d4119a13e42b42318f0e814b0614864405b80b60844a12909e80b700f431a833124ba0b048774033990631b44018c808063327c679880319dd002e019811901020a7432389210016301478d400b806604642b080810c86185c02d800b003702940c4400b81020a4c019892100b60464324829d0c8e0fec00186450c5a098411782c110ea45a41a6800b088613ec2bc85510036141c11d401b9fc23f4c01890028017006c005824e80b700cc08c864901020a7400186430c8a3cac7978edf05820d2428381ff0036002c2e740338c92020414e864707f6000c14986430c8a1a4c316826102ca06140198f2b1e4e08bc280887522d2110c005832880670594231908d21be08bc43688f900b643842658a750e7600ca0b2d0c1218a3c6c843822f058221b447c805b218e132c7dd88a30cca05c486581d102c9046694f86470c8641ec10986930c8602040c581830231084e2a6927283171f0c3e084e30aaa1c620c1c6490102000c32386430c8a1a4c1e683df0002395c28c82cd0582194c0058be682331924040829d0c8e0fec00182930742190c130831502c2133425f84850232062c8628f1b069a060a08cd0911f66424c78181190e4e27920c5c561028619f40c580df071606c20c5c34d03063f14876805b0cc621ec1a391651f1618d402381cf14ed060e39d89e482c313044fe8aa682a31b1c5508a8906122ad2005c01b07d210ec243829d0102192432386430c8a1a4c31682610006058400587dd10f6459431a8215056e123c19d860f01b649d42e2891107720544297818b052624848ec89fd1ed612fc61241618c861914834400b80360a4c14e80810c92190c322869304c2002c109816123060ba44ea86ec82c316fc2cb87dd05260a74265806f159206cc1f4826104d605840c1846300f643842a7908c8307000c2438f2b0c3a3b1c1608183056509ae84a8f2f00b643ca109c01b05261a4c135821302a109ae130869301020a74149801b0016121c95b829d0102192432386430c8a1a4c1358ba5091e204453e426b92420a7406d880b1222060c297816114764004797823b832e40da0c5c161030b3cbc23190e282a31f740c2400b8fba192400185e307d210ec32186450c2e07140de85c503160d34795861d1e5e3c0c763822f10e6212400581cf1dbd002e1a48151001604d42a78eeb1e5a16bc9fb418b8b8a06f43ee818b030b01bc56484c90aae06142ac83788317) (ReplayFast.packedGroup 6 0xbdc060816d00e61fac215921b0f121bc407f8a19240a0634011843b196e2bb422183a113ba1ea49c980dd0c6d110e1fc942b193d10ee3f582f702da022c116843b085e131c2b2443b845a14ec216ccf50ff20bd2215c22d084e1ee43f583a582e20e942b8442783da018a20fc66903a5106e7648ef90cb63cca1f0c78516650f7e0bc8175157d0b36343844c819b083c0348073057648bc10981ed0982107c39282cd12161d2c06680010dca1dc406085dd0e0a1f32166c131002a007410987dd011607b41f080dd16c60b342d5851d0a26195c113840a859b0f7c1e685a509762a3c16682270835107e33b825d0f5a1a04476862512160f7c459441b811604c400a801d01ba00140f6840b00920a945b18537077247bc8b682e8841f0aec109856108b2404c48882b50cee023c30387db19c61e0c2dd82e911860b2462d85d900ee14ca080c06f0a0a1322050c1ed00c61f7415d82c9042607b403784c30a0a116428e808f0a55009e002813b0f82009c098860500de159c2828120804f04ec2bc85510a8e0284109808b000a04ac013820f08021aa2013c13b0ea61b5408089fb0ea21ad401384c1000233643eb420f827615e42a887c10d520f1c1e583cd0fb227f4179887f1012083c20982fb0e59102e03083bd0f4d0b26002808b0262500410980c1027607d42a0922f08b2404c266867712e2023c24280d30fb61aa430380dd0f3e18fc0a940a18426022c00287c1059204c402380dd0046070c05085d685931f040378505036604ec3e082c8878704ec1e143fb89e215e2164c5790a2e1322163c0db058e0b24a04855322624d944e583bc87e33bac774845d1ddd04860378120876b05c41f48399a1120b7c868438da45e0a8a1c5c34d0a210cee22e906082af16ac5b4833b090a055a1c3c387211100d624a8034870f117432f83471f7905a639a90dd1f8205a484643819f0611747c7427d80d204b4047845907020014375862504f90e06373888911ed0df61f4817121810de608f84b70b36056a1b8c2f1150908ee167823a86df0434174426384c6427a1aed0a108ba42e2131d0af08c242b2036c06d04f2098c784435784620aec14588aa823304641ab845f0b090d5e78684692141085637889db014b029410a8f3908be434a09fcc9d07d2338a01dc13f00750d4e38b803a86a344ec01d43498caa00ea0c0c18100750d16360803a86831b3c01d433d8dba00ea19dd01b00750cde366803a86630cf401d40f181e200ea0d9c1b30075046e08d803a80fb01f401d417d82fa00ea194d30f00750c8646e803a86130e1c01d422d845a00ea17cc86f00750bde1bc803a85ab0b5401d42f5900200ea177c4ff00750bb65bc803a85c3140c01d42d392c600ea165c4d900750aee452803a84e709cc01d42b9a82e00ea15acaf300750a364d6803a8517450c01d427595a600ea128cacf00750926984803a848f477401d42318bc200ea0fac575007507be2f1803a83db16fc01d41eb8bca00ea0b3c1eb0075056e300803a82ab17fc01d41418b8a00ea09dc5c30075047e2e0803a811f023c0028b3682130ea41dd8456820b1f7406a40f78cda074a06ac0f72629034e06980d51e62117479f40d588ca117c87540d3a1b23c9423590ca818307b401d408b83de00ea035c03b05c211e2026c7c10de2353c691888b04e9007e026801f245d018e95b803a803f00ec031804d0806007ca0b92b500ea27a200fc04d00ea007c060806308060aac0fa815b099d007e031804d080606f400c801f0276055433d82ab24a6107c4b6810911a61f7436c84e280c700ec02682450116218c035825d0076013412382450116018c035886320e2034c12492f5132203541b8816700a214ba06ac03b009a091c12281eb03de022c031806b10c6100c83880d304924bd444b899111d612748c880bd159a2682069c03b0806505c060855d244d01ae01d806301164c240268247048a26440f580d500d6034c12484031205034e01d8403282e03043e2931b01a612ac378406b807617848a9806a81ab00ec031808b261201341238991080615d411886f1263603040b3941680c700ec0f7808b10c60134122840303d6041406a89a1051e0a2c146819101de279c031825081ab00ec026808b020a07ac12281ef0322091c20180c1023e05041dc80d4828309140c88249051a2e5c34b84f7066e46440a0411f80764c2408f823184921a5c5cb828f144218a208fc4f7066e1d940a085250de1041601d8863048a1ec206ad1910331034e01d85e1080617140de85ab13f213b40609416811701341228249048e264401d81ef0772279c0458051170e4a34153408b807607bc04681d30f4d013601d804d01a901ae276855e809b00ec082808b00d607bc20182ab13ce0ee40268d5d151e034c2ba86f1023e0d347878f0d1db63c5c02d850705a5047e01d84790aa2135a069c03b1aba07bc0f58191101a034c8a2847881a7034c26983e481a7047c773404d807607bc03583b913ce04140458403055607ac15a889701a60b2c520804d04620a941ae8a08856b0aac54787a7232200ec88f81b908e24d1c23c428382ee3baa082c03b020a07bc0494105807626440f782ab24c6023408282ec84db1d4c17441058116109c08282e883c73fcc816819b2199022e0f1806b0fca09b404583b90506)) (q (ReplayFast.packedGroup 6 0x271416a82f9232501c6261812b00de02a4265802321ee3a3c39984c905aa0be48b9813d19c50106017812b00de02a4011803d05760b843df8275232500f60378ac908b21efc30b81ef072d00be041807b025601bc05484cb0046044473c8f8721c200f4846802f21be193402080bf009e113c12382248083437c73c812b00de02a4060802300820d140f6806f01820404278818e8083437c73c843712a64c540cf863e807b39e491784c305f20b8405f8ffb00e2068c856402d83da047c3534023831a008c05e802d007a075c233812d1f7d00f601680bd004604b43ae402d817a008c016812d1f8100b605e8023025a3f2422e8fbc8047044401682350082020401e818d05ba04bc3a28381004603b423a8685006a4332011c03d008206343a2808100d2077c184802d05ba08d407080230222001c87c835d085e30445b582f1219a404c16a82bb027d00f604b866d007a025e0168041010208d407090dd04de04bc0b44081804603fa033c9870569010601180ff008219b401181d300830104033813500d2069c0cd826321f2000c04b8461010207448194097805a430c526812f10f61ae439a408180ce01a40208135034e098c87c8003005a08d43cd82dd00be11848758665025e08fc39a887b22ca248a020c067005a0444020818d00d20244130808103a204e401480970136118410c90ea8137010403481390052025c0488261005a0444861865f01550206033818d00d200b4040902921860684526826310f604bc87c91650e6a3acc00140818082019c0c680690122098401682dd0222118481981a104c604bc87c87350006026401b80e71245019e0c680670082119c0eb8171005a017c0888e651cc601a416e809104c20304045812f1f0a026417290d72026130417c80eb0fe22cfc41f902d11024062033c46703ae00b411a818d1fe6078c03481a703a2428c86c812f0f3619941a38f84807b008c0e9402d804600f4016806703ae119c07b908a80cf008c843846101ee423a016c0230136029423381d7004600b40838ff303c619ec0d38081214500b6033804112fa00b48518e651cc6068491781ef205a022c0ab40a5814a019c0b88119245e07bc0458199026a01044be8263034226ec02081a508c239f40ab9032834b010472c902902af15643f8879303da055a0ccc1a70336098c220902908c240ca09acfef08c23ff208cc9b500ce008c3378295005a1a641b581a5007e01043228779091e14d40868bcd17d2200c5f640a58046026e08380bc807b008c052908d0cf600f40e980bc807b19ec01181d3136a48bc86e803d20621574872865d025e000c86e827b2182190439a8eb322ca2414955403d8006437413d90c10c8200f40fe811100ba04bc04d8735236202644368875102a4b5492740a58222029422e845f0232063484b89b520ea00f409a90b904ee00d40978f8e826b26d483a81fd0cf601a44be829108824014048825b207200fc16b813500263e3a0c6c02301ed00d632082bf0069046601180bd1e0a041e33d81d2814b008c84480a501ff03dc05e40a58cf648bc01189b520c20294866874301fe003c09781f91f06338c342863705c609f486880b523d103fe8668743136a418408882d70cb606ea052c9b50116008c14a82bb005a1a641b581a5139200fc5d284b90c6e080c48d8ff0805b019c96d4023804604bc083402384ea03fc0c6802d011603043908111026204643368427004624449fb922f0c26500493c82b70332073422f8ed31e0a3bb477082dd042a486c0528507167e05dc60f421584c20a6477c87550c6902162498084839b3fc478e81972055063613a8107025e046423481d7025e34d40e68073031a0f9c77441cd805a19b422c8023023e0acc1a9418d884e1a0a08cc02d0cda022c213802312224fdc93c80be820f00b41bc80ff0262008c7d440ff805a008c56440ed867641d2016c0bd00d21d443879013005a07bc0ad81ed1c1e0bb4096872102220e94076823d219a3ef45b59089001e041c37880fe81db02f4034802d03de056c0f682ed1c1e0e943d48751202614ec387812d025e10bc216811906fa0fa4407879b07020e1c866402d817a04bc0fc4023804600b4118815b045a109c336869b074a190c324823b025e0d22016c66d0d36190c00840238182008c116853b084e19b4349818d042a382c0e6802d02e22cfc6128c7905ea1eec17d82d917d6314c076845b040900b610a8e0b084e063421780c10046022c0168cd718ee2cf42068afa805b382c34981cd001e0984390811102320a7414c83b9014a116c35886ff01da0a34095802d07d20bde61282fb17d500b68308399005a3e0a10ac427031a10bc118815b0b2608b429d83a50f520464149842d07d242249978269076a0b742658fbc8233428408c90ad092a04bc7bc418d8d26008c213818d1c160734007821513ce116c35886ff1926327c1da8c12842b109c011818d1c161a4c0e6800f0ae208b465b80c101161c8417b8769143e10ac21d8215076e0cca21dc23108b61ac437f8d2d22b20f441e3906d053233aa215c57102861f9c0ba8b3285ef32dc1308111283a42848448471053a434478e807b2791063611680ff8ae232dc060823102b6022c11e90d313b62bb407f8c6d166632e42fe8c9e804708c4045822d084e19b432287b902b6) (q (ReplayFast.packedGroup 6 0x8607c81c10081004e0fa8013011a008202bc30f17cd00de36c8c628043004c10981ed00421484289852322d6015c3b08687077a0eec3d7813111861cac1e683cf0b5613148b1874e805b0c04134402183ea084c0458013006e023c9178ac90cda248448881310d3650043218649002225542f6802d00420c0a047c9d3252102360348098806f1d4c35a800113f61d440f686050816130480986730262007400a80dd0db21a5c48593b0802707d42b080e7011a32c400984df1705004e0fa80c101ce15840468cb10d3a044439d806d011e502481980eb025a04bc4ff8fc31f12430c01b80ed060a329c0bb81731332004a076cb7d02ee2c32075c69d01421e643fb408d81d6067434e80c101da42bc1de83bb11860ba41f0916d2552023481940ed833a14fc284817727fa083443388c3109e1dac4d240eb86320c4c4d2800516b5039e07380eb01da058c3fd40ed81ce03ac1748417051103ae65881631925039e34e80a1025a01a4107408d82ee1f3202bd16b0a46144c29081ed0ac24ee403080570d3a115c3c18ce318b616ec0a494230a6611ac7f4405783ea0b3400a827f011900e610985230a4200e402b8061019217e406586df05a100e601c87dd088e144c082929701d6018402b40398a4614841ed83cd00020e4c9518061007237e46d9879d1ca1015e29081ed0426258407384570f0603b407a83cd000239443eb805681eb258407380c10426115c04581f50f0603b428487dd088e144c2b08105252e0c8c075c5230a4203aa076c4470a46144c2908fe91c8a390c08292970292316c075c0c90bf20b42073c213016f1d4c3a886b5000210a2055c13b136d02667d4808da0261d42042c15520f6021202cc39b053e00844f38527021a0162042c66d03a61d3c26585790aa204c47d881550116248404287b70e1e00440468959001e002c35089c513f9023649085790aa219b4001839b13ce023490d8133053e05ec4fe408d821a0ccc3d4856909263f8a042c66d03a60ef41dc800b0526054c89b86f1115e31ba036c74121cd017603489fd202500e6390869d077a018439c873d215d006e95f82e88007002400185950b910026001801b001200e479581d702aa3cd201cc00300360024231845f02aa437a00dcd4708be3a02004c01b007248bc78489110012018c18a8ed712423bc402e8f2b03de19b40e987b70e421d3c08e82dd0982046c385870f0e0216ac13484ef040a1eb432480b700da281201cc0630cda002401c40438a621ea201cc9fd0085006e00180630012117c2b0866d031207bc0cb8fff03a605843a740038012000c01c801b04ea0d4c23e81ef023e259c988805e8037000c00d80399d3a39a432389c48037000c01c90d50cda006c26080438e9e074a00dc039003643142c8800321aa248481781ef0012010c4788085032e05847fa4085803643140aa859080870024042403983de006c00180090072010c17c919321ce11a43e3808582aa4c42021c00916de09fc0f690e70b5611a428990f4807345ac00d800309861304021922f16de09fc8738a6108d243d429092b120f23f2c87d909921fa401c25e910f0071010e2c9801b0006114c031940903ea4ac48c99007032e40f200dc0031e423cec323801b089211340f68015122208c40fa815a8037191c6a3800904a20b54025844f0a2609d2001c0031e42006c79a84671e55006e6a3867d0012006c2a880b702aa3cac4fe873f1e821d24696906a8037351c33e8009010a48bc7848d47001245ac9588b6f1dfa298477281ed0a42144c0f784c91e8616ac76b8039098221b42e38f40800711ac02180830132006c917808d22d64ac45b781ed0a42144c7ff819708d611b40048e812122000c8778189099200e43398fc510da43b447c8b12811b0024046401b88d611b400481f50a8e006c74082d480374ac4224861700350266235846d21bd0236740808580be144c16a405f84a20b54025844f0c36185c46584f8808711ac8624035812609845c38069011a4b8402180351f520a540fc80851f323f847f78f590006026408a82dd00be0884491408584ce1c840558f571e8e3d4c7a881d7023a021416e8f5b155a3d7c0fa83e90e8e0dc2055c72102462ab424b84951fea3f7c7ec8f970e8e017c15f84fd1fed00d67ee8ffd1f363fcc7ae81170069026e65c85a7166501c61f783ed160501161ef8ae4805b0ef44eb83ba8047026c011802d008a490c038871b056901c601681ef00460114038844a814b026c7d4802c805f0114017409b805a008c02282bb005f1adc09782d2805b008c0178131005a018a04bc2a3173232941808c2a81030304599407b994e25bc680402f899600bc21382750046464c44993a70c0e40fa038c1ed02b500f64c98f6c805f00bc69f8d3d1e4e04ac0118111099601bc79b8733007a48bc5648f0501ea0b7c20d916b24b245d4020c4f105a900f61188023025600bc79384cb1e6e1ccc01e828b1a7e34f46718345024d00f61ab8022805f00bc020812b00de02a4060802308d601c401e80410996008c11882bb0516224a038c06f0152008c1ab806f0996008c9fb8ac90c7e063c30b874d1d1e07bc227844d09e20f02020c06f0182008c017846b008201c49fb8ac90c7e063c30b8e8f089e091c278810080e304ac03780a90046156426180710c8e) (ReplayFast.packedGroup 6 0x3040c68977007a0024306819107ca48bc564861f183901be556818d030a1ea40f588b720ca063c03791d90fd5063e0c68921030a1ea445b834d1afa1fac48a855107ca090a0c6c1851c1e1ea20c4c7450e8240ca0c2cce30ff6324a0c1c353139e07e20c0c64b0eb64acc3ea87b282ff32143fe8c6c82e71ffc5c14169845e107c69641638d762c220b0cb090f1a2b8a0afcdad0db60f343a7811b0ea5055e04580ee82a73c6c9bd8f80827f13cc2778578824b2d2407e8b3281cb13d41fd40dd82824572040c4930f5100f62bc80228013021423884270026002c004829d01ba0204637870b007a4ec206ec6690026002c26e821303da0372040c0090772109c009829305320a7409f800b011607b40428471099624440988c6f00925004277833512aa14dc4b4839e801304fc33484270026002c26e8213011607b404284710de6054c91789111f5209fc637870b0012130400a804909de20342d580810f52124c71940dd9f2a1d842898015015203940984057859e015a040c08b0182279c092833d073601ec09e87950102045c06e4153827e109c7018153084e004c045922f0996244498f85f682a719a4009800b09ba084c043829b025e04b410480a902a619e41b3915f0efe1abc3584153890a2a9a09fc921084d04f61d58ea6810b04ec0028835226e0f34042811b014902160428139827615e403140858272001441a813b083e44dc1e6866901ce1f0411682bb0786464c490805d010a203209cc005106a04ec20f9137079a0f1c1e4866901ce02ac1de83b90526008c08d83830af21e8c490839e81bb0a1457840578586015a023c04703520372075c13b01d644da09ac3dd079e1a2c1b4413383d60cf49c9937123ca1ecc6964129a2da4afc1dd8362824f0d0c4688b42823b0bdc64f411986162f5208bc41d09c2169a08ac8a703aa064c76441138c4a081c3f783c912b9041e39a838108ce075c7c2410585da010a07fc4d307d22f0a01fc02310161164488861727e202f4094803f066d03f63fc8b4a81f31fac38586b281eb0fa455640ed8f6219c43d68763072903ae1e392be81cf1cbc1a8405f823e017c1e09315011e006400a87a481ab1be469c40c98f4a0b52062c7c3124a34b2056c1971ffa11947f7409f88fa07bc478406786a607e4177812b00cd01b63a2806c813302544ca808b257501b639d806c812f1d4c3a889fb0d0e19d426e83c10ddd023e25493a6811b065412887c5105a1f72041c7c1060501ce009857880d71ca404f40418082350c22e8d36808311ac22f8e6480730fc4328846508d640a2009c039077a004c02081f107fe0574035866d2522486c0c1404180720eec03581f512422b247ed403983ea48bc035869d0082004c04981f503da19b434d861b13a6190c324907b11fa00e2035c0410026024c0fa840b118601ac3d383a9065a01cc1e38423084207c468c815d011a0d82039c32d245e4cfc746406b8026024c020840b118607d4917806b00e6020c04b40738026024c020840b077601cc210816700d607d49178213011e275c0f0857f02fe230c15a84cd090a24040af80a306b6014c16387aa811f0eec21081bf042607b495486770242079a039c073002601040358093011e102a04bc24f0605023e461868c80e7004c0498041081607c41ff815d1a3206f403583bb065a230c0fa922f042607b42bf8673098201cc1cf83d70a3a1ebc046c9cf04d901ce34083850e464acc48582af15e901ae1dd801301260104205821303ea4514211860d22da1f54388821d0ede07c40de8d1902ba0ffc3d7808d044e4702020c5130a42004c04981ed008201ac3e088c30a82043449987d7077a018425483cd0b5606e40f586ac80d70104291852100d635745628073077a0ffc3d740738082148c0358d5d158a06f44b08513002607d40f680fd00e501ae020896103ea004c03592a3077a01cc11481f080e701cc181406b8082148c289852100d60eec064843107fa0d941ed82d4811b07ac129406b8082258400985230a261484196806b06d22b1404682e9260a2b12046c67f03e101ae1e683cf05a9010600985230a2614840f6916b00820ef41dd87af118641b439583cd079e0ffc06d808300d6023c3d483bb03d61834046916c811f29ec2e6406b877611e403581eb0c1a023695485ab03e21314376404192c2004c049818100c2010413390af07163c3a020c013030245ac4b081f50a46144c29081ed00821d24086922f0119020e041834d14d9023600980930e1600e2020c09300c245ac3648041245e09c401c87c314da044c49e84c88083024c12482c5008201ce917857c8083010452f8a45155a061443e4041869a02b476240398f520c0c23c84d304c9004e1098013008201cc2908523088e00e4046869d123e19a43a7929d011d0236046801300e600e422385230a4201041098753260a023e4a58ac501aa0f3c3d7408d802601cc01c83bd11860eec22284470082084c04686b500020412046d17f08fe0c84174407380263e8c020c0130426032c02085210a462b144b08039016e1ebc3ee83cd11f5010600981ed20f604ac0fa82130026010405b820f00e61f74097840b118648bc06580c501821ad499d84ad0002147428f8b4d20da09644d283e1010614e41f8874502ee025a020c69d0c260ac48a88c0906a5)))) (q (q (ReplayFast.packedGroup 6 0x3264a154145828a1f4c3fe8c99093d051664f8aed17e2311208dc0c90d3a2e8408480b502e5046606081248207159457640e1825a083a059c5210865026e039800b0af207b4478809b0b5502ae336811f06a611f43a382b311e1026e09f883680c33cc477583771e05012e0f587c3122a01743ed4037874200dc0f682bb009601840f5815b002605a491782a5025a021c1074061809600dc06082bb03360ba43e088c3000a176411b8061075617d2030c4d502ee022c0608cb915da026c0308c4502920fcc432886710b2213c0e381ab014e01dc0108130809700dc0f6804b0026018a025c03701820aec0118561009602ac059807b0372049c29e8103013502ce1d080ab13ce012c01b82bb0166383c3f582b1002203e49128757163204ca059cd490fd502ae6be804b006e008c2b082bb0116030403d842f02d60db41308cb719722ccc576809b0b7a176c0db8177083a0fe44338869282a504c40e8143028a31141d88327028e226c3ca879717aa0cac40983c50552068a030cb3302ee0632025c3a1006e008c390808b01820aec27d8249118606944f3815f009602ac194810d00c20f2c1e682a1023625fa055c02302be230c124821303da1dec28a84890d62021436588e480c30e8419483c700c1012e1d0802302be0aec0d288c304921c8404580c109f60934122824b00961d443a780ab0d9607dc1c8806180c20eac33082fb1805018665c83411666324c5768c1305023112025c2bb202500de01e83a1031200dc0258005016601840ce817309be0ebc00c856a81670e840458189006e012c00280c1033604642178cb915da327c5ea80b307ea403407092b88233046409e83a702ea32e45768c9f03b249ba09ec17f190102ce65c8aed193e32c45ea860310ae442c937816d25b206a2025c03703120ba201bc18904620e840dd80371156103c92c811f002a013c02580a9059602cc09e83670862461c2a192ac806f008c2b081bb01820db43908189011600dc12482cb19ba10bc3e48cb915da327c5998c930682189c0c693ad18261ef420e81b5029612041fa895102de215c42d82a911aa227c2878759067e0caa0e5c3e9039100de0dd8037023e08c41a981f908aa20b40958183108622ba0e2c1f905aa11540e086588167047c0608231011632e45768c9f166632dc20e85df029629a4a0a885702da442c4dc80e1016622bc3d186f126060f5442140b3a21626e40708019060603a40ee40378376022c0c480230ac201bc0e28303075e2bb464f8cb7090216e40a58a6910b62354285850f0b161d9c3e588af0392029c0598bd5183600dc41b41c580de0e840dd808b004615842178aed193e32dc24085b9029629a442d88d50a16143c2c5876713b61f2c19681c9163202cc5ea41bb8182279c1d481bb0e12039a0ddc189011606e465c8aed18da327c59985fd196d06e64f183a70471062601180b5046215443ed92bf0482231c1ea87eb0312001408c842f10fe06a617f8c12831305a405a83a107521f0c01983e1113205d403681890b1a152c16a41a78cee4aca0d2c2730af2230c1c789e6834709a460941a183da16ac32683c10d5627fc05086e682931ff4622814915d9062e53d818a833f18bc162419b864a2d1a0ccc2491556101c9bd837a832707c445b8478831f45ac15182a70ea21a1c16691cf0e1e00545b38389241103f606181eb01160f7c55e870b0c19030e07e803d056203f41f680230e1601260c786b5000201cc0618155007a07ac0e285610ea234b43069159001648943d983d907a20f1c1e9895d027e4e4c3ad8477151e01bc29b85bb0286072c42e885b117e213c024911d1632029c1d081c90946117c0d84049809211620c7c03d0e9e00243a940fd969603f45a480c10f7a09240c78b15167e230c58e84190026057c59e834b05f62ca41d68b1a831f04ec03180c1202e216c46a814b0ac2063c58e8de7082a2cf43b383e90a1d063e1248b1508221ef41d182fb061a2ca458d83ad161d06369d68cb9111a2cca0acc1eb0df503961fc8cb2819301cc0118092811b33cc25a8b0880bf09841de815880a315cc56b8cb68033047c1308275002600640e181c106aa1ad4956835300961edc014401984ea098400987b700a211f408f8019011a4b5c02f408d803209d413080130f6e014423e811f229a49ac02fc6890191006600c827500a2098489f868901ca0b5200cc27504c2004c3db805108fa047c02f801905a649ac34493110079017e13080130f6e014423e81ef023e196495681f90b321a2402f87a5011901460f7811f00ea060c028815a8307070405486590da10146130807500a24b5c33d818308fa047c0c2818e80a3098408f80750cf6060c8a6818d06a61ad41aa847d00a212bc0c7d311245d063693580bc80a30d4c37086d704c201444ac8075248a090417441858ac61a3c143894483074a4448f864306a50146130867b00a2247c13080510cf627441a9405184c20144091811f00ea4b5c935914c80a301440c14123a806048c77a828720ad048e13c827b1e2504562b0834f0362213442c8095004e04c476d8085014e0ef41dc81c726aa2b6205fc7210e821cc47c4841f1f19029605f8123022901be3d4818500de063c0c680a500221ad4238864300021ddc0c8ca150a921aac0aa8200831f1ea40f5806f030a) (q (ReplayFast.packedGroup 6 0x6c17486050ea21d4c09886730d6a12b400085448037008c2a380070f86071200cc0050025003631d82c1063e4de4108400580460554003800d000a1b6c83d4005801a1f040118019010a1d3c35a8001000a06cc56440058046003400c8921006e004434880e7010a0014003813100ae011c149922f05762034013845f1db6104c011800d0032248401b80110d22039c0028131008e021402b829301f650048ec880d000e009c22f8f190fc648bc15d874f0d6a00043e0802102aa188c09f85ab014e11dc25385611932021c16b801b0229009e7868fe3032e407a00dc45f07d21244580853318a90066302802c801b008c07b800d0142009a006c00d0d6a00043e0802302aa001c37082d5229a04fc095822b00a1003601180f70f820554060800d079a00642bc8825004d006607b800720fe0282009c00700cd0046011802502aa022c008869d00e6004c490866d0aa21a6c90d86430c9226dc00c830312ee382c094800f0776016200cc02300221a74336869b0c861d3c3248073004a055438784c112b24dfc34493108023008c039800702aa009420580370f4e0eec05a80110ea21d4c33986b501ce0004181818513f900460118025000e01cc01b87a7077602d400982e9004e006412b40078022006c003802301661f74025836e802300440368007004602cc00888ab13f6063c009401b8022383c003916b0022008c017801300e6006c35b8a6b024500be3e1802f0097001c008802100461ad49d380010a260682017c00722d6008c008802f03ea012c1c6402f8046001c05980110af21124353844b0d6e186c30b8131002a088c05a8609121e455200dc023000e02cc00993a709a21adc001810d0d79001e010801b002200842d187c30f820f8c00384e500320ba40418025012e0a8a010c2130045006e011802f0a2609540fa922f0a42008408f801102020094086813101964a5c04483d5019a006a017c0210022008c2bc92590aa2151c12a802f00320154151807503060b5202ac25701d62692010c011004600842bc854704aa1d4a010c0b700234a3404886470046004c34884dd03ea144c109801104aa09fa008d28d0122191c01180130d221374289821303da004401080550262503416785ab22d6131494e405581964fc2010cfa7053621e2008d28d0e9e132c946809100461d3c01280030a420434010801100460244009928d03ea002410986470d22137401281310a264a5c1ea83db0a4220dc02a922f0eca03b408c807b053205dc1608dd080434a340088091251a008c0fa874f0012111c323802104661bcc290810d004a004c41b86390046022c56a81f50ac20e841dc92090f2a01ec08c8177022e06b45e34021a51a024401181f50e9e00242908213004a191c009869109ba144c966802102624a5c1ed83cd06d20a641c94091a7b6464c12893db24ae0054054802302aa4a348c985790462023c3368544811304ac02bc023004a022c0988057011234b2046c0231a5a0094098808b01130ad4a0081e480af009409880a70046084c04582f100ae1d443a786430d6a0ad4266940108ee458c48883310576021e043808905f6324c209848103922bb2044cc1d15b630940a781ca810f2b545f3856d03962faa02bc02505d2014615a80f7005b008c1648026804b01b4012813b136e00b4064869b0c4219a44cb402d80da009400288e90096008c01b8089053a0a5434880e700a215e42078231025e04b404c802d0e8e1b2c31182f1124227cc063933d0411014615d808c804b01b4025802301221d3c334812f02aa0094043800b0152137402e402d8972015a012c023025e022c036804b01221d3c334802500260c0c34d8ba50e1e00b402880370b020472048c04b00da1d1c0468c1b00460554096812f009601b43a3808d057614ec35a80010c86009433e8561006e01dc14d869109ba248498882b5090a458c037820909ce4d0c0a181b110a222f423983e9085a1202046cfa900d90096036804b03d602443218747011a456469683c707a63db414d80e5004a04ca072c06d0122190c011804b0e8e34b435a800103210246008804a811b012c0968a3680db01b402587530ea2192c35a8001004619cc26e815500b901b602587530d6a00043a8802300da01a480982bb0b32055402e8e871ce21174751406d811a0324045853b0046004c02587530d6a00043a88561006e01dc034891501c2024426087eb02aa4c4403683dd079e0d7a046c04b0ea61ad4000875100460234070c7c102760172046c023122a012c3a880870fd6022c8098547057614ec339870f0ea6158401b807700da358c34b8051011a12d408e408d95da061c046406d93b605847538bf10859012e02582610192022c011869d002600dc03b80e105d201b405a810881c3008c3ee804b04c21a74064823102760014097812d00d202a400c805d0d520f1c1e5840105e60ef44ac83388097046c04380e10096008c2b0803700ee022c036800501ca33ba036c561160e33bc03684b481cb039464c84b5160d03965758bd717a501b61f680e48097046c0a3814500da1ad4000802302aa012a070c0e10045051e0438089006e4bb420f87450e6242ca0a2c02305d20014043803708ae0514070803c828b008c06083250ac200dc03b82bb011605141d9817f02ea076c5858cb919ea) (ReplayFast.packedGroup 6 0x1ad42da83e9094a231445a804308dd0066009802508aa02a40108023005a00bc26e80190366012a00cc0250042008c0258005004a006400484fb03f6004c33e803502960534006829d08aa02a4016802f09ba055498889fd0e9e2b8c016802f001a039c5b6916280330014009802d001213ec00c809501ce009c4088192804f004c01684fb0012006404a8455015200bc26e81b3002600b407380250042008c01b4019804a008401180190aa6012a00cc005004a11540548023002600b401784dd0012003401591d9036620440148aad00a6087c1f48299051e086c31e839b004e3f447fc8f5706ea0062015c00502e2029407a81cc805300140128455015205c40118013005a00bc26e8811155a0fa40e68155262227f4242885313e600a2012c1ef000a008c00984550da202aa011c00503de004c01684fb2326495c9ed811f002a00ac22c847d255a1df42a24013800a008c0048025002607e41a986df03d1004e0028009004614b4028801300d21d4405480e08027001401180090a5a009403783e9000a01bc01081930086004c7c0405180460094010804b83de0bb401bc06f006e0df2012c005170d008e3a8802309f600943a9403783de00141458104804b07bc35a8001009600dc047802502b5012e05e804102aa27f42bc40238ea207bc01184fb00961d4c45580250515012e27d808f0ea500960f7857902aa49640069315274e00540c1942d0a89008e05e815509f615e400d84c10ea1006e05e801b1cfa39ec988401b80364c4469c84651cad006e69d84651cb100260f784fb028206f400487c106e60bb42bc800f13fa1d42004c0210036100c702800509f60504004834d0f52010c45583e91e3601a4085401b83de006c65b8bd507ee13ec0a0815b0af216dc0128cb90bbe00241a68171001a0bf4609805101d2008c37889db188a10f4636804b115e250c31586fd0fa1008e0f7800d01d205040ad8579037a033c22781370b46008a028c00509f61ea4455804301620fa40a9401b80120c44028801b17f901460028009060e09a4012834d001a0aac2018d07003e2a3c1738043013a0efc1f482971e3605d497080652051012e1f5800c80931884089404782762112022c00d174100f609d848c806f07b48b9402f8d260032016c691001900ae36f80d1001900863f5800503de22dc8328021002215442bc402582ce0492004c00508f207bc0a0815b002200242bc4011800a00ac15681f502ae1584012816700221fac6be8795005a01bc707867d024e0c9c46f88e1117a215406f81af09a613aa016c1ef055a06f433b8164802300140f7802b055a07d40ab802502ce06f400682610022059455581990492067c03e85410e0e069c06c80d3017200e40bc8177005a3ca40358f2c805b00142c44011800a00ac15681f502ae00940b380112812010c092839d050500ae0f782ad03ea06f4214809f0ea1009615d81ef0282056c002834d004a1f0c3e08478804b00141a68167004a00ac23c800501e100ae002834d004a00ac0168e0f08f100b60f78005155a2ac40b38141037a003413f809b12420c5424184c10d62028c23c815902ba073c275892b07720af2015c005005603e423c402b800a11e438587eb0e9219dc0c04025800a01dc0b381bd06e62aac124819f00fa150429280d924ea07cc05c81970071008e0ca8353027e20b2010c0050a19006e3fc8bfa803300140c5400d801a1c3c3a8800d0e1e18543a7400d801a22dc00282eb0032092423c4013815e1594501400d800a07bc00c800d023e11f436f907b255a1f7c3a98707123d003600d870b00260c0c4ac800500361c2c009800d0042010c29c402180420044324869a8043001400c81f10806006c3858013001a256418187531d3e017c23c807f139e0d6415c401b803200443a8869b0db21d3a00cc00514b9004e002824914b90046383866d0ea1003e005807c801b0014049400b800a24f2003c1f1000b0094045802301820014009801901ee003400380098aa21c2c3bb4007804603dc4bb80210022002c19e800f124200dc0038561007a00245648d7b01f2102405181430036187c015939701fa11ea015c0450f9e01c4024401b806e158400d93971859006e58b80c3157500360118019124203dc00980050232003401e922f00f60024564858302ee187c0d1400d8046006407b8721124200440058013000a001c08881f50aa2115400d81c307b60f340e085a900021dcc054817b136600a45d5837f005620dc21f89c711161bc46618293001a020406a400d8002004413080070222363c7098dfb05ba003200dc455004615440fa853b0026001400c892100de004400589c501ee05542b08315262227f4098847709061d3c42980a70dde1ad410589f32636050c3b387a1196e10b41f485b50c66129200cc013000a008c0aa800700320ba408c86050ea21d4c09886730d6a5024000803902ee01ec0fa89fd000e008ca0480390f8a010469d869706fe02b200cc02302aa008400c85470aa24afc1ea80c48033001c01180370f4e004c0aa8011245e006426590130e2204c4a008b6306420cba00cc023245e1f0c00380370f4e0084696860d042e19dc19781210119004e002802302aa00440038021003200f49178013016e0a8c1778353229a44640444019800a008c0aa80210032))) (q (ReplayFast.packedGroup 5 0x12c01c400f828206f402f8a2d0da610e448685a100cd002e0018023000a059c01093a700b601bc02a803100da02d42a983e9006605d4814400780ca003c0294005800a00740018057000e011c00587c100ba016c01085530f6e154422981b304be26f40308008800b00740118057000e011c01093a700b6001400c80bf009201cc3fe803719d1007602a914500390066010801f005600640124023803a008c8a286e9000e4cc402a40238aa6000e034827500b60084031813b028201bc01180bd274e1a9c001875f006e058c012402384ea018c09d806f0282115402d80210d6e01e4083803706fa2c02010c2bb008600748a280551186015c202803d06521b8c3bd8715117201ac0108029006a009c01d87b500ea0112010c05700421cc40118cb911de2e0c03ad337001100be396802e80e71f4c0124009801204f2038c1ef01b901b600483e080d700240cd4069801203da033c1ef0189006607f801880cb00240e94005800a14b2018c0090061016e004805b003100ce004803280bf00240be405d869a006202cc0090fb9015e00c800905b5015600482e880a7002459b4051801207bc354404b800a31ea024ca030031010e00280ee807f038c00c403b862e006201bc0af003100d60048d0e805f0024619402d800a043a015c00919dd00a60048cb0804f002462d402580122c1a011c31b0031008618e8018803f0024671401d801200140a84013837a004a00cc005154200240028019157245140a84019801200140ff40138176007a008c47d023e4c42006c47d023e03cc988400983de00140098155002207c40058009001a00bc0168921116e271409081e7078e108400c85790a76008c12480e71b5a036c1dc89e7086a2aba00cc00500260554006802f138a002c0168121002207c415d89111f52007400a80190326009406b8810801b00140f7801302aa00440f8800b001a1d443a986730996502437681e707ae1084212805d04ba4f9415182a513fa193c1dc826b0af1004e0f7800905da056c14581ed1156004c3a880bd0ce60e7429d8020802707bc00282ed051601bc0ad81ed002207c400488b70206008c23c853b069a02bc01f8fa9002500960f78586802307bc0028167001641940088373001e00943a84011800a07bc008816720ca15e429d8009004300840114025802215e40a087c113f9008e2168c9e803307bc17685790f8204ec01093f70242079c7ed83c70f62012401d4013800a010c7634009804613ec0048579004209d4025400980460094010804b000a0094004801901b62ef412480a7004205c4009802d005e137433e8155262227f423b874f00de) (q (ReplayFast.packedGroup 2 0x47c35a800703f200240008010801320c4020801a800f11f42cc93150966013c00b80150012001c0084009a4b2168c09a807100ba0132003c1bf1232003401640058046000c010805b274e01740028141037a059c02c80070016101c007806b003205d4004804b03663b44028803f002600bc60940198aa6) (ReplayFast.packedGroup 0 0x10800102720072000c0030042008c002806908fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36061 : (runProg 6 (evenMask 217) (s36061,get4 s36061 0) p36061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h80 h88 h96 h99 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3278 64),(R Z7269 u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4574 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),Z5516,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6371 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z159 12),Z3505,Z7559,(R u12 Z159 12)⟩,⟨Z1005,(R Z4815 u96 96),Z1005,Z1005⟩,⟨(R u109 Z1906 109),(R (R Z5702 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2644,(R Z6612 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z340,Z3792,Z7844,Z340⟩,⟨(R u24 Z1206 24),(R (R Z5175 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2150,(R (R Z5860 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u103 Z2816 103),Z6807,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z551,(R Z4147 u96 96),Z551,Z551⟩,⟨Z1391,(R Z5369 u96 96),Z1391,Z1391⟩,⟨(R u45 Z2298 45),Z6102,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,(R Z6993 u104 104),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3341,(R Z7345 u104 104),(R u65 Z26 65)⟩,⟨Z924,(R (R Z4682 u60 60) u124 124),Z924,Z924⟩,⟨(R u93 Z1591 93),Z5567,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6428,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3591,Z7690,(R u65 Z227 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z4856 u60 60) u96 96) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1947,(R Z5736 u96 96),Z1947,Z1947⟩,⟨Z2681,Z6660,Z2681,Z2681⟩⟩,⟨⟨Z366,Z3821,Z366,Z366⟩,⟨(R u24 Z1226 24),(R Z5248 u100 100),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2176,Z5962,Z2176,Z2176⟩,⟨Z2840,Z6843,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z575 12),Z4235,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1413,(R (R Z5412 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6154,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,Z7064,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,Z7490,(R u65 Z63 65)⟩,⟨Z960,(R (R Z4727 u60 60) u124 124),Z960,Z960⟩,⟨Z1736,(R Z5602 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6508,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z3660,(R Z7741 u104 104),Z281⟩,⟨(R u24 Z1108 24),Z5073,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R (R Z5758 u60 60) u100 100) u124 124),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2754,Z6714,Z2754,Z2754⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨Z1316,Z5298,Z1316,Z1316⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6874,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4354,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z5438,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6206,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7145 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3458,Z7524,(R u1 Z102 1)⟩,⟨Z989,Z4787,Z989,Z989⟩,⟨Z1832,(R (R Z5651 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6544,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3724,(R Z7799 u104 104),Z300⟩,⟨(R u24 Z1156 24),Z5118,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z2053 u39 39),Z5809,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2777,Z6757,Z2777,Z2777⟩⟩,⟨⟨(R Z506 u76 76),(R Z4009 u100 100),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1354,(R Z5329 u96 96),Z1354,Z1354⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨(R u113 Z2933 113),Z6921,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4458 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),Z5474,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6268,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,(R Z7219 u104 104),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R Z3290 u60 60) 64),Z7279,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4583 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,(R (R Z5529 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6380,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z179,Z3547,Z7590,Z179⟩,⟨Z1009,(R (R Z4823 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1925,(R (R Z5713 u96 96) u100 100),Z1925,Z1925⟩,⟨Z2651,(R Z6622 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z344 103),Z3797,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1210 24),(R (R Z5190 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2157,(R (R Z5866 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2820,Z6813,Z2820,Z2820⟩⟩,⟨⟨Z557,Z4163,Z557,Z557⟩,⟨Z1395,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z6118,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2993 u124 124),(R Z7010 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3357,(R Z7354 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z928,(R (R Z4698 u60 60) u124 124),Z928,Z928⟩,⟨(R u93 Z1595 93),Z5572,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),Z6436,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3602,Z7694,Z255⟩,⟨(R u29 Z1044 29),(R (R (R Z4865 u60 60) u100 100) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,(R Z5742 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z6676,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z3830,Z380,Z380⟩,⟨(R u29 Z1267 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2180,Z5974,Z2180,Z2180⟩,⟨(R u64 Z2845 64),(R Z6857 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z585 12),Z4247,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u12 Z1421 12),(R (R Z5416 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2326 109),Z6164,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,Z7088,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,Z7495,(R u65 Z67 65)⟩,⟨Z969,Z4755,Z969,Z969⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z5610 u100 100),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u113 Z2552 113),Z6515,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z288,Z3677,(R Z7745 u104 104),Z288⟩,⟨Z1140,Z5081,Z1140,Z1140⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2760,Z6724,Z2760,Z2760⟩⟩,⟨⟨(R u12 Z471 12),Z3880,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1327,(R (R Z5310 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2218,Z6014,Z2218,Z2218⟩,⟨(R (R Z2887 u104 104) u128 128),Z6887,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4362,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),Z5449,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6216,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,Z7152,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3465,(R Z7539 u104 104),(R u99 (R u65 Z118 65) 99)⟩,⟨Z993,Z4794,Z993,Z993⟩,⟨Z1836,(R Z5657 u96 96),Z1836,Z1836⟩,⟨(R u113 Z2602 113),Z6552,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3739,(R Z7804 u104 104),(R Z322 u39 39)⟩,⟨Z1192,(R Z5141 u96 96),Z1192,Z1192⟩,⟨Z2083,(R (R Z5815 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2782,Z6769,Z2782,Z2782⟩⟩,⟨⟨Z510,Z4034,Z510,Z510⟩,⟨Z1358,(R (R Z5337 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u12 Z2249 12),Z6064,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2952,Z6948,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4502 u60 60) u124 124),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1501 29),Z5490,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6276,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3237,Z7242,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3320,Z7310,(R u1 Z14 1)⟩,⟨Z905,(R (R Z4611 u60 60) u124 124),Z905,Z905⟩,⟨(R u29 Z1557 29),(R Z5538 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2499 49),Z6408,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3572,(R Z7607 u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨Z1023,(R (R Z4835 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1935,(R Z5719 u96 96),Z1935,Z1935⟩,⟨Z2661,Z6634,Z2661,Z2661⟩⟩,⟨⟨Z353,Z3809,Z353,Z353⟩,⟨(R u24 Z1215 24),(R Z5212 u100 100),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2162,Z5871,Z2162,Z2162⟩,⟨(R u103 Z2827 103),Z6832,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4179 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1404,Z5399,Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z6132,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z7017,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R Z7370 u104 104),(R u1 Z38 1)⟩,⟨Z933,(R (R Z4710 u60 60) u124 124),Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5578 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6444,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,Z3633,(R Z7707 u104 104),Z263⟩,⟨(R u93 Z1082 93),(R (R Z4891 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,(R (R (R Z5747 u60 60) u96 96) u124 124),Z1968,Z1968⟩,⟨(R u113 Z2720 113),Z6682,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3850,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1287 93),(R Z5264 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,Z5986,Z2184,Z2184⟩,⟨(R u64 (R u24 Z2849 24) 64),(R Z6861 u104 104),(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4302 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1435 u60 60),Z5422,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2332 45),Z6184,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3048 u124 124),Z7093,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3436,Z7512,(R u65 Z71 65)⟩,⟨Z979,Z4769,Z979,Z979⟩,⟨(R Z1763 u97 97),Z5623,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2556 113),Z6522,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3707,Z7750,Z292⟩,⟨(R Z1145 u88 88),Z5093,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2042,(R (R (R Z5787 u60 60) u100 100) u124 124),Z2042,Z2042⟩,⟨Z2768,(R Z6740 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z484,Z3888,Z484,Z484⟩,⟨Z1342,(R Z5317 u100 100),Z1342,Z1342⟩,⟨(R u99 Z2223 99),Z6022,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6903,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z710 80),Z4386,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1489 93),(R Z5459 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z6238,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3183,Z7178,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R Z7543 u104 104),(R u65 Z128 65)⟩,⟨Z997,Z4800,Z997,Z997⟩,⟨(R Z1840 u35 35),(R Z5668 u100 100),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2612 113),Z6560,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z328,Z3759,(R Z7810 u104 104),Z328⟩,⟨(R Z1197 u88 88),(R Z5147 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z5848,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2786,Z6774,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z515 12),Z4043,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1368,(R (R Z5349 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u12 Z2257 12),Z6078,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2967 u60 60),Z6953,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),(R Z4538 u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R u29 Z1505 29),Z5499,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6284,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3261 u128 128),Z7250,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z7316,(R u65 Z21 65)⟩,⟨Z920,(R (R Z4663 u60 60) u124 124),Z920,Z920⟩,⟨(R u29 Z1567 29),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R Z6420 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3581,Z7618,(R u1 Z195 1)⟩,⟨Z1030,(R Z4850 u96 96),Z1030,Z1030⟩,⟨Z1941,(R Z5732 u96 96),Z1941,Z1941⟩,⟨(R Z2677 u100 100),Z6648,(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R u24 Z359 24),Z3816,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1219 24),(R Z5225 u100 100),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2170,Z5954,Z2170,Z2170⟩,⟨Z2831,Z6837,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z568 12),(R Z4209 u96 96),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1409,Z5404,Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z6146,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,(R Z7045 u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,Z7377,(R u1 Z43 1)⟩,⟨Z953,Z4719,Z953,Z953⟩,⟨Z1723,(R Z5588 u100 100),Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z6502 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3652,Z7712,Z270⟩,⟨(R u24 Z1096 24),(R (R Z4902 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1973 u104 104),(R (R (R Z5751 u60 60) u96 96) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2743,Z6692,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z434 65),Z3855,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1304,Z1304⟩,⟨Z2188,(R Z5998 u104 104),Z2188,Z2188⟩,⟨(R u24 Z2853 24),Z6866,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4330 u100 100),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5432 u96 96),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2336 45),Z6194,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,Z7121,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3452,Z7517,(R u1 Z90 1)⟩,⟨Z984,(R (R Z4781 u60 60) u124 124),Z984,Z984⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R Z5644 u60 60) u124 124),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨Z2575,(R Z6540 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z296,Z3716,Z7757,Z296⟩,⟨(R u24 Z1149 24),Z5106,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2046,Z5800,Z2046,Z2046⟩,⟨Z2773,Z6748,Z2773,Z2773⟩⟩,⟨⟨Z502,Z3991,Z502,Z502⟩,⟨Z1347,Z5323,Z1347,Z1347⟩,⟨(R u99 Z2230 99),Z6036,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u49 Z2902 49),(R Z6909 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z746 u16 16),Z4422,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5464 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z6254,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3206 u128 128),Z7205,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3498,Z7552,(R u12 Z146 12)⟩,⟨(R u24 Z1001 24),Z4804,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u45 Z1879 45),(R (R Z5690 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2616 113),(R Z6604 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3765,Z7825,(R u103 Z333 103)⟩,⟨(R u24 Z1202 24),Z5158,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2133 u97 97),(R (R Z5854 u60 60) u124 124),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2810 u39 39),Z6799,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z522 12),Z4131,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1381,Z5361,Z1381,Z1381⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6088,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R Z2972 u60 60),Z6985,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u96 96),(R Z4547 u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨(R u29 Z1510 29),Z5504,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u64 Z2452 64),Z6358,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3268 64),Z7255,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3279 64),(R Z7270 u104 104),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4575 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z6372 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3506,(R Z7580 u104 104),(R u12 Z161 12)⟩,⟨(R u24 Z1006 24),Z4817,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5705 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2647,(R Z6614 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z341 103),Z3793,Z7846,(R u103 Z341 103)⟩,⟨(R u24 Z1207 24),Z5181,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2151,(R (R Z5861 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2817,(R Z6810 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z554,(R Z4151 u100 100),Z554,Z554⟩,⟨Z1392,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1392,Z1392⟩,⟨(R u45 Z2299 45),Z6106,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,Z6994,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,Z7346,(R u65 Z28 65)⟩,⟨Z925,(R (R Z4683 u60 60) u124 124),Z925,Z925⟩,⟨(R u93 Z1592 93),Z5568,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),Z6430,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,Z7691,(R u65 Z232 65)⟩,⟨(R Z1038 u88 88),(R Z4858 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1948,(R Z5737 u96 96),Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z6664,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3823,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1227 24),Z5249,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2177,Z5964,Z2177,Z2177⟩,⟨Z2841,Z6845,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z579 12),Z4239,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1414,Z5413,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6156,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,Z7082,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,Z7491,(R u65 Z64 65)⟩,⟨Z962,Z4731,Z962,Z962⟩,⟨Z1737,(R Z5603 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6510,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z3672,(R Z7742 u104 104),Z285⟩,⟨(R u24 Z1111 24),Z5075,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5770 u100 100),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2755,Z6715,Z2755,Z2755⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨Z1321,(R (R Z5300 u60 60) u124 124),Z1321,Z1321⟩,⟨(R Z2213 u35 35),Z6008,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u24 Z2859 24),Z6875,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4355,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),Z5439,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2358 109),Z6210,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7146 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z7525,(R u65 Z115 65)⟩,⟨(R u24 Z990 24),(R Z4788 u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1833,(R (R Z5653 u96 96) u100 100),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6546,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,Z3733,(R Z7800 u104 104),Z308⟩,⟨(R u24 Z1158 24),(R (R Z5124 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2054 u39 39),(R (R Z5811 u60 60) u124 124),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2778,Z6758,Z2778,Z2778⟩⟩,⟨⟨(R Z507 u76 76),Z4023,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1355,(R Z5330 u100 100),Z1355,Z1355⟩,⟨Z2243,Z6058,Z2243,Z2243⟩,⟨(R u113 Z2934 113),(R Z6924 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4459 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1498 93),Z5476,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6270,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3216 64),Z7238,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z7285,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4587 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5535 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z6382,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3555,Z7591,(R Z188 u76 76)⟩,⟨Z1017,Z4825,Z1017,Z1017⟩,⟨Z1928,(R (R (R (R Z5714 u60 60) u96 96) u100 100) u124 124),Z1928,Z1928⟩,⟨(R Z2652 u60 60),(R Z6624 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3799,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1211 24),(R (R Z5191 u60 60) u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2158,(R (R Z5867 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u103 Z2821 103),Z6815,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z558,Z4171,Z558,Z558⟩,⟨Z1396,Z5386,Z1396,Z1396⟩,⟨(R u45 Z2306 45),Z6120,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2994 u124 124),(R Z7011 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3359,Z7355,Z35⟩,⟨Z930,(R (R Z4699 u60 60) u124 124),Z930,Z930⟩,⟨(R u64 (R u24 Z1615 24) 64),Z5573,(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6438,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z256,Z3613,Z7695,Z256⟩,⟨(R u93 Z1070 93),(R Z4867 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,(R Z5743 u96 96),Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z6678,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3843,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1278,Z5257,Z1278,Z1278⟩,⟨Z2181,Z5976,Z2181,Z2181⟩,⟨Z2846,(R Z6858 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4251,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u12 Z1425 12),Z5418,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2328 109),Z6170,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3045,Z7089,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,Z7496,(R u65 Z68 65)⟩,⟨Z970,Z4756,Z970,Z970⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R (R Z5614 u60 60) u100 100) u124 124),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u113 Z2553 113),Z6516,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z289,Z3679,(R Z7746 u104 104),Z289⟩,⟨(R Z1142 u88 88),Z5084,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R (R Z5780 u60 60) u100 100) u124 124),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2762,Z6731,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z472 12),Z3881,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1328,(R (R Z5311 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2219,Z6016,Z2219,Z2219⟩,⟨(R (R Z2888 u88 88) u128 128),Z6890,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4366,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),Z6218,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3169 64),Z7158,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R Z7540 u104 104),(R u65 Z125 65)⟩,⟨(R u24 Z994 24),Z4795,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1837,(R Z5658 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6554,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3741,(R Z7806 u104 104),(R Z323 u39 39)⟩,⟨Z1193,(R Z5144 u96 96),Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2783,(R Z6771 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z511 u76 76),Z4035,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1359,(R Z5342 u100 100),Z1359,Z1359⟩,⟨(R u12 Z2251 12),(R Z6070 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2953,Z6949,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z807 80),(R Z4519 u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1502 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z6278,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3258 u128 128),Z7244,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R Z7312 u104 104),(R u1 Z18 1)⟩,⟨Z906,Z4619,Z906,Z906⟩,⟨(R u29 Z1564 29),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2503 49),Z6410,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3574,(R Z7608 u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨Z1024,(R Z4839 u100 100),Z1024,Z1024⟩,⟨Z1936,(R (R (R Z5722 u60 60) u96 96) u124 124),Z1936,Z1936⟩,⟨Z2667,Z6636,Z2667,Z2667⟩⟩,⟨⟨Z354,Z3810,Z354,Z354⟩,⟨(R u24 Z1216 24),Z5213,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2164,(R (R Z5872 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2828,Z6833,Z2828,Z2828⟩⟩,⟨⟨(R Z562 u76 76),Z4183,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1406,(R (R Z5400 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z6138 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2998 u124 124),Z7029,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R Z7371 u104 104),(R u1 Z39 1)⟩,⟨Z934,(R (R Z4711 u60 60) u124 124),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5581 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6494,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z3635,(R Z7708 u104 104),Z267⟩,⟨(R u93 Z1083 93),(R (R Z4895 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z5748 u96 96),Z1969,Z1969⟩,⟨Z2731,Z6683,Z2731,Z2731⟩⟩,⟨⟨Z406,Z3852,Z406,Z406⟩,⟨(R u93 Z1292 93),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,Z5988,Z2185,Z2185⟩,⟨(R u24 Z2850 24),Z6863,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z618,Z4314,Z618,Z618⟩,⟨Z1441,Z5426,Z1441,Z1441⟩,⟨(R u45 Z2333 45),Z6190,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3049 u124 124),(R Z7099 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3437,(R Z7514 u104 104),Z87⟩,⟨Z980,Z4772,Z980,Z980⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5635 u60 60) u124 124),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2557 113),Z6524,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z293,Z3708,Z7751,Z293⟩,⟨Z1146,Z5098,Z1146,Z1146⟩,⟨Z2043,Z5797,Z2043,Z2043⟩,⟨Z2769,Z6741,Z2769,Z2769⟩⟩,⟨⟨Z491,Z3979,Z491,Z491⟩,⟨Z1343,Z5318,Z1343,Z1343⟩,⟨(R u99 Z2224 99),Z6024,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6904,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z722,Z4406,Z722,Z722⟩,⟨(R u93 Z1490 93),(R Z5460 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6242,Z2382,Z2382⟩,⟨Z3201,(R Z7180 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3493,(R Z7544 u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨Z998,Z4801,Z998,Z998⟩,⟨(R Z1842 u35 35),(R (R (R Z5669 u60 60) u100 100) u124 124),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6562,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z329,Z3760,(R Z7812 u104 104),Z329⟩,⟨(R Z1198 u88 88),(R Z5148 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,Z6793,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z516 12),Z4045,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1369,(R Z5353 u100 100),Z1369,Z1369⟩,⟨(R u12 Z2260 12),Z6080,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2968 u60 60),Z6955,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R Z4539 u96 96),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2424 109),Z6288,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,Z7251,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z7317,(R u65 Z22 65)⟩,⟨Z921,Z4667,Z921,Z921⟩,⟨(R u29 Z1568 29),Z5555,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z218,Z3582,Z7620,Z218⟩,⟨Z1031,(R Z4852 u96 96),Z1031,Z1031⟩,⟨Z1943,(R Z5733 u96 96),Z1943,Z1943⟩,⟨(R (R Z2678 u100 100) u124 124),Z6654,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z360,Z3817,Z360,Z360⟩,⟨(R u24 Z1220 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2171,Z5956,Z2171,Z2171⟩,⟨(R u103 Z2832 103),(R Z6840 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4211 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1410,(R (R Z5405 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6148,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3021 u60 60),Z7047,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,Z7379,(R u1 Z44 1)⟩,⟨Z957,(R (R Z4722 u60 60) u124 124),Z957,Z957⟩,⟨Z1725,(R (R Z5595 u60 60) u124 124),Z1725,Z1725⟩,⟨(R u49 Z2529 49),(R Z6503 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z271,Z3653,Z7714,Z271⟩,⟨(R u24 Z1098 24),Z5059,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1974 u104 104),(R Z5752 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2748,Z6694,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),Z3857,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,Z5279,Z1307,Z1307⟩,⟨Z2189,(R Z6000 u104 104),Z2189,Z2189⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6869,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4331 u100 100),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z5433 u100 100),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2338 45),Z6196,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7129 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,Z7518,(R u1 Z91 1)⟩,⟨Z985,Z4784,Z985,Z985⟩,⟨Z1829,(R (R Z5647 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6541,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z297,Z3718,Z7761,Z297⟩,⟨(R u24 Z1151 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2049,(R (R Z5804 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2774,Z6753,Z2774,Z2774⟩⟩,⟨⟨Z503,Z3994,Z503,Z503⟩,⟨Z1348,(R (R Z5324 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u99 Z2233 99),Z6038,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u113 Z2921 113),Z6910,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4426 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5469 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z6256,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3207 u128 128),(R Z7207 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3500,Z7553,(R u12 Z150 12)⟩,⟨(R u24 Z1002 24),Z4809,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 Z1880 45),Z5693,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6606 u104 104),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z334,Z3767,Z7833,Z334⟩,⟨(R u24 Z1203 24),(R (R Z5162 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2136,(R (R Z5857 u60 60) u124 124),Z2136,Z2136⟩,⟨(R Z2811 u39 39),Z6800,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z524,Z4134,Z524,Z524⟩,⟨Z1383,(R Z5364 u96 96),Z1383,Z1383⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6090,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z2978,Z6987,Z2978,Z2978⟩⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u96 96),(R Z4550 u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨Z1526,(R (R Z5506 u60 60) u124 124),Z1526,Z1526⟩,⟨(R Z2457 u16 16),Z6362,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3272 64),(R Z7265 u104 104),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3280 64),Z7272,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4578 u60 60) u100 100) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5522 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z6374,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z164,Z3545,Z7582,Z164⟩,⟨(R u24 Z1007 24),Z4819,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5706 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2649 u60 60),(R Z6616 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3794,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1208 24),(R (R Z5184 u60 60) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2153,(R (R Z5863 u60 60) u124 124),Z2153,Z2153⟩,⟨Z2818,Z6811,Z2818,Z2818⟩⟩,⟨⟨Z555,Z4155,Z555,Z555⟩,⟨Z1393,(R Z5373 u100 100),Z1393,Z1393⟩,⟨(R u45 Z2300 45),Z6108,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,Z6995,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,Z7349,(R u65 Z29 65)⟩,⟨Z926,Z4691,Z926,Z926⟩,⟨(R u93 Z1593 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z6432,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3595,Z7692,Z244⟩,⟨(R Z1040 u88 88),(R Z4859 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1949,(R Z5739 u96 96),Z1949,Z1949⟩,⟨(R u49 Z2688 49),Z6668,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3824,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨Z2178,Z5966,Z2178,Z2178⟩,⟨Z2843,Z6846,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4242 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1416 12),Z5414,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2324 109),Z6160,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,Z7085,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3401,(R Z7493 u104 104),(R u65 Z65 65)⟩,⟨Z967,Z4752,Z967,Z967⟩,⟨Z1755,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6512,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z3674,(R Z7743 u104 104),Z286⟩,⟨Z1114,(R Z5078 u100 100),Z1114,Z1114⟩,⟨(R u103 Z2019 103),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2756,Z6720,Z2756,Z2756⟩⟩,⟨⟨(R u12 Z460 12),Z3875,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1322,(R (R Z5304 u60 60) u124 124),Z1322,Z1322⟩,⟨(R Z2214 u35 35),Z6010,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6876,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨Z671,(R (R Z4358 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1483 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6212,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7147 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,Z7527,(R u65 Z116 65)⟩,⟨Z991,(R Z4789 u100 100),Z991,Z991⟩,⟨Z1834,(R Z5654 u96 96),Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6548,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,Z3735,(R Z7801 u104 104),Z314⟩,⟨Z1167,Z5132,Z1167,Z1167⟩,⟨(R Z2055 u39 39),Z5812,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2780,Z6759,Z2780,Z2780⟩⟩,⟨⟨(R Z508 u76 76),Z4030,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1356,Z5335,Z1356,Z1356⟩,⟨(R u12 Z2246 12),Z6060,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2942,Z6925,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z757 80),(R Z4470 u96 96),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1499 93),Z5477,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z6272,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3228,(R Z7240 u104 104),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3318,Z7307,(R u1 Z11 1)⟩,⟨Z883,Z4603,Z883,Z883⟩,⟨(R u29 Z1555 29),(R Z5536 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z6386,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3564,(R Z7605 u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z1018,(R Z4827 u96 96),Z1018,Z1018⟩,⟨Z1930,(R (R Z5716 u96 96) u100 100),Z1930,Z1930⟩,⟨(R Z2653 u60 60),Z6630,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3800,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1212 24),(R Z5197 u96 96),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2159,(R (R Z5869 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2822,Z6829,Z2822,Z2822⟩⟩,⟨⟨(R Z559 u76 76),Z4175,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1400,Z5388,Z1400,Z1400⟩,⟨(R u45 Z2312 45),Z6128,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2995 u124 124),(R Z7012 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3361,Z7356,(R u1 Z36 1)⟩,⟨Z931,Z4703,Z931,Z931⟩,⟨(R u64 (R u24 Z1621 24) 64),(R (R Z5574 u60 60) u124 124),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨Z2522,Z6440,Z2522,Z2522⟩⟩,⟨⟨Z261,Z3620,(R Z7705 u104 104),Z261⟩,⟨(R u93 Z1076 93),(R (R Z4873 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z6680,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3847,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1281 93),(R Z5262 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,Z5978,Z2182,Z2182⟩,⟨(R u24 Z2847 24),(R Z6859 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4254,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1427 12),(R Z5420 u96 96),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2330 45),Z6178,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3046 u124 124),Z7091,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,Z7497,(R u65 Z69 65)⟩,⟨Z971,(R Z4758 u100 100),Z971,Z971⟩,⟨(R (R Z1761 u97 97) u100 100),Z5618,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u113 Z2554 113),Z6518,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z290,Z3691,Z7748,Z290⟩,⟨(R Z1143 u88 88),Z5088,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5783 u60 60) u100 100) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2763,Z6732,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z475 12),Z3883,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1330,Z5313,Z1330,Z1330⟩,⟨(R u99 Z2220 99),Z6018,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6893 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4379 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5457 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),Z6220,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3171 64),Z7165,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R Z7541 u104 104),(R u65 Z126 65)⟩,⟨(R u24 Z995 24),(R (R Z4796 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1838,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1838,Z1838⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6556,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3756,(R Z7808 u104 104),(R Z324 u39 39)⟩,⟨(R Z1195 u88 88),(R (R (R Z5145 u60 60) u96 96) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2784,Z6772,Z2784,Z2784⟩⟩,⟨⟨Z512,(R (R Z4038 u60 60) u124 124),Z512,Z512⟩,⟨Z1360,Z5345,Z1360,Z1360⟩,⟨Z2253,(R Z6072 u104 104),Z2253,Z2253⟩,⟨Z2956,(R Z6951 u104 104),Z2956,Z2956⟩⟩,⟨⟨(R u80 Z812 80),(R Z4527 u96 96),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1503 29),Z5492,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),Z6280,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3259 u128 128),Z7245,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7313,(R u65 Z19 65)⟩,⟨Z907,Z4659,Z907,Z907⟩,⟨(R u29 Z1565 29),(R Z5541 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z6412,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3575,(R Z7609 u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨Z1025,(R (R Z4846 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1937,(R Z5723 u96 96),Z1937,Z1937⟩,⟨(R (R Z2675 u100 100) u124 124),Z6638,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u24 Z356 24),Z3811,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1217 24),(R (R Z5219 u60 60) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2165,Z5902,Z2165,Z2165⟩,⟨(R u103 Z2829 103),Z6835,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4187,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1407,Z5401,Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R Z6140 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,Z7039,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,(R Z7372 u104 104),(R u1 Z41 1)⟩,⟨Z936,Z4715,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5584 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6496,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z268,Z3639,(R Z7709 u104 104),Z268⟩,⟨Z1091,(R (R Z4898 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1971 u104 104),(R Z5749 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2734,Z6684,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z3853,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R Z5267 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,Z5990,Z2186,Z2186⟩,⟨(R u64 Z2851 64),Z6864,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4319,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5427,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2334 45),Z6191,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3050 u124 124),Z7118,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3439,Z7515,Z88⟩,⟨Z981,(R Z4774 u100 100),Z981,Z981⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5637,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2558 113),Z6528,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z294,Z3710,Z7754,Z294⟩,⟨(R Z1147 u88 88),(R (R Z5099 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2044,Z5798,Z2044,Z2044⟩,⟨Z2771,Z6742,Z2771,Z2771⟩⟩,⟨⟨Z492,Z3986,Z492,Z492⟩,⟨Z1345,Z5320,Z1345,Z1345⟩,⟨Z2225,Z6030,Z2225,Z2225⟩,⟨Z2893,Z6906,Z2893,Z2893⟩⟩,⟨⟨Z724,(R (R Z4410 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1491 93),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6244,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3202,Z7181,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3495,Z7546,(R u99 (R u65 Z130 65) 99)⟩,⟨Z999,(R Z4802 u96 96),Z999,Z999⟩,⟨(R Z1843 u35 35),Z5674,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2614 113),Z6564,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3761,Z7818,(R u103 Z330 103)⟩,⟨(R Z1199 u88 88),(R Z5150 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2805,Z6795,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z518 12),Z4047,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1370,Z5359,Z1370,Z1370⟩,⟨Z2269,Z6082,Z2269,Z2269⟩,⟨(R Z2969 u60 60),Z6982,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R (R Z4542 u60 60) u96 96) u124 124),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1508 29),Z5501,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z6350,Z2435,Z2435⟩,⟨(R u64 Z3266 64),Z7252,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,Z7328,(R u65 Z24 65)⟩,⟨Z922,Z4671,Z922,Z922⟩,⟨(R u29 Z1569 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),Z6424,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,Z7625,(R u65 Z221 65)⟩,⟨Z1035,(R Z4854 u96 96),Z1035,Z1035⟩,⟨Z1945,(R Z5734 u96 96),Z1945,Z1945⟩,⟨(R (R Z2679 u100 100) u124 124),Z6656,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨(R u24 Z363 24),Z3818,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1221 24),(R (R Z5244 u60 60) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2174,Z5958,Z2174,Z2174⟩,⟨(R u103 Z2833 103),Z6841,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4215 u100 100),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1411,Z5408,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6150,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3023 u60 60),Z7054,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3386,Z7383,(R u1 Z45 1)⟩,⟨Z958,(R (R Z4723 u60 60) u124 124),Z958,Z958⟩,⟨Z1733,(R Z5599 u96 96),Z1733,Z1733⟩,⟨(R u49 Z2530 49),(R Z6504 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z3654,Z7719,Z276⟩,⟨(R u24 Z1106 24),Z5061,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1975,(R Z5754 u100 100),Z1975,Z1975⟩,⟨Z2749,Z6696,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1309,(R (R Z5282 u60 60) u124 124),Z1309,Z1309⟩,⟨(R Z2210 u35 35),Z6002,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u24 Z2856 24),Z6871,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4334,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z5434,(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2339 45),(R Z6202 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7130,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3455,Z7520,(R u1 Z99 1)⟩,⟨Z986,Z4785,Z986,Z986⟩,⟨Z1830,Z5648,Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z6542,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z298,Z3719,(R Z7797 u104 104),Z298⟩,⟨(R u24 Z1154 24),(R Z5116 u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2050,Z5807,Z2050,Z2050⟩,⟨Z2775,Z6754,Z2775,Z2775⟩⟩,⟨⟨Z504,(R Z4006 u96 96),Z504,Z504⟩,⟨Z1349,Z5325,Z1349,Z1349⟩,⟨(R u99 Z2235 99),Z6046,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u113 Z2927 113),Z6911,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4442,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),(R Z6262 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3208 u128 128),Z7209,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3501,Z7554,(R u12 Z156 12)⟩,⟨Z1003,(R (R Z4810 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5695 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2628,(R Z6608 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z335 103),Z3773,Z7834,(R u103 Z335 103)⟩,⟨(R u24 Z1204 24),Z5173,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2138,Z5858,Z2138,Z2138⟩,⟨(R Z2812 u39 39),Z6801,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z531,Z4138,Z531,Z531⟩,⟨Z1384,(R Z5367 u96 96),Z1384,Z1384⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6094,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z2979,Z6988,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4551 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2468 80),(R Z6369 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3273 64),(R Z7266 u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3284 64),Z7278,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4579 u60 60) u100 100) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),Z5523,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),Z6378,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z173,Z3546,(R Z7589 u104 104),Z173⟩,⟨(R u24 Z1008 24),Z4822,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1924,(R (R Z5708 u96 96) u100 100),Z1924,Z1924⟩,⟨(R Z2650 u60 60),(R Z6620 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z343,Z3795,Z343,Z343⟩,⟨(R u24 Z1209 24),(R (R Z5187 u60 60) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2156,Z5864,Z2156,Z2156⟩,⟨(R u103 Z2819 103),Z6812,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z556,Z4162,Z556,Z556⟩,⟨Z1394,(R Z5378 u100 100),Z1394,Z1394⟩,⟨(R u45 Z2302 45),Z6114,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2992,(R Z7009 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,Z7351,(R u65 Z31 65)⟩,⟨Z927,Z4695,Z927,Z927⟩,⟨(R u93 Z1594 93),Z5570,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z6434,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3596,Z7693,Z247⟩,⟨(R Z1041 u88 88),(R Z4864 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1950,(R (R (R Z5740 u60 60) u96 96) u124 124),Z1950,Z1950⟩,⟨Z2705,Z6674,Z2705,Z2705⟩⟩,⟨⟨(R Z375 u16 16),Z3825,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1255 29),Z5254,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,Z5968,Z2179,Z2179⟩,⟨(R u24 Z2844 24),(R Z6856 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4243 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u12 Z1419 12),(R (R Z5415 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2325 109),Z6162,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,(R Z7087 u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3403,Z7494,(R u65 Z66 65)⟩,⟨Z968,Z4753,Z968,Z968⟩,⟨Z1756,(R Z5607 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6514,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z287,Z3675,(R Z7744 u104 104),Z287⟩,⟨Z1131,Z5079,Z1131,Z1131⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z5775 u100 100),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2757,(R Z6723 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z465,Z3879,Z465,Z465⟩,⟨Z1323,(R (R Z5307 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u99 Z2217 99),Z6012,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2867,Z6884,Z2867,Z2867⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4359 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1484 93),Z5442,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6214,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7148 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,Z7529,(R u65 Z117 65)⟩,⟨Z992,Z4792,Z992,Z992⟩,⟨Z1835,(R Z5656 u96 96),Z1835,Z1835⟩,⟨(R Z2600 u35 35),Z6550,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨Z321,Z3737,(R Z7803 u104 104),Z321⟩,⟨Z1190,(R Z5139 u96 96),Z1190,Z1190⟩,⟨Z2056,(R (R Z5814 u60 60) u124 124),Z2056,Z2056⟩,⟨Z2781,Z6768,Z2781,Z2781⟩⟩,⟨⟨(R Z509 u76 76),Z4031,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1357,Z5336,Z1357,Z1357⟩,⟨Z2247,Z6062,Z2247,Z2247⟩,⟨Z2946,Z6946,Z2946,Z2946⟩⟩,⟨⟨Z776,(R Z4471 u96 96),Z776,Z776⟩,⟨Z1500,(R (R Z5478 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z6274,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3229,Z7241,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3319,Z7309,(R u1 Z13 1)⟩,⟨Z904,(R (R Z4610 u60 60) u124 124),Z904,Z904⟩,⟨(R u29 Z1556 29),(R Z5537 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),Z6394,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3566,(R Z7606 u104 104),(R Z190 u100 100)⟩,⟨Z1019,(R Z4828 u100 100),Z1019,Z1019⟩,⟨Z1931,(R Z5718 u96 96),Z1931,Z1931⟩,⟨(R Z2654 u60 60),Z6632,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z347,Z3808,Z347,Z347⟩,⟨(R u24 Z1213 24),(R (R Z5205 u60 60) u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2160,(R (R Z5870 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u103 Z2823 103),(R Z6831 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4178 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1401,Z5389,Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z6130,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2996 u124 124),Z7016,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3368,Z7357,(R u1 Z37 1)⟩,⟨Z932,Z4707,Z932,Z932⟩,⟨(R u64 (R u24 Z1624 24) 64),Z5577,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u49 Z2523 49),Z6442,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z262,Z3632,(R Z7706 u104 104),Z262⟩,⟨(R u93 Z1077 93),(R (R Z4886 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,(R Z5746 u96 96),Z1967,Z1967⟩,⟨(R u113 Z2719 113),Z6681,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3848,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1286 93),(R Z5263 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,Z5980,Z2183,Z2183⟩,⟨(R u64 Z2848 64),(R Z6860 u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4297,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1430 12),(R Z5421 u100 100),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2331 45),Z6182,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3047 u124 124),Z7092,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,Z7498,(R u65 Z70 65)⟩,⟨Z972,Z4767,Z972,Z972⟩,⟨(R (R Z1762 u97 97) u100 100),Z5621,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2555 113),Z6520,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z291,Z3694,Z7749,Z291⟩,⟨(R Z1144 u88 88),(R Z5092 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(R (R (R Z5786 u60 60) u100 100) u124 124),Z2041,Z2041⟩,⟨Z2764,Z6737,Z2764,Z2764⟩⟩,⟨⟨Z478,Z3885,Z478,Z478⟩,⟨Z1336,(R Z5316 u96 96),Z1336,Z1336⟩,⟨Z2222,Z6020,Z2222,Z2222⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6901,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4382 u100 100),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1488 93),(R Z5458 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z6226,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3176,Z7177,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3489,(R Z7542 u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z996 24),Z4799,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1839 u35 35),(R Z5662 u96 96),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2605 113),Z6558,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3758,(R Z7809 u104 104),(R Z325 u39 39)⟩,⟨(R Z1196 u88 88),(R Z5146 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2785,Z6773,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4039 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1364,Z5348,Z1364,Z1364⟩,⟨(R u12 Z2255 12),Z6074,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2965,Z6952,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z818 80),(R Z4535 u96 96),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1504 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6282,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3260 u128 128),(R Z7249 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z7314,(R u65 Z20 65)⟩,⟨Z908,(R (R Z4662 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1566 29),(R Z5542 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R Z6418 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3578,Z7612,Z194⟩,⟨Z1029,(R (R Z4849 u96 96) u100 100),Z1029,Z1029⟩,⟨Z1940,(R Z5724 u96 96),Z1940,Z1940⟩,⟨(R Z2676 u124 124),Z6640,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z357,Z3813,Z357,Z357⟩,⟨(R u24 Z1218 24),(R Z5224 u96 96),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2166,(R Z5922 u104 104),Z2166,Z2166⟩,⟨(R u103 Z2830 103),Z6836,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z567 12),Z4207,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1408,Z5402,Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z6142,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3011,Z7043,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R Z7374 u104 104),(R u1 Z42 1)⟩,⟨Z941,Z4718,Z941,Z941⟩,⟨Z1712,(R (R Z5585 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R Z6501 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z269,Z3641,(R Z7710 u104 104),Z269⟩,⟨Z1095,(R (R Z4901 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1972 u104 104),(R (R (R Z5750 u60 60) u96 96) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2742,Z6690,Z2742,Z2742⟩⟩,⟨⟨Z429,Z3854,Z429,Z429⟩,⟨(R u93 Z1299 93),(R Z5273 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2187,Z5992,Z2187,Z2187⟩,⟨Z2852,Z6865,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4326 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5430,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2335 45),Z6192,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3051,(R Z7120 u104 104),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,Z7516,(R u1 Z89 1)⟩,⟨Z983,Z4779,Z983,Z983⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5640 u60 60) u124 124),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2574,(R Z6538 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z295,Z3715,Z7755,Z295⟩,⟨Z1148,Z5100,Z1148,Z1148⟩,⟨Z2045,(R (R Z5799 u60 60) u124 124),Z2045,Z2045⟩,⟨Z2772,Z6743,Z2772,Z2772⟩⟩,⟨⟨Z495,Z3990,Z495,Z495⟩,⟨Z1346,Z5322,Z1346,Z1346⟩,⟨(R u99 Z2229 99),Z6034,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u49 Z2895 49),Z6907,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4411 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5463 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z6252,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3205 u128 128),Z7202,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z7547,Z141⟩,⟨(R u24 Z1000 24),(R Z4803 u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1871,(R (R Z5677 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6602 u104 104),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z332,Z3763,Z7819,Z332⟩,⟨Z1200,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z5853,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2808 u39 39),(R Z6798 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u12 Z519 12),Z4123,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1380,(R (R Z5360 u60 60) u124 124),Z1380,Z1380⟩,⟨(R (R Z2291 u76 76) u124 124),Z6086,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2970 u60 60),(R Z6984 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u80 Z827 80) u96 96),(R (R (R Z4543 u60 60) u96 96) u124 124),(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u29 Z1509 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u64 Z2441 64),Z6352,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3267 64),Z7253,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7343,(R u65 Z25 65)⟩,⟨Z923,Z4679,Z923,Z923⟩,⟨(R u93 Z1590 93),Z5566,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6426,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,(R Z7689 u104 104),(R u65 Z226 65)⟩,⟨(R Z1036 u88 88),(R Z4855 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1946,(R (R (R Z5735 u60 60) u96 96) u124 124),Z1946,Z1946⟩,⟨(R (R Z2680 u100 100) u124 124),Z6658,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨(R u24 Z365 24),Z3820,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1224 24),(R Z5247 u96 96),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2175,Z5960,Z2175,Z2175⟩,⟨Z2835,Z6842,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z574 12),Z4227,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1412,(R (R Z5409 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z6152,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3037,Z7055,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3388,Z7390,(R u65 Z62 65)⟩,⟨Z959,(R (R Z4726 u60 60) u124 124),Z959,Z959⟩,⟨Z1735,(R Z5601 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6506,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z277,Z3656,Z7725,Z277⟩,⟨(R u24 Z1107 24),Z5067,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1976 u104 104),(R Z5757 u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2750,Z6713,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1311,(R (R Z5295 u60 60) u124 124),Z1311,Z1311⟩,⟨(R Z2211 u35 35),Z6004,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u64 Z2857 64),Z6872,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4343,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),Z5436,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2356 109),(R Z6204 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7131,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,(R Z7523 u104 104),(R u1 Z100 1)⟩,⟨Z988,Z4786,Z988,Z988⟩,⟨Z1831,(R (R Z5650 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6543,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z299,Z3721,(R Z7798 u104 104),Z299⟩,⟨(R u24 Z1155 24),(R Z5117 u100 100),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2051 u39 39),(R (R Z5808 u60 60) u124 124),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2776,(R Z6756 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z505,(R Z4007 u96 96),Z505,Z505⟩,⟨Z1353,Z5328,Z1353,Z1353⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z6912,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z749 u16 16),Z4451,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5472 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),(R Z6264 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,Z7217,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3503,Z7555,(R u12 Z158 12)⟩,⟨Z1004,Z4812,Z1004,Z1004⟩,⟨(R u109 Z1905 109),(R (R Z5699 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2640,(R Z6610 u104 104),Z2640,Z2640⟩⟩,⟨⟨(R u103 Z336 103),Z3774,Z7835,(R u103 Z336 103)⟩,⟨(R u24 Z1205 24),Z5174,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2144,Z5859,Z2144,Z2144⟩,⟨Z2815,Z6803,Z2815,Z2815⟩⟩,⟨⟨Z550,Z4139,Z550,Z550⟩,⟨Z1385,(R Z5368 u96 96),Z1385,Z1385⟩,⟨(R u45 Z2297 45),Z6096,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2982,Z6990,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4563 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5510 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2474 80),(R Z6370 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3274 64),(R Z7267 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36061 ok36061)
