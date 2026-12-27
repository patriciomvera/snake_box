import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s41213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 130852890460196) (lf 57349)) (node (lf 84122707067016) (lf 376867) (lf 84122707067016) (lf 84122707067016)) (node (lf 104466222563498) (lf 819740899189112860) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101321375) (lf 117661166649416) (lf 15101321375) (lf 15101321375))) (node (node (lf 22541666230281) (lf 3408215) (lf 140751448047696) (lf 22541666230281)) (node (lf 127005875314855) (lf 123151745384515) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 7896161313535881281566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 9445777875628221857800) (lf 7986798631) (lf 7986798631))) (node (node (lf 25839664226311) (lf 107212047761424) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318390292645) (lf 9371720687753653223440) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 7896026213243641315372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662515) (lf 9445480641351349747726) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 774706001822973982) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187605) (lf 1008889885857529880) (lf 3557187605) (lf 3557187605)) (node (lf 9003002017000365523092) (lf 8264961099116549947444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358887615) (lf 134151425392676) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3211569) (lf 8707800042780114944038) (lf 1335443)) (node (lf 120958896808076) (lf 954862087988478004) (lf 120958896808076) (lf 120958896808076)) (node (lf 12685058205) (lf 8265105201110486532124) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 139652339056726) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241161) (lf 14362894422) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 954855485616799784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353596925313064) (lf 1146892) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 86871083442310) (lf 13087408144) (lf 86871083442310) (lf 86871083442310)) (node (lf 61026184060971) (lf 8264961079325340647440) (lf 61026184060971) (lf 61026184060971)) (node (lf 1712209) (lf 7896161321232462676012) (lf 1712209) (lf 1712209)) (node (lf 134705544077493) (lf 129751902421006) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108525670533) (lf 1144001175226966046) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098981675319574692) (lf 10201169944) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951430) (lf 7896161325630509187124) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304291655872) (lf 127555160834096) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 8707800048277673082928) (lf 11074117765)) (node (lf 319523) (lf 954870335600754742) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 7895981169550786134046) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 128104984289445) (lf 83572547584016) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 8265006128515753967656) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 129751768203276) (lf 7315742797) (lf 7315742797))) (node (node (lf 10035389090457605750792) (lf 83567984533528) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 26941189365777) (lf 117657408552976) (lf 26941189365777) (lf 26941189365777)) (node (lf 15034097808) (lf 864791188308672558) (lf 15034097808) (lf 15034097808)) (node (lf 16577650871) (lf 9002758786880050085908) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650327047) (lf 13087604776) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418967) (lf 86871887822876) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 954863182198439990) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 129755660517446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3539277) (lf 129755526299716) (lf 4765048839)) (node (lf 125906229469349) (lf 13087801408) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 8264952079822667284510) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 7305658325498614562824) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 9371657637358869921808) (lf 1417261) (lf 1417261)) (node (lf 614411) (lf 864785690750468140) (lf 614411) (lf 614411)) (node (lf 8523735143) (lf 114358739402766) (lf 8523735143) (lf 8523735143))) (node (node (lf 936845489248256136) (lf 819744752848519196) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105564995944592) (lf 756688303369289752) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327135158293) (lf 13422362670) (lf 64327135158293) (lf 64327135158293)) (node (lf 8658002029) (lf 91269531746326) (lf 8658002029) (lf 8658002029))) (node (node (lf 118208171532423) (lf 963864884029186092) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362510361) (lf 8264916049926136627228) (lf 4362510361) (lf 4362510361)) (node (lf 15101304989) (lf 954868679756578880) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 140753058660456) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 8707908128071660404772) (lf 1106053)) (node (lf 10268885128) (lf 139646432993326) (lf 10268885128) (lf 10268885128)) (node (lf 4362575901) (lf 9371765730346996776988) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 14227767372) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 130857722298476) (lf 79791760605869319544422404)) (node (lf 1035920284480454790) (lf 139646433067075) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687899719) (lf 9371909846634584522782) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257863) (lf 7674485122781442850828) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750411) (lf 819744752043212816) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390243469) (lf 954842291477266448) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747527) (lf 7822284272944942678060) (lf 7449747527) (lf 7449747527)) (node (lf 2007157) (lf 8707655914397899292686) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 878301993499017246) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412501) (lf 98966247473176) (lf 64324987412501) (lf 64324987412501)) (node (lf 47834326425623) (lf 864790089602433076) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708849987774) (lf 108862791794726) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 134151559610406) (lf 2483101701)) (node (lf 1288081172555022350) (lf 1008905279020490804) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362592311) (lf 9371954881531346681884) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 5534662808028219293704) (lf 942147) (lf 942147))) (node (node (lf 7379382255801213173892) (lf 3260771) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751766537) (lf 15033172035) (lf 2751766537) (lf 2751766537)) (node (lf 40136939708425) (lf 8264952085320225423400) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241449) (lf 134149814779916) (lf 15638241449) (lf 15638241449))) (node (node (lf 26939175854093) (lf 734172511369134104) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026049810471) (lf 864770298393133072) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223433) (lf 8265105209906579554348) (lf 6510223433) (lf 6510223433)) (node (lf 69826975162455) (lf 8781713106670514438158) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822122132367603810436) (lf 878300894658461736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098981675319459988) (lf 8265105198911463276568) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108007568553853078) (lf 9371909858729212428340) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3219847) (lf 135251742343216) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 135251742343216) (lf 13221798021)) (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (node (lf 1144019871287656606) (lf 810734797835321374) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8929278100447367282850) (lf 114358336749576) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 3252619) (lf 15944059559947) (lf 15944059559947)) (node (lf 1044931881915957412) (lf 702640709794234384) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035269) (lf 1008898681950797864) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 8781713105571002810380) (lf 7315497005) (lf 7315497005))) (node (node (lf 114908697059469) (lf 10201096216) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416605737) (lf 6346382606463792283672) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 1008906378532012078) (lf 5839167571) (lf 5839167571)) (node (lf 140204310192311) (lf 8781541973183208931348) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834835) (lf 94568939110444) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161190) (lf 7084306414808068325404) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 1144014369366573110) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 1704016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 8781713136357328388164) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 954873083104755784) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 9371765731446508404766) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 8560081958509419560968) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720901) (lf 3441023) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403964965) (lf 7084306408210998558736) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921869) (lf 1008900880973807660) (lf 44535388921869) (lf 44535388921869)) (node (lf 139654017663206) (lf 130851414065166) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5570207763) (lf 85767007789084) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 9371702677753190219800) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879316) (lf 963886874261880878) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1711431637323710524) (lf 114359276273686) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7895918115861830975622) (lf 11544059948) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405158271735889944) (lf 819740897712652316) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 6510338135) (lf 1144019866924712000) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 140753327095916) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 96768163708966) (lf 1597573)) (node (lf 1279072875734867988) (lf 878301994975412276) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 499765) (lf 105563585773596) (lf 499765) (lf 499765)) (node (lf 12987084341976450695248) (lf 15033172044) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 92919001325703) (lf 3490139) (lf 140753461313646) (lf 92919001325703)) (node (lf 26940786663461) (lf 1008922877850550356) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821732469624815622) (lf 774711497971826728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154370575) (lf 107212048007184) (lf 3154370575) (lf 3154370575)) (node (lf 130303739076749) (lf 6715425569931664982032) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449698319) (lf 7822320301741961707564) (lf 7449698319) (lf 7449698319)) (node (lf 7852564533) (lf 107761669537806) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283283) (lf 107212987531294) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987297813) (lf 9371765728147973521432) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996332616565440534) (lf 105565196386356) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8658083937) (lf 129753513033766) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 9445777892120896274470) (lf 4630618117)) (node (lf 105014031999119) (lf 12080144436) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 7084306415907579953182) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 6493893499862860808200) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399556) (lf 3260777) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7046766601) (lf 17046986878) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874309) (lf 7822239234749645635624) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 7674638245168773726220) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398543) (lf 774708756306296856) (lf 44533509398543) (lf 44533509398543)) (node (lf 91277957943850287122169894) (lf 9371810759746200797200) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388905489) (lf 9371954890327439704108) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783987) (lf 91269397528596) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230220957885309060) (lf 878307491728326696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7986405427) (lf 139648178307096) (lf 7986405427) (lf 7986405427)) (node (lf 761931) (lf 7379562420672666271798) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 1605700) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 9445804919216218685488) (lf 1543577607)) (node (lf 29140078370853) (lf 105558217089088) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 1008893184392413214) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 130851011411976) (lf 7047258181) (lf 7047258181))) (node (node (lf 42332338626565) (lf 3187075) (lf 42332338626565) (lf 42332338626565)) (node (lf 1044931881915941000) (lf 85771570872336) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044949476249747652) (lf 9371900844932887904296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307833233580) (lf 6493929531958414721038) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 97316510998665) (lf 711654507528044572) (lf 97316510998665) (lf 97316510998665)) (node (lf 11215841098488869093392) (lf 702645109854011416) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 954868679756480558) (lf 14430150867) (lf 14430150867)) (node (lf 17249001705) (lf 91269531746326) (lf 17249001705) (lf 17249001705))) (node (node (lf 118208171548823) (lf 819749694678155308) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 92369446043676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 117659958689846) (lf 6510321693) (lf 6510321693)) (node (lf 3522833) (lf 140751448047696) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 130855172161606) (lf 13355835527)) (node (lf 1368103) (lf 13422362691) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 105563719991326) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8781541966586139164680) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 734170311808974864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416781) (lf 774698303832293392) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 7084360466799689891884) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017663206) (lf 90169483231246) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12013723795) (lf 1008892084880957468) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 774702703892070424) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1008923970718318638) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093889002893308969022) (lf 91270471270436) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 7896026205551422750854) (lf 1144021519279570988) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 10469359644) (lf 417835) (lf 417835)) (node (lf 778327) (lf 8265105220901695832128) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 8707610890496253411364) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 7674728331454972461094) (lf 1597575)) (node (lf 121506572181645) (lf 900818886352986164) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 10469605404) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 123159530176596) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110510650499205) (lf 3408225) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288670247) (lf 1144030864524427348) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575462789314) (lf 94569274638376) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266164902) (lf 96766418878476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 711647915559436422) (lf 1008913528579162128) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709976289488486540) (lf 9371756716550672252944) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920481182422974478) (lf 963864884029259820) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443662517) (lf 114358739402766) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190661) (lf 10940039198) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 8265006119719660945432) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 963869282075770932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249067233) (lf 107763951239216) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10000343173) (lf 3473723) (lf 107763951239216) (lf 10000343173)) (node (lf 122058542669974) (lf 900819985864613942) (lf 122058542669974) (lf 122058542669974)) (node (lf 8523341871) (lf 9371702681051725103134) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 6124994647185017716744) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3342701) (lf 9597722763) (lf 9597722763)) (node (lf 97318121824393) (lf 6346364587667236257808) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101424440460528091144) (lf 9371765736944066543656) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943819) (lf 8781541968785162420236) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 819744752580083736) (lf 44533509398537) (lf 44533509398537)) (node (lf 91277957943849737030778894) (lf 9664299024) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085524113) (lf 954862082686615598) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783959) (lf 129752305074196) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836387863) (lf 954870334661230632) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 6715326497336932417564) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154291384394) (lf 8265006136212335362102) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3514795) (lf 140750642741316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 8560226106682844512324) (lf 2617368583)) (node (lf 99517413531813) (lf 1008911876090257472) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922748) (lf 7379508364282998194206) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 8560027915313891016712) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888517) (lf 3416479) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611234443) (lf 6641539514444890226704) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 9371954888128416448552) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 91268994875406) (lf 1957999) (lf 1957999))) (node (node (lf 792713258540826760) (lf 774708756574732316) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751733905) (lf 711652307095502872) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134419) (lf 1144019866924613678) (lf 14430134419) (lf 14430134419)) (node (lf 17181884660) (lf 129752439291926) (lf 17181884660) (lf 17181884660))) (node (node (lf 100615985488019) (lf 900827139401121836) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362526761) (lf 6715389547731715719196) (lf 4362526761) (lf 4362526761)) (node (lf 761933) (lf 139650191573046) (lf 761933) (lf 761933)) (node (lf 3424537) (lf 1998964) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3424597) (lf 127557308317776) (lf 1122313)) (node (lf 56628003266567) (lf 116553870311491) (lf 56628003266567) (lf 56628003266567)) (node (lf 117111478853765) (lf 963857187447865374) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 130851011411976) (lf 7047274535) (lf 7047274535))) (node (node (lf 774704907278172292) (lf 774708755769425936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90673421184014633310388236) (lf 774698305845559312) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947140) (lf 9371756731943835041836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986896979) (lf 7674593210272011567118) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944596496403) (lf 13087506460) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308953267) (lf 810731499300438040) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 1144037459110920238) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304358953199) (lf 1343524) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1677910025) (lf 5100650531) (lf 1677910025) (lf 1677910025)) (node (lf 1548459) (lf 8264952078723155656732) (lf 1548459) (lf 1548459)) (node (lf 778271) (lf 139650862661696) (lf 778271) (lf 778271)) (node (lf 3309861) (lf 107763145932836) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286727) (lf 3326247) (lf 134151425392676) (lf 286727)) (node (lf 84122707067016) (lf 1335342) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 7896026204447548293148) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 123158724870216) (lf 17114587351) (lf 17114587351))) (node (node (lf 40133852274697) (lf 3424599) (lf 8781713142954398154832) (lf 40133852274697)) (node (lf 127005875298439) (lf 1335372) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026937276495052932) (lf 116558836432926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 8781713103371979554824) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603766799) (lf 810727101253836816) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390292621) (lf 810727101253926928) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 8264961094718503436332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880243) (lf 7674638246268285353998) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 810737553727979550) (lf 46732801187861) (lf 46732801187861)) (node (lf 7852171315) (lf 10200924184) (lf 7852171315) (lf 7852171315)) (node (lf 1098999269653250196) (lf 100067638165556) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310388927) (lf 140748495257636) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3162419) (lf 8781587019075087368230) (lf 1597587)) (node (lf 990895282651824268) (lf 954862082686738484) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12684992669) (lf 117658213859356) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 139653010145376) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670245) (lf 1144031961552699459) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 1008898681950552104) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 127552744914956) (lf 15638257865) (lf 15638257865))) (node (node (lf 86871016292486) (lf 1144003925214478352) (lf 86871016292486) (lf 86871016292486)) (node (lf 26941189316623) (lf 100065222246416) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 8265096202707324796972) (lf 5436448841) (lf 5436448841)) (node (lf 1103514964915290292) (lf 130851414065166) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136348821) (lf 774711505823563816) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098981675319574676) (lf 1143997876692156440) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 999917328870719638) (lf 116560312827956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 129754184122416) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 8781587024572645507120) (lf 13221601413)) (node (lf 352291) (lf 1008906378532118582) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 8264916051025648255006) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 96766150443016) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 128104447385737) (lf 9371630615761105649680) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 105564391079976) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742765) (lf 134149814779916) (lf 7315742765) (lf 7315742765))) (node (node (lf 10035389090457605734408) (lf 954852741401444376) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737416622121) (lf 123154966773776) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159329702032) (lf 100060658843694) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204310421687) (lf 9076545763175022510100) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447049751) (lf 1144006675268616232) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 6346436651858344083484) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827019) (lf 963870381587398710) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 130855172161606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79187223900077411688054791) (lf 3359055) (lf 130855037943876) (lf 79187223900077411688054791)) (node (lf 99517413499013) (lf 1144019866924638272) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 98966650126366) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720907) (lf 3359103) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941055131661) (lf 6346436645261274316816) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772246155) (lf 94563100639276) (lf 15772246155) (lf 15772246155)) (node (lf 69826438291503) (lf 1163278) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 936845489248239752) (lf 878301993364799516) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105564995911824) (lf 756688305382555672) (lf 105564995911824) (lf 105564995911824)) (node (lf 64327135043605) (lf 116553870311470) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711438234930479164) (lf 96767089967126) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 118209782210711) (lf 1008900880973979692) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557105689) (lf 94568469331996) (lf 3557105689) (lf 3557105689)) (node (lf 14832803997) (lf 963875879145537600) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 130857722298476) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 8781713118765142343716) (lf 1138821)) (node (lf 10268868744) (lf 139651063988270) (lf 10268868744) (lf 10268868744)) (node (lf 532541) (lf 864776895462899740) (lf 532541) (lf 532541)) (node (lf 12987084341976450695248) (lf 1144030862041055308) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 84122371432583) (lf 3391835) (lf 134156257230956) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 139651063988300) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912925767) (lf 123155906297886) (lf 6912925767) (lf 6912925767)) (node (lf 15638257831) (lf 78074720927756) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080497675) (lf 878301992559493136) (lf 2080497675) (lf 2080497675)) (node (lf 130304007577765) (lf 1008885487811018768) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436399631) (lf 8265006130714777223212) (lf 5436399631) (lf 5436399631)) (node (lf 7852679253) (lf 8781442890692871716878) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108257235091) (lf 864777994370547742) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557072917) (lf 9371756720948718764056) (lf 3557072917) (lf 3557072917)) (node (lf 65426781003799) (lf 7822284277342989189172) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153061708313116862) (lf 114360350015526) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 135251071254566) (lf 4630585349)) (node (lf 1288081174635470870) (lf 1008913530995081268) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592303) (lf 139648446742556) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 78074452492296) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454313395251101828) (lf 3309923) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7046766629) (lf 15033983072) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874311) (lf 98967321215016) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638012073) (lf 140746884644876) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361898509) (lf 702645109250031640) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026049810447) (lf 7822284257551779889168) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436416017) (lf 117659287601196) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 9445795893325266255886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230220957885309074) (lf 819747502097350696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 117657945423896) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 123157382692916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 140749300564016) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 140749300564016) (lf 7231862348606289805445)) (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 864777994169073694) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1114120) (lf 1876069) (lf 1876069))) (node (node (lf 42332338626571) (lf 3277175) (lf 42332338626571) (lf 42332338626571)) (node (lf 8560081976655523119240) (lf 6641530507245635469328) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 11274911784) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429720636300764741676) (lf 9445804899425009385484) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316511015049) (lf 13087473688) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941055115281) (lf 702645107840745496) (lf 26941055115281) (lf 26941055115281)) (node (lf 7718232147) (lf 12214255662) (lf 7718232147) (lf 7718232147)) (node (lf 9372058511608756486326) (lf 114359142055956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118207768879251) (lf 94562496659500) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220161174) (lf 756690504405811228) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321749) (lf 7896161326730020814902) (lf 6510321749) (lf 6510321749)) (node (lf 3408145) (lf 127557308317776) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 114362497499206) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 954873085252239432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 864777994974527518) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8707655911099364409352) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964941) (lf 756683907336044560) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 11543101484) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040935654) (lf 134149948997646) (lf 16040935654) (lf 16040935654))) (node (node (lf 10134659219) (lf 954852741669879836) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 774702701878804504) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 1008922871206674478) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089087) (lf 129752439291926) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551489900690) (lf 11543273516) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1405158271601672216) (lf 85767007617052) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 794719) (lf 8265096213702441074752) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 140753461313646) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 8560081975002093977638) (lf 1138823)) (node (lf 1279072875734867980) (lf 864790095440904244) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4094009373) (lf 9371810766343270563868) (lf 4094009373) (lf 4094009373)) (node (lf 1585337444088922192) (lf 17046683724) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 110511187370119) (lf 3539291) (lf 140753863966836) (lf 110511187370119)) (node (lf 2751782949) (lf 14227767331) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 7084324435803647606824) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 82472767504396) (lf 16577781959) (lf 16577781959))) (node (node (lf 81604190059559036492267526) (lf 954842291477438480) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936768500368374268044) (lf 7084360451406527102992) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449665551) (lf 7896107278036934131756) (lf 7449665551) (lf 7449665551)) (node (lf 7852433461) (lf 108861181181966) (lf 7852433461) (lf 7852433461))) (node (node (lf 86321931657349) (lf 954852741804097566) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025196665124454420) (lf 864774696439644184) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248672278) (lf 9371810779537410097204) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658083905) (lf 130853024677926) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 8781713119864653971494) (lf 2483200005)) (node (lf 122606218043535) (lf 13087703092) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 756691603917439006) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 78074452492296) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 97318121824421) (lf 17046683715) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120437257) (lf 7896026211044618059816) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 96766418878476) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 83565971005464) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957880799342247591950) (lf 109960827043856) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750395921) (lf 139649520484396) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880279) (lf 96766955749396) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 900812295390167080) (lf 1237015) (lf 1237015)) (node (lf 3691307031) (lf 6198817663272125448220) (lf 3691307031) (lf 3691307031)) (node (lf 778323) (lf 864791189114060854) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 127556503011396) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 3375433) (lf 108864805060676) (lf 2617319431)) (node (lf 88255274414894044227608610) (lf 954868679756480547) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728433) (lf 10603577374) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258149) (lf 134149546344456) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 6198817656675055681552) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 117659019165736) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906717868) (lf 82472901722126) (lf 15906717868) (lf 15906717868))) (node (node (lf 114908697043081) (lf 878288799225069596) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766697) (lf 8264843990133075312664) (lf 106114751766697) (lf 106114751766697)) (node (lf 16309199059) (lf 963875879145439278) (lf 16309199059) (lf 16309199059)) (node (lf 17248985321) (lf 108861718052886) (lf 17248985321) (lf 17248985321))) (node (node (lf 100615582834823) (lf 878301994438541356) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362526773) (lf 9371702679952213475356) (lf 4362526773) (lf 4362526773)) (node (lf 6241820749) (lf 9371909859828724056118) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 1900648) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 134153707094086) (lf 11208417415)) (node (lf 30239724216359) (lf 13423370312) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 900806791993557022) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 114358336749576) (lf 7449944167) (lf 7449944167))) (node (node (lf 702640716170477700) (lf 702640711203520528) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926403915789) (lf 6641602564839673528336) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 810742496027377708) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 8707601871202370748430) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 1008913529384468508) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 8264916047727113371672) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 14362001454) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093889002893308837950) (lf 96768029491236) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1253401) (lf 98959536537635) (lf 1253401) (lf 1253401)) (node (lf 1414164371881738282) (lf 1144000075715166236) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8523604055) (lf 117660629778496) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 9445480653445977653284) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 107763280150566) (lf 1204363)) (node (lf 103364630315148) (lf 900827139937992756) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953559213) (lf 1144000075715411996) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 139652204838996) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 92919001325701) (lf 3473761) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128487) (lf 1144030862041055299) (lf 57727649128487) (lf 57727649128487)) (node (lf 963880284776317062) (lf 9371720700947792756776) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1621353597059760168) (lf 107761535320076) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 711647915559436422) (lf 9663963152) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 7084369458605781860368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407054862) (lf 1008900880974053420) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443547861) (lf 8707800029585975410702) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235077) (lf 10603749406) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460757) (lf 105563317338136) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 1008905279020564532) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067201) (lf 108863462883376) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 108863462883376) (lf 11074084997)) (node (lf 122058542669966) (lf 900827140072210486) (lf 122058542669966) (lf 122058542669966)) (node (lf 8523341855) (lf 774706000413687838) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 7305586267904576503816) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 128104984289447) (lf 6641512492847125954576) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101532526851584983048) (lf 7379562412976084877352) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943787) (lf 114358605185036) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035244958226898321416) (lf 819738699561877528) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1450033) (lf 1143993478645645328) (lf 1450033) (lf 1450033)) (node (lf 15034097864) (lf 1008905279020367918) (lf 15034097864) (lf 15034097864)) (node (lf 17114783927) (lf 134150351650836) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447000599) (lf 963877533915988008) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258007) (lf 7084261378811794538524) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 105565330604086) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3440973) (lf 8707800059272789360708) (lf 4764852231)) (node (lf 95119098552453) (lf 1008913531800387648) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151792) (lf 810734799445983262) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932933) (lf 3441021) (lf 42333143932933) (lf 42333143932933)) (node (lf 15772000427) (lf 7084261372214724771856) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 139649252048936) (lf 1663051) (lf 1663051)) (node (lf 8523735147) (lf 96766553096206) (lf 8523735147) (lf 8523735147))) (node (node (lf 936828446616682632) (lf 89620667023388) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446778294416) (lf 6641539518842936737816) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8929188018558074372242) (lf 109956263641134) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16510779624) (lf 140747555733526) (lf 16510779624) (lf 16510779624))) (node (node (lf 118208171532435) (lf 94563100811308) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362526745) (lf 774704902915325980) (lf 4362526745) (lf 4362526745)) (node (lf 6241755165) (lf 900825483691229248) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 2015350) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271623) (lf 3473749) (lf 129756331606096) (lf 13745036271623)) (node (lf 88859811084653856798556166) (lf 116561319460940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276696404162) (lf 1008893184392658974) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986864231) (lf 134149546344456) (lf 7986864231) (lf 7986864231))) (node (node (lf 774704907479523460) (lf 774698305241579536) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90673421238059478307651596) (lf 7822194185559232315408) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344237589254090412032012) (lf 7379517379178834346028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986896947) (lf 91268994875406) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944596496389) (lf 1144000075715338268) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929043885775664726162) (lf 819738698689396760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990909030104334484) (lf 17046683694) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304358953183) (lf 127554355527716) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1677893641) (lf 5100822574) (lf 1677893641) (lf 1677893641)) (node (lf 1564851) (lf 98966515908636) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 954873077803089992) (lf 8523603999) (lf 8523603999)) (node (lf 3162407) (lf 108862657576996) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286739) (lf 3195179) (lf 135250937036836) (lf 286739)) (node (lf 10268885140) (lf 548910) (lf 10268885140) (lf 10268885140)) (node (lf 4362575925) (lf 8264961085922410414108) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 139651399532616) (lf 14967038111) (lf 14967038111))) (node (node (lf 40134926016521) (lf 3473751) (lf 129757942218856) (lf 40134926016521)) (node (lf 819747502366670982) (lf 622659) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 9371900839435329765406) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080514063) (lf 810737552788455440) (lf 2080514063) (lf 2080514063)) (node (lf 130304007577771) (lf 864770297587679248) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449747531) (lf 100067101294636) (lf 7449747531) (lf 7449747531)) (node (lf 16309182643) (lf 96766553096206) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840614172431630340) (lf 810734798842003486) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 1143997876691910680) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 9371765743541136310324) (lf 1761367) (lf 1761367)) (node (lf 1153061708850118878) (lf 96768163708966) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 129753513033766) (lf 7158066364012550996100)) (node (lf 1302559) (lf 963869282075697204) (lf 1302559) (lf 1302559)) (node (lf 864795044384964764) (lf 9371909845535072895004) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140752589652176) (lf 76974940848136) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110512261243017) (lf 3195235) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 15033172003) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 11274666024) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257833) (lf 129751768203276) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 1143993478645571600) (lf 1187857) (lf 1187857)) (node (lf 61026184060967) (lf 9371765723749927010320) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223437) (lf 116559775957036) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 140747018862606) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 107213658374184) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 116558433779736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951382) (lf 8265105214304626065460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 130853695766576) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 127555160834096) (lf 11074183301)) (node (lf 417827) (lf 1008913531129298998) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 94568603549726) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 107761266884616) (lf 1990851) (lf 1990851))) (node (node (lf 909820592747806859) (lf 3162487) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 128104984289417) (lf 5829873768000938803216) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 9371810772940340330536) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693645) (lf 140746884644876) (lf 7315693645) (lf 7315693645))) (node (node (lf 79724190736521) (lf 10200834072) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189333009) (lf 9371954874934276915216) (lf 26941189333009) (lf 26941189333009)) (node (lf 123159329702032) (lf 954863182198259758) (lf 123159329702032) (lf 123159329702032)) (node (lf 135805995245751) (lf 96766955749396) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 84023517546404981246148614) (lf 1144021519011135528) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 756690502392545308) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 1008906378532192310) (lf 1728715) (lf 1728715)) (node (lf 3358987) (lf 135253218738246) (lf 3358987) (lf 3358987)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 134153572876356) (lf 9597689991)) (node (lf 125906229502117) (lf 1144021520621748288) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 819741998700740638) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 8707610875103090622472) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416811) (lf 756683905322778640) (lf 59926672416811) (lf 59926672416811)) (node (lf 128656485138570) (lf 954857684640055340) (lf 128656485138570) (lf 128656485138570)) (node (lf 8523735087) (lf 127552879132686) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 900805692213452828) (lf 1543675923) (lf 1543675923)) (node (lf 864788446778294416) (lf 7895963151853741735960) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12544308438262509879364) (lf 622638) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1711438234930348092) (lf 107762206408726) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 118209782145159) (lf 1008913530458210348) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362412057) (lf 9371720694350722990108) (lf 4362412057) (lf 4362412057)) (node (lf 123160135106716) (lf 1008911876090331200) (lf 123160135106716) (lf 123160135106716)) (node (lf 3522845) (lf 134156257230956) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 9445804912619148918820) (lf 1204357)) (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 7822284264148849655836) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 14362001484) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92918464454791) (lf 3440987) (lf 140753327095916) (lf 92918464454791)) (node (lf 1035927981061849222) (lf 963886874261880899) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839052807) (lf 9371954882630858309662) (lf 5839052807) (lf 5839052807)) (node (lf 16577847527) (lf 8707502790911056789516) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750407) (lf 864770297789153296) (lf 25840603750407) (lf 25840603750407)) (node (lf 103915728511117) (lf 9664053264) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747471) (lf 105564659515436) (lf 7449747471) (lf 7449747471)) (node (lf 7852679221) (lf 9076590795872761413646) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339626131) (lf 900806791725080606) (lf 99516339626131) (lf 99516339626131)) (node (lf 7852171301) (lf 8264961083723387158552) (lf 7852171301) (lf 7852171301)) (node (lf 65426780905495) (lf 7896071253637961613364) (lf 65426780905495) (lf 65426780905495)) (node (lf 1148553160883421374) (lf 1359910) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 140748629475366) (lf 1409392645)) (node (lf 1288081174635470862) (lf 12080021539) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592287) (lf 756691601904173086) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 6051171642093026263048) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793297612932) (lf 3178857) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288670217) (lf 1144037461594194016) (lf 3288670217) (lf 3288670217)) (node (lf 44535120453641) (lf 7084369471799921393704) (lf 44535120453641) (lf 44535120453641)) (node (lf 1049465172316979368) (lf 8707601870102859120652) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 26939175854089) (lf 711652308504789016) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049777679) (lf 8265006115321614434320) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223377) (lf 9371909854331165917228) (lf 6510223377) (lf 6510223377)) (node (lf 13798732086116386390070) (lf 82473304375316) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7822230218758660702340) (lf 878301994170105896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691405351) (lf 123155503644696) (lf 3691405351) (lf 3691405351)) (node (lf 778333) (lf 9371954894725486215220) (lf 778333) (lf 778333)) (node (lf 3285391) (lf 108864805060676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3227973) (lf 8781713125362212110384) (lf 1105927)) (node (lf 1466531) (lf 1144014369366499382) (lf 1466531) (lf 1466531)) (node (lf 8657575985) (lf 86866519244830) (lf 8657575985) (lf 8657575985)) (node (lf 7315726437) (lf 127552476479496) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888523) (lf 3342711) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044928033423917192) (lf 6715317483540607893520) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 1144006672785178664) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906717924) (lf 81373390077966) (lf 15906717924) (lf 15906717924))) (node (node (lf 114908697059465) (lf 1144003925751349272) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416605713) (lf 6641530511643681980440) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151123) (lf 1144014369366392878) (lf 5839151123) (lf 5839151123)) (node (lf 17249001717) (lf 130851816718356) (lf 17249001717) (lf 17249001717))) (node (node (lf 87421443301511) (lf 810742501865848876) (lf 87421443301511) (lf 87421443301511)) (node (lf 1107986125593821334) (lf 7822176177757792567324) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 116560447045686) (lf 6510321741) (lf 6510321741)) (node (lf 3457297) (lf 129756331606096) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3244369) (lf 127556637229126) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 963880284506996808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 7822284265248361283614) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 107761266884616) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 8264898028930557345808) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1144008871808188460) (lf 42336231399437) (lf 42336231399437)) (node (lf 17047609578) (lf 135249460641806) (lf 17047609578) (lf 17047609578))) (node (node (lf 12013707411) (lf 954848888547205148) (lf 12013707411) (lf 12013707411)) (node (lf 7717969971) (lf 6641602569237720039448) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262509764628) (lf 14227767342) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70927023792239) (lf 130851950936086) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 7896026202252887867526) (lf 13087637548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 963856087935991836) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 116561118134336) (lf 8523620447) (lf 8523620447)) (node (lf 3473695) (lf 91270471270436) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 8707655927592038826022) (lf 1204359)) (node (lf 10478164998020038557708) (lf 864790088998453300) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 499757) (lf 109961632350236) (lf 499757) (lf 499757)) (node (lf 1585337444088905808) (lf 117661971955796) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 84122371432581) (lf 3318163) (lf 8781713156148537688168) (lf 84122371432581)) (node (lf 22542605918217) (lf 14227767363) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 774711499985092648) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 90169349013516) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 963859940119330832) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486564) (lf 8264952072126085890064) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920488879407054918) (lf 109962706092076) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13724904574675183108148) (lf 8707754993589701623822) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339658901) (lf 954849988058832926) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 7822284261949826400280) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419007622332438) (lf 900818886621462580) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70927023611969) (lf 134151559610406) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 9445840942515679576102) (lf 4630814725)) (node (lf 104464276177038) (lf 1144013269854871604) (lf 104464276177038) (lf 104464276177038)) (node (lf 8523341879) (lf 8264898036627138740254) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 81372987424776) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3178861) (lf 2885804043) (lf 2885804043)) (node (lf 92919941079177) (lf 17047249022) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 8264961092519480180776) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 107761535320076) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 810737553325326360) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122169870) (lf 954842291477512208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750363153) (lf 819754091852234798) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 107762072190996) (lf 16577880247) (lf 16577880247))) (node (node (lf 17044108140563) (lf 107213658619944) (lf 17044108140563) (lf 17044108140563)) (node (lf 7986405415) (lf 6346391615862070296604) (lf 7986405415) (lf 7986405415)) (node (lf 778315) (lf 7822284278442500816950) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 129755526299716) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3424585) (lf 8781541999571487998020) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 954868679756505152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304816) (lf 1144001175226794014) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852630117) (lf 140746616209416) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154485291) (lf 6346391609265000529936) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 9371909852132142661672) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833233580) (lf 9445408583757311688718) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114910844559501) (lf 756694358065217564) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318390276241) (lf 85772107743256) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916691) (lf 1008911876090232878) (lf 14295916691) (lf 14295916691)) (node (lf 140753999134952) (lf 114359276273686) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118207768879239) (lf 864785690951942188) (lf 118207768879239) (lf 118207768879239)) (node (lf 3691421737) (lf 774704900902060060) (lf 3691421737) (lf 3691421737)) (node (lf 761941) (lf 123157516910646) (lf 761941) (lf 761941)) (node (lf 3277079) (lf 1933420) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 140750776959046) (lf 13355901063)) (node (lf 30239724199943) (lf 1144024269602144328) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 109961766567966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 127552476479496) (lf 7986815079) (lf 7986815079))) (node (node (lf 774698310208405636) (lf 711647910458277904) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90671650296583557193433100) (lf 6715389541134645952528) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162573) (lf 8264952087519248678956) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679251) (lf 9445471634152094990350) (lf 7852679251) (lf 7852679251))) (node (node (lf 945853788350218387) (lf 10940022812) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16308936883) (lf 94568200896536) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 1144031961552699438) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093889002892771967038) (lf 108862657576996) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 13745439023113) (lf 98966985670702) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 6715425576528734748700) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 123158187999296) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 96768029491236) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3522863) (lf 108862791794726) (lf 1335435)) (node (lf 120956816359564) (lf 98966985867316) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953559197) (lf 8265096193911231774748) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 123159664394326) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110511187370117) (lf 3490145) (lf 110511187370117) (lf 110511187370117)) (node (lf 2751782921) (lf 14362632278) (lf 2751782921) (lf 2751782921)) (node (lf 1035937878814244998) (lf 819747494782418984) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 108861046964236) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79174434898054) (lf 10939924496) (lf 79174434898054) (lf 79174434898054)) (node (lf 8707709976289488437388) (lf 819734302119346192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879407022094) (lf 11543347244) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443547829) (lf 8781587005880947834894) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 13087522846) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 109961363914776) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 12080218164) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358772929) (lf 114361021104176) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 8781541988576371720240) (lf 13221568645)) (node (lf 999903581552427150) (lf 100060658950198) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575607) (lf 6641602572536254922782) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 82472499068936) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 6715299469142098378768) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 7822284270745919422504) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458493610) (lf 8707800028486463782924) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10035389073414974177288) (lf 864780748853870616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941189365801) (lf 8265096187314162008080) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159329702032) (lf 12080021550) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577781975) (lf 140747421515796) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650327059) (lf 1008913530189774888) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730988573316399126) (lf 711654508132024348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810643) (lf 9371810780636921724982) (lf 1810643) (lf 1810643)) (node (lf 3358983) (lf 1622086) (lf 3358983) (lf 3358983)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 8781587035567761784900) (lf 2617434119)) (node (lf 125905692598437) (lf 12886237248) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441922736) (lf 7822230222052832739358) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906709733) (lf 9445471630853560107016) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217674757) (lf 3473789) (lf 42334217674757) (lf 42334217674757)) (node (lf 15771984011) (lf 711647911062257680) (lf 15771984011) (lf 15771984011)) (node (lf 630859) (lf 810742494416715820) (lf 630859) (lf 630859)) (node (lf 69826438324271) (lf 107761669537806) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7674638247921714299016) (lf 107212853067804) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105564995944616) (lf 711652309108768792) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 954873077803057198) (lf 1744981) (lf 1744981)) (node (lf 17181884648) (lf 90170020102166) (lf 17181884648) (lf 17181884648))) (node (node (lf 118209782145171) (lf 954857689941966892) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691323417) (lf 7822194192156302082076) (lf 3691323417) (lf 3691323417)) (node (lf 761885) (lf 8265042170506912530496) (lf 761885) (lf 761885)) (node (lf 3391773) (lf 2097280) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293831) (lf 3539285) (lf 130855843250256) (lf 22541129293831)) (node (lf 88859811120682653817520134) (lf 117653516156995) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954873085387358340) (lf 10603823134) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927719) (lf 140746616209416) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 89619861717008) (lf 1171471) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 8264916043329066860560) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827885064449117683724) (lf 819749695282135084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577896691) (lf 8707610878401625505806) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 1144021518205829148) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 83567984361496) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 7084369478396991160372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304358953151) (lf 129753378816036) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1261021641035644936) (lf 116559171977262) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564843) (lf 9371756723147742019612) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 13422395464) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 8781541981979301953572) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 140748495257636) (lf 77978150488493595035746308)) (node (lf 84122707067016) (lf 1597486) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575917) (lf 100066027552796) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 963886874261880908) (lf 17114587295) (lf 17114587295))) (node (node (lf 40134926082057) (lf 3490135) (lf 130857453863016) (lf 40134926082057)) (node (lf 1035927981128999074) (lf 1597516) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5839069255) (lf 117658348077086) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 78074720927756) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154255887) (lf 810727102260609040) (lf 3154255887) (lf 3154255887)) (node (lf 103915728511141) (lf 79169937850384) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436432399) (lf 9371765739143089799212) (lf 5436432399) (lf 5436432399)) (node (lf 1108019665060905138) (lf 8560081961807954444302) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 86321931657363) (lf 819741998096760862) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 7084360455804573614104) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003847) (lf 7379562419573154644020) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153061708850118846) (lf 107763280150566) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1089541) (lf 3277107) (lf 130853024677926) (lf 1089541)) (node (lf 1288063580368977934) (lf 1008905279020367907) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564735) (lf 123155772080156) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 8707493781512778776584) (lf 843877) (lf 843877))) (node (node (lf 6198790635083801870468) (lf 3228003) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 15033720928) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259987013) (lf 1144006672784932904) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 130851279847436) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 1144021517400522768) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060943) (lf 7379562399781945344016) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448785) (lf 9371900847131911159852) (lf 5436448785) (lf 5436448785)) (node (lf 69826975260759) (lf 8707908115977032499214) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6641530511650192507012) (lf 810740302842593320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 9371900836136794882072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 117659824472116) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 134152230699056) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 134152230699056) (lf 13221666949)) (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 9371720695450234617886) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 108860778528776) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3211639) (lf 1155085) (lf 1155085)) (node (lf 792726454291169416) (lf 6198808649475800924176) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595147913) (lf 109962437656616) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693613) (lf 8707908114877520871436) (lf 7315693613) (lf 7315693613))) (node (node (lf 97316511015053) (lf 10939990040) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416622097) (lf 139647641436176) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 963870381587218478) (lf 1728595) (lf 1728595)) (node (lf 140204310323383) (lf 108861583835156) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 87421443301523) (lf 94561087356963) (lf 87421443301523) (lf 87421443301523)) (node (lf 855784546461073558) (lf 6715371533333206204444) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060556353738) (lf 12214435894) (lf 122060556353738) (lf 122060556353738)) (node (lf 3326221) (lf 140750776959046) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 140750642741316) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 109964249628744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 100066161770526) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 9445480638052814864392) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3408255) (lf 95118293049483) (lf 95118293049483)) (node (lf 24741897609229) (lf 6715371526736136437776) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 963864884029014060) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654017663206) (lf 129751902421006) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 92369177608216) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 139646433067054) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1711438234393477180) (lf 108861718052886) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 6715326495144419672198) (lf 11543085091) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405152774043533336) (lf 810733698323693596) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1826911) (lf 12885524544) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 135255768875116) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 7674638259462424887334) (lf 1335429)) (node (lf 1279072873654419468) (lf 819754092724666420) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4094074909) (lf 7896071240443822080028) (lf 4094074909) (lf 4094074909)) (node (lf 1585337444088922204) (lf 1144031961552699468) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 110510650499207) (lf 3473755) (lf 135255903092846) (lf 110510650499207)) (node (lf 1384489) (lf 1008922871206674499) (lf 1384489) (lf 1384489)) (node (lf 56630687883271) (lf 139648580960286) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 9445372553860781031436) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080497671) (lf 79169938022416) (lf 2080497671) (lf 2080497671)) (node (lf 130304812916909) (lf 1143993478645399568) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449698375) (lf 9371810775139363586092) (lf 7449698375) (lf 7449698375)) (node (lf 7852564565) (lf 7674728318260832927758) (lf 7852564565) (lf 7852564565))) (node (node (lf 117108525670547) (lf 86866519416862) (lf 117108525670547) (lf 117108525670547)) (node (lf 7852171285) (lf 100065759117336) (lf 7852171285) (lf 7852171285)) (node (lf 12618104422856248672326) (lf 8265006135112823734324) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105473) (lf 127554489745446) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3178809) (lf 8707908129171172032550) (lf 2483134469)) (node (lf 10551960982613777367054) (lf 12080930868) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523358271) (lf 6715371534432717832222) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 6124958618387998687240) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399558) (lf 3211625) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7046832169) (lf 1144037459110920259) (lf 7046832169) (lf 7046832169)) (node (lf 57729259986953) (lf 819747496258879528) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 7674593209172499939340) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 756694357796782104) (lf 44531361898505) (lf 44531361898505)) (node (lf 91276186993368266130636814) (lf 105562780467216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395977) (lf 123156845821996) (lf 53331750395977) (lf 53331750395977)) (node (lf 13798700558169410289718) (lf 82473304375316) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230220957683957892) (lf 864783498371137576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691405335) (lf 9371954879332323426328) (lf 3691405335) (lf 3691405335)) (node (lf 761939) (lf 139650057355316) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 114362363281476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 9445795912016963928112) (lf 1006706695)) (node (lf 1351717) (lf 1144021519950659638) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601584) (lf 963857187447619614) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852597349) (lf 129751499767816) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932939) (lf 3449251) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044931881915957384) (lf 7084252365015470014480) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035209) (lf 116559507521576) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 82472901722126) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114910844559503) (lf 1143997876692082712) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416572945) (lf 7084252369413516525592) (lf 35737416572945) (lf 35737416572945)) (node (lf 102158438002440724053245970) (lf 105558217064494) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896681) (lf 134150351650836) (lf 16577896681) (lf 16577896681))) (node (node (lf 100615985504407) (lf 810742495423397932) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220062870) (lf 8264898035527627112476) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794717) (lf 9371900852629469298742) (lf 794717) (lf 794717)) (node (lf 3490065) (lf 130855843250256) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 129755660517446) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 1008916280780783688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7896071241543333707806) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 108860778528776) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416805) (lf 92368640737296) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710733) (lf 6715425585324827770924) (lf 59928551710733) (lf 59928551710733)) (node (lf 17047609574) (lf 140747018862606) (lf 17047609574) (lf 17047609574))) (node (node (lf 14161191059) (lf 963877533110681628) (lf 14161191059) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 6715389545532692463640) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 1144030862041055278) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093889002893308969054) (lf 134150485868566) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 7896026205551489900678) (lf 1144008871808360492) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 1008892084880785436) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 9371900858127027437632) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 8560036937906308562980) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 9445525690541763067942) (lf 1335431)) (node (lf 103914386137229) (lf 900818892459933748) (lf 103914386137229) (lf 103914386137229)) (node (lf 499741) (lf 963856087936237596) (lf 499741) (lf 499741)) (node (lf 141302345490641) (lf 9371909876321398472788) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 92918464454789) (lf 3375457) (lf 9445804952201567518828) (lf 92918464454789)) (node (lf 57727112241189) (lf 14228676692) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 7822194198753371848744) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 91268860657676) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 1008885487811190800) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 98965710602256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322848423588385046542) (lf 954857684640301100) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662549) (lf 9002902898769591320590) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525703317) (lf 1008893184392585246) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322573461) (lf 7896071238244798824472) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248573974) (lf 109963242962996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8657838145) (lf 140748629475366) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 7674728336952530599984) (lf 9463472261)) (node (lf 122056462221454) (lf 864791194952532022) (lf 122056462221454) (lf 122056462221454)) (node (lf 4228243487) (lf 92369580261406) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 82472499068936) (lf 1925351) (lf 1925351))) (node (node (lf 9814001136676590682123) (lf 3244397) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 128104447402149) (lf 5756068777307456864272) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 100066832859176) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 108861046964236) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398541) (lf 810731500307120152) (lf 44533509398541) (lf 44533509398541)) (node (lf 91277957943850287122137102) (lf 1008885487811264528) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396644407632368042000) (lf 98961147199534) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114783975) (lf 1212436) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650343447) (lf 954855490918711336) (lf 30238650343447) (lf 30238650343447)) (node (lf 7986405399) (lf 711654506118758428) (lf 7986405399) (lf 7986405399)) (node (lf 680011) (lf 7896071254737473241142) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 130855037943876) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 114362363281476) (lf 1543626759)) (node (lf 88255274414891845003001860) (lf 1008911880586788928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151792) (lf 7084360459103108497438) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 6125057697579801018376) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 711647909048991760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747592) (lf 123156577386536) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906668716) (lf 90169483231246) (lf 15906668716) (lf 15906668716))) (node (node (lf 114910844559497) (lf 878294296783290396) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751766673) (lf 9371648634557661675544) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309215443) (lf 12885426222) (lf 16309215443) (lf 16309215443)) (node (lf 140753999134952) (lf 1228822) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118209782161559) (lf 900814488306475052) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421721) (lf 6641602571436743295004) (lf 3691421721) (lf 3691421721)) (node (lf 6241820701) (lf 9371954895824997842998) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 1949806) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 8781713137456840015942) (lf 13356032135)) (node (lf 56628540203047) (lf 116559171977292) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 954849988058906654) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 129751499767816) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907479523466) (lf 878294295977984016) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90673421238059478307651620) (lf 7084324422609508073488) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 98967589650476) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 6494001589552452780046) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 9371720692151699734552) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 15033172014) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884494345342271550) (lf 114360215797796) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1677910037) (lf 105564055535662) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 7084360458003596869660) (lf 1548467) (lf 1548467)) (node (lf 1040479) (lf 9371954901322555981888) (lf 1040479) (lf 1040479)) (node (lf 3260709) (lf 8707655926492527198244) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597579) (lf 3178801) (lf 114360350015526) (lf 1597579)) (node (lf 120958896808084) (lf 98961147322420) (lf 120958896808084) (lf 120958896808084)) (node (lf 12685058221) (lf 116558702215196) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 9371954913417183887446) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046766631) (lf 14362001475) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 864783491727212584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059530792) (lf 114358605185036) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 86871083442314) (lf 9664225296) (lf 86871083442314) (lf 86871083442314)) (node (lf 26941189349391) (lf 7822239221555506102288) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920488879004368910) (lf 1144008871808434220) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443416757) (lf 127552879132686) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339626117) (lf 1144003926154002462) (lf 99516339626117) (lf 99516339626117)) (node (lf 846776247694688404) (lf 1008889885857775640) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 1144013269854945332) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 1441840) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 114361021104176) (lf 10000375941)) (node (lf 303139) (lf 954863182198366262) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 774706002426953758) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (node (lf 97318121808009) (lf 8264825971336519286800) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 7896071247040891846696) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 8781587004781436207116) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750796) (lf 900809545872900120) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416622125) (lf 116557896908816) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027391120) (lf 1144013269854748718) (lf 14027391120) (lf 14027391120)) (node (lf 16577781943) (lf 6125057704176870785044) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836371475) (lf 11275624488) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 8264852999531353325596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 109963377180726) (lf 1810635) (lf 1810635)) (node (lf 3383707) (lf 127556637229126) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764917767) (lf 3490125) (lf 127556503011396) (lf 4764917767)) (node (lf 99517145063557) (lf 12885450816) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441906352) (lf 7896017198347805163550) (lf 140750441906352) (lf 140750441906352)) (node (lf 16443580645) (lf 6494001586253917896712) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053936882281627786) (lf 86871082516496) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 876619) (lf 819749693805674540) (lf 876619) (lf 876619)) (node (lf 7449960495) (lf 108861181181966) (lf 7449960495) (lf 7449960495))) (node (node (lf 936845489248256140) (lf 810737553593761820) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318323159184) (lf 86871619387416) (lf 97318323159184) (lf 97318323159184)) (node (lf 46734814781461) (lf 1008916274136809518) (lf 46734814781461) (lf 46734814781461)) (node (lf 17181868264) (lf 7305658333195195957270) (lf 17181868264) (lf 17181868264))) (node (node (lf 100615985488007) (lf 954857684640227372) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362510377) (lf 7895981168451274506268) (lf 4362510377) (lf 4362510377)) (node (lf 15101305045) (lf 109964048269376) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 129757942218856) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133315338247) (lf 3359063) (lf 134154378182736) (lf 40133315338247)) (node (lf 100616656707719) (lf 117660831105100) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026930679425286276) (lf 1144001175227039774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 8707908112678497615880) (lf 7986798663) (lf 7986798663))) (node (node (lf 25839664226315) (lf 79169333870608) (lf 25839664226315) (lf 25839664226315)) (node (lf 90673421238059478307602444) (lf 94567664025616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 7822239236948668891180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662547) (lf 9002758783581515202574) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 878294296917508126) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187621) (lf 954846689523777560) (lf 3557187621) (lf 3557187621)) (node (lf 1098995421161226388) (lf 819754093328646196) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358887647) (lf 130852890460196) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 84122774184073) (lf 123151745310766) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 7084369465202851627036) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 116561655005256) (lf 17114603743) (lf 17114603743)) (node (lf 3260711) (lf 129753378816036) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p41213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178c2be51e38b764786222878883df07ec79b41eb83de00540f551df8e7645a28eed1dd05620aa47bd51dd9c9a0aac71f51db9c6a394c1c88e3ea3b3091c0208266a3af10b42f78f50a3ab3cdc0fb8f56a3a705ac0d346d78bbe1872369c6d70c5e1b4a8e8c5d901ae45ac36482fb239f2374407c8bd101d473610e816b21b1472e2938ba09027212c40946778cee1a728e4c74d0af9471e16a8334a38b19bc13751c38ae2171a8e0c0b901e146fe1fa91bd8c0208ea146c443051946ee0b581e8a19b433419a51b98a4e38428dbc16b035946d60d183a2a36702e408e51b1817203d28d7d0f908021c0c1bd48d786d20fcc46b88d4a1df43bc2e351ad849246ae34a828ca3531e7c31151a7823a0b6405c831aa34b11a42ef84828c4b0d4c05846238c4a16ec311483d91de0fcc425883ca34723a4416c8cf10594686234866b0906178c2bb821ea33f0f143ad519d8c0218728cdc0b901e5154e2a98706918322bc46988c0a33302e408d519784960b640125195876a09f28c9c0170c91230e45d88c2a323011c0d4518f914622b240fc8d1103d463600a801b0235462e2b2918991b621e64678878a30f001c3f988d10f45235e47288348f67235c3d988990c1d11d62308474a30b46148c38f8f05223dea8c3c2a705363dc28c2cf731f420a5c7c24f3582fe3cd212ac23f04a9460e03380a8a303118432884b108e91bfe37f85c6a2ff0e2c329803304ad20be1f387fb11a220ba8bec16b035145ee26e85cd09f503ee30384470f1503de07b800b01f545e6299813ea1a7110c8694f519ea2183a8bbc6030e921e228bac433036e08aa8b9c437022208b28b8c4410e6245be3cd8788a2db10ac8ae516b882a1b243b351558816173c2f48fc58c223d462278b61913a227c42345038bfe2d8227ec4fd0b62140a5b0c79d116311043c548338b261fd63da87ea88bf16ec11d445d9bea06c63c98e22835706ac00681b08163117c1fa845c815f02c400480ae8f83011c23e47a98f821e9e00387a90f4d1f6635c84e48f5b02f407a407b80ea01ea250c7310f12170438342338c2204863ba807f91c6225a03ec8cf0fb101ee235859f0d261282027c66108f5013633182b70d59000e028805300aa013c092807f00f601f4099915510663b7c7a98f9b1f12013412487ad0ce21a543488fc300060a141e181210466073c3c68b610dca2da2001c04d22ce3efc001800105661fd47ba47ad809a459c7df824900060004144828d05660f147ba8fc50ca619d43d64833824a0144029804f009a11ac8b58ecf1ea21a5c09084a12242181422182388feb194c3d6c69d115e22c43d487ad0fea20cc12a83e905c2112c1b0516b80a6013c7c68125009a3b8c890869708d604840f184a0a2d311143c345738ade15cc2e3516784921a2c15d8288a2cb1c7c3ad516388d6130c344849ea2c30dc41e4515f808e06b28aec40b089d456e8a68830a2b3006c0f45157917620ca8aad155075604cc03e807f00a60154026800300023e6c7c48249051a0a1431686370ce21a2c1598fbf1eea194c34e88af0f521fd412a82e105e61b447e0515580a63e341d5804d2241454e3048540a2a3199c241514f8cde012423f514d91a61fd28a5c4c322931a248a1514782da10028a2c0d501ae2f8a888c0c102351f9e88887e6893711ac24d514388d6127289ec46b22791eee3f886110f762282898d1310fcd450628b90cb8f6e1fb2433d0cb10cd44fe14686910d2a1e3289ec697093944ee34a828aa2730924146513782d6079a89ac5e1215144ce211909c90c7218c898c8e5112d44be0d0818f004944b60c5819b004942762f1909ca2571a4c894c46b0941449e88a8610a24b106c1a98454a24711ac34b84a0a243092434b828ca23f107422d511d8836116288dc8e510c51f4e45d87d2916f232445b51198d2e0a2a43fc8e510fd445e3e788988f6f1edc433480d91b220323dfc7bf10c6147288ad0bd1131444e43f911191ca2352443c89f110d1ed63da8882a21f1074110484f909e22543fc510d8d561362885c1d104114426355875ca20f1acc36751058c7e1b9a881c62d0c5e1b9a880d0a511bd43fe0408e42a1fb238c46a50fb8836115287cc24b049a100287bc065015643d6005811aa1e71edc3e6813e8fbb210c3e7c8d90fb91ee63dc87cea1e3096420f8312a1df05cc11c482991b220a2876c46d08de171a875c5490b2543a60bb87090af9439e235868f00ea1272872c5dd0421438e85e8842a1c3108486fc195043d43763df887f0b25436e18c825906c54366110821d084206b286bc5dd0ec943560ce820aa1a7073c11c50d18cd61202867c7f3114723443fd46ef818e04fa376c6ed0c6e1bba08fc11f00260482424c7bb109120763dd881c8f4b1e94451862aa19b430c3ba50cb917a23aa864c091218f074c10450c5866a430e4758819917a206240ac8e5102943060b58024a17f15442be50bd91b2235a85dc841217323943f350b791da1fbe44f87ee91c7239447150b5818e0c62859c3f7079142c620c8454a15f107c18a50ad889e42ae47188e5108142a62118220a14f10ac204833f089e034c4238213214b1ee43f150a381a6084c850c13f0f971f7446c87caa13f17ac308509d832e087a84dc5d10812084284cc5ef085a08aa30ac0a50415184e30a85ad0c25) (q (ReplayFast.packedGroup 6 0x194c95352c18cde012424152bf8d760b7a015c02b01114af60248480a57719842649194a49f011c92752b989fe4ade42e883a8b5319f42d452b3871a4aca95ac07522914abe34492aea567196412b52178cb6485a958c3710795456e8ad83e6a55f130c8f752ad8d121ab2955c69705114aa6210821aa54f00bc1768254a54b15a4951c87910dd4a862dd85a4a53f18b48a1529d839605d294dc66304d54a662e0861ca52f1c7c2bf52958d160a22949c66f04d94a4620d8455251f0ff418c528d807a132c055528b8cde09aa944c30904d54a1e01d8266857301a415c80a6a50b01ac26380aaa42b01ac90a52838d2244e291ec16b247a46ea940c443079549fe21e8456a4fb203c404527b8c1e49e64138898a4ef1a5414452758aee120a939c6370d9949c63a88622a4df139c41c526d887e116a935c71f0af149a634291fea4cf11142004f7f9efe3b5a932c7cf2135428e1fc82209eff428c76b806b1eee1434894868f1efd498e3479128a4c3177c2bd525f888e4556303823a806300c48aa427b864609ea92ec03d24b7198423f5259883a087a92bc43f046949561578f72a4a70dcc0ba48919646070c5a0486d8b861872426c86d10991a86328805911211a7e45686278d42189c34f52518c0208da851d0a31eed493e2bb90d0a49b01ac24d524b80d6227a915c68b0d5948a6303823ca42f13cc23a51d18cba1ab28c0c0bd0fb145ee02c83230cf209ea400c80123f542ce8598456a2ab13cc8c0513f8ebe1bf43ae50a38a163dd2472c66708fd23666df8b9d07ae365a469c6850d5a1e6488148d181c60092467c4432379232e3cf80b0919317842108220917b1e6431148bb8bc20872455c69105111936326869a8fa71f4c00348a98ea602c2453c697093d227e344849e913b174430748958f2e4552449c4132145224633c9228911f10548e8488d849244fa445c0732455212e030921684a714948bd423f847e094a12bc23f04ad11de23084768923118c248427b848209ea3f8c84b0fe11f9642587e48fa3212c3e84837913e20da434c89f1139217e44f8868907f227c42f47b1907e1ec23e3c83f0f8d208e44a88228f5f22543d7485d917a21723e6c8bd0f99215646788549057233c415482791b2209a403c8d9100d216646c88589073239441c40b791ca02da031c8e500c51f1645d87c4911322ec46547bd91921ef2436c8c910d90dbe469836e8f57234c3d5482591a22092402c8d110091e8e46887a28c5722ac3154873915218aa438c8a70c5516e644985b890df22342dc483b911e16e241cc8890b7120de44885b8904f222c2dc454f90e6153a412c86f0a9d208e438854e87e720ec1f9480990720fca403c83707e50dbe412836e900b208c1b747c5904e0dba16bc80905ad1ef640382d68f57201416b40b78f8a02da031c7bd00c5001e3d580068f471e8c00347af8f5e001a3d8c7b1000d49262f0919ca3f701848fd43cf88d60f3a8f7c46b23dd0a36124828ca38b091c8e247d988da1f628b9c5f922e545fe155917e8f8311a43e0445f887e117a8a8c46922a1013e234804e809b1a2c02642df84960b7a144c24905110a1e124828689cb11b4272426f848e09ba136c24704d909a6123826884d7091c135428584920a1223ec46908f9120e2348482893f11ac24f437b849a0dea2adc46f0ab5099e1238266a1af105c86b447f88d211fa23dc46908f544ee039913a8faf1a4c3eb46b784961ada923c06f22cd45de2229176a24301dc890514f88d2453a922c3ff07fa0f22921c0250c760a22920c5510b4148fe0e38024a47b0454012431d872e100218bc31707f20c7291dc177040948e60359128a46f1a4c8a15235803603c2919c06b24631a3c8a1522f8d661b323f1c7e307e6227c41d522b82d648aa401c83f100548b62de85a0a4570f140f642338bda08ca441c5b91106164a914c29f10a2463c34e5227814e002c08e513b84920f1489d487791b221da891c0772245470e0b785c68aeb15d48e1520984820cb413d427d848209f235bc6b7241146ae0398249078a46aa2d4c2410b5148962dc88839106233c4465223817a171a910c0712251229635a85c68faf11ac03a859f093d1276235806b0939001633d86af0e5e231c46688d3107e22943eb862b000a071290fc6850d59487616286ac8ff71fec1a8521b8bfe188241ac8e5106a0fca90cc63f0dd5485e1d991faa42b11ac34484c7093944661249118a4271d041e6521183fe02b22c1c039014d15fe2bf85bd0b05483e20d8312a41b1d042d3448188d21202905c5e30439207e31786ea8ff7207c3fd519588d2010c23f485184824652400c80110a1482618280bf05bd481e0eb8208a40b1cc4324520391a62294315428b84920a2a462c8d11189480605c8147023946563409194a3ff1acc37551fd8f9e1fa28fdc2410d0609f28fcc447061b181c11c4303861a0c0c2004801912a2002882c68d220a1d2a2d4c32504f5169e2d385c10b5144f603b913ca3ef15442d250d188d243423e1c8950f850f3e349806b093d0f361e683fb079d47d601b8145236145fe11f917ea3e7003400481e6a3e300240f4449988d612623eac8bb0fa947be038849c87531ce439d81ea874b0ea41fb83a4a3db42dc11551eb8bbe47a62fe861ca23301dc88c51e783a218142d251e5832e) (ReplayFast.packedGroup 6 0x1cac1b4883ca67310ec3b99337a16e08b299ac69309314cce08885f90dca146c432886b0f6e209c3f888eb045e162c3bb533190ce1452997c5f709ba4c6a996c6bf06314cae3728774a6530d5c058485f90be1452990c17d04214c6e3ba88670a354c461ff8314a61315442bc530787fa0c52779c0c704293ab6220879d08b50b9e173835711950b9e3cf82e69d1b11c40bb857a90bf219c3bb445f8346087a173c2e70832117c2ef85390c3e170422c83fb0e3e0e848a7857888bf0b9c20c885f0bc21b4c983845f016211640a7815508821bb474693091de631147568f22a6131b24760908901be1b945f8445f887e117c0a7845aa60f10646b280b108b2053c21f844118fa1bb470981111c4f1b94791485f85ce10647138539262a4c1c6e38dfd1aca382470684310be211642208e130dca217c39588870eed4c1e98a85391c4e0b9c20c86d3016211640a78155087e110497886ed1d1a4c246928d6d0d924c1a984c5d926221b246828d151a5613742fb9308a623176426e85f7260e352c6b98d6126131524912885ea60f1b947948ec902223b1a746cc8f1a6635ec61581111d193c5641f88ec9c7320dc476486190f2159241ec83d0eed0b9e71382e71b8e36743cf931090bf17dc243872b0a92163a409c5e124b10e1e395877285cf137478a93070a421764364841505ce36bc2fb838717f6037c27f885710c2217441c87e511ba151c10a87690ac21c246d185df26110e1e9838f1505ce1b242ec84dd0da614842f0841d0442031c0a4815509fe217446e916b0f1e116c21f8e3918c50b9e20a86c90bb2137471385390a424c8498d83870ed2235446d88dd1056217427f84f901be11c46038c2b183e0da421a879f0bbe105498985c10af605dc41a82e707250e1e38484150d9217641c382d517e235b43cf80df0bbe4c4c2e09308870f105436485d909ba0e1c42f80df09fe21843f28813042a0e4417e485f980e10c45f8438789ba0e1c300885f183e4c963cf931290bf105436485d901be13fc42b8861106a1f941c48214870f105436485d909ba217c06f84ff10ae4c941c3883490bf301c6158bf117820da42fb86e502220fcc42f851aa64f177c98985c10af14c9620a86c910ae218440982fd01be301c991c36910694c8636485d90a42178420e8221018e055427f885d11ba45ac98fc78f01614c761c382fca62b17f430f53098af215f42388177261213f278ad30d088217fc3ce8789260e1b4c71385390a421ce49899315263a373478a8da2a63b13742e9931b1b2e369c23986c90be2152495b84f8a637174c20686c90e261da446e88df10ba429427c931908e630527afd2ff09f53c5629c84410bfe1e743c485030d1a12641ea80b1029e0d648de8cc7186e334c7af86c9090e3c5298cc40d0ba6037c98bc18304294c566e38d9d26230f5498853138bbe187a988cccb261f0d64058530d8f3a11042f0841d04424c2e0aa845aa6134bfc10a5307a60e0d64465530799ee389c982cd0507aa3262981d103243d4c0640e886aa5ff21743f04887910e23b297ec69309394bee41f88dea5f319b413452f781da0882977c31305b61b32976c04711c94bae31f86cca2c710f48584f27808a099a713ce2711953c5e0d9872507953b1e62280df178138e63768daf1a7a33dc08886e50d923ca2713c43d029e055c1ab815506b246f49788e391782311461b8c7d1d8e1e7c22c841925e61b4c7134ec7988a4bc45e08c7d01be3b1c36992ec9d8f31f462286d31d8d38e63cf8e389de733ac3728d329c730554978835906ae055c0a792eb1de638e49778ee49c730d640aa835702ae10f422c84190da638e47af92f31d5a389c0888d649c4f037c3648e269d5b04446754e279c4e0aa47564e399c720d5c6b28f2719d538e62fc843d06b214e422c841908060fdc1ab814f086e4bdc6fe8d1d1996367416a83e3174238e40d981d303ae08bc8b191671c1a1fa41e48487100e1d3c1c18f16a5ef10f41ac845908320d5c26e8f27193233dc97b83e316e94bde29c8d150bf2148471c81b303ae08bc69587ed090e4bd63db85169e4f05540a780df1d0d3bce21e8bd117c62fc460c81111e4e116420c8bfb0da609443648ef325e7198c13452f18bc2443a793cbe318321b4c3648f26a5df4bc473092eea5e31074977c6d3022235946758bf101be3b1e3648ec6a5d710f422c8419083a4bac7af81110da635946758bf101be4bb636482b11c4d4bae36992eb199632645e88e8d81be1b2474652eb85620aac14f8e2d1c5e45e613482670c5a00241444f5f82223292730c5e1044138ee03a849a9c7302c40ab820880bf10f422c405d81ae040c1a0822d22f201563e687ec80a3014402a806100be38e202ac0511cc2017471d405180a2014c02a8f5ea54f196c95352e983fe46ea973c66325cb00ec13552e385464a9a925c4c72495456e959838d22b54b8601f81af0432171a860c06d21814b7e0b6837aa5bb01bc94152db82de069a96cc6050471202619a881910114b5e2ff8788a5ab01c491848b38f6e20ea3e1c06f115519e63e188b30cf21a72405c83510160bea90cc63924314b4e020826aa5a3114420052bd8cde4af2967c60504754b36004826c856f0adc13647018e020dea965c0450cda0e7413652c98a4a2eb2963c8810b1d4b16021847ca587))) (q (ReplayFast.packedGroup 6 0x10849ae5321881e4c829adc41f26b509ee02c827a9047119c411482588ce20922a7c4670a9d201612288048f8b09143e2436f848a0dba16bc24305ad1ef612187bc8f57090c3d554438826510aa54c5fb29510e1e21a8386a90b105ca4254bd829e047a9cbc5d5272d4ba603392e8a75b10549d652f788464bda22fc5e308bd0ade33182b6a2f70a6c8bd54bb887e46f2a5cc41d213949d63359274a517012494552e785864b9a92ec4cd24b9229e03b88a6a38b01248e254b5887642e447194b4a96f10fca1054b58bf652a4115872503661692a21c5db288552ce300861ea963087c11080b9225d52be0d08222a36b0dc48da54ad8f2a102c2e78765295717ec46a88e12172238c424822d27a60c9c8b654a988761dca98cc4170bba1f3c85e82112632435aa53c5d502fe105c10843878be60e1a8f0c5ff23c152962fd90b911c6528e11583b70ee552062ed9480a9431e542f6860ea93f068c38f857ca6f3108c9bc549d81da4f32a4dc1b7213152662218371039e525e39d83caa92b17a444e4833906608aa9c6c607088e1e340e7938d2451524e116805502810616059802d030952462fa81b90455523e1ab845a80ff183c03f8772a91b181c2238788a91713742e985b8a6f71c7c9bd5489839e110c1e35311883e4c441d05487883e0964988935aa90b177410954838e721d62a40c0d5042551fe2fc87890f0a109c36c93410459481639b9204a453111c914547d87e210a41d6547b88520cfc16a83f3075b0eb4197535780760afc9ab5479851a08e2a12c5f10a9250942c85275808e49d2a3bc06702d607fc0f6547580d249daa39c06d024511d632d803508e9095601a865b04a9464e00c919288eb11d44278254a8e3449c3b35469808251a2a37c69123fd51b60eb8204a8d707fc05354698cd20c44135546789a202aaa32c65d2559518e34686eaa6af0c2c9ab5461890a1352a2fc5fb045951760048122a587177420b87668ff74b0ca2683508fa70c943fd85a8830b1f4c0c2545b89da20e2a2cc7390b415036333803d099611fa90bc1d70e820f2a575c18128192b1e5638aeb01be2b8a152c4b3054a213c90b5457961a2cbca2ac33f15fd514e32e86ce854b0a949535433808a50ca961c2a72585514602391d2a89f0e341da8a0c8cef129c33b4627915e128c313544da29a2082a25c5ef28215126320863b0dd5511e0dc8228a88b1a5c03b8288a887037c10952ff8a4a173406f821325fe50c2a20c6670cca15e2a1fc6050e82078c2d2543d8d72171aa1dc5e30182171aa1cc5d126414a5e0d29296a86f076c0f08024a86b17b42e88826a8670e74a0154318b9a4e9aa0fc2d5020e507aa17c4430c0a078c11c542d89b2134c3449128a8571744a0754298886073c11a54278c0a074411b54258a2e508e3db8884a84318140e88238a83f0d04a0ec4390dca4332a0dc44303be08d2a0cc5d1281e445c30754178a5a17aca0ac5d1281e445c30847d18fa22282a09c5c50b861692a08c22d05ff44c430742f985fe0fb417c540f8826034c109540d8baa1c4c3b491892811502e35a84e4a81315242b45407832a0e929fdc407067e4feaa02c63f0e45500e336826ea8031ce43018788a7ff065c90553cd88424f328b5c5cd224e45aa9fec33d27f70b5417d53f98f1e188a9fbc54910714f563a493d4a7eb065c2bd53f383aa08229f8c5e121c14fbe3728334a15742ac3b953ed88821e749e550c58dca43143bb53eb8d2a0a1a9f4c0c704354f9e16a8341111d4f960ca820aa7c700e405553e18f3e11629efc33b11954f7620e878f08b14f6e2de85a4a79317ec21d872b27914f662f0879d27a14f5e0378284a7474e8c46d53d583ae0f2a9e9c43b0bf61dd29e8c5ff0c3d4f3e1bf8834a79b065410d53578cd209aa980c3352602146a98cc17726ad4c3620993190e261f9447093aca4371784986921aa797106422c51a3a3461dda9e4c1c30eee42dc117521b8f3a486a9e1d3c306694f1e0398284a78b1cec3c453c38fde206a9e0c273065d4efe20e805ea77b106402f53bb870a08529dcc5df26294ede3cd80b0a76b107422c53b39022429410a53b1902a0cd29d7c4350ee54eb636485d90ed14eae2ff87990c3d4ea62ec916aa74f137427f53a5813e082a9d1c8790ad14e863d7862aa73f1c2486b539d885e1dca9cdc8ed10d24e66292860aa72f10443898764a72b221c2c95393884603b410d818703264bdc2df808b013e00948cb936b029603129c8c4850b414e3e0d9923aa71303ac9c4538d8f860f329c5c259073d4e260728024a70f0d5412c82c6a70b0dc41d144e789ce15929c1c83711bd4e0613f83c6a6ff438c3b3537d89ba13e29bdc19d0af94de62f09135043e00fc073818700494dde335847ea6eb1a4414353738bc2087a9b6c42326d94dc62ff861ca6df15540ba487d8fca21f29b6c5e125ed4dae076821b06320c4c0c99366a68f17e49a3536986264d9e334826ca6cb110422c5363812208229b0c4410f3644729afc4170bba1afc3b3535d832a0e8a9adc25907414d662a885a2a6af1c241d1535581da086a9a9c2e70c454d4626e851aa69f06741d152eb8c624baa9a6c79f269714fc311534990d2182a9a3c111045d4d16220879b08b54d0e03a9136a683432c28d533f887a115299ec60121a54cee8e782f6907b) (q (ReplayFast.packedGroup 6 0x4943df837d0ed61de4092811f2a5a150c770852b1c051efe303844729f61efc6bb488dab0243923dfc4470c0e51f4092837d0ed61de42059597111a1b64aad81772b9245b43c7948d1c06309c39c852b21ca38743ed84870be21efaae4c1770816210c3e795caaab704941be876b0ef251f444684470c0e565c2a1955b22da1e3ca468e030d1a1ce429584991c3a121c7dd555b8db254fc20f947d1082210c40a87cf217a0cd4169955b0f1e52346ea8c2728c60f64a4286b319ae031c12c831aaab7102c60e95c8911b111c303951501f622343a8874d0e7255a412c82cd2ab60e92ae5d0e5184d57261d282592ad1533e2158337299e45b2ae3c44701fa4552ad0c2650e3a0e92879c41f06e25682408d0f30fd91ee609f87b9102157162958892ab87570c61095a329c234a2ae1cc4329c22efaae0cce929c22fbaadfc1c726dd56f629584870a2d56ee08f8eda98432efcad18c20ab73082c1028067015556de2a891e4ab6b16b42ec822d18f556ce2ee8766ab630d9c41a55af8ef237d2ad6c437045956ae2188103044e0ecc19755a98bba105cacf8210ab4f4ea4ad2d2fb29911b7e3c793a88a0b093c1cf40b7820e10c416a8341082a1774069889329c21f6c3f08815106a1f34407832f066a0dac1b6813b05f60bd433e82750dbe14143638029016e4e82ad1c103086e53faad0c4452912073c200922905b201bc08e559fa202435aacec0d329c2566e9fd9599901e1f82acbd58f2799565660294811b89466e131919aab27466400491b0ab231c243b2558f847602e4a95558d80e60a22ac5c60721a55626200823b2b0f02fca955585831a067c01255838b76088aac0c7dd089d55fe85d844eaaef0e94945857eaa1342ec11654c98bb21b24a84482d8a92522a3bec42b085a31423bdc27f232d1de66d58e230ef220b43c795770efa1dec39c87510e765322abec1ed047153ae8d58208911b46ac446806f24515326a3e840b2a7e113c42090b929d653dcaaa94c906c6029412c82cd2af722340379154a9935324ab45577aa2a55daabcc6ab253555dea3e8d77191655d68b6954b9082541e85c9172a9d735dc6458dd51c3a040ca9b547d868e35da416d1df2a7e03ec2058d77191637541a3810329d61c9439c8e1d0bea070c11683db0fda1fac3f78bad103220b4a3e83d9077a335c13886ab014a51ec16682591a5d53ae8ef8dd507b2442466b481f8c5a207a3bcce231b56541c3c087790f1e1b64aa5957529d54b7696e888d00e608f2a75d51d081654fc2278841102a34bc6bb82d529d555d6a8e86d906e20f24ab9c2711a5e35dc21582d522da533c198554b8f021de43c7954aaae3031ca42556f8d220924324956d85b61002aa5c41f0db2102c6bb8347085645b44208843102a42f4aa5956d0eb61aacab4556d8e121c7cab5c7650baa3862aa5c371079209c419882d30801541ea83954b2ad6547436c8d2f191635dc08182d5278555ae1b08447291a12843469511aa3a34bcaa986b32a21552eaa586a30d56335c1ec95651ba955a66ea956787b2335aaa5c75f2a961d72ab2c41f06e21114ab1c4012ac30b6c37550dba1b60e92aa5c7390d1a1c7caa5555f87fe0fe41d0555d83120092aadd4770471556611c90ef03d91c1e1ba8706aaaf2f3c1f28b52aaab2eb41ed8dd4aaa72aac5538648a9ef547470894f71a5d12861ba871909413076384871f0eca435c2ea8c1caa0f18bc31a86330e3a541aaa5c5412472552c241555186e60092aa7ca4507b226f2aa6c6650cba1d6a9e1d173086e4f0a41fc34105aa10542ec86c901ae5354408883f274d0ee619783b9044d1d1e38483a68e871d1c3a1554ba472002401e912909ad55267e58f77052e3e2aaa3c21f2a8e0882020c041253554fe215953eaa8f00fc07a55458442087c01f91b0aa870d34a7b554184e60d147c2553f88523522a9ec1351d3154ee00f811caa73040c11655378386089aa9ad4df074d54ce20090f905b61922a97c11f2a5d54c6039888caa5f3b6ca96c107020a3142a95c239047601b408e55298086120aa93c01b03d948e626c923909a154960348284aa470d847d5552186ca3eaaa8fc1050bf208b2a8ec34d1a5d546ea46946301f554661318316aa2f22fc38a55158c0e111c3c655138346088aa88ce110a821b242939040aa1f0d3c66b550d868e45b23a1c7430c91542e0838527028152c62f194b0aa13035c9d3c527274d535636494d4aa0f1d7c3ac86a72409541686b950382ee1c242bf5501a19e09f2a7fc5f5045953f61b18faaa9f703f411d54f9820606dc11354f788164ea444788e107de53d6424844ea9e7110c20054f1901e4feaa77c1b3040953b63f8948aa513010494454eb820e0cd222fc42108bd53a60e194e78bea08aaa72c19d0afd538e13082d0a9c31774a0754df87fe0c6aa6ec3950635536e3859202a9b30d8c18b54d78e6a1cfc32454d581ae0beaa69c83f102153460bb83670745533e40a8840a5030dc494054cd901e0beaa65c421043d532605294c784b20b4202ec43700b94e4ea4e9392a98b0ad4a3a52ff88264bfa8dac71f2369530e335847aa93f178ca4f548f887e523aa60c5e921d551561a39454854b00a415253d5888a4f52575c41115d552fe2a893f4a8631494a18541f8bee507aa23c5f5288d4ce62fd9338a6bb) (ReplayFast.packedGroup 6 0x105c3a34f9391c21da2786c23900da08ea783c41f033e03bc10d4ed1814e32d401c821a9c63235447183869ae30cb47d24cb5806e029a61ac28727d60a149eb868b00e630d43c7879b2aae35c261acf931c6232d461a8ed1076e3c32718d52d1c620ac4783560980ce079a941c6870f193e4e1a28cd6857301f415c841f08aa37d2776c03701510ae6b048f931dda335c1b8841f25ba0ae41e586950e6a0a24ab6919285730dc420f812500e6459c94182b92c494a0e1b8841f2c4a107c0ff9283073d01be34a806f051158968ee928386021002776d6091f264fac9eb828500e64a0c77682870d165494a968e2b05623b92776cc35196a3b3c1db8eeca5073e4cb049282ac47019487a80a6ac4301948d9561fa3e6019c053561d8ab6171ab0dd4850f9604eab05c4312a5a322ca2f960b0fd958663f788ed295135c66a48d711af23144b0bc5f508760e1c0e191ec9c833904154829d1ee1390672082931c7d584eb09829f053a3932b09cf8f056239027c9cf93083e0dc4ab683c925ba1cfc39a95529f27584cb0b8dd51aee09cc9e5879b0dda3e4c3728e22ac2f582466b5615872a10028d3d1ff234d489e0329226ac2758240928362ac2305dc1034ff39cce0aa47f955ef85563dc215cc41f0572098caf7560fa632239ab06c41f04c6067c1cf560b90323072b04c07d06a637d2b03c3712c0b1cec1e45603abee580603381ec979f105c5e755ff80e622aaab7c265262155ae9ba93eb0f0d53f621f8454a70301a41455283850a4f5c0398234a1ff0d4c858469d89461a725a9c2d1059201a48d6477b80d24a0a3bcd0b727a51dc60ef938080fb112c03e41fd8e76523203ec40b00fa1e4ca3e842f089e210c85e876b0f422d4c20f812529fa0964ab7837126b60e7c38481a32ad501f65a9841f09420df4092877921fe0964ab7837126b60e7c0bb819f031a068c03e845d088a1cec55584010ef60f2203ed47d081657fc46d88e100fa2124a86844f170235e46af842701061cec3b881fcabff1c24ab550ffa8fa0494250837d0ef202bc1b18bad21fe335a60ec6e5183957f63a081e3079557ee205842f2bf5544e2f19512abf71e4cafac44f108257ce471932aabe3176427a8766aaaf4fac890828500e6169a60ec107066d2d4ea3e8b530ed6117460e84a116a610bc3b5845d2be91d1e87290d702ee1d1a60ec371085e128420f840b089e210c85e9319183a4d6caab557b820a17e4a494b5396a655ec22e55ef80720e7aabdc78f2ade0dc4222873b23be0f24ab2c6912ac955be2509554980b57dc0f64bbf8c0e111cabd4b53883e128409295fb2be21df4af7825916a60dc439d844525ba4d6c1cf83cb07921c7c38c816b00e606a40f480110c0655bc3c64b538efa128409295f31082210c85c840b179e2d4c5f78c0529f22efaaf7d557081257baafdcc291af2102c5e795f9908645b2af8d5f104b2128420f8607088e08e487c95f72bf20dc439d840125ba4d6c1cf951507920b6c38f87190d22192400881a8abf31284a9f95f5abea57caafbc37302d60e7aaf9c44f081257caafac4a1024a210caf98409179d57ce5a983db180957c609284a11c46555c3038447047657c41b8873b2a2a1f0c1e455f1881254fcaf7c44f179e210a8aac0fb22aa1b6407e8334abdb102c3b255eb8e921e32af4c125023e54b477755e783a20812af2c71f2bc706741d254df883e537c1cf55e1ab025202aefd1fd290157768fe951eabb7097c1cf55d981aa4282aebc3fd063557562049480aba71b643929514aba316f42d1532b8bee4caa61acca3020630d2ae7c7db1916573685c9590ab971aac3af55c983aa12542d355b5889e56ae42090b92a3d5646216951e9e2f52a478b822aaab71f3c1a695239086113aa7dc24d2aa153de21794f6a1bf4404a42477183660f2a250c12509421e8422e947d2a461dc46bb4bcfa17a1f3c20f85dd26324394a4290d70ece0ffc0bb80c70e12556a3b8c4a108ba51f420594fb085e113c42190bd083e1e843b893cd21be3eac18485c92b22501a3b8d4fb085e128422e947d0816113c42190bd024a1dc460e95ab083e4c649ad8c0507b22f3aad5c40b085e113c42190bd183a1f3c20f83ff184e177487294852b921d9aa7dc4a11c454b7620f82650e3a0e823b8c42b068e107c1b8840b089e210442190b911c64c64614877129f64b723b8c3710886073c3b883caaad34d6c14443b9a17220541dc8834aa7317eca9c54f7a94a235296ed45f177d48fe0e6923e8f7f019405547718e4a1b943b844a1a8fa1efc25092dd0f1e35dc697873b23be0b54a4686d9191654b49e152dd86e21114a3e840b2b161df42278841108642e440690bd25ba10840ca935d08020e7c38482d3049e1d942e485ad0446031c64582f5045a040c67452dd90861f3c87944a18f7e51f420584a11aee37546458d2f05aa4b743f488172b554b7640694d51c21128609287bf06c253dc2238607024a1e3c07d948d09424b7434695692a22098435482c8a9ef1efca7b50f39a5e538461347bf824a1efc879952d024a51f4879877d06e24f5422295b50f1e477c6bb8c8b1c3a1cec36c95a307921fb41388819066d56d63be841f0816113c4208843217242f498c8c2126ba56d4ac84c2198422fbaae4c177018e556e35f90daa9f72efc0818bee8f7f)))) (q (q (ReplayFast.packedGroup 6 0x53a2b32c389018e1afc41a82d3063158fe069963f29c14a4e3e78210944f012494947e385aa1054a7084310fc502de0138a2714522fe469d80b719e9598e032811cacc3435c2ee88df214a4c82b2fc00d002a029ab2ec0271b55596e38d86489f27177420b8f932909596600e800f01e5595e23784690af10bde20382f6acab101c17d5653801206a2b28c3a3008a0e82b26c013001203d2b24c5fb087608aab22c43b2949517e21d945e8d3f228c251869e9e2f108478b51f5a3ea082ab18d5fd00760e7a78bc1951e2e4f3227ec4fd25f64ea2733c29f1ccd589e3648e10aaef1c7cabb561b8696330299bd3d3087617ec99b55fd873e19b413551cfa39e0bf2aedc6690d9d57163958776ab87077c0ec8024ab8310cca8f55b1886a17eca5483bb045556be66b834b1a5d4afe004811c911f02fc95f47a98842067caed407d880e113a013c07d1aee5914013878f0f520b544478e10aa231c240bb9408a5a7110cafe51878e3e178c8c34f178cda4b4c1cf43358bf610ec85c88e31e2d009e19a802700fa3774ad7812506c254bc07d948d0d1a518c31f862f2a2154be092952ea78b11149e2466d873e19b41d155af804e37d2acfc4430791567603a81ecaa3b10e408386e50bee149c26e93008ee3110c3b854f386e253ca19ac07d004e377409283349bbb54746ee8d54ab3358c43715187834642fa013c02708424d9401384212c52322cacc807d004e10846978d7708b258a4aee843d230e040c16a8341082a0eb46ea559981622eb4092807d06be009c210819527960fec1cf94f9857e082a9f7c7ef07e543162fb90c485f3035c36482f8a7434d741fd93caa30f54e4a7c8dd6a1c7020486ec0550275429e01c81a89bbb0d1c1a08d0a9a6310bc2274d2981ee3a92674d59905f509de13883c8804f309c13b8d77024a112c03e951d004e17741b08fa70f5256743b090a68dc710bc3c9844e84ef1b8c6fa427584ee09d49d04be180da079a371cd770832009c03e86e306e20e841d1824f02ee591420b90e50fc2203c69780d305aa0bd237ec79b03f91b8e6bb8419004e1ea416a80d3082601f4b2294e10fb61f8440782f5049e37541d084312b611b76345913888af17c488d887f0a3616dc2c943b9888200a63cd93ca804f309c013807d024a0ee401483611aee591422b8edb1a5e034c74c91c1007e00dc7998e4303f62eb2250d0e3089d115e07e810324be322a014c0270e1201f422b84a10dfa00a219ac36104fb1e8422e8faa8053388c069841306fa538421c82d506821f6c3f090a5102a20d43e6880f066a0cbc122813b05f60bd437186dd00a60a5432b802904ae1fcc451827d06da51ec52c87a48dfb01f43848027020e12866aa95c10f2635e222bcd0b19d234c4204951d08561e4c22790e321ad0ee603e837d024a12846aa8d0b0bba53841a087db102a0ee4ad78ddd020e57121dccd0b1aaa0d0416a81018872041c9f74027804e309a07fc43f0475009e1dc8be11aee009c07f80d308260b5403e9645083210fc38481252b3e53843c787db0fc2115c07d948d102a203c1af86d90dfa1a3417a824f020e586c19a833300f210c413882cd1baa197c1b895530d76100207fc07d16e610fc38f879b2802348ca4681fd1a52529c3928d030a9217c43ed81bb21b9009e61383b917c210fc6bb87a901a6104c16a807d2c8a1064384837d024a567c2ee94e10f1e2eb43ed87e10fbe115c38f8815101e21e41af82fb05ea0a3c5548aa51c463864b1386c7049e10e4a0488351c3a0d9c1cf8027065e586c138807901060b343558e02804f181407e810101fe08f40f1917d1baa009c1b5918704ad314620a93ad239e5352610c60503c608f25f0c3b908321c246289649088211643c78c8b184210dc081807d16e62f8486b88d511be42e485294f9044e570c68181b30e924ac2b24d64918a31064384807d2b821e3c6288458877310641dc843f08b21ea43c7964cac9f4294476564d8e123086acf8c26877335dcb2484410f52322c6bb9649086e040c16a807d2c8a0ee41b893d52c9630843f688192c0e09c4197564ba9c21f6c85c95a31c390ee603e9645184e105421b810305aa53843ed83b91ba91ea603e8d2e81131ea4044564980fa591e69795dd1916309ca7087db217254e47115645868234baacfd59f29c1590eacc82f4875b1fa43f6880710320eb2628c43d18a1590621f90b09f271f947c955c197de567cae0406f80de0f2aaeec4370872323272bce570556398a628cd4918a25774ae0563f8fc2203c17c563d8c0e43b2941c685250558ee2939638906715242fa8832ac73041c09f55dd88665772b19c5d72c65543ea878df4ac6f03f409f531b8bee4c6ab1ac5d7081258ce0bf8210ac6342eca9c562f820656eab16d30708ad58ae0bf9408ac5310fc22c5627984e05fc70c4c3581aa083a15cc417290101f603e82b9186a11046fa4c3580fa30d46fa560b882e4392aa0c709074130d615c843d07fa0fec20f960b2a8230d412c935b062a1994058875305a201a49399138986b0ae421e95412c1610fca928c3501611cce2ab87330e321c1aaa0d60b05720fecaa0825926b622a41645541857210f466b8dd52c1655046bb560b857210f46ea82b9087e0d4c19d8e2319ae35dc139960aa3db10ec2fd91ed27a558961b883c68e8f) (q (ReplayFast.packedGroup 6 0x56bc5cf8125089654828aad15519ad2e7e0d882f585ea2e7a8aac2511a5d0bd601382f51b5543ce3a081e885eb0bd46fa93bf1baa0da413e812506be49b48aa42f5816e009c6d582f5066f0f546ea42f5816e009c6d58d2f04a2309c069840f04fa56bc879963f0fc21f7c3b0880f10560bd41f883e307262eb40bb8205039e0cdc645427d851e09f4711547d880a101c67a4bf9839e081213ecbf9089651f413e8bf9016e009cb418dab089604941b0845d28fa10bc202844f108642f489993971c31577e2058766abbb5934776540983025022a9fc2d506825472a97c2d5081a201a936c41d24d9533e37296a2a7df10443b45155804e34bc6bb952d1b56322c20682d52bba4fbca2f4bf9816e2fe46fa862522a90cbe3a0875884ef1fa43f6880710320d9c13b832ea2ab322c05b841d1aee577469782d5082a009c6d58e232a721fa4403836900be3752872c6ff0e452fe66fa8bef883a58a25cfc6d31fd22e66b138d2e902f04942a091b91f391df62a091b91fa10aceaef951e816f335c613965d056602dc40b8b9f0efa1e3c201947d2d51205e5f796bd05662e7cb44947d2a5e4554af442b3804e36ac5f78607102e434c159878f016e100cb5e8df528fa54fcb5443918722439240bc2b30f1e02dc1fa83f72d7a2fbc40b96bd2d5a2e6240bd25f01fa1e3c39d951507921b64138881728fa2fe240bd6ad102d2fe640b94cf07c22e0240bcd55066655cc40b42b3804e36ac5f796bd03fa5a1a05bcc27173e02dc159947d2a5d02de5cf840905662fbc05b80272cca34ec5fc8d9b068e59fab32cd772cca1e3cb605665868e10ac2049665089d5b060fe9688accb210c85e87cf1082521487290d72cca56cab46c5ad04215a0600e8017023159feb5b9480ab2b006c00a811c85670acc61354f98e7247da159c0271b560accb5e96868567009c6d5841717de5af4159833b173e1df48aa96a8a65b1cec3c65155882e009c092878f1aee45dc645952d1c3a568c3f4811f0f9e59fc8728177071653e476b4b9fad7a37d2159cc27004e36ac5f796bd05664554207833b173e5204aca83d31bc92e7e20787cf10862e7c6aa953f2d192e7e8b68df497335af45cf87cf10862e6499683db1be94cb66a4916d1b7145563c7840f088e0cec0138d771baa10c41b4932d05a6201c40b9154a65b523439884470c0e1004996837a85672fbc05b873b2a2a0494b4081cf24520f3413f82810566469ab40d6bd2d012e665c0916d17315afe3cd805ead7b2fbc9b080b6ad77106c1a99344ad731afc18b532388624c8ab5bc7e10f9a58eab5ac74923ed5a9e01f81a68e0b1c142ac837aad2f42e4b3e55f5887656aa8d1c37907910ef621a91a307792fe65fc80d51b3557ce2bd857d0e3611faae2c01b001a03caaccc01b01e54cb60b88238973f103ca409697173d2fbe5f78cd69af317ccae24bef97de4cb43be95991af23234225845d2b565432acccd7717de4cb43be8027068e57cc5fc8c6108125662af9d32d17de1df4202834708961174afa532d9c4659745f780b71aee5a9c6fa8c272d6a0d4c20d840f2bba37542ee83692be6521406396b711ce42f49968806ad6f577499556b586a64c7ab59c6bf0e121da2b53cdf508360d4c99f55e188125782b23d0e521ae05dcb23569dad1236aa614d66922024e5a5f7d69d004e2fbc6148d791b5a37dc22e96a72a195ac612d809b05a157ceaf987daad5f55cc47356ab848e092416455f98e821d725f7d69d004e1174afc8bef1a763554207947d2d5557e6b4e845d004e5ab4afc8daaad5b51f46fa56ab885e5aa622796a7aae6210aafccc271bea55ccafc567facfe36aab52c43f22395a76b4e8cd6ad471374293851aad43388c3728d76ad3f00dc079569d816e0d4cb4dc43f21f55a661bb83caad2f05f4872569591aa1f6c20790e50712435ab49c6a50e950dfe164837f059d387e2fa8e1ead230d84add55eb888a57aab47c3f707955a3622783d30f1e07f46a44c218886308293ec38b070249f417a4101881a040205bc0b7184d5a2e35582ceac97111439d916e816f02dc69756478e1242faae7c43d0f361cec85940b7816e591cae794e0ac8f02dcb2394e10fb642e464595c11ba9591e05b96471bea11143cd94011aee592c6455647816e591c6bb566d87ae0f846dc5573882e59b205bc0b7184e5974ab99686ad130f4c6ea56879baa0f4c6fa5685888e181c92f80fb280208e478681ed02e2223c20055739bba110cb4081cf2d0a181c0fe873b0f1e1e341e68df50db255cab42c4171bba388c6fa86e310861f3ca708d2ead0759741f08bacad035974b3fcbad28070f846fa41018fb61f8441a880f020102de05b8c2686ff00eca01410187e20dfc17a40b7816e34bca7087db102a1bf46bb834105aa040471140b7816e34ba3f1c2c10ebd02de01380b71baa309c1b487e31aed4e3639d938c80df50a40e7806f291159f621d951eacf7198c136455386f21c5c2a95679a9c21f8440787db2172034c20b9678866f041419b8d2eacf30bd41f7951f19150cdea7087db2172517c7114333866e0fbc19956778e82075cb3ad213288a169a996c2d3265a1d9ab39c663062d59c63b4966f8e121d62b36c7cf217a4394b35c38f21ad0e461c890d6816f02dc6c05669881e175c0c18210accf00e40d354e98866) (ReplayFast.packedGroup 6 0x5c8688b860cae3f06dc21982feae3b177c85f5535883e0964a9a54418bba182c88a90d6914b510445286ccae37582cb8cd1fd04555c5e99091fd29215c563448498959b50bc56657138ba22b42b88c11126814e8e9cb871327455c3e2078210ae1b10ec11752cd850e0a1431692ccae17231c3974c358bb630d29fac5e327e954de2199536ab7f062cadf532b88724caa8dac42123695c262ef94b2a91f106ca475439881e50e2a3dc81b28f520f621a883ca66710ec999536b88464daa91ec06d247952b621c94ac9a8310d46a0556f8cbe55bab83c7410b4152ae21594aa824317b4090860eae0b10bc21584291a99409e73684b11ce93c166b88efb1e460c947824d71a04e35c48085703882a1d92b80c41304255bfe0eb920cadfb45b462a404b84c6012ab7dc013001203e2921c24924850dce0c48372adf317b42f785e919115bde3358482adeb44049d456f3885a5242b78c07323755bbe3e79485018e107c18c83ff263142d698c948507fe42d2b76c32728bd56b608195acadd7112420056e980260024078565daa7a1842099c5ef0fb61f3c85c8899045a04c4308412dacba04b471581331d0d1af689d85a085bb0b7435e5013a02611f2b73c5ed1f895b962048fc4adc717142df857ca6934d244764ebd8d923af2b70c347069a33b2b6fc3fb07ea0e82b6ec01b001a03d2b6bc16f0351466e12396d6862b107c18a919b06315b6e2178232817f02fc20055138842544a4d8c4b520ad26964d889a5068e23da731d585043d1eee3dd945e9cbf398c72f56d98812084ab6bc24b06291b8e20586e286e715641b956d5a29e11ec3e0866b07495b4e32f866307412b8e5718b28ada3198424056cf885e1282809c049202501fe2f6807e9cd310840cf8043043504e609c8e689cc70abc15682991cc55b3621094fb07460e841239584ad9706cc17f56c9848e092416654798d2a46aca3c56c3848e5b0a5dac0d5176923f62f787bb045123e64e488fd067e23e24e4c34d068e272294ecc410d9231e264fc437193d0dce1b9929cad8f10b42275533883e54cab62cfd3053e3e32aaec03f2ab95b0e12482c6ad5b41ac83c84af1ce55a76333847aaa53199ca944e9f80725574056404b8332012a096c12d0252389209ac1352d3a5ab474f56c183860bfab56c1271c915a76095812f1c4954f6898822a826b3b8474381351c550bfe2f782ff04552ef606b80d31779499e1b892669fdf17a43074e5983fe08e272bce5905620a7c72b4e599cb20a4c1548e569cb33fbc14e8e58a027107c02180472a6904e609c8e9f0266392209cc13702723892734cf9d2a7a390a72fce6920260ac472f4e69853a0a7c734555185263dca571cb07067e2be21a5cae30695324e21090f92aa21002574c06b02c10d2e1a5969d15d2324a1a5cce1193e0d2c5825027864e0c8c8134ae3ad5a2b8a250c40b094257b2569cad315af5b041a3834f18592b4e56b8adb06862b4ab60cc4b068a30c2b5ed0bd27515ae62f7842d28971844898822ca82310dca254ae9867a0d045744af18b7a05d2572c5ef085a5042571cae315e20d2457256ad869a0d1c1a78c90ad5317a42c755278026549a571c33f06862b8ab4ec345067a2bdab43c5e325ed52fe04f86a5297d5a16b3491fd29d1596e00a8009035d1c5e38b965aacf3510c3ee807c991b10bc2168c8c902f0cf4b3c423d902e08f2b41c357223d59fe18c804526cd59e616a8330acdb44b4105566599ae0f8c5d655b3882e1f3c85e94852b66031cb5c5589a1fa1d9aa02d4050d9954b61b4952eaa434764793821aa97f0a04167526d8bc652fa8d7c5e304410466b4081190c9143d603290f50151469e03681e8a32701cc89c4817a35e10020d8c81703612f868c68be08363049408f952d024a464a05bc0b7036210749b24817836202dc3038aab088e08e492f91a7102e10840ca93cd21f202e491f80370415205ea90969d016e205c9368df4a34f06c42239401016e181ca9082391e1a04940f68171234e108cac451a78362548405b881724da5a1421091a6aaab0b5440451a7aaaa2eb240bc125234e0d8c8d381b1016e04941b08423102d377607781930435205e2238607047203eca4688171bba46bab1fc44703fa50040f65627824a0d828d7c3c1235d5556b3695551b1d543e1e98daaa34f2fbc05b4ddda91a03ec3468607088e3c3492f841f04b2469a40bc4472c7d02de05b8ddd2c4e0a3ca878816acbb3a6472181271db54afe00592beac7f55b4a3151b98016002408d51938a8246e47704119a326007c08c5627824a02dc14783631bbb06c46ee841b26c956be1378045041554860fe81b0a35f05c43814ddd9a5e56bc6ee91af184e02dc013967904a236aa8d7c1b101f65234ad79521004e111c303925f21a608e444781c7235d097e12f809b058d46be21291ae8e071c0c1bd55e9879606cc11755af816e0a3c092953986be02c2a90c0b7004e2eb41f18daaa99f17dc08394cea62f103c98b54af84a2330298bc5d7262d4d3e07e9428a187430c199527d8e3e4d3a3bec1d500ca0822080c10124fa08520d8ce23004e36ac0d881250ef909f62f1842301de52ba0d8c1b104f935e621a8d78a197040ca494b9f887254e219bc41b00bd09f613e8df485eb432cb51427d85ea106c13e8cd700be0cda17ac2f504fa))) (q (ReplayFast.packedGroup 6 0x3a6cbbd8fb9aefa3ee4bc0c6170c3243b2bbfc1772c155df62348fae9d373a6c53957738fbe21e42b34f358832116a74dd7751d365dec106802300223b0c0d48469150e2a5c4a597731e693a6e290846908d6134c050820d0c8218cc008801f0d9a03cc54397731d355dee320863b0c661914aa957799232009c5154e9b88d23a6c27a8fb49d3711a474d5777882e1f3c85e95f129095dd62928a86aa0b1f3c85e95052c155dce27984f121bd5dc688092c2aedf1f3c85e960b0ac6435a761c46908de177c761857b2edb1c240bb95a89d8711a42378ec2aed717fc87650dfa1be4b0a7dcc4691f715da6824858d1ec52f360c0817d17995d9e20e94b0aecb3f4c7e484ab1f795d8e7e982af1f3d5d8615182ab1f415d7e771850b1f915d76260924cac9f593c995575b8a4a332aa35c06728d55d663728cda910715242f884dd0ba6220ababc50f10715d5655a87912aa55d4e2d08aa0aea31b9470247d3853601643e9574fa8661d6a015c4b5005511de3c984768d37193c34d47578f421d5aba6c11f01895d2e341829104f65d268678254ae8f549ca9557458f2a4e7233bc6510ced4b7e20e821a872b0e5496f574395fe2bbc1a48b2eae8310b42f78fc4ae7f041429696b8ae7b211cb94c869113900a62238028a2df11048b757258c0210fc11c5723883e558a908c57f0aa248442bc85bb26b148460338039242158968a78f768b3b167499a4ff38ea23f72417c82f23f5397604286870d5926be7f9829d052639724d5c9ab135e0f4c4d35555a19e212a993c8a323f501061608309008148769128598a15710c4aaa5081899e4872825c38d05de08fa73ecfff2116229e01a92b28faf0e34832464bab02426a23bc42f0be642ac3714085810a1aa433186a70e9e1c9499383a502ee11dc6638ddf07ca0f645ce8dbf280e1d0439d8c151c0238143c9842f0be61dcc73d88e688ef1d443a7865d0cc239f404287510e9e1a9c331865d0d524c9c23b864b0fae229a73dc7cf2c15229e2398de68faf157445387410e760dc41d087d71cf61e4cb914e7ba11a401c83a972505461294825908102ae0d8a453c3d9114d192e23b84730d52332a23bc7510e9e1a9c331865d0cc21aa404293271cf6102c1d281770e4a11dca0395e5183e333c2ee83d91b9a1d0439d83711c2a386c96e87930be63494b9e908d273a0bcc47387cf042911de3a8874f0d4e198c32e86610d5202149938e7b0c965c9cb12873b06e24b7423b83e517622dd43c983492e7a423482582f32e4a0d8c0a88ec488ef336c64c8793211a1b2423b572787b20f6c5b35625996e0f945c74e7badbe330c6f695e5252e2e6c04383dd1b7639ec056806700d25892993c7510e9e198435480852e4e364465597290afe05dc39283e507b22e246c181970e821cec5fd8da71b5e1e4c2f9939d11ce1f3c84d93271b555ca6b9387510e9e1a9c32e86611b2e5ca473e57278d4e1aa40429727198e0f7c6ef573b8bda4d249ce57278ea21d3c331865d0cc20214b93973b2e825d0cb9f838d1ffd5cfe3b087512e7d5d0e1ea8dbb0e7637e48498791264e37d2ba0c3df2e771aa40428cc32e765d041e98cb6ae831aa40428cc30ea21cec66d87932e7f0e34b9ec663200d5cee3548085198619843a7857f0e4a0f4c1f08cb716ce1d0439d819719a6336c5e885f30f26435c87e939cae4f1d443a7865d0cc21aa404297271bda5ce61ef8cceae4f5c9c73e847307be379ab93d72719955cde3ca8daeae53368c2398d9ca2ab45546d557239c2611cc70d48a788e6371a3ebc3f507ee1f5c45383c69d87177c2bc40858ea21d3c331865d1d860214b92962d05265ca2a9ccd250d9238229a6cb390d922bfa89dd629016202de20d835e810b3b0c354865d0cc61a9c3a78751227602c419d953908365cdc03c96292e464d3405b80852e715c8e35386a9015e1984318874f0d0e1d442bf819b03fe4a14b9193590aa216ec2bc40858e9e1974042908aae7337fc6b68b3f190614d421b81030bde524ab91c45900be11043a540858ea21d3c33197230e260212b9bc7510cc619743548ec32a72106c7f8805f27d55cd62fe9358ae67170430d5653aca65cc6599852f1671594e29a85331bf902de05b8b42aa731d443a786a70cc619743548ec3227654e2042c7510e9e1a9c331865d0d523b0c89d8b171b2e02147ff8e7b0526594c812513ba27602c2b32cba116ea037c5aa513b86ae5c8cb32913b2e665cc47ff57339b2e2e240438e7aae630f8c1288b74accb5c8c1ab972b0c465cc4b32973307c62e845ba8b9d04a214bc7bb57339b3a365c297907aaccb59946d55731811649dc7be8293204944ee104913b1fe33fc472d82931cc93fc6154829d1fe15cbe15682a91fed5cb60348288ae57055c0585725ae4a58b2b94d65326155c961548e7aaca71aa4a3a562da0061d84803530ba05a1d848144ec38d52198432e86630d4e1d3c3a88ec2a0ff0054b29484f883658b223bd007212600d4959884f08ed3b0eb928cc71996335c2978e7d1d864234803909321021b241c6854519325ca46554ec3998e335c297879119b61104b9586c90ec213dc64c907f1d86106c9858544ae5714ec83d572986ae4c42b93c4731cf95c968d482e7269539f683290670ec2418273dce771cfa1d8473d5723adbe4f2a984c5df2611) (q (ReplayFast.packedGroup 6 0x5df4aa74a1baef2276605093e492a701844a983d307b2286cbbe89a892ff1e843ac49538b9e102c3bf89530ece57b4384842900c20f644bf977d12ce501c12c89d90d92299a4bfc5ed0c6600444ab8195280e579c135897f293a52944da88f7112e4006299861092a729fc03088d513120f644a98a752efa27124a9c42911c611ac23785ed294a5d1439285a123ce16ec87089529313238c85c846b2dfe29fc4b18a4f032a17b4ba295e70e4a26242d38ff5836642627f6c5ed2e893d3e3a895149e4b0b0c1364f0b820a3ba2777c4dd0a4e4cca236c46d1ddd29ce29c88bc88db2a1c785897900c229cc008801f08da1e3c3118539124203cc06a8ea09e171784bb54eef956a190431d86e71dde3f5a545d08320ee142c79449f195164ea44f84ef18bfa168273ec7230ebd229e54386c913d9213e0308a729097041476747ffaed240ea3ebc5fd0b451cb621f92ce8b53041c785444d85861ab21f5c60107d3178430f406188d23ec48768061094a3f22030c7d70e5a5d54a80975305860b140309007089a16a2030d0ed10961f5c39695012dea11a40309067211a40a48018f2480c31f5c39697552a025d4c16182c52dea113403082ef14c2213c4f640618fae1134876884b00c20facbaa95012ea65bd414784a30032004423490610e9e3f9c42883b50ffa1ffc8a69157254e0fa476081f32f01212e3eb872d2a025d54ba982bd205a113416285a9816229821f5c72d2eaa5404ba982bd2dea0fac985902487d71f5c39697552a025d4cb7a90ed051e018442587fd07d616a2425c2c3051e11a48a688a71fda401442548a7ac5a3ffa425c8a720c10faeba98ff321da1a0cbaa828f0fae09ec39695012ea60b0cb7a84a300320044234844d109639f405483eb2a763bc21f5c1f31e9e0fac418914d1fda1964959823f006a0bbc8304feda0ca40048454f4f87160e347a781ff1edd39f6b958a608faf5d54a809753058a3e7a396d7552a025d4c15e82c3058a43b414784690ea61d4439690391fea40448239049006a01843eb472daea61d443a997552a020af416182c52dea43b414784691fda018473e85a90ffa45343968ff920ca401632b904a8e5b5d5414795012ea60b1415e875121da5bd416187531fda1cb403085a90ffa45342348e7d20023bc4801c14d2a75400617782548b5316a442886410c761bac8474e7da0c23ffc7f3908b006a1f5e86788508e5b43b4baa96f52a025d4c16282c3057a1d4c7f68683051e11a413d87fd229a1cb473e90608e5b43b4baa96f52a025d4c16282c3057a1d4c7f68683051e09ec3fe914d08d2144c396865705de08fc81487d68e5b43b4baa96f52a025d4c16282c3057a18ec3a987511fda1a0c147827b0ffe22243209003200a0ed480086f30e5a1dac373502985de5d2a7f6cfed204a40a4177838d13da521c519578182a602a2ba9c4692ea643b2bbdc5bb043d5dc63d08fdcaedf144c77156f5adea128cbb756f5a1da5d54a8084692dea3ec47bc84a705863f4ab7ad50102ae3e7c87684692dea540432086330da20534baa82e121da11a47e98fb11dc60af4ba58f8caedf1514bc0934aaa770064a9d575588d63ef4251863b0c661ab423497539fa65bd62538fb0acbb29843ca8ab4acaf190431d86330c8a5d52a8bc791156929fe3018a7eaa0311ac23491159f623ef42548e4a9f87183c88a95ec8abf17bc219965c843317242dd846d0c8218ec319846b0c8a11a42378fb90bc61b34aa98a87152e3ec47ea84f109ee13ac3098ea1112e086479b855f0ac620e47ec85e90e9a5d4a7dcc77f12f111b63bf846d0bc225e2236c46d0efe188c7dc976b1f92190431d919d0dce545c320863b0dce11ac7e1850d1dbe54044bc55178a123f5aa80c46908d6134426980230032004400f811b0142051486c87532cad11b62368fb99f7229ca236c77f12f217842364eef8dca281a236c6410c765dac373853908d60064236846f003e5e042e38fc71fd61804289811b1ddd3ee67ee978108d63ee4bb2538b8c32171a3bfc4691f621dfc7dc90ed094e3f4a876c46b1f793ee62358fbd1f723f72867d0cf25653ee67dc84a9094618ec3198ff30ea6392c7ec8fdb0cfe1ab414782c3057a3de47c6803500c20ed4a8092b29f7311a47d84ec582fe3cda761d7712c153a6e1b8841f271529eeb7a944294cb3d7c15c49918dea20964129516924f090c12288069223249ca868a648eff29ecbbd8e9b14e61dfc29c8fc88eff3a6c3bf8fc90c323f723bfc011041a007c079877f1d363b0cbb787e91d8a3ee448890ed2ed61804545967d13213ee63bf85dd09ee13b496188d511be4294b05855f1072179c8764ec39d862a5a762c46d08de171c75d86171d893b0e7618fb8aa0b0dc498c545986aa096418b4fb994f65dea53fc46b08de516253dca7b0efe29fc44c87cf217a521427b92c294ff3a6c2ee909e94f73a6c2ee8a7b0c22179c53f4a7b8efe11a444c976f2a0a29ea53fc46b08de18442f485ed14fe5164545477f9d363ee42ee84690efe541444c909f2ef53d7e06a8f5eaefb11ac23486ab014a13523bfc77f1d363ee410685e521d91dfe74d85dd0bce5df4308889711321f3c85e960b21ae5e0c2b088390c8218ec235846920ce414c28790630efe1b9abc1c4690bce3a6c2ee977d0c222264a828a96aefb) (ReplayFast.packedGroup 6 0x2712453c8a712f91dfe4a580112cba17ac30485cf0c221e847e3463380222982235c35729f90046008863306ae4c7c3bf846d155611ac480c94b15691dfe319801108da2aac2e485d125ee25e2235c77f133a11b455585ef280e11aa453d32b12b91dfe21f80110c661b461ab90fa8c7716eca95463388da2aac4a5863b08da2aaca7686328c8317ac306463b88da24045554633956a11b455585ed150e1734235c611112e238c9958a0688d310f495842ad81da0c4a135c1b70abd008e2f69000803f1e449d4401188da2aac00894ed0efd00460088978803300647fb82ad1cb50066b9782a31cd50046453846d0da211a42a086410c661b3c36880230032004400f815706b209ac4e092431fe111a623686d10a76107499f88a708da1b4431d863308d6006400884690a82540426a80a304d60a2c8c289c0aa03190431986cf0c76006400886ab099e55e41458ff1138153b64a59516a9cb10eca4854ad9fae5dbc7de5449899e02aa3c3c4410f0d3f1ea24846b1f8e14247f547b38f661d9aa52c52d0c21525e20e933e8da3190431986d1280e229c7e6540788da5dd455553c388721b94083931aa61743f49d452ff88da2aaa967c7952db54a9e20c927ea36310d4119426f84de0b42876d58927a5411e063815ea05303f4063815c9e5f10ac2274ead88363ab2550c41305e2084a4bec77f12f92a5e408822c9467107422a494b80460064030894b0c0e111c519879b208d29fe0fd8f2e946729fc530894b2c7a1724223863b00322a842f490ed03fa1cec3c7860f081640a444c85e3217a2a5c3b28767272e1c244538a3322c20dc4ab450ed9296111c303806100460064abe50cb88163d42847c5d114e9252e847806114fe17ac4a54a6f8f2e29824a5d775129626745308aa10b9e29ba847c79b08824f2c3cd806108825004011801903d2252c9da8011034e4752846c7972e7d422e2e884092e8141de2e7840b2e813d3e7a780faa05325e48148a60a0971104825495d8efe2572832c4291129412e3cd93b4a09349e43065047ac7e08e2814c7970efd404642e889aa00b121c28a4a6f94de5bca801c7972bd93f0e26e927a9f73111ca004ad38ba2224a548c1072d4529d63069117287129be898860c94db10dcb8b4a6ba2e6137408885252681299e21b90ca94b7110c0e792b0949f1c7ca724a4b8dd603ea43ed66910fa15a2522c50f0b1d29063898f3a9437008c0088423143528ee19f8a2b85aa04449e14a1b81da5a1c0d6821a94231c4c7c04a0b84e63e424f6c1051dcd27962a08fcc93a706dc79649bd8bf21524a7696f2937710649c249b9888e50824dac371088a525a4d6c4a91c9926a620c930f279602c41fd83572bf925ce3c781b092cf0284105491986e2213e21e83c68c8b17ac237c52522d50b7e12c83a48433445c309406180c2298410c837d08da18ec319801900221914234846f109e5df413682df137a24643c7877f12e64fd454887230e263e0414982891f292466236864108d611a40d88919014202c426a835728a627945cc896384a23df216fc2df08821e6c22c841b13da213cbbe89c10432213cbbe863300220df4136895784a23de247bd6a322361f6a16fc2df11ee1e447dc48f788da25f4b2b877e85bf18cc008821906fa213cbbe826d0c8a11a423793f50e463f641c68f788433213c16f877f043211b4515896312e50866bba82df0efe23dc4bc82df1fa208648708a3291ef0b7c3bf977d08da18ec3198019002225e42a080a127ca0a241368e4113510b7e030846d0f1e23dc3c882de92171b2497f42df94c228cc16f8ab4920314b449048f78f1e296c515965705bf11049e5406188da190431d86330c8a018448582de80c328cc23686410c7618cc32280611202242c47b490188da190431d86330c8a2404485c7972aa52406030977d0efe0f7c4ab406188da0184234846f14de1e5c3bf890b12ce4fd42e7890114d6269644c896fa17a4e5a47bc2df11ee173c485846908de5df49fa83df137626e42f489118f664e5a47bc46d00c229bc515977d07be26f216fc90b0efe11b447b897312de173c2f482df108e21a430742df91ee1dfc03089672efa255c1ec82de91ef242c0118019002210840ca896312221c24a03935d07f60dc410f820b040a4f342dd81f1047623dc0a291b104b202aa47bc96312221c249ae93e500f20044a0386332efa09aca4e819507f6173c21093cd043e031c2dd823b01fa23dc4c4c5eb0c1d23de44d88a10f9a212416f83d9136a23dc299813c92c70df42368061143629ba488c90b00c2173caf688df11c221a442482df07b22404bbe8fef137524067f78a6c85bf1dfc525837105be1b8c488977d12f20dc41be844b08da0044210819526ba57f45fc8709293a5de456989a5295a0d3c48049118efe11b40308a6f12ce173c2f6935d0e123f0a16fc3710efe0184320863b0032007c488896714ea10840ca895324ce0e7c144825905bd24463bf977d122202849f289789223112c31d80190512254c4888a0a92a71114b03490b88161dfc030846b14fe5bfc4a98a3b12c6293cbbe842f135a262422783df06920d3c50889d3293a242a4c4c46b2dfe11bc234896327ea29042368a451082210c4c490bd272e28424a9c46b2dfe29fc0308a6712a629d4bbe83d91389299e236806114de))))) (q (q (q (ReplayFast.packedGroup 6 0x58f46ea8dc70b9a16ac6dd842b22ba2c8c0768d05080e51846ec87950bda14947e25461a8c2319cb1e8dd524be05240a385251f3945766e385ab1b7610aca308c67018e58f46ea85332e22497c07e813f0f9a21143cb915cae2358f42d597111b755e163d08faaae971734216879728e31b249bf54618b5636ecba58dc728c22c8c0768d050d9251c2ba5d63d1baa16ac6dd974b0f2e371c68297852d7a2262bc2d63d1baa17342f79398aeeb58f46ea85ab0f2e36eaba5d2f71646371ca30d63d1baa17342d5908d1b7504f626e85270f9a21743db813d09f6145c03c847128c158f68718dd92c7a2c8c2d58dbb2bf6352a113c1b3044d58f62f0963d27563762b1ed36d1a0a1dac6a586ed0dca371c36986c92111486e3c98dd8a1c71e649594e278c0248fc08b82368b5716ac6a590e31bb252e46e68e2724364f34b2b8d82a4375e145918d4b21c637646e38e2701da3414898d0cb2751438e3cd90e289cf139c41c4d71acfa44c473545ab971e438c713977518ce486c2de85bb0b9217842f18dd51b8e37342f79555112e226485c90bd275234143cd8dd9087658f403f812128be352c17f949116461c9436c81b31ba20d5c2d591211ae1486e8718e2724363754bc28b2325ee371c68285cd0f3637649d488df10d25d2abc2d21b1baa14b4bba8c67243637542f78e272ed6225c85c95ad1a95486e3cf90e28fa31f440a050e39c4e5dd4633841d08b202c42208dd91a96486c65b978506ae2c8c8718d83173e1fa41f190bd171e4e5c84e8dccacaf432c9cb50e3aeea319c20e84591a9602c4bc283571646040c6e3921b196e11046ec833b07f6595c0638309073e06545c790e3173d595e22f8dcd25e237542999656af0b371c6828e270da65e0e3648fe8a437107422c84411bb2352c0588e2706b20d4c591941f1a09389e3c7841d24361164591977518ce11046ec8d4b02061bb408f8e26a4371e3c90d84411bb21e449a98dd4a4371e3c20e8d4b1b8e5dd4633845b06ae341436986c92f06375490d8e611bb21bb40a386e502223ca2bc1c79120963762bc0ca47272e4ea46c18d0525ee03b478385bb043608ec11c977d822a0042bbacbef148e5d9c6ea93dd2eea225c4718d4b0f364cac6ec5767883a17847309767043d5dd621f841d148e5dd46e693a30bce173cbb7d76f0c154e8e11d8f0d27455dd6bba8dc6aef317a4aaa57758bd6172c9cc576f8a4a371a9eec43f27b95dae2e78610aed315640ed85a4aecf5c94ac494baa6ff102c9bf844eaab71024069955b2e0124462f685cb0f222442ae1c7952b8551c62e485e11baa371c29285eb0f2e102ca3857579b8e188c29088650fd25d54633844724be03ec07e86d909ba146c2f894011ba15d568b98d4aaea7121c2c857518bfe1e742208788ae9717b49cc57458f9e42f4b234e7b82ee39eaa28c57d28a215e2b97c7390eb925beb3e896f0fd15c466ec842f1baa1e542e685332deb1b9411955fb868e57ea4aec95d10812aae3c98aaaadb725bc42156cd8a722c8ab4bc3e11b0559b62158d4aacbb180c3c256579baa174c3c885ed0c22225c44c90b90f9e0ae4603963d17de319ab1ecb9f1a9558b62fe83e8ac0f06e47ab50f5a1ea3b4a874c7cf217a582c8748764abfb5c448b955c3885e01fa959c5e127a121f62eb818310f923160dc88328fe7330c3c98cda8cf34acc37987f3118a1cba328c5ff0dd9014e04e8093004900ae3288053054219e401540e185e20382ac4c0b9007e0042ac2c23b2afb0fd4110556999ae1e5c66151e18e7647823e5c07109351bfe359868f0c9115ce37f85730e4504ee09d87cb0425557639d875caaab172c3074185ac160614a42554f8a9217a42c8553d8bfa4902a9dc5ef2a7a1832a99c6b5218302f4272401180224302a8bc0112ecd398e0088e62aa030044b6654fb802254caa76c01129f5535e008966c9927004464954b18022557274fc0111d3d50de00895848e2f004438b54078022570a91fc011247d1d0e0088742a7470044a585205802248129bcc01126f14e4e00894d6a7130044a1b512d802244b2897c011225d4bfe0089388a4ef00449c9523d802248f28cbc011232d19260088648804b004401252658c061ce43c2469b829a1efa33ac6750d353c9601d8f248f67173c2f687b2a48715248f8c5d5274546ae01e847ca1f749dc1e58284a1df46ac2d150cb92ba235285dccf70d9236723eec7dd0dc542deaaa92b2a00335cc3728e209f8f5d446b04ebb82de43bc1fa821e9cd714b484f4dfd885a10242e882130f9e04cca914ab582fe083a555d50d21762e7a543c3ff07f20e7a3fdc2a705da1fea537c0850d59234600880e911a1298600691f0943714a46fe406180c2281c75d84f11d69281e27a84f720ad018683d8ec109e64182008c061002127c699590b722e52716288927a93830d3403e499d8a5a3f12490c36f1069240643c885a8c6717cc2a485cb0c16225c471887f0ede5d5c2c7446d8c225a5c44b4011802218cc2368a6f155518ce97f801114c22404319892112fa0d1c503497d885e17b42e790ca92f3184c44b895d91c64caa4a5d2651131229e20591d68c6718cc97f477f8bfe1e12319c63312960044b2e877f112e226445088e3217a212445385cf140e4cac20589f12bda45b43b38a1b0e120cec1a186bf290e) (q (ReplayFast.packedGroup 6 0x29024afcfb71f5a144c76e495b8bc24c5408d800f0042191c98981ad21b2156c10f84230f5a171a48ac11b128e28bc1f08a5c9213257c79b42958c8618f43758784842f3cfc52e411b92b60a5448a890902360a543c78623042e24240928635001e005c32385df13561c8c10594490ebd046e3c793ab296625d408d8417133210ec1598a828237049400b801d02360924123899f020a3b5c1498ed892b70a543c785e10c3e17043118915042e24240928635002e191c4ad8993251a133c9fa8e7c9327245414bc249048e390214ac297122a0a543cf8a5d07be28ba4adc63d0c6a09240078017048e02ac3568e56852f188c3cc91a9052e24544848a5d12ea49241a7840b1e86113c42090b913323d0ca8f4297852e1e645588909122a0a5c3cf8a5d08120d3c217844f10861f3caea8a82852f245431182958c7a18d412482471f063e5c14b8291052a3f847d590811ca9248e7c1838b1e6124564df8217842e248cb614217ad86242410b8a2f2ae6210ca868a02842f5b0c48a82171326256c5174993881625d42f08f8127560cec7a1844e92b7210c85e9397042e264c4ad913313f9264e48a82172d8624244ba85e122664eac4c98aab1531245648a96c29f03190c31a842313931b348cd421792125b0c4e48f812d56248c1248247042e3eac7c28f730ea61d447d3944f1f513e067c0962712115b0e52e8f81921218f431a86470f3e232c3128f81058a1d7c3ae87232eae4ee42ff82170e953e063cf86251212005c0108209041626aca599315042e07c2484c91d1f0224244df896106b229727c0c91d12120a3c31e86350492091cb6180a10d5a46140ab8f80ad870a3c31e86350492091c72b86ad0a723e068d48a5c9357003c01085df0bc206ba484c9091332245699e89149213242448e842d0816248c227833b12c228bc1ef89be92c3027cb6149099082210c85c88e3120a2424491c78f1e7e478448aca2f07a6291a484ca2f08960f4c1ef957312122ac43cc92b323c22582484c2492c9252a40d9872504120f3404f89aa920b10b4124824d120a0f4c4848a77122a17d411581b3078e0f3422287251f02248abc9d4ef2c915e262ef93aaa1e727a49d48a82909f092400b8021049a10f4879884e9307260c49c54f9923a040c50152139efe081a427c249049a213a7cac7991f713e063c994a89e8710b4217899e9e831aac3ad4f3f8f262ac2798c38d2b513bae2ef861a92bf05fc0c0895e8b1b3ef47ed858d1ead3a5e0d9964894ef075c9094a1389ba4ae24fbc4c10b41274e30194f89307008424f80171306079c49e843f21f124f64e983d707a624f24e9c93507b6284a4c1c021001e127c0d3824b049a27dc2008a77126a0f6c509843f13a6260a53bc021001e069c79683d707a624f421f83d5125e092412383b3076e3cfc7a1838d1e821d3cb5583591dd623c24fbcf5703ee251a24fc00f0042093412383a1073e1c7c0d44217824a190c31a800f002e0934123801d14ee085c384849f0742540420c80f11d2a1b3c75289e905de0d8474c449f945e085c53b8125001e091c00e80f5093d20be124824d0e820f2224fc38d1d29085e74b81250492091c10b843d1f023a5c4fb8217087a0494124849f079a1d3c7ca449faf1204940078017015207cc1d58a771d2e085c22183f5051e18f4126824703fe075c1cf849f1dd65e4c7488e9d1d2a0e2c4174eeb824a5a0412482471ee23b647758f30af13049410b843d1d2e1aac7cac3612d553e061b082c69dd70e2cbca421793ee29dc092800f003a085c0788ea09d5307fc8e94217849a29dc0928635001e092c00b8647003a324c20087230bc6085c07a821c955b267c84c8aac842f085c75049f794ee0494007824b002e0934123801d1d523e0407897892a025e5c7d389f70802085c79d838b139a0d3450949f784923e54221968113ee3baabcbc01d001e049453b8ea901e25e241b057959306040c4fa49f791f20c8c4fb4959939a24c40be8958af27003c00e80f49d2f26fc53b8125001e007407a8249048e3a541498e96af231b3cbc650f3a1e60f22bc7c5091dbd29de53b89e8af1b5e2c7be82ed1f455e2e17982f11ee529de32186350d9e091c7ea82f31ef1287650e871314ed28461288a10af1310f420e90f8aaa3092412395511f095e1e49480d312615e0604d825b058d5dd62968ac0a59318249648ba081e7004c00480f2aedf293c8a795e49c4f004c0048e26aeaf4c9439157558baa209ab66c4fb0b6e159ab3cc42b067e59e2abfc42d068e55fcad6565d9b761e5cb2e8dd491ef23dca40565d98ce59746e885f50f3217fc98997551b9a1fc44168dc6acbb1e642ff85ab180e1ce4b2e93ab0c465d5c2de87cf0b4216946e382b900ea5b349185697aa0e1f6ab1ec42d0812239c47688ef0f9e1fbc424821328be04a422755138b9e5cfa8aec5cf1cd516ae6a5963d1baa4574591852d0b5636ec21583472f0d4576bba915d2a262e3c9e68d8327fe37349cb88df10d258f46ea85cf0bd65dbaa89d15d0b5636ecbc08dcd2a265a5abc0d63d1baa5dd42f59555112e226485c88e3217a4e5c6c184211a9645cc9958c671bb2111cbc08dc6af0f58f46ea85ab1b76102cbba844f108e21a430957118b9a14ccba0546183720bfa8aecd4b0b5636ec8ae8347067e2c8c0768d04a2bb) (ReplayFast.packedGroup 6 0x104c0804275882e591a120c24104e90eb621883ac9f4f3c34aac4391881e0e4241ec5f310793e96b4e90129cc710847314f7d8f265b3a7b9c5f12b793dc620a94d4983b10e460e4f438f2652aa79fc43921893cee32e956e9e7311043cd9400861b0c34bbe925e9e67563c9ff4f318aaa15ea76dc42b0b5a16c428d930110d60fb4a7a4ed7abca4a2c5274c9f885a327a4e4d507112d20be4f4882f0c8618d419d841b139139ee125824d088210025e6d0df12e920be4f48a5d105e280c1a3891c905f0cec123824b055a2f3420f882e93fb25d44fe882f945e0f4c14a8aa7105e291a156c4230559394ea2f832727a538d63728fea942f285c7eb4bcd8c8618d44e44aad9f9e3edc2788fe2854714e48ce42998492091caa882a305323dc254ec251145d292e321863d14952a6651b8eda8257102421685ef2116113c09595088c9710243254a698a5a58e2520c341020e2b4a51bd4f9133127d621789f49443103ca4049f58f2a5b9a4e6d5d92ba9270e2998a82933f24c4081881092d70a5452e49618812176c108494d8492092c12692d11f2d24163c88386905f28bc1f089cd145e25d41248905105e29dc4fa894c905f1114417490584920934482873b12d524164e6879712ea1744517829508123d0cb7c96af144225344cf8a37089e55cc1ef833b0fd222644e1822d0c2225840988904946f267cb7c8f430f2e174420482471082210c42390b90f9e42f44348aad045a426c1c88611036603f40bb8521242528865178975139a27d63cb96af1fda1c941249573079a1fa40d99099133127363cb8a2f12ea273422189f514421c941f0894d2d5e3fb2510c249049a0f224fac44304920934b0249cd84920934a4449438e12250a4dbd3db0c350a564e68975089624542fe8295089626dc20f88a913e926de79f89b693eb091c4fa8ab0852b1e6439c8294941b1e64a0049fd883e26da4e6c9cd0f3217fc4ba89fd141a1e2c50bc6430c7a1baa506c44b122a1e642ff93c507ea2832508c1570c452836123824d073e05dcb0587db2172291c4cc94e9153927f64e6863d0f3203ec32186ea93eb1e4c2ee96cf0dc61c244218e7b0749273655889cd12e927769958a02939b1e4c2258915048e26dc20f89cd0e120e940bb960b0f9e210c45486e2939b112c48a8793136e107c2ee88a92d9d26de126824713670e84bb6839e92b705dc94949598c0208e2374c41f0635127e497844e806703c4019896111f23e7a019c95b001e0084123801d093e069c0198f831f563cf44ac82ed01f23aaa019c95b093e00cc37449ab8ea65aaa374c0f1125100ce0788021001e069c14786430c7a092412383ab2d561d4c3a883cd130622a437489fd1e663e942c28f731f4e3ea4019867b0cf1127e4ad8249093e5aac1fa89ab1f561d448b08a4707b6251a4d5c0f11151269ebc689931d49256e078800f002e00744d596ab12b654024d1c5cf125d264ebc58e9505de3a624c1c249049a25ae22283c892b71d4c4548faa92ab173c801494382ee5c7249fc32d064e403a49ec5cf094124e622390f8925f211c4348e6a91f323e452e4929927a283451b83e1127122a650189e9067e2972078c24d048e03c41fa8929074224bc45496aa925f02c407883f51252093412383a104921d4c497432191c620d41908774926b1b9408893c8926317bcad64929816227a451780f108822ac4078843d148e03c43c78a0306d2109ca9788f191ce4caa427c29113d10e3629c86d681e327a407882918d922a0a078d0f901e2190c31a838d11e2190c31a824905221b3c7c8438d848e190c31a86cf1ef903c620e8419126203c44d189a712aa190c31a82470d9e3df4bc6884e81e3107420c86430492003c123801d2d5602c4494875328a603c40a28fa31efa3e447f28ee7071a0c8c4fa49318492091c49882c7134524c61248247058e10742018955016217743218635048e1e3c96188df214a5e44109492fa30a26fa494c64328a6091c75280b11efa5e343a989cd071a3f92478c6cf1f45213e1c68f928de3190c31e86350c8e554a36ac79f26a5046e48a879f023618f431a8249001e005c12386d5261e242405686f10bc24c5423f9129222a1ab472b89b28de3245436a89090f3e4c3c378811b0c6a003c0108647048e069c4788723109e24d44988943142224ba478c9090c6a003c2ef93250b8211fc2bd484f8042003c0d386350c8e1c8c42788f1127d242629c91a891e318d400780170946021c05684811325213e31a86470e4626dc4d38bcd14811b56010811b001e24544ad841d034e1bc432186350c8e213c3009757264a1b5447889351252250c0c189dc91e32424510896b02fa2772427c9150236213c378800f003a24544ad841d01e2008408d81a7002e091c0f391d5126a23c4bc38e9507163a424adc9150f3e046c007824b002e0084126805f12b6069c200843f03ce47544c1495b8de200742f095468de324543cf8a170bc24db498a895b0bfe180400b863d2252190c378936d2d0252b250bc9150836285c50ec6430c6a092c12396590d9a0c6a50bc9150836190c31a83571391277679c8f3b0e26287436489dc935726ac4a349fd8492005c010824d03d2567c0f649ab87c228ba4c9c2471c8a38d48ed8e530ac6288249fc00f004206b431a86470e4624fc50b8a690302))) (q (ReplayFast.packedGroup 6 0x119c232883b0f6e118c2328517020a247a642c46708c6119453c89130bb217e408292f510752f3623084631f7a3ec425e91ea954f252455885f508c2119c23184650b7221bc3f288790f6a16440d98aa7040a25dc0bb81970ace2a52558c5d915092a9e23084631f7a3ec4b0584c12c212186430886e953b119c23181b90b212a662fc811108c611944328517150714843114a5d8c0a4d6252bc107020a314a1f6c107085614b42f58edb1f8a39ac1f693b1112d292e740829d2061291e85c88e31ca528de4a385b12785008e2ec8791004528be2328467104d285e9cb91f111be16cc508c8692aa9280e038889e93fb20bc85180c493d3061c41749dd852621424dfc03f2b3206a24d5c6010c9208e24ccc6a504b242bc79d931105b61c6412549838bda17bc64249758f2e56a21f7c3ef05d60b944b5d5810425127e3cb849e929b3aec2e34947887214b4b7a42198432529a49cc42b068e3f123dcc0d705aa0d043dc8f709253101c4fa48f9804a069c0d680e7235d2346022967a861b1e643bf400f801e0c32460c00f2b1122e60078e2680a7003c02946ff801e1bfa454c00f2745213e0079766905f003c4684011801e00423e3c00f2a2d1d0e0078e628e2f003ca6b46f1801e52c2367c00f1d3d19d600794368c9f003c38b4649801e501a323c00f247d190e00787428c7b003c9024635801e4e4a196c00f27110bce007912c85db003c8974299801e4bfa14bc00f24ed0a560079378849b003c91e424b801e1922012c00f0049005e3278715118219d2007c00f002e0a62123c21b043a0fd408cc5bb047100ce3728a2a80431ce4a8a400f804226fc00781190c1200ca010c021001d046e21c90cc8043008452e4119849626fc00782950042005c1268247023610841d089391356046214ac02114ae00ce01080171f02191c019424b802e092c0078247052a0ab432186350d9e003c00b82971f46092c1238295055a213a14bc00f002e092c1238295055a008445442958042005c14a8f8111f10a5600b96811531085e3648fe6823318d432180171f021b3c10b884f1152413a078c5e123d1008600b8f8101e1003e00b800f01e2046420d80c723361afc5e68017263d003e4ba82ed14ba26fc00b8247001e00847d58f83052a20ba010c017049a26ac9ad8032801f0bb414b896b001e00840d38a2f05e61e844c1892885e73cf40be894685db25ac3234297852e1bc452e42978c8e29744df801713fa00ca14ac2ed05de437a124d6df1cb20e9208cc0170496091c90780f0803b1f1c45c4017852e092408c801706b226fc00e8a168493046400b83570c6a190c36789e9140618f4375801d048e055c0a5815104920a5414b832d0a1a425c179900c865b3cac1798ef4852f0a5c00b4295823205440a58017003a0a54747829788a6114487c42958c8618f408c80170dd6280c1ab89e90c6a1b3c0ab814b02a2092400e81110a1a2664765843f08a643e2124c249048e3ddc14a82f31d123afc1968eae852b420c810832d1e35005e00b8295154e173c4df894d052e2974205801d0676497c8eb8998852f2974205833b15620a5455385cf13ea1494541429594ba005c08c829526da0d7200bca5d003a0cec00b8ab113ba23bc42486e2802f28448fc86430c7a0464375951506aa005c01089830e720a5c0f64a119406297400e833b2aea26624a6c1190492091c0a58e40922b1e647f442978232190c31e8a4b0dd60d74a8a8751052d1bc608d93f105290a5e04f96c8803b00743c781190c7a18d41248247042e0d6437889090d5a26fc5088e56803b1e3c08c86430c7a005c123801d122a0d641ab86eb116203ec4f48603024639ec20c89bf052e055c54e8f7e922b1e3c32392b312d51bc648a86f08c8f190c31e86350c8e2534aa94a1d81be566ca214a17848e09244d749c3882a4ea4364933a929b1e5c52e491d8f2e41da48ac7911561127e2f7957e8653173c89393968523107c9334119923a0cec08c83ed0816105c52e897513862ac4501951d1505046619d8291154e046452e82951506176452e800f002e007448a93f1128e0f6c5238fb7156254043848f7c82330a4455381190832046a08cc291154e39ec55893e1123a0cec321863d0c6a0924323843d087e285c5238119133228dc5018b9f1db20ca41d64291893e297448e86430c6a1b34541894d0f222ac44e189752cb203547528e7b0522106c4f449c3883a39ea4a6c91d138618d432186cd0b9e0cec1258247143a107473d894d156217b43088899113642f43e690f30636280c063813f08720cb41194a1d950625d453d89e90836287224fc5cf123a0cec3cb849f0856280a9bac41b27c14daeaa5844ea5a3173c3cb937ea46707e47254785a51601142bf46bda2321af21e1d37527d61e121dfc3c3077e1002118d77b0471047689e82ce817f01b45f0811d046202fa909c73506f20f2a8f0c5d909ba16e227ec6c909f93fce3ac8ff30ebd476e2a8943ea18b08dc11a85bb2af94206006800903d907160b283b703ee0712339c6030ce5404ea4e936a948314b45204a1b8a4a286a55ac5d71569403e20c96288ce7075cb5a464d8ce6193202ec5ef00b9260e39d8982a00700e4a354fed8c0a5da27f2c43d22c13f862fd970c980f16ac6034fb78f324782792c6631e493ea626292328203) (q (ReplayFast.packedGroup 6 0x6cc00b85d710de017c1fb894f079524ee00b85d710a924ae2fa80170bae23fc4a79750923f12e449b88ff125624dc47f801708c61194a5d891f2e4924ae4d088538a06250cba844b991fe005c230846712da17cc49d85d711e621d425c898d125a159c2b281b30e5605dc0c187092e4a261c4dd8984897325b42f980171276175c51787e911e61f6c43788ff146a12e4a74966914724ef450c44b9927610ec4b685f3002e175c51787e9292223cc43a8853041a24dc230846708c612e44c6892d0ace01e40d981c30e4a05dc100892a9277275c4b68a0912d2178449d4a0993ae25b449b88ff08c21194479885709f6031c978897693af175400b496d81522a7a4a8c79f150524ee47f801708c2119c92c81770ace23cc43a49378a4246a447f492b91fe005c495893b030611a449b494f8e4a24b24a1c6d90e4a250a48fc1b301fa5092479c46708ca17cc41c4017923e005c4798a632f12295248fc8f3123e2a544a7897b0bbe1e7c99294b30bce26842ee8a2f153228224a7c5ff2649250e233846308ca17c428a94230b1d24b623384631e35247e479891f125a4f6454d492d8f3e52e42f0820d08c61194959861f0c463afc4a785e70a422a7444287b70a2e0444504491f91e602a49ec8aa291e723fc479879f123e1804427931312d9247e479879f123e26544a8845f083a52e44c2805f125a0f5c4c3491fa352148421d8e9f05ce247a479c8f311fe46a43cf899b0876148474f894291e723fca5d8601015246a446593250a42053c54689130be623cc53c498d8be621524b2c35722c523d62e984fb1202159a479c5db150902a600b80a914bd12ee3cf83e8815328c42fe878f07d22a0c05488f31e72259447a8925087612ea4b2c78f26a523ce3c794b72772188c72c894912ca0b9c479496588c2119c1738913294e05fcbb940a99e72263451a846108ca275ca5b8e5914ca0494230846312ca24ac04180a893af396453885f7150a275c4a84a8588c2119c23280d5190929c64bd846108ca29924c6c98d1e722a224c6c5fd14621e3c30f85e112d24ee453c85c908ce11949a9890f0bee28bc2dc87e90fca59f4a53898c94631e7c7ee49d788763a7a4c6c98f296e25024a1d353123d23fe00b8a5e90df005c3cf8a5e90ab119c2318eda907742f43e7960b1286435a41bc5fd23ed13e60e194e90fea164200bca85002e438c00b879909f118a624c849b0c5a002423f44f989f2177c9e8801689f328d44bb85db002e11842338465152a1e6431185210c522a7c2f89021107620e442e887509f118a600b87990bfe4f1452484291f2a266c7448a0489fb11fc98444bb9d1223fa00bca310aba28d48188017206228c455984bb27fe44cc0638a3508c21e4c314898d1302148c27e46298bb228d4230846708ca17ec41b883b11be21749d484fb0a46275a25dc9770bee266c2ed846508ce16e43f2842f1ebe2a9a00bc62908c2119c231846514e22acc4cd8949085e17ec2ec840b0f262a9c41b886f11da237c42a83e503f20f84a548765002e12ea818c6011462177c36b861f0f1e14842318465140a2acc99586e50bee4cc2518ca3115294086230846320ce41d423e847b00124a7a518c5d3146a11845598793201a28c4b6a8fb0a01b118423393971f4f1c4c8c540a99c963ec40548fbc9f03479c2d1873d23dd3d7e0d9923b12c13a7e0828e9e89f313e43b085649e3728bc96347d9a3f23e9ca9387d89deb4a8c2b340a9807a01ac0544eaf8f3203ea744c1111d3d3a06050910a946b28d429c88bd146a14e423384651e36188c8ce8ab3140a1e3c2e48ef4946b3a0451a85211d123abc55984650f264f0c5024f2b9e5608e2757ca351d0214847448a851d5e438c4bb4f2b8bc2108c89a88c1043d28d648f8a351e563a043c9842f150a57841a38a049e573cac3114f3b86e24b4a795c799156528d651a89772492266a78dca3513353aee1b893d49d033aec7448e809deb4cac2fb8e389db728bc44085909db34ea436488dd10ba1402765c7cf05713aee75d8e809d7f2684427897a9d7728d42908a5f150a1184232899b1d76176c5324ebb909e25da757c46108ca57542ed8f5e9d3f118c23285f9228208b2744c539123d321695b84fa946b2a1451a85390a4217e42ec846708ca3a246424a35946a188a747c5f508ce1194baa8e8e954f119c23285b90fe208aa51ac5f90f3e2a9c3cc8a3512ee297c23384651d3e5d5451785d914f20f6c1f08eae9d3f10b43f4822b03f211842318e9e9d5f28c48da8a3c946b1e3c23384650bba105c41c88270fb623543f4960b26421d948ba8709146a07dcb24822b085a298a51ac1771d5e592451a89bb14993abe230846303ea3a7e7d88fbd0982392a747c881153939ee2f0861c9c4f0d1caf049eb88ce11942ec883911aa4ea44f54c8588c2119c23285d91072215c27d80c714be4bc47134bcd82ee082a553c949154e39ec5e6897727e232142fc8e8e990b32145464e8f88c2119c23285d510de21e42b2871314612f365e68a9e9cf7252473d842d0bba119c23285f90b721fc43f2822d290a03f40638e8f0a7202840ad4e8f8bba119c23285f91d1316e421687f12a3e247a73dce7b1d0346a452f4e7b841a148429c85f91c4d398e0508206990b17848f485210a723212713ce271cb317742ec89689c4f) (ReplayFast.packedGroup 6 0x15cc11c80bd065906863028551031e068425c943b065a009424a8a5c897318142a885e3046e5614911832c84a70b5408d4017802e094c429446188464d52123c1d12842509c12383fb07ea045c10f8af1105d094e3c885cf0bda21ba00bc253156612e400b8aa90b9e118443a8a9f0e72266ca8a86d90bd61494431487588c229f44cd844723f250840f1894107b628f242dc55903b60634929485790d2457225cca9f1e72297a230c5ef1275094e4bb84b904a611822b2c89912d91186558887b0aca214c2f48857121a243c3cb852508c21194305916b1132216c47d48579562215c43a8a5090b7216421193e909f5215e2f489368acb21ec558801708c2119496f80c71202245c54085650a4e13ea2b2c01729722a3c230846710ae216c47188790aca1c24389904b14522abc9d089bb0f1e0e1c521490190f64b7c0638ab108c211942f48901121e149427d885920962264492860a92032ac429685e908ce1194824487b90f606540cb80171432065c0ca85e9130d21ee0cb8177002e240443d8a8114f217a44b44901832a065c00b89171226241c4b8904b124921ee0ca8197002e21ec5478a2912e625c243dcab110eb119c23285e90a664122430c4230435094e25c8253297244cc84e93ff07ee0fd407480e30b5a2ac4063801708c2119c23288611502265c4f185f50d9220e442b850090c3031c23384650bd224dc41c885713a121560e481d3105d16b6adf89d70a2f191c11a42538972215412985c90b5a173c8708a0884a721840c3819302ee118423384650a2e159c43a887b10fe21744c580c701da094c4c789011301094e07680e3018e005c4eb864724ae094c4e8892d1501262e0ca81870326005c4c58997145227844b88a430f1e0f4c5f78a58931706540c3819302ee118caa781b3110226343cb87911316412c4d0488193ae431228bc017151e26544eb89e124be28fc54d872b0a2d218600b846708c62204547899514f217a443092df0436091c52a842303661e5c4ef859122264ea2430c0e901c621841294881802e22045408997135203a4071892d10c229624d4c01708c2119c9e6821b1452108c38989e3130b15948c493ac925b005c2308465018e03b44f186c913fe1404a6993fa910324b42f4846708c6094c9e6821b084626a444085910366091c4c589850f2e25c24d4c46108ce21dc85e85650e26287c50a89cf0f2e4ea2129c5e9018e03a407180ed1352191c8fc825314a22a244ed89fb0f2e145c16a86e5067e1cac08d934f1479094e23089eb13aa272c4f7879704a63c5499549eb88c21194364850110ba23749d4801f0f2e298a4d4c46108ca262c4c0898f0f2e3b62496c46108ce118c232925925be16ec06380e901c603b44308981131e1b24280885710ba21fc46e96a9003e1c948b789a090c3191c08c4855897217d400b846108ce119443090e1032a4f34a4e85c9018e03a441c892d10aa215c46a87250366070c4d489d1126e278c4808a8093a3118423289d5120229424d4c469135228f436f89d090c317d4230846708ca28242e789871072215420e887511aa070c511856710c205dc5078a1f0436017c076878f13d5288e20e8a23082228fc02f94970f1e0d5c512d5390ecd282600b8a08943317c4504ca8f10c228a24ebc11713ad2786a14891f13af0454012498d88ce26548f88984930f173c4c3893788ce119449b44f988ce118c27c498794aa218450a497b869a10b4ad5807c92e31754806486188c2119c23285d50e2621824b6c52d0c1925a6230846708ca172c77a49498c8e47e225cc4b91291218e23184650a2a218c306494f883a5afa495c91f0886178c11a823b03b2170c41789fd05d9247e08b941a8a2f17a449644b992ee214c2f4891f097206e428b892b1277119c23285cf126f1e5c93d492b8366262c8fc8a630f22173c437c46708ca49ea28bc1b3037224ac2f4846108ca145c4ca898f0bc6173488780c710de24ea28bc1b30a2e10740dd843f24ae08e449b85bb0f8e443c51f8943828e4cfa28bc1b3037224ac2f4851724ae266a49dc60f202213ea28bc46308ca03f449b87c7122614b428b8612926f01c42318fbc9257118c4cd843f046a47e449587c700e23ef2495c791153524963c88924923f214c2f485cf10a92406364850091ff173c3cb860e85db0bb490548f58f4206c2479c41d087e22a225cc0171d1e12e447a8971132e23fc479891f122d23ce00b8a810baa24042dd88f314522bac80686c90f1e1e4c4f1948f14b123ce2ae92c108c2119c2108e69234223cc43a856702ee0e9c10d83fb07fe038c7868c929203175400b846108ce119497b89e30d922bac5148421299608840bb80c70ace2404280491f8baa005c2308467004e23cc51488750302159a47fc4611f6123d625c85cb0be6119c232879124f5046621f811924b121be00b8525132d12e67478ab30972266a28bc8630a2d12e625c80fb0db25234392846708c611942f8858f110a1edcae3851e897317543c788530bd212e4aaa4853802e2aa225cc46708ca49e2054c1b323f1005e4b680a9097224dc47f801710a625ec2f092f124b2031c0bb8a8908c2119c23288f490a724dc42988fe815312e447f8017015221bc551844127da4f84512841b14fa4c344f0486f91fe12e448f892b0bea24ec0e18a4d087a)))) (q (q (ReplayFast.packedGroup 6 0x4c94a5e841b01ee1ee45268e87020635ca526cc791902317c9868c4094471e7c4fd91a9082e17741068b412c5244ec20d87b91c1a288c10a81770c2a14fa511c7e1101e35cc5118d2a939f008c4fd88451682273c611879f16824fc420e805f1c1a38846b98dd11b4e54fc1ea8d2b0c4a334a4e7c44127b22fb460b93e1083629424d4c3f52b1d268e2ea85d91c0d24e64718a631ae521164228b41184635cc70680d52d6e0ae2422c939108a06160c28df2908b24e401189fb168221144e78d2a908b2d046f989a9108a1f3453885e12152031c14a919d039a1484b1b92509273438c011c9390896008a49cce1d1be627ec5268b41134624e45a049a38f2e268c4d449398c0e434c54d842b12712a662118ddc949b2d042058797149a2a6254dc79708162a664d1844e952b2a541bd499fa1fa4e5a4a3c7af0c550b5e3d782d690e31f3c85a47e78fce45ca3dec7bd10e10c1e1588e6686030c0418384008f731ee406b80d517bd1ee668c80d3182d008e5a08e1d1be635cc70685330f72321c498899f2172035444b8c230046412c71047b9968238746b987b9128e34aa3dcc53327ce1ee4ae389ca928f10fc2e7841b08b21e3c3cd8946952b18e431f8a8f8dd65452546c19301de4b7a544cb9f0fda1edca6749fb93f62eaa542c42d081657d42274a8181aa2852538c40b14f229c42274a7d883e5412538ca711081230e32a88738e2a230c4394a71a17229c453cc42f085a3222444c6f30e5e22244394a71aa3e321a45bc6cb116e21c2532d32b1849298e9958e2094bf107c86d4a5d86c60c620c2c7931c41005e00b818494b3005ca6d4089802e0222120c0170481001e00b80068f63005c3d847a3802e1e8a002c017000921c600b88708c57005c3154a55802e480a439c01710e51e9600b87a48f5f005c3d747a7802e1e9a528c83f17bd28fe16c86488fbb1f74b1a49fb93f62d043b78a3f1c1a35cc41f8d2a949b10b42158c4e9493108c4ca4a3f968228fc7068d7312261e4c7108fb707b6374251fcb41147e321c6b98aab1c423edc521c3db180d28fe61186011682178421182212b1e111c7068d731c4228c63c989de93f72eac4fd8a311be528f691a81e894632d04611876f146228f451ccc871c4228e46b94a3d9c1a17fcb258b4105721f6c85c8c870bf256b48ba8d46946328c43c78b4118461dbc300843f201e4c4c51e80d51c1928f60d5911d0da603dc7528e9102fa42ea51ac5f9020a23da518cb4118461dbc6b98a35147228c46434a39973e1fa47658e0c946b308c3b78b411ae61e7c5188c8702063884ba883a90bfe592c08f8ed5036e3742518c6010f3e403c98981ab1e7a05f40bf8da0945f175438993ee945345cc6a94a2386820b547b84a1f886606dc50cc17f2e352856850948493f727ec6f9876f27b22d04643811f0dda40047854a0f86a6525a408c81128bd282626886932471281696287c1117527fe210899493f71dbc4278df293df1774990476f8ede38724d4d50d0dc635d249cc4291a8d1dbe5a0852d0ede1e5c2058b410b9e35cc2f589388edf26a46f9467f8dc21dbc33f851489f7031c23884fa93d755cc44c49e38f2e37ca4d4c9a91c39277ea6788672655274621f8a32935326a44e889df175508f6ab6823d2b2a0dea4efc6fd1ba200a41eb8da693b714cc70649d59b4e50e461149d19682272c2e78d73128f251c71049cf9ae6507c71049cb8f2238824d9c52d146d26a65a089a913662ea46f8802707c236924d9cb410b9e321c84689a91be511b62e7846c92530d342968928893f102c24f412b9bfa04ac09481372d7126a670e89a9190e2eac6b985ef1682272c706853313665aec66949cb968234ac02e8e0c9353321c7108791135126ce081843701020d14a4949a993e235ca4d0c1b324ad266e3cd8bee932f11a4b788fe4932b1784730821f007e110c4d580b92379263e97d9430931b1b94292932e93170cfc019498789ba45cc08886e52681260620f825906e226ca4bbc2592b6525ce217840726560cfc85649718a4a25b637292ce92d30cfcaba4941ad2a54ba49dc43b2172238cad888348f0b0dc498c846684cf099c97c878490a717743ed88d515424b0a2dcc5cd273113e61fa833488cf1fa447394a92c921c940d9846888cb1e7c02f40a98d2613e200bc0a9002e214c2e8846708ca16e493d49378fb6225c46a94852be218422abc557049524b60d989d2921f1d04234446b883611aa3fac71f137502a6429879101522aca2dcc5eb10a513e6894807b08c701c491440a98b7224b44298a5f1e722a7c2f484f90e4a118c4cd80a9121d118e42985e908ce118c3fa44f990a624b452f8f39153e17a42dc878f291a13e44cd45b98f1e005c42985d108ce119452493c503fa179c2dc87f1133645cc502492d8f2e214a383c9d70475155e2ab8706924b154430385a4922f07444e949138856389a487c0170bba119c23184652439243632482348feb070ca7487f50b31241e84e83f5284124063f494e8826317bc2e7840b0f2e10b4308844f026208b247dc447001d21ee8c4856a90eb0274105486f80a64fcc01245ada13a4ffc1fb83f501d2038c2d6486380a60822123c19506e64f3441781d50116080a0d0c247284e064c0c389d6817b181422f85510bc6068485f821f0af6087438d83f508f2) (q (ReplayFast.packedGroup 6 0xe4456480c90a7a1bfc2e88e6b112e226485c87cf144250e46358b931ae257046f486731b651bfe5dd81050bd6457444b90b92cfa08a44968c128a7b03242a88ac90722063c29685eb159a174473588971132238c88d87cf144250e45c991e70e4a50fc2a18db3275e2362064cac90722063c06485eb0a5a1c342e88e6b112e226485c911b0f9e59a463686ff020a57046f788fd1b6a180c0d9853c8e1b17ac2968c0d1776172c0828d711cd63c6c47e8c13112e10cc0d98603223614f45ff40c9831e0e4456485eb0a5a0b843048acd0ba2103c73588971132446c3e790bd2e1e59a4a1c821314a62e5406485431be228dc3b287090e1a1c441c487bd1b6a1d044bf47bd886a46c441a86db0dc21ef2566c18f07223042564c3911b2123e61a38f2e8a7b1d2429e95ea872314b41c8818f11f22b2456685d1025639ac44c87cf2baa426ca1c83d302ee2d74a368c64959b173c2f5973f0c22226485e95ed07a61c245dc87411e820f7c5d94ac991f22b242e889eb1cd52b2647c83d3285e301a47ccac9031e23e22a1d25f01fa150a47cc5d11cd622643e788a11092543447c4ac9831e2fea2a1c1d10e72545429ec5a70db2121428e4391831e18242a1971315922c9c5898acf0a5217ac30888990f9e59a4595970f02ee42f420783910eca1c242bf853d2c492b262a19731031e150c56697130bde184444b90b9213222643e796b91d0e55cc0888ac89d0f06cc565909b02ee07dc1028aba959b063c2a18b17159a5c4c2f58e6993d61842566cacb158a0f4c5664c6d98da315cb348bba8a8714b42a146ff9ae231b22a1c6ff0a8539162d285a103aa48c22a1c6090a86047c76d4df19bde364cb348c129bbb4af418b4c79acb6081a52ec1d10c0a3e024d6c3471ad91bfe29686090a861bfc3d08fd08dff50bc4dc86ff1f9123e669b95d517cd23666f48d931442304a468d5730fd1218601e88e48f031e0443084a7135921867df84b51c8d1e067d68fb3095e39123a1c7391be11bfe29a88d8897f149459c449585b60c620c7c18f1d0e1ce44dc827d2b9239a40e58a991de906b6391875a831f3a1c0c781ac872f453c3308e56835b06b474386030e721d0c13e41dd86320c5c0229196835b3a1c1cb87810c12150413e81ad033e077489b849500ce0de626984d70d4e120a0d6c16b0c06108c8af89db035a31e489b89a30072124caf591770dfe0de425f47818c123cf42de83970846086c2a08e870e72180c2d08075134646640b8827d09263b8c7ee8fc9097e14347eb44bf8f02558a1cbce870e7254540f08ddd03b6111c30184230c12218413e8a5d0a822344347915f097e0e5cb9148619bba218213ec6090a8a594c7e4418f93a61ce430185510b4201d42f1918704fa108c79e818f11f13cf6211821e9e3717bca254f158e72180c52e4f0ba2420b341b14ef59882465c08f8a9c9cd31ce43018e670b4a15647344e27a2a6389a76dca571dc1389e2968fc898f3134c26886ab20051d0e2d2874318f137c676d85a686f748641bd86ea91a31ce47f69515088e37c435586a7098e1bfc31f87330d9a2344a6c4df189b200e48cb81ad08020e5e1cb875a94bb377471385a08dff136488686a71be21bfc16d8a5c9db7545496a92289db30d1c5c14ed58d723b2e06084e48f1318bc3c487c3a8c61e2a0eec4450e92108c783926725620b640f281dd00490f463e183d09d7f557c1894e9f8d461d6a747d6ff227a29da744c3e116311d0e2d38e67092a1d0c8544e878c125dc2734c9a32151396672c926c9ccf16f49504e59a6ee56da713c5bd2151381e1ff94dc87a30dc41e84a4bacf6289c26a4307860e292a6fed4c31f490e8e3a683a29a8310bc21c8d409bbb039c6ee4b919b0a2e441e98b8a9be31a8c353824a9b0b0f6c1f08d84942f060450b437b86f655b26eec0ef065936962df80c49b430b6c18d4c8987c23672098c8d511be238485c8869109204c2642c3d3180d31060ea8c409347039c4d14c8183aa168c035820298f3108c2de85592152087c07781ac800b238ca5490b921322554aef86f30caa591400249f5881627d263bc5cb0b9a31da62fc71318ed313e0ea9362983b09cc60e4c41839600925f7c0e706252bc63c88c8e95d7149459d498d886e04444c64ab38396061c1024ab1acae2d1a557d19708012aa62f5852506512a9e3c88b46954710e44c64a9f8f222ec254ec0e7018a16fc854474381ce1d0a54dca99284e07442d38fed23ce01c42de8025017242a2538c5a325fa1692528c6e5265d29369ac92fd23ed28e637290c3265527ee884853e93b7005400481ac92d710244b549a381de00923eacc252cd2385a3b8c7d5000d04ce12c837129e62a1c3b8960d05b2063401240238266008c19d88cb14711eee2ee87932c7a52a2099cb41004604cc6b983411a5504ce70e81331472106c011833b268a272a099c9a31472008c5a089db08360cec6118c8702664d1471041338bde173c21d8133290a04dc09487ba9347387451c802306764c7c51c89a31472008c4edc33b2d35268e4fd8b412972268c4ed8c870bde184444b90b92b5a35ca118c1c7030e08c251cc023168235cc1a38df2944710649f049cf84e60cca422c40f04251ee63ac8e5d0ebd008e4228023139e2d045118a391446232c8d4820d168211042ff93ed27c2) (ReplayFast.packedGroup 6 0x42f43e788972236238c26e9443213658d467689c702f24b3cb9d94350cfe577c36d86f9104644b20bdc17b0856102c2e685eb12e23f1419f8be507b61bd48ed8d0682f717344b88af682d3016c2c2817b02d217343158bf321f25cec1f0844303c61c949588be68c5717342f59399113242f43e7889709ba161484d9635264226420b4c5cd169624cc5c285eb09ba4b3cb9d93990db61b8444b889910721f3c85e86f92136577caf681690d8a1584315417b82f617342f584dd12e24e6444b889918560f8485e87cf0b9a161484d9635132305e4aef95ed10721b144c8438f883e21c20bdc42b0b9a17ac4b8939916ae226420587cf217a3f1484d96d92bbe57b41a18177018e1afc384838f16d254d45c5405b80b605ec50085cd0bd64e6444b889922361f3c88990f9288644de1ed8cde94032dac53d8b4a82f7102c0bd87c9885617342f593991f8a225c19f911b22261e9e1ed8d0482f710ac20585cd0bd63f14089c33f16e9016e05f81250b9a08942f584dd2732225c44c911b0f9e444c01086d90a2a42d402d9137170643e484d96d902f605e406781130f9228043d351378b9a44dc1f08a43225e44fe1ed8d82a26f17345c783d316aa2e24897c41f085610247e290fd867621c287cc3db17d11bd669386f50c19245e2e685eb12e24e6444d88a10f9a212448b83e119c233e479d90f899c310ac67049179586245c5bb4ce1867e01f257bcb772cf22d5a37ad1172c690fb62e7912f0dea0fb46a746f5a25e44dc2f586f512ee33848b58af68deb44bc4bb86f5225e173c87e8b9aa25f1bd45cd912f025544de37a8b9b017e5a1c42d912f226e37a46f089111b1144de2e7897721fb50bc42d85eb273243f444b88e32656355a897d12f14eb1e3c7dc491781ae0d04b1d46f58dea355a1f6cde907da209621c96f48c57208c31546f59736379c26e85eb0b9e18142c2860d112e238c88d9137122e15444128c130aba173c26e89770de9209621c86e50eee145439293908deb17ac53a860d113242f43e7960b28824b0c93d81790dea195441249178b9e17ac48b51378bd6183444b911b09ba181439c80210db214542429241122f245c30648fd81d6039447e51138c0a57ac61086d9222512e60bf8d8a85db0cb411c41498c0a154425c943b022e052417650fda1fa36f225cc5e30c0a12e40749584a25f216ca1785cf0042497c36c80fd21b636cc1eb8d88a1b717ac85a87b71136182a42dc60510b6436c07480e313ae0cb411b50db8c0a216c0cf8881065a275c86d512d8d8a18aa893c299063144769a4932aa22703f485a50fd87ae364a0cfc421033e086a4fac5cf13e943366ab83411a19338686689b319c143e65bb83db1a0d33866708d4f21e717ac8b550db84760ff46d295848e671ccc38e824a85bb138c16e50cd9ab2343c9f38de8a18751541a68cea805712d4015492583c61d244924ae1961e04445704871a17a21c285fd6772aad389e01e848290e34d7c4384aaf8e062aba3a2c745234504ae713812aa16b17ac9a850ada32e0c4a332c665074d42a60fc8f68a1471974b3950a18b7a16ec2d14495a3fe125284ec6032bd5425e98c8bd2a11b2f4415c8ccaa107096454390f0a0ef0b64062504f807a00e42bd4495892a1baa824c06700d64d62818c3190cd21b32810d13d25fa0f32806d1f301e64032808c105020e3152806d59903cd400e3c88e1a9fdb082c7d2d27509a93e3e2688f4509ad3e063c88cda9ee31cf45374f5f9ebe0a7caf74f5f9ef60a4c7c74f45807a5bda79fc1071e7d3cbe5d28b8918522d5277ad2b50b413b862cf87549db710445fd4e8784b60b2273ec1ef1c9539ae5e88b670432333a6f8c62d24e531b631c86ac913b42e444b889c98d3392414e8f8a98974ab42d345639e6e3f642b18fb097ff1c04381875a977731041044bb9a5de0c5a5d9c2592abe43c25aed13f1cf92c9e7a281f71ec52b3603585a2959316f473393430b4119a618c866906251c163828400953b00944d180c494bf0b6454e4a53ac264b348ee4a378a663592510d1210ea21a2c8c985a687db1e446f440bf817e0fb44c449ad89ba0444a3f49898f2e2cba4bbc79712ed0fb64c486090a8214b405f8977017e1e3c7dc83ec93131e5c05f49778f2237e2497d117057124b60888f1a922f22643e788d9982237b4a538b9a8f7b5ca447643ed823e0fb237fcdb51b6611cc6d843ed9dc20e460828107189502fe05f8e27165d063e3048541097e3f4205fc0bf025718242a084bf1f9103261a3834f194902fe09580c907da3cec0c780bf2e0a0e4420488d922b90e462e78391185617b437f8610817f3cec302871f0aa2107c48b89d30e72497c22395150b421a3c05f958f23fe0ffc7038a5e8a8710bc2148c6887db0fb4095c7bd0ba204ac204854311f2314a2a1c7bd0ba224ba1f6c7bd0ba239ac44c88a1109210240648f3b07da5c14227833b068e0d3c4bb8ca487db174473588a1109222643e78897223617ac29684090e72150ca8a86d9125a58d476c844f07da10a45bd492d935a113c1f684291a8923f619691f891b3226445087cf1092575422783471ac91ef60c785cf1cd61bfe45088490dfd1c361a38bf08dff54345f843918a663062064c18f01925c4c1c886ff13d6262237fc18f01922b4229ec1112d710e4658b80c9831e))) (q (ReplayFast.packedGroup 6 0x4b7a5c5c4392a592e1620d8b7b86ae4cfa05ecb7b017a00145becf391c252dee05e8d6516f3173c5b5c6e50872048205ec525017a04aa575d3a915fd27d68db821a9153035c5da417b912e1b6457540bd800a27d420e80bd02f6314c21f86050e5a045411c885b11520cb40ed80e925be457c5198357029e1b4c03049f5817a27d45c18bf1043235b24fac9f5000a05ec05e8c53087e181411c872d022a0cb423c929717062d644f9c5eb222e16e205ec17b13ea00145b583570da627cc5bc843f0c0a1cb478680bd0472216c0a7920103b64b7c8af806096f300140bd8b6b06ae173484f8b69913242f45ab49f386b23ce45b4843f0c0a1cb4786942f022a08e40a7920102960cb403089f308f239aa5b7c6e5191d2dae002817b1e722da421f872d01fa115420d85eb0b722a8c44c96bd1a652da62e68825191d2d5e9d48c4495d7446c4b8417b8b9a00142f78611112e226485c90bd02f63ce45ab835706b22d84b2481b315d62da25b0d3a919d92d5e0bd85cd0bde184444c889721722d5c5c185ef16c12da65c18b61a2ea352a5abc0051e721f3c21e8a3317062d5c5accd3d28722fc25abc371066a35ea57bc54710712bae3a0967483c73e7419381e293eb1824570493f882e3b6a0f1c0fd03c63e72192c9f5127e3c0c1928ef895cb225c85c9173186d078e19181e295c314ec7e44a9d86b242c253acc072886341252cd0ef0b412956568944315fd285e6229443178128065f886e5185527e62f585b893eb410c81183231e3927ce14793d718d1271eae38970929707dc4a549aba0222b824c8d197153904ce2118132927b1e5c49e497da19a049486149718a4a42d225fc52d097d0e661cc961492db107c7034933888626aa22ec97708b9150e21685428ae719ac2b9492d882e5d12492c40728f51ece3c887b2918f1e5c4be48898556456a3e4c42b085e10b462a41c5885610b462940bf885259b2002c0bf0f2e071405f80051aca04442e78ae4800b00140e28c7c800b071405f800525920f846ce8f3b0ef70f6c6e3470f8a5a2baa362c42b085e359a315c5250a52376a1bdd77711cd0dbe0be971a838b149400240bf800a003e2928de6800b00143cb8d57000a1e5c0028977001e00143c786030e7231c44d68de6800b003c2c2862b0ef60dec2e781c5000a02fc2f78611112e226485c90bd22ea0f843e492cf2e7619ec1b789f31a6e577caf686c10d8a22221b7c5cf2e764b3c33d85ef0c22225c85c9175113242f42c2918706de27e46b195df2bda1abc38786f314b25c2a1b7c5cf2e764b3c33d842d0bde184444b90b9045606d41f09175113242f42c2840b2bbe57b436086c50de61cbc463836f14aa090c41a47c98b9e17bc30883e1112e42e48ba8899217a359c6a68d3f06e245acaf68ced0e120f949ad8ca6817f173c6268c550bda18448b58899187642f405f80ed2bbe0f8435f8c4907ca51646164005970a2d6421785ed259e5ae43088897113242e485e822b00ae00120e2c5cf038a24942f7842d0c22225c44c90b90f9e42f411583e10f922fac5f390f922d657b41b883e517aa1c249ad8bc4924b173c6268c55176e17b48b589f507c2184461d833b1892245e1c78898838b2e140e28b588ee317442e68bea838b10b42f78b7d12662d2c2e6973b0c225ae444b889921721f3c115909b2db2059402b81c5005a033c3b848fda90a4b0c06d80cf0d821b144a3482397a62f946048bfd2bda09641b8841f2a811f260fb909a8deb17344b8462b86f61bd42f7842d0ef6173c3088897113242e485e822b03662e0ca4d83e1123a102caef876506761afc38483e50c56350c4da8d368c570f848b5862b136a34f2315c62b19be521c64e477b8dea0dec2e7853c8deb003c63e800f18a60dec00786f48cff10ac33f46f588562d7c37a867f18891bd62e686f5213e2d848b646f586760d0c61b840b213e226485e95df0eca0f8435f8709290e318a1f6c2d905b613921bdcd57001e379c2f585cd0c22225c85c917318e1078e0b08fcf0ef63e2a0bdc5cd02d310dc496405ba8864c84678400f801e25dc53a800f87da003c02d816916fa0f841ed8d371e76350a0b4c1690bd605ecbb588971142238c424932b19c2347a0bdc5eb017e173c30888971132238c99583e507c233346cf835510b60964ad98c1a82d32e8c2e7896c80b7003c1f6805b16fa0f6c6a189251ac6285c79d8d3680b7003c1f6805b0bd6173c205842b1f8a0cfc68e405b888e003c1f680bf1742016c211885b23f20084a1781db06f61a3c78a405b8bd6173c47e86111132228485e884907ca0f84aef916d0d7e0cec6ce94592dde2f2a007c3ed00b6003c0bd81690dea17342f5916b07b633b466f973b07c2110c0f18725256233720b4c169122d05ee00783ed02f61bd42e685eb2732225c88d911322d644da37ad0f316d505ee00783ed00b605ec20587c88cff0cfc36492d082f717342f59399112e228488d8849222633845b783d32a1a2db442d8ab8801f0fb402d80bf10b650bc007816902f618ae1f083db1a6905ee5bc83d316f505a6a17885b0b9a25c45c8400f817e108c076821b285e216c22391f924be003c01081db008a011c40f837b177218dc0a786cd00c1016e2c2805b02d205ec50085cd0bd64e6444c90bd0c562fcc00f8bd48c5717342f593991132) (q (ReplayFast.packedGroup 6 0xf443a34715843217342f4860f11321f3c20f8ab529e60f4416c88d906e21c541cf4747a17a1f3c3a343d184b20f4238ac1a5032219244eb922887a3107ca7982d9088a0dc4ab6826504c6190c324951507a248a2309c18f06e2107c10c84450e2a259485a960d08020b6430988fd15bd25960c7871512ca086420f85cd0bd2183c44c837111fa1bf498c8ac491fb17347818b0c8e2b063c002896516810fce2e689f307e5063e10c8005031e1c5447e873b15b2545436c82190b9a003c92f80fd21b52b6655a871491fb086422285cd216a266cb5d8aef07c62b647818b028e2b108c2228b4111fa354c6c680ed07c632fc39d89c906aa31bc8fc95151b6e49a40ec925f28de3a1c4eb418f8b9a1c542f4860f11321f3c0c788be8c2719248fc418f8432184c3cd818e8e2b08640028714956b17346388f031aad27262f789c90b7124e6088941091fb184c5a048bf9b2250e460848238a922ad40bf909e900b31345e04715968227e42e688990f9e0fcc309c41b06ae16063cd927e87e7303c9908d8c8433086449c83f30a66184c4508849113242f4877950d16c1086649c8219041a290c10c842312720fcc0028125004614cc30988a110920f9444c88770b9a43bc2c0845f2a1a329c4028d6e8b0324e487783e11b5d13ee1a38d7a8447178c11184fb0b010fce10c90ef1272173400283f30e2a38842f4860f114221241ed8d0719c235323d4c407080a33e238ac5cd1b0a5c1438a83db16491c5621180ed0e2a51846478f0725ee086c2dd818d13ae24ac1aa83db07ca32e238ac3db1ba50fce10c90ef1272001441183f30b9a38842f4860f112e226445090b9217a2124b7987150f522c046708b0e8f53247c1b88b6119c20f9464d895522da1ea4384833b2a02045411a4823800a24e4877821907e6173471085e90c1e226445090bd10922d8467083e119f11c566238ce118a90fce2e68e210bd2183c44b90b92de60fcc38a8b46900b0dc412c839f2a224d6a38ac08d0e2a03b42118f070436247c0c687a3a32e53ca38ac3e518710fce744968717cd0236076835504b243c454382d90cea023413f9386843343bc61590ef1272001410c8e210b9a17a430788990f9e43bca218d3280c717a43078899217a2554450884910d2225c215916d03f607dc0314219843209e61ed8dd8843309e410c85cd0bd20dc41d5860f07ca226485e837d05c2208c30788990f9e107c84d8177073e096484b4219984a14941b882191c2e1c7c9ad83e519a909e613c85cd0bd2183c44c87cf07e5123e246848b0a9623f21f9cdaf287230aa13cc5cd1b5230944f9932080c71c5445f87a5100a1e8c1f9848f04f20c7c0314ce7a752339a879cc23288634aa51fca3f250143be49c844b0c121e842e694a1113242f4ae18725081659bc3b250cd848609141f94939927204aa84fd45b0acd408e39593949f234cac5864db786320c5c1ff82d904b619241e549399272408c6fc8db7218619146994db7800a3e42135cc6f04d636da811d09f0bda408a861c43f216b0d5c519509f9272001485a85cd0b5610d484f90b50b5617342929001236142d64bc85ed0b9a183c44c90bd1f164ea4675509f8e5601fa821d0bd275234aa7c9c359292d25e620e8b7a927325e449c8f931bf217a42e6860f11321f3c21f8c2b2642510c6d78d3308320d5c22a4f9392723e4c2f490239f16355a808d39b070d3e4e2f485cd0c1e225c47183871f263e2c6a54f938bd23e4c7c58bf09f2717342f4860f11321f3ca2185e9170a3e2c6754939800a388400285ed0b7224e444b4979800a25e47c8ce21191e17347818d7a9e2b308c53d8d2a92f300142e689791be63c5463845878b0e14524bccf910a4a25e42e68f1518a53e4600285cd1f22321cb8f8dd09f230014b7c85cd0c1e225c4718f9106ae1b4c37690011fc64f4c94e4f918b9a0014b7c860f11321f3c8b189d4925708dca3b8158846b110c11d82350b7624aa7c5c5cd1e77149488e46338a4a1cac3194f1d870e4cac5f4492b923e24ac0ec882f21b2056401c821c8b0f161c41c4f1588765182439c72910e53c0e21b946087df10bc77c840b29ee24ec1f792c29df32104429807c9cd70f847354edb8b9e5c7c6d9494b8ba217bc216860f12960bfa735c3db1afd381e3c88e129bb71e3c7dc845c9acf0f6c2d54d379a6e2dd269fd5df173534dea218b549a6b0d34203971099d314cc8b54cdd8f2234ca666c6c918892b5656280df15a93276007916b1a192f669d48bd898d319146224c4da642318a53ac897113242e43e7917514e925c636c8970926f105c2e68936989319145f14c1b886209cc40b411b8222046a5f3ce1b155236ba5dac0fd15452df617e80c725bd02f69d486c901be263a002c0051e7202f2142c533161902f614280bd14171e446bd428582562ed40028b7d176a02f43c780051e722f9c647843f0c0a50bca478f0d261e1b4c1428f811a6637643648a0a97cf001479c80bd153e2ed45f386d318360cec1ac8f810f1e34cc16a86c9082a30ec615841d00be37640db82731eb24f1c7c84c3ba886037c6744c1b8f1e34cc364930f1f460cf466d4bfd882a1b24a2180df0fb61f847c98835101e4c725f3c78f26512f960d9971a97ab1494b904a6b8bde29aa5e9c78f00bd2ed63c880bc9723107407682ad2cfe) (ReplayFast.packedGroup 6 0x278c1118d0d0d9208343c7860908ba07f460381bb291a1c942f480fb0c0e17343068897113221fc42c90eb0b2637b42db85470bc613fc2e380c71daa5612111c00500b609ac4f1854b041a1e3c304845d042e07f460381bb01f6523434687250bd2181c2e6817908462624299860d112e226443f885921d6164c1ee8ded0b6e151cab485e30b8e50f476a863d0c9e48a4042825d0446222ca3b82cc8a9709ac02d85cd000a278c2f48c1110463434a2187cf1132152a423c457112d208e02d878f042e09ac304845d291a1c9400289e303fa30446dd81bb104623646f687db10fe5302411c78f0c1211740fe8dbb13c60f5c6c885e90b9a1c7c2a588990f9e582c0bb82df07ba55a2360c35324fd16060408bd084d7085c02d93dd0b02085c02d878f000a1b0441185250bd217343068897223609ac07d48239846242c69546c1842e016c3c7948f097e1824002821700b61e3ca47876f0bd216042e6860d11321f3c0fe96bb0d82208c1ee908c90470f7457746c196460ae4603458180b6085c2928005139617a438a85810f1e403c423458180b61c5400289cb0bd2085c3c785cd291e2a9c299892f0c19152e007860c842f016c36082170b0231c400289e303721e3c2e6854b1b7610cc007953a8b03001402d8823190e1e3c2c086d300b61e3c2c08c450d9200149df81eb0b5606ec7ac45818bd2107422085cd2d065aec56f8c370a661834040889b0f9a0f7463385810676542c62948238a4a016c41185ef083a1e3c2e6860d00be29d2411c44100b61e3c2e680050c125a0c3b784bf03721e3c22096830bde1834a9d8897086e42e4a23880594ae2c322a5c73b23be152c7ed42178d82085c638800500b61b0410b89e303721734007953b086e355a10bc8230da6001402d88050bd2173410b8bd5142d085e4028525042d22fe8ef89532bfe26d210bc78f042d152e36c854a842f17342f4860d14ea1cec8ef86d9077217a44238be30a96085a423c5cd0c1a22643e7908f288633da411c00500b620143c783370772208c63183d718cd208e2e681b90a4a54ec21b84331a9520162208c87104643cc3c787db0fca42e447088050e761d6438493ad1a55208e64380230f1e0d5c19b8f35100a47f44ea48058bde45d46e846c180b6001436089ca8e2b1e4461546c195e206e42e685252a7610dc21d8d7a8b73110439d968f00bd161e2438db08a9717a42e684dd0a4a183444b911b0b0d123e0dd872b21d5099639588c484331c4ca04417b93ae24aa099c41f08860dc49c29651074255b496e83990c6a28fa031c71f0ebd016e002821900b6018c099826502f617347f78897223608342478a4284d71b644e34265800a016c09985cd02f63fbc44b90b92de631a20bdc9f920862262099c0630432173400282650266211c4348fef02f504ce002821900b6018c13285cd02f617a430788972236152c135820d148604cc1f08d3c82671cec09989b512a657fca8a426b841a290c135916c8a9705e4247d25f0e7603f44b8951482f7008c0bc925f0e7603f42f585b902f65452132c06300b6001409582650b9a17a4307889721725bcc10683e507c2290c631808d186d09966b985eb0b72225c85c8264852325f4a2b426b87ca0d1c1f08aef02662c5a132d173190d05e621180ed04d5018e0318c4900c6016c10c80051e2a0a442e6949511321f3c4b0817907b6510c44b911b0bd21494682873b2a2a1b643e796d9288642f4aef84ef13ce099441342919e2a525444c87cf2886252c622406380b6086400280630e290996247851480c717342f4860f113242f44aa870907b6099403182911486352cbbb912e85230a441e8955e80c717342f4860f113242f4aef86c112aa195420583db10ee1f3c434889716b210ac1f090cd17f61374411909b2db2036c067927b02f2018a132c5cd0bd2183c44c90bd12aa1c241ed889721725bcc1328c6707ca314c1b8935b15c9018e2a580628e2b17ac2dc88a10e2a212419d916d1ae51c5644c87cf217a0f942e689552bbe275466987090d7e521a309d4630dd61a447f243f38c0e111cac3925e80b7016c092812a831f0b64148952680b7016c0c785cd000a37cc2f4860f113242f49d48d0c80b70fcc38a818f00b6184c2f48c9c8e2b00140c7805b0c2637ca321c5ef08dd184e10c899b0c2617342f4860f113242f45ab8f030a4a45ac6754613800a17ac2dc8897113242e485e8ce722e62d5a02dc18f0b9a001402d821905071e6c7ee405b9be617a430788990f9e016c608426ba3f2497c840824d0435063e0c7828307e608642e6800504d62c6cb8f8adb088e181cba391f884d70864002826b1b7647e430983550c85184e20f8bbf0e2a096430947159b76190e1ee8cc28c27580c163426b800a2ad413543f3877208620b4c52502d10a0e0c78219000a0a0c1f9861316360f5c58946138b9a184c6dd971f18e1184e076842323f25a1c84089f484d71734292826a87e717341f985e90c1e22643e788be85074d8410c42658b9a17a430788990f9e20120c7c18f0c261c54597808d0432111420f837108020b6413289b512a60e7cac682830ce9099604680ed088a107c1b8840105b255b4132864325624584ac682830d2219d4ac1878c8e2b184c0c78371083e08642e680051be617a430788990e2a2b3c5828f0315b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10b420485db22e61fa43e7882708b6151c55c878f158a375455a83d91c3a335c301873924ca44247224ac5a2e61fa485e85f909ba477c39d86d92bfa13d4b384ab9a2e61fa485e95df2aea55cc35f833b2dde36aa55bc1b32c2109165cc8244956b17d4a7481c30fd25c6c3e7817708b60f640638cd70cca543a122cd2f143a35da121c243048a20d2544c5fd09751626432851a8a3f162428f4a878172048a53ac561042929b63c7931489d357c42749382947f13742ec86c901ae4ae250bc2d5067e50724f6c6c913da4ea24fac2d5067e046e2fd811a93e738c49d449eda9e223724f3d3cf11a9078630091f9088e3edc7ca974683b746f48df925107fa07840ed912693ab17c49fb47d99f6e1f6207cc0f902b5044e0898b9a82371b9408d49c78be21374291900485db181417649ad8c024c924c4c2d517f925162fd8af7296923de2f888f690fb1c4c43e480d882e43a23fcc793069e2a123d7c7f123c1196612c90f117665db454342f7885e1f6c3e78a472a450426417822081bb0f4c364833f05aa102c21587e90fde203485e8807124a595417b93ad06d6043408480dd0cb21ebc1ec87f904ad245606f9643288523f62ec891491871e4c4f8468dad2e510a2a6d17316bd116e2ed96d884274b0418d40d1a28647bc5744089969e2e540c18b8680072eb45d0800301a21b4c5ba86c908b62b0406b808916be084c2f0841d2a8a27b222dcb750d920b9c7e689090a462e72109c0f71d4a084c06b80d51691084e55b80df157103465d086d51582034442793d916be2ec45448b8281a31b54109878f1582106c5aa80d501a22d7c21f94bb01fa116c19d8a831429034636a8ac116aa0ae43ed90b901a1084e109884f27b223f2109cac116aa0ae43ed90b901a22d7c21f8b830426277c5d8421388361e7422c40d1a2e62e0a065c0d501fa2852044c84f1a51000e461868d175a2e6c3c7800316be3edc3ec8ba116aa523439887371f722eac07d84470bfe1bac11c8f0d262618bcb1f8ba502e217c42a491e10fca34dcb3494fb1711000e5d0800316ea1b245ba8b83143a4acc5aa40039f6e2e3c5d085d90bfe084c5608ed91706040c21489451742472c26e95910bf226b454b87e90fda524c39c80d10196209c3db800317563dcc2a683d90111084e7db8b8f17421764205936d16aa2e0c8b987e90f9e084c10880c702ee5c9c1e9866517110e9e33183a68ccb107c1aa825921e251641ffcbb907fe1992346cbad0d1a2e824a7c165002d1a364618fb70d19245619f842b28e11a364618b9b129e24549b6898916be17fc2238f0d04723e543cc81ed01f6523498981710d1a5c8c7974989922a2e3c5c187e70bb234fcaf686bf0e12552c1e98b8922da0ceca439726922b2dd436986c91229253e4a78ba08fb31e6407d8f950bc21f624a7cac12a862dd42ff898916be111c5c18913129e2d524c4cb831db255d24a7cf2b2379252e39c830c91872ec44a788c317422e6c5d6894b1582277c5c1494b885e17649b68b750d924dfc19f8b8291872ec44a7894b17422eb45cd842f16aa253c4618b5f088646f45c1837b81fa137499586e506f64c6a4b8c42f2d5e4f4c2059573089e1fa4b7648c3929e230a4b2c1b3106d253e5d887931735252e5d08bb117362eb45aa8b8f14f62e0c5ba894b17561cac1c3847711ce5abc19d8343171256cc12c8b6692972d545c18b9b0bb217dc26e932b11ce1f3c85e883b104e2584af68561174923f65af8bb1118727c45c1405b87a2164c02d888b1186371c1eb83b91b39230e02d83d11116208c20e8bd28fb3181c22387d890470f4402d882311171e5c6f348478f1e07f2306c8470c19208e2c983b900b6182400288230ede17a425f8d9d211e3062411c3d10f1e208c80788230b260f443c7805b03fa4c3c4458d7f07c632ba411c59308820f443c7805b10463cd41ac88bf1b8e0f74665488b87ae3672411c00500b638342e78c191b3a31f45368d648c7b181c22391f91e1a30121d1c421088e181c0bc91f91e1a497ca93908129da324c33a888f01f60e8ca8a43d18c7a0f4402d83db1bcd0f4602d83d11b8d18f624683b90b2512361e8805b0c7a222c2c9899b091918f67358de6891b0f4400281eb0b26016c31e88c3091a39ac41148c3837606e463248239db631aa31ecdc307ae3662246c79b1eb50f4600288230b260f4424688fd125e008c2f4805b0b9e18f446282910816230c7a8463d904618f2497d1f9123e497c0ec882f033e275a485ca37160d23f6411805b1912379a46cc5cf2bbd230e2158d649047164c37e848c8c271e6c8ef86bb0c251d1eb6e964d03d112362e7800500b6164c1e88e0d129e23621e8c05b1832173c002805b0b26230c7068fef11fa208c44c83d11bce22844248d1d19c23592245c48b091a251a1e8c37107a2107c3a348238b9e001402d8e0d1fde22643e7882291fb173c002805b1186383446ccfef112e42e463e96f31bcd231639d95152aca254a461c00500b6383444583710832173c7f7889926323062445c5cf000a016c7068fef11321f3c2e78c1910474c846ce459380b6164c70945af8bda10d4395854b0b5e01fa31ec05b1bcd099621d82648b27173c02d879116d635922a5c3870376408a135d32b1a9d088e35788c280b7016c3cb805b042e09ac2a5800f000a) (q (ReplayFast.packedGroup 6 0x36de6b994951b63225c6d4c8e31b3335ec1c38d4a9b1b1e546bd4d8586862f42583c34316cd296e04b81628deb110c1b89429039e01bc48f8b068c7b04ac37a8607088e18f4462d25f23f23c3408a8ab9188e191a31eca5b000a0e8c4118b55000a0e8c41188c50c7a1e5c002842b17562e845b385e906862d2231ec41f0c79296e00283a30f2e296a1d1c92f074534a619f8be296ef05dc5b8c96714352a3e1e88bb08deb112c4bb86f502562dc40ba8a8f18561cd46948b769aab107c43888f09a5303940758647040a08240458ab896ef2ddc5d1cdd907b2336a5bbc3550cb12dc6547805b17612d2620485d10df64dfc27a8fc494cb29949858c16949f142caa746f58f2e1bd23f1ca4f2bca435404f928a8deb04ac37a87e302eb43849e680e901c605d23f1c7e31a662a3e22586090f42033a378c6f103322a3a3f1c42b067e25cc615844b0c121744325817709421c241d287a11f561f8c1ae4a8f8de2074404a82028deb016c37a805b12e623f45d14a5b94b6016c5a888fd1691296e2e8840b0856112c02d8113089e210c3e796652db11bd65b886f516ed221e01b91c08e631cac1c38887298118fe06085c70ab618e431f8731151d1cd620f844306e2296c96e956d0c69154e39a855297530f645774b8d913243f47a84201832a4f34a6580ef01ce16ec32382372cc608025bec8690c8118f612c863c936726cc6d746418a5a19021c2cb8d175e1cac5d442cf881a05dc1c28b7c83fb1e3c0fe845c858f0b3c16386a92b5d2dae2ee840d01be2dac9d488d511be20d485293ba93c3027c0e78201030e064c4f04c61886e4d1a581d3ff032e2c0a5e9c20b28661d7a5b5c6c901be473c9d449e7883a54824e1d1ff0c5a441a150c7611dfd09a6222873b03925a6206dc2a101b60d6466b40db9b5609a422e80db05420cec66b835507c2342c6f28d551bee2dac20693a905aa10e44f342a18542270c1ab8d2e93870a3c5e942a1854236ac19d82511c22270c16a8d7685430a3c134845d06ae1b4c5cc86ed2d420a848aa900a85430a3c979928722f2425474182a120652dae6858d291bc91e1e006800903e109a63c3826906b20d5406d8b6b03fa1e3c6304d4d809e4452630cd4d1be9294e3278f4084d31e1c63091f917a60d5c3698b9924be335c13492f3248e3fc2134cd8514a6563431682689b03053c92f4c618296497a3c3cc6106ae0d6466b8787250e052c0ab91551b011e1e630835706b21e1c97986d317323fc434582872b1a1e6c2dc478798c21e6c3c34d859b0a0a7c1588e649b0b40bc14e8e7e94a7361415482ab1cfd1e1e630835717321b4c1ac8cd722aa3614134862d0c5e1bac3c3873b14a5361680482b11cb5360679c8f7e99ab3b9c2858fc098c3036c19d8bd306aa360439d8cd50f1e45a436c940318c136065b580da9aff49740304d7980da4564a394d53a04e39ca634c04708fd2dae6348b6b1b1d35361f08cf51b3623f469d4cd5a806335269fc07503d134de90c881f0e4534a66aa82d51385318667a8d3b14563182683c00b28b9339e04c808f0049335669d8d8f2aea3182660c3550da52f4e06d8bd307c60f946c74bd397a63302657d0711e46142c83e41fb9e9a07ec73c4ca982d64642653c48f193b221c6bc4c9b81d65462649c14724bd32266fa8c6f9aee0d0c66b4c6987b60f846c04213ad3a084a1f6c3ed0b8d31260e98c48989b07245d94c4983920a62623c095041530e603982088de3509c1b989d682eb191c2de85bb047208dc1fd811713ae1bc40ba448f8be6123a612c6e5169d303e100809f2c61301647387e91ca52ff63f483812a5d2f9e1bb818b26dd2f5626c91c505a1141e28391c697a70f8465449878bf6261a5d9c09f04112e56a16807509a52e1e1ac933e921b110c4864b6b87ae36e25b0c07b0eb52d662fd8e1e87130e24a974b4f9af2219e43389c694bb2974a134b1b8dca2b12587c4dd13a92c1e08a809f160b2ae41004881888601ba06dc0db1c21091607689d7110207344c840db848a1dac3d0845d01b52c0e42a820095ef039414c8c4101160822562c5491c7235e24b5c64704111f1685c8ac52c911bee2ed896a81b735dc3b580cf8dda38d2003c343081217ec217844f05ee2104421845b12c242e447180cf01b6592411693d32952059402b832b000e201c49d86fb07be1f12122c2451be92ad6354825d05a11e369ff819710aa0812122c003048a388c3c68dd5156a322c56c9566956b1e346ea8af7184e2ad46bb478dab16322c6bb878d19ae2c0ca4e83df1b551e36ac5878d19152bdea4e950e8f1b35dc1aa8445297e1cec5818af70f192c0e55a8c26960311149964ad986aa497c8fc958b177e045c08a81c715b11e361aa92f7084603b42dd83192ac21e3257bd2f70b7647fc3c642459c46000c1228c8b24be47e4ac58117022a191c6ea809507a636ac574cab9041509166978d77067e2e64369824506ba3e8a122c22500062e646978407067e0b54574878f15ee597421585d9013e09146138b0127ca36aa580c369106a202c46a80c70ed24ffc3898e1895ef1114215873b23be4f1436c85e70222202413b83672bd12ba619f842b0bb24dfa572c08b00492b6e793928704152b66bc08024959f1aac29d4ac583660822113c0fd044e080a55cc1890332009255ac5f909ba) (ReplayFast.packedGroup 6 0x225c85c97928acb0ee403e448b936a254c30983be80fb1234245807d1aae1594095949d0d662fc2385c09f0d8f1aaca6345658aca007c246848b00fa355c3e48c550bda122c095949d05c62eda2b2c48d003e122c03e8c531aae107c095949d0aca1b1c6a54565936a06cc84c85650fd11b1e21685cf0d8e5b046b946c78e720eac21685cf05fe06cc1db83b30b4e448481542e38816107c2e78b8d11fd01f6246801f0c1201f4171871f0f423fca171c2e3091a007c03e86c685cb0dc42108195279a215460741bf885a102c2e7977923ae0bfc44b88990692070c0df90bd07ce255446c88310e160b9449046c79aae10b420585cf1ada1cd43b78d730d8e5de41b891d711321f3c85e895511b21c249ae8ceb15422fc23b7c24717e233ac53d8d648e6b35ec14888c68ddf144441c46eb8bde173c3d9860f112e226449d87cf05d65212171c01f18a501f662986eb1aae10b42e7807d1ae61b1cb6589b480fb355c1238ebb085a102c2f78ceb17e2352c77c973d217201f484c83af106a0b9417190de8dd7314c6ab8291123a0a16142890a8d8f0bfc0e18d4a8d83179411646b3883e102c2f785cf0c1e475c320d0fd1131179602b894f0421092e16e824a891b34f41d1848d0772282a2b2d50517e1141e44c8897083210f41b89505066a2fca246c3a309171e5c6ab446b8b1627121d1c3d117050a0614883612f0905d687d89188053173c453401f891a007c14083a31a7a05d437a86f11aae00a45058db717e10e8e246801f050234f46ab843f296e4f2c011878f00521f441d18735161a173c2f48a371b6218421d1cbf1161a10fc01493cb0f1e52dc01184190a5a17442f494150c2233b444c87bd2a0a0e1c66f4281803e0a0469e436d88361b02140c01f1c2e0ee400f848d1aad07b61409160803f1234304801f03da0e8c1b689b924be47e408a8647012a364422bd1f9038e181c2238f0d24be266c3cd917111621c5c76a85e52c390db61d1801f06da266c1dec82317110e8e00f8daf06da07b400f830708d64cac47390bd047b33dc9d48d9c83db007c58b823d003e12340f6878f2d4a36420f6c23d03da007c24683a31b22106cac591f9038e111c3038f0d24be0fcc95f8401155e2a521d1c01f136508f600f8b17003e1b4c85d86090a5a27920f6c1ed003e0e8c1b6841b0c0e592c8b8879b22de181c223951b05b608f20f6c01f162e007c24683a303da0ef4223878f280218243b78bfb19ee17442f4942b0f9e15921b6c01f091a36420f6c3a30c0e007c24683bd03da2aec579971316262b2c48182d508263ce4b25916f16822c4439285e9292a10c40dd88971132201c43f87cf217a0db41b585972e024b0c06680d90d861b1c24541ed803e12341d183bd0c0e182422b85850bd2141cb25879b22de03ec39286d903d9141e678941917ed115e3b78f391b2107b60f68b6d282e2d320f6c6090ede17a42e78fef112e07b4a0c8cef0376115a0f6cbd703da2fd21dec99b1b210e8e00f830713662c5a183c7911b5d0806b109256831f26bc9798306803f007c0c788c5040102a605492632a290c6672f8cc28403007c01483a3091a007c0c7949904022cbc2e78bbf083e1824608852d020e190444d87cd0f2a1e3c07d951b05b61acc28383632ad20c641de86ee8a0f190444d87cd083e0964375833b0a0d1e563208bcf11310e8e00f8029031e007c2468607088e565c1d18c108b630dac00b43a3965e2904686418f803e12340c783b9173600141d18822831f063c1dc801e83db10c40f644578a5a041c22b41ed86820b542f581070a5a471c980881b0b622df20c7c01f0c0e111c246925f23f23c34a9580fd2b2a58fc3c7800503da063c4a98b01052209c436c8333103621a48ae8b2e8dd709641648f4f24d22662283c607088e1e545348079018e0b347a7928324d2368437543bd868a2cba00fc48d003e04ac45b83bd087e42c41ab841908b21e3c69983f18c8a384a1dec4390bda20940d9843f21621bd454e83570676106422c878f296e1f8c2838773077a23a447587b5103253041f88dcc904b10fc8589257022a045c0a58b0487e334943728c1b199d0ef62f684390ee623ac40c90011ba2334c139833106660fc407e89a10779141e21f90b106ae1f8c2e784390676106422c878f0dea2d2c3958dcd0a92209460386e52656239c4758d05286a20642834b4b887217b421f90b10dea2a741ab841908b21e3ca5b90010eea23ac40c8dd119a6306c69548b79bf218243d088b695b30e1c6dd48b78dda1b944bb90908fa343840ca93cd040216ec8fa80fe8f2b14b408387d10c81123e2478b3e803f007c3c7900f12ed007e246801f02550ce61388338803f0f445cd843f083211541ab8bb12656239c85e8b75003e2e822c9c593153d1dc632a88b68c7b14d4a0a448d8c7a34f4095863d091a1dc43cb879523f2497c08a8647012a2fec0c9820a8f2b1744095863d091a1dc42158d9d2cf217ac29296e519ee0d0c56c8caa848b118497b8a99030e16fc12247718c7a5cdc22586090f421bb431e8feb0dca36ba246c63d0f2e12345c4463d8c7a04ac6dc8b4b02ea1dc437a88c51b1a2fb45f58be917e617a43ca90109b1b1bd46c68db6969736e46fb8e170746208c5a54e178b262e0a6fbc20d10462e0a6dcc6f10009231622386071189))) (q (ReplayFast.packedGroup 6 0x231e57d8b2b081a562c58f83691261223e43f807d111e0086010925e911f007c2028705031e008c2f4888f15f62f7467285d108560d1c4ce48b7831e1c14447cb3f0e87505c60f4705916e21fc92f807d00430744a5b84470e7200843a1842523ce223c69b87051e824e32462c07d19ed22de0c780232ef2231444c487f9342231c43f94171a4921fe463818f167d11be215842f17e5063e45b887f031e11bc45b8ded003e562c1e98dcc90ff307c237c8b708de242c00f96690f9e210cac589b911325de44888df288df172c45b925f022a47e43238095137217ac43f8bdf08de305a45bc8b711b3110c46c48b7803e231c45b94b71c3625e46e58d2111e235a24bcc8c71342386c2e889791c1122de00f89af1bde22dc6a849af803e386c1e98cff12e635124d0cc1f118f007c61488c692230f4c6a38ce11a01231e00f88c712222fca4bfc5e90a362ca249cc2d508622daa43fc5eb23f206cc92f80fd2b1621fc28d860908ae302a43fd1f90366497c07e89390a37149426e860b112e446c43f851b2ba6530249cc939003d25e62f48525223a35b24a7c8e3115124e61e98c009263562c58f925f01fa1e6c05880fb06761b648558b08924301f458b48f1971623c248cc52d0651063e485958b177e47e492f81150c8e025403e879b261e063c667490ba3f2497c08a8647012a52dcac58bbf121601f43cd930f031e334a485c01f1207060c92148d9a852073c5d9820900de02541bb89d6918f307c615932b11ce231685e9397003d22de4788d09171636d2458cad914c522a69958bf0914f1b2460c4875833221d244dc415113631f446e86c91d8e53322f2c1c30e6101f62e7807d06fa01742f4801f113a183a03ec5cf00f913e627c950480fb0df449c807c8487235446f90b9214a08ac85c822d0486179244ec899217a226e5ab8c7c90e34e3c84d48558bde183c44b90b905fe59242198dce90631aa4a714507814225fc283939e904b029410447bd9ae230aa23bc543089d11ae4548bbd187d0e6e3958476863b0e6c18e412197b2300203fc60f112e42e421d812100fe517c23596488f6744649c086950b4d0c7e8c691a680b7016c18f402986fa00a23d7c5d10b9a2d423c2d29311311d2e1e8800517551cd6256906c8b5f104c2e8821085c701d405442178f5e3182014c2e3042e2a7c1dc8028866b18c4316874a842f007c142805d00520b8c1dc8335042e16bc20c8b5f17621e145aa45af842e25e45af8bb116ea2e84b5e8466842f173c10b8b5e866b0ee45af85af087a0dc419a87db112e5de45d287f5236a05dcb058b548b5f2d7c2f485af2172173c44b97750c211a3616a8641882630ea19ad0b9066a568c5614217886e085c17f45afa9d224c455e42e380521064171878f00be007c014805d05c60ee42c281eb2c0e2bc22a6c7911bb10bf653f8e3c85c7017414282fd0052007c14282e309162de4647448b8832122a171c029003e01741dc8c670b5e323a014c05d0bd20a1400f854d00b60c7c5cd842b00520b8c5aa449f8d560b42014cb9b08560c7c5af85cf093e2b0401482ff160e070c04685aa8a9b0a1400f805b02260c7c5cd842b0816113c42090b90a990c7e3cb8b9a81bb0374a7442fd8b9e3c0a10bc1c3171d065685c8c6080bb0a1400f831f00ba321c21b85ef083206540958357042e19045bd90b1016211043c78c231ba238843de889d2945085e22582171c190656142801f063e0174643843708321cd43d9868d1a560b5453d8c23032a4f3406382fc8f67112c10bc21717551cd602e8e0c8d1b1e3c9e5844113950bf69d484150d920bf202ec31f0e6a001414287b3104a1e3c418805d048e4f2c22087150d1a337202ecf39154e017466e4831a65204aa412c2850f66272439a47d1a69a42f49618ad08f670c7c00f87b31e722bc23d9c31f0e6a0a1400f8f39191e17b47c54735863e1cd479c8e068e6b0c7c39a82851e7227c4709479593e230aa3b7c33d14551cd600f8c7c8d8f025457246b3ac1e4caa282c8c104110d9e2f6852922390bf646a88dd106a203c1b3850505f919fe8908a588c835274095461385aa0cf49e0431f850a007c18f89e30f1e0ebc4bb853d9116499436c8a6a875f1e5c638431f850a007c29e80231be6321c21585ef1c1a184c205867f1a5652746118b49126e42e4523822d2132388418f81b3136a20d41d78dd08c270f445d54565a9de426229ec285003e184c00286410d66159409585cf08561cd419d83430a7a286c05086c72eb51cd62e7840b0e69159600f82850c261acc320840b0b9e17bc002842b02561cd4694833f0aca347239ac6cf2e82149460c46b38d660012367c4090c96422c22781771436210405090b91fea081a320c00518fa10ac3598bc12cf2311420f85cd0a4a17ac4fc86412dc91ace123812a8c2731c42f780051bce04ac1238c110acb541c49b450791aa237c85c90a504562adcb05448d98e20cfc62242859a7a01f6246801f00fa159414284190b9e282c6bd85ed18a610ec095949d06ae2fc443887e911325924a2f8611036603f429082050412057c309809f01160394367428598a633ac1428d7b082e08342f78a0b0b9e1bac30785071a95184e4b380a102ee2f941044285850a282c5f881951af62dc4309428594162fc46bd8195050a184e2f785cf0c22) (q (ReplayFast.packedGroup 6 0x33f2434c07d026233cc2b285ef017a0d244348d1690af159442b887f0142173421696cb041121fe05e81310aca215c46285ef10fe344c29783291a421e341e98d0090ff02f4098856510ae23142e6842d10fe065c498487f90fe2444688487f8bde0f4c2e6842d0a5e0bfc43f88ff0e763f6c2c58fc291ff24446e6487f8b9a102c699887f19d5215e03e8131017a33cc68c83d3122233f43c68d168acb22dc098c8570aca24640984565826202f442b842d0bde4ea4ba5856522d6235419d85212172426411681b301fa08240af808b13d1215e098885713f121667d393a890af00845b44349832e15442f1920a837f216443b96cc826302f40df81312b6e1c241a4807d0042215c21685cf12f21282098ce0900fa06fc0108857069236749cb813116710d260df80bd12fe02f403e8021037e215c10689691c1210b4389893d07a60d246038ccb03ae2eca434d39710d2237a42bc5cf18b624a456e885711fe19cc48e4857925a215c46f497f832e49b4905804301c639646208e629253316c1ef8c33013e481c48ec3d318c923fe56e892918fd21a643488fe923334d42f7807d2e9645ac19d97430a42594c3558918837f247427380bd037e065c2b2491d89ce25fc59c834d123925fe05e81bf00fa1e3444ecdc707a63672273c021113a18ca0dfc4e70c86139c70681f3037e38224bcc34d15c525a603e8d9c92ab320c4888c6289cf139c0108c8689cf24e42f4802118ee01f48b58c8316ae318c389854911aa236c43c84e69273008463e4565a752235485c8564926353bc17f492da752255462f8c5a923b12fc48e41bf922206fa48cc0a517a924464d297788adb1c4c9cb91890ad9242e21d84371ab123c614296691aa1231e0b581ae916f0084622489583922f9a438c611112e226485c87cf10e24262447c7db11aa09d208dc2d5067a046a43fd6b92e820c9c9674389925a210a05ec0bd071230446ab8de70ba205a23d4c897217245cc6ab471b83a6081a1c4c02118e202f61c4871b0ba202f467581691a391e564f88cea817b0e2438d8969017a3592398ce0513e2358238dcbf112d22f8a246c3df19b50e26010807d091a318c6228bc1038a314c20285d1089e192c421838909411c3e21b81110a523c6a382c8d122e519163ca8bf08c6727e463e448d891a314a140c7cf208e2112090d1c3035d00861408021024218242a084bf0f363f42010c281088e181c09080211e66048425f812101ee0a0430485410da60d8414890411d624d3492f80fd0c6645145698d1c850304843228281296e008a2f1c1970bc647942bd871b232919162f481210042182432294b9032e1e84382870f0a821cc43d48d1c8e631cc43d4c5331fa11cc66f3842f069a22547d596530c2a0d92387cd3319d2384a382c64500424ffc0638121269a2ce44c78aea8c8b048425f86090a8217a403e85cf0da619143088fcd113255cc85d464582422b44319cc192b4e2f8a2f6c69324410fc605286ab059a448426a4281824218241404121824247e492f81150c8e025422386071e1a1c5c010412182420fc401083670b5a23646e18d01017a300a090c12107e223646e380bd1a0904861f880210b5a2364604812111aa238c78e452d8a4205821f8c02106ce0fc400f85ad0a5a18cc69584350bda38349d488d511c640043ba46339a5a383c49c8d748a5b2f7c5328bec87e3007c2e783f1070e239c85e843506d217a429693a91e7633aa296c01f0822201c6b282d51a390fc601085ad1856384c05e8d3286cf3a040374231813e0d64a7582c6831f0d9c60a406f8aa22972010c02100de26e40c782312b16008c2f4899b097e0fc48b58d2487e32cd468b8dc11bc20d34832423180de26e40c78023046217a448c801e8463008403789b9031e008c4cd91f92b1606cc92f80fd0bd2007c2e5897f0a360f4c58e418f804201bc8fc81c724be275c0c98c4682130f4c2d5406f821201bc118818f19ca569c6b142319a4e382c9f38d6e831f277ca0f8d1680df04240378b3e821301bc084818f00460084a13942107ea55142de942f296e350400f85ed23ce1c944cf8772831f08c42a48921031e4e5c8f888d502ee238c1c3852517f22c720c7c18f124108c600f852d031f17b419441198dca2c32084c06f02320424a5b8de91662343c9f38d58821301bc0848022823301bc03e87a9031e008ca10942f084e007c08c96e12db6113a0c7c06f021104661e98b24821315242f4870f06521c3c03e8b1919f228fc6cf406f80de34940378d6d003e103470d90cb0b9e2892037c02100de068408487051a550426010801f0342042432296571c410426010806f003e04240c7801f111e0fc2084c02100de007c0848aa91a85042608480210c66107421f82311af61cc40d9811924ae064c4eb46339ab218cc6a74109804201bc00f810910fe0f4c67f487f80de007c6b683d31b9e44c46e04109804206840848d2b00de1c1600f887f0e09223e4cf838690ff595c5548d1e8e0b33b4671863319bd0426010806f003e0684084864507a6595c6e94645834235ca084c06f003e04241e9818f8c8a595c6e44109831e01be869891f088616ec4f0806f07ee0ddc084418f8b5635ec3198d64804321fc0c7807d0e0a17a401080228e0b063c43f8705003e223c46388b717ba1744ab988992949) (ReplayFast.packedGroup 6 0xb4e06780212266527416985cb0b9e27245548d6c8b9f359470487e7272d172e14289c91b390b4e067802122665274122829718c6255464383d30b95033e60880cf178230644e48bf0855b19145e040cf855a033c92f91f91372045c08a8647184602544888717183d033e5f886090f42033c61542ad855a2fec14285cf004255d4387833b1b0a1c2c60a42ad803e2f02127c4371be6172c9cb88db10562354208871306d20e4c41a83d5049e0b4c66183550559172e9038c0684274b141094565882624522a5c5f30a9514d61ab8b9082f309140bc452f8bf257f203ec01300f914b6218861289cf175cb1542198baa086225fd2c9000511b6216890a85cb527417243d182d21eba194c5ef16b10b1e2e7800285070a1469d411b85c2046a02ec37d00b9063e0f983d082d307cc41140bd8f262a1203fc5bb159101f600d89fc8043008408d80bd00fe52e403e8c450bde0a0c29788990f9e1f4415c8be280fb0ca416384e700fe09bc05080bd023652e40c7807d0f364c3c72a8adb02d23e0c1548c9086530b1c03f811b017a52e403e8bdb19e61e6c9878adb12450b1e27385ef00fe09bc05080bd2972046c1418d330f8a24dc5f1428382363472137c60914362b820c7c5d10b9a2f6a08dc2c7031e17bc137811b14f612fca0a8b38823702f43cd82c7031e01fc08d807d01424c3c2b28267086e248c142426f858e063c2f7826f050612fca0a4283831e09bc53d8b3884df0b1c0c7811b0142159421d8a7b1c25063e05e807f29721b4c0c7879b2f0630620c7c18f017a01fca5c826f2752253c46a426f817a01fca5c8c18831f01fc05e94b91855046e0c7941702362ccc163818f023617bc53d863d1671063e05e807f297230542e780bd02360b1c2f7807f29722b4429a846d0c2230ac44c90bd2e061c243cd8ff2823702f414180bd058e17bc03f802100fa046c1ac809f04de100c5d993a5036605dc0c785d104221f6c3e790b9113208a430880fd0a59063e03f80bd2972063a08dc11b065229ec6654329823601fc03e826712ae29ec6ce411b817a01fca5c811b17a1063e2e78c2b031e2fc208dc0bd00fe52e41638c2b02362fc2163c0bd00fe52e40108bc114f631f213ec053218e0092137d30f06b2027c5c382c717664e94039819b031607c489c8a210c5a09ba03fc07f1a4a01fc13e8329017a412c68e8d33131a33aa194c07f118a30a45f1427d916e01fe03f802104fa02f4194904b130633a4704432984fa1d0c03fc27d00fe2cfa13ec60f0bde02f42f2827d0b9601fc825832919d235c47094329817a412c2f7841d00fa24849cb88d511c62d1ca54872506522d04369934d0c8602943558615240e1d6c93a943307e1190ea90896315dd0ca62e585490652190c59c460f817a179403f802115be412c647941f18a5179603f80bd0bca1bac3078f391222008a307c5e5282e183c2f285cb0f791bae03e941717f51796307807f00fa2c5c20685e515a1183e03e802118c630a45e045e58b96060c118427d80fe09f2282c505041516be3988c748acb17bc105820902ee06ccb8c85ae8a672ecc9d281b302ee5c6a11ecdcd07aa333a118c5ef0f0a183a03fc0bd047a01fc03e85331f264c3c1ac809f058e4e941188a212e9e0b42299c07f017a08f4106802100fa279cb3b90bf0a661594206856d194a333c65b843705aa235c9cb456d87aa301a2b2c6d321763ffc8128293195514ce63182cf986e0f54633423d8b9e01fc05e802100fa182411e85330ada15942f790bf059e21545e8456d86b2027c5d993a5039606bc01f804502c62b3c16845658aca31941ea8c328a67481c53b96ff014244f2167c07d04a25b149798f78847b01f436990bb1fa901fe05e807f209617942f7823d00fe14cc36985cd017a01f49d486c922d6235447182cf1c2a386c48285ab1f26279c4b18cce859f4ea446e880f11aa1b2420686430a9238846b9843b05aa20d41b482cf1ba215b47c984f327fa334a2f2c02100fa2554643423d80fe02f4825807d004214cc631807f017a0a146d185ef00fa42ec2e6823d1b4e36bc20a916b11ba15242f284e9101e360c9fe8f931955190e9d488d524de21622b2cbc1261a320a299c9391c1a01f46ce8e090bde490c5bb832880ff02f429986430dd610f42b285ef0b9e1f546148e1b00fe38523eacc1f0bde4e5c50888de8dd717bc05e85cf0dd61e6c98787d510ab27ac30747d5980e10cc60f8369081a4e5c46a883505aa0f545e246eb881a17bc2e788571852183c42a8dcd1132070c37587cf0fa9215e6038c2b183e179461146438a6602f403e864308821e6c987845907ee215c2dcc73b23be16e41e481d31155215e3cd8285086e4c3c22085cf2ad60bfc7cb83b31b05190e29985ef0b9e01f46d3807f1b5d159639d879b23be16e4987805f03a60fdc45583c88a67008403e8c631782321c4818c82826305ac0f840bd826202f46864131826202f4010864318e111b62f7846c8263379c05ec1310aca02f42058533085a17bc29788a110920a442274533aa262be2297c5cd0c2214cc57f40bd817a215c43f852f0142481c084452f90fe21a442b80bd0aca04c41a4852f07a63a3c67d452f8b9a17bc2978611112e42e484c81b307be2ecc1948c9690ff01f40988cf690d3215c098807d19e621a405083d3240e)))) (q (q (ReplayFast.packedGroup 6 0x93e3238236846b05f40c08c0c8467152443e42318bd21832107d24d0936044e038815880b7044c2c9811300b610743c7936482271e3c0898977083a4ed402f930f049e0fec7c08f170f2216ac1ea8dae8227412c089845f293a2764b6a87970da6222c3048ded1a1a18ac6ef86c908e614ec82d4113911618240899133032e1b4c9d2835d2ad2099c3cb8d911a1a1b241288ff7067a355a089c797111636446f685490b9a17a426e811301da108c10d817703c71c4c95241138b9a044a0eec7131309063e2dd822082f316dc28a411389ba1c4c4ea8d0d11aa4eb2087c5e327fd033e96d8578816b239c47189408043008405a818f174227241d140b5804208c405a80cf133600840c784bf0bd60b1c5c18611112e238c9958bb0819f02d40f193b7021d02d6010818f16be063c0108b9b0042063c05a820f000a1014067860723f2111c78682c70bd612fc5c1842b1f8a0cec0bc8112819f00840c780b5019e1d2c010818f058e10142f48b830856044c7a840cf8042063c05a820f2d0e07740674231831e2d7a107c18f004202d401083d1031e17ac25f8e6916a9078e1ab8021031e043c6498d811742063c25f86d316ea599475e41dd804200a4002818f08c203b497b835502ee077410785bb03c603f4862823b236e110c840420f972e0f7c5b241dd97260f7c5b1417988c205e40b58207105e118421184951be20772103c6071601033e010818f016a00840c78ba1019e2ec411a8bb51705078e9218ba715462dfa087c021021e2a3c010818f07a217ac25f911c821f00841d140cf821e063c067410f831e2e6a067c3d3171d02d6014801f16b5008601080b506ae106c22a8427019e17442f581e3021e02844b3820902ee06cc11587e921721f3c44b820f05fe1842087c1e3016a00841ab841b0bd611542138609170a033c2e8853b1436184478d810f113203f4140828483c7008405a8357276e106c37694fd0bd6033c2e880bf040e259c2e581770c22078c44c42078c12172c29d8fce83c742f43e784172586085435f80c7252102fe5b78c52816b02d40f1800f019e02d405f85ef0ba2184444b889921721f3c11841e383c602d4119800f019e028405a80bf0bde17440108611112e226485c87cf217a582ca4290d702ee031c38496e30afe11e46fc82071b76157ca7481b313a628a2103c895040e1c6c0d98025232e08a407e80c4846702d405f80cf0ba210ec1194231a2e623c20f1c0bf0bde033c2e880b50c561ea43084117891a36ba05ac117016a02fa08dc38f0fd102d606780b50676046c216840926d5046e21685ef1692359205ac0cf0042146c05a82310236149402e89172929046e614852903c502d628d8521085a033c50d86cf0142096c05a83432eb502d6067842d0a4217bc2e8811b024a0a141ef85cf0169096e355968b09ae448c3399120816b10b420485ef0ba255cc1c186132bbe1fa441a822d0d6202d43d5882106a108c62f780cf0ba208c412d861084df2d7463687228463225c44c90b90f9e426484d81b302ee398a08bc231017e10b4067826f022e096e50d80a10a4210b406780210d9e096cbad83df06860a1212dcab5093e443412d848284df033c2f785d10c22225c44c90b90f9e426484d81b302ee398c06785d10bde184444c87cf2db2031c84d88972172422c19d96b901fa182429d815d013e09bc8b9828484df10240c183df070233441698ca0846302fc13780a1085a033c204823084df286c13745258a4a14a46ca451b8bde033c2e8887084df17bc06785d12116184419d8897113242e43e79099213606cc0bb8e630c15045e19d86ce817f02fc638851b017e2364010801f06aa330c1ea8dba817f146c2f2826f014202fc31e925f23f226e46c08115022e14d4a16804712cd18f646c801f019e102419d97050c96113c0c1884111c635b49958e1a817f0cec05f85eb0c7902fe46c80be8c7b0d9c05080cf0ba20084b72864b0a4205dc10181cd038e50b414c847913ae056a319c41f24f9184e3ed88d52cd6426a1c1c381070625d2305c0210f9e42f4ad9909b21ae453ca81451b8c16146c63885e58bd6033c2e8802118a610ac63e85250c665b9444c83430f9e30dcb6c909b018e05dc33289eb18c5146e067802124be47e44dc8115022e071c3238299012a17942f591f90366497c07e87170ba2379c6f9851b1bd9179604a81630c12179429d460b819e182c63885d118a62dbc64785cb259d182e13780a1221618f446c800f019e17442f58d570c16225c47186128c7b02842f2c5e5019e22643e7909b02ee259a309c8b11bf1183e6a08d59086236f22f2c5eb019e174401086110a4205840b1811501d625aa17fc0c70a42058a118c5d104622adc17f45cf91aa237c85c90a5045a40a442245cb8a4a31f2119c00f0466153e3728d568a6b191ca3941e39aba27246fd410f83c63c6a085c511021e042c41c87b10b161be42a7426b84d637a2190c7391c8a4992169c43906410916bb78dfc819f008430480cf06ae0b4c14b80ed04890b4e01080cf08360d5c9db94fd17822fc4615898d183109160b182450a75093e1ab8625223e0ff4809424586ae0a5c0768159293a2e14519929104120ff46f8806d0a6a44e4b4540cf8042033c14b824501da5274211821b226605dc1698c711bda355c6c88911049d) (q (ReplayFast.packedGroup 6 0x318c0e6c9351b0506fe01385e127e200841a681bf296607343c78b17283e33da0dfc34d004e4fc4010838103a606fc13e8c571462316a13ecaab126a35f20e9c381069a009c9f8802103a61e4c555941f1879074e9f88cf1107e36220dfc381069a10e42f980270bc24fc40108423052a44d454c913301ce087c00a81d32192031c13e81770f82082487b8069079a1c941698c5718b6317462c87930bb211cc2988773037e239a169c1031556362c6c482d31b0d0e0601393f100422c5a1a6c02721c64fc40108dae804f00140108339004e0bfa19cc0051b5509ae002802680a717d4abf402180a6008499e884f04d60ce41c081971aa20f4c6a2433984d600842f08053267a52cc871878f272e36a446a426b84d6014c010933d021109ae0298021109e09ac1c081971bd909ae01085e100a652cc3c7834d0b0a0ce4427939711aa238c68686ed05220d84369826b27ce1b24598811920990e0e1fa95448703178430088bb1352087a1a6c053039a0082183c005060e375a1a0c34105aa3cfa010c00500a60084225834d06d723d45a1434dab160422010c00500a608341a682ff11ea06c4a5c878f0042301c100838711ce42f49cb826c869b00148258df4839b492414a913501ce14fc00a81cd10c50ce68fc81c7088e497c2f086012b1e54ac9ff863e860f277c6e242cf800a335a118c5f32739014e118805318a50a163c98c8e80a7014c142834704620a04871844b07be0f4c1678361023e2dbc37685a8859f0a5461b90c918cd0a161188ade8503001464542318462014c899844b06c20a447cf42318822014c14082850462438c16787931af50b3e208805305020a14118842d07a656d4225834f052232942d590c9052908c621685f50896040c1a38231018e44d4b484285858e014c14085f508220a12140c05305020c1c1678b0c860f1e4c5a342cf85022ac459f4281800a438c5a14231820655fc1a38a97042f1e3c541412b8baa1c4c27684ef10f628ba029c05318a6014c10b83070bea04ac20e94b927b235ec6b685490f3e017c52b85ab2792070c39595370fd21facbaa87b50a1e1662095cd5700a7085c1838053025652e41188c4519060d0416a871318a231f2118c41d11961e7c1a9805f059d04ae6388053842e0c1c0818437025610749ec879f00be014c2d583692a6e1fa4a9789351a65014e20e805f1026061c0bb92f127b252e421b81030bea0b84073934b0946014c10481b3045e1fa42d58231126a386a118c369217a21dc41484110a921c4c2ea9755145e15ac1c984eb07aa11d2095c21702060c1c871823105220d8414093ff1a1a1b4c0958de685030a446868ded05aa1c4c6288de6846344cc6fc8ded1bce1754777421795be2c341838411165e10749ec879f00be085c5a3811905020b5441e8b22842f107402f8813030e4f6497894b90bea039c59f934b0a92014c10481b30672085c1184339842e2cea183c005191600146bb8005060e52e46fa430785fe09b40028437020617d40d8878f0a924e5c46a90b9045e06cc102817723e10bfe0028b4285a711cc78842c7800a35da142c00503621e3cabf4281926a2bd2136c0051c3108060028e22839f00146fa412b8d92564c7844021839e434c2dd910f04020822002c005004204aa133c3e11581096e59f834d1a4909463c793bc8303060460f4231926a2c72114d1451832034c68e416987ae2c8a02ac13f00aa08a2002c0050255017603381e880b74764793821c802f108c184830104da086c3188394801f10fc96c4005802e1e3c987800500b6003c02e8306800b0df402d8f8102d2005c3c780051c0e02c41ab8adb0da642fc7208f5f02ae05446bf4169801e272c02dc01708823ce4007878f20964c3c05893cb06760d5c6118d731c1a34ac16a864121760b542b2825119a5005e3cb801680531c24a4140178f1e182422e800f13c6355c6ed853d075d003e02d800f002e05a454f401f98c633dc3b78caa801f016c0078017003e1e3c19b81690f1e477c36c86fd16be2e0c5ba82d5145610dc8b9811106761fb4ae788190671007e00f80170052016c1de401f801e005c3c7930f003e2e3c1f18cb6803f0f5c1ea8b66802f1e4402d8017001e1e3c00f805f261e0fdc44093bd060e2bc438a8f81141610f45c285e91a66094412d81b3078e45e47bc401f802e1e3c007930f04620a1400f878f01620d5c987805b1f021c5457883071dae400c2a684370ba2070ca7488332a761fb43f5872b10321ed46998a4f0a5908c67c083d50a99005e00784410f1e4c3c22c83f70b72003c3c7823108824f2c987805b0502005c6a5828507aa329200bc78f0882116420180b106ae0cec9e5930f03e6099c21b82c71b0628b467b81c329d20b543f487eb0f9e201c3da83ad06d60ec4a60810d002d0b1e9828437058e26246e342c7886e0da4a74952f0fd10a065fd856d17a1099e3c784412796318c9878c3708b20fdc1ea85b918cd08c62c2860924be02c408a814b08ad07f63c388c6801f1e3c304845d001e477c36c81fd075e1e5c6ab8a6b1115003e11883af0502070c02d82670ba210cca9d8797001d08c6304845d24be47e40d9860908ba1e3c07d86d9291a1c9402d82670ba203f43cb800f04610a06304965d08b9099e3cb8c1084b710dc1158bfd2e35022604482350971) (ReplayFast.packedGroup 6 0x3c041508efc893f1aac24b81251f6e1e646dd8c071b8e140c20b86d9227628d463340d7893e2f0c06b8bca893f034c06a8c94892f125c24f8fb707b2352a24fc8bd092e1aac06485211f6e0f646038dc7020e2a0224bc1250f321aac6658ca5020e125c1f58f9501f62f4401186d9081223da24bcca5020e0324092844b06c656ea24ac3f5251d11d61fe82d90a2d101e2f885492ea50c1e00283071a910ca6355853e856f198c22642778bc2532a11ec79d0c4504ae2ee812a83fb00146fa81e3800a062c0bd81e3184e387464580051b560f4c6ea823d000a036c0fe8005088a1cec6d58d7722e61c143f4878f0f9e4f148ef91e32aba5214b0585c124d21a1406381770af6125418b804907ee0adc1e4423d800a36acb4480051a5e102c39d84451aee10b40889173067e0b5413b41fd800a36ac1198e1883c7062c0bd80051b560014ac59688831700140c5817b184e36ac22e8c291c31062e002817b01b6062c3d0845d18de3eaa0c5c005274a2ecc0bb81b30336062c646828106525c6a0c5c5dd0315066e0028c268317001420493a5013e2ecc0bb818b0336275c3238159018e039410a87e511c2388c002879317324b0a0bdc1171f6e227408b840702f64eac2ef85c903fa13740f1417b8f32188c29c93ab0bbe3edc22391f9291a03eca8d81c70e0618bc35d8401084a05ec72e8b5c83c7321c6418c630be215240c181e283fb101c08b87992756177c7db822503fa11d426e823c88eb369c1e98dd0847b17e4112823d08ea3f74b42965c88eb15246c19755120108f611e8da2880f045c3cc93ab0bbe188c29c848d18462fec60c8c15183e11cc243871320a6530c83943d1961e368a08bc3bd07a211d42038e211b5e045c64788d92e0a37646bd8e1306d20cfc16a80df0d92202a23ac3bd07a211d43c98a7b1c1911d62018793092e1e4c23a8c531aca23644f98d4a88eb1e4c21782e1067e0b5444d8b6b08e9125e63188d91b0627cc6ce44038be610bc2ee87931df242e4471964928be52a49e9858b0ddd0f46615840307a22f02201c79313ea2fc21dec3bd080634ac6b98e210f26369c3828c8702f60f7c669448d9c76126c9268c7888f35864b24417b917223649d28355176605ec0e381af2f021b74b5844338812318c2ee8243258507f69d281fd176510162398fb088070ef420184051b5e23641e98dd882f7180445c88d9274a0d545d9816b03360a640bd440591b210143c98475086623641e98d0488eb2364230c3d31b8d10ce46c97050866115e1e98d4a8867180421986e52656239c47590bd0f6e4e5c4e383df198e0e3466744338c0222e446c93a5013e0d545d9816b053224ac0b180fd0a422942202c5f30c0236746c18d3d0bba1b9426e8b4f158a365c1c68da288070ef42018c8f022f10b42fa8533022d100e1de8793080610146298411ad5e4caa202c5f3085e14ccab983df108625c4652440398c6001e6ce8d3d0f2628b4204800705ee32acb05817727490ef61de83d191b232145fd43bd98460ef45e043c78f2630aa1decc1917e230ac3c98c2b070717642fa82f989ba4cac47388eb11da209c3db87ef05f10d262ee80df27521b2426e88dd11be217485285011d1a085217cc5f318c21b94088851e8257060c2a4939711aa237c41c90a502564c5a14acd1d1a2a34146128cea84fb06fc2f08021004647a40d88b170a7e087c12dc3d31645087e90384c52dfd06fe0028b430363008401181b10bfa178430f878f002e009c6f395a71a1906c60028027002e00840118d0b1b1e37940d88deb032e0d2430a8295043e0be20d8c6c92b4a28ba013c0210046009c2f080170362509c1c194208363005c0108023004e17f42f0861f0f1e47a4871853f04b606c40df425b802e008401195b727fe49b423c87ad0ae506fe622954318f906c6205842d12f656ac227825b1a6625bc67b4027802e008401183af13720b4c3c7827d0362009cadb41b1837e10b40d843af800a23d20d8c005075d009e002870903622e643c781bf004e1d8a1d8d2130e450ebe0139591217221044e08cf5272e348a181cd53060641e4259905e860712dc4d84295800a342ca578d8e84fb0014a3e421f800a342cb0d8b2c802f0084011821f1512001413e80210046087c1d8967715662a3421183bd08a2005c1d78295221e16f42dd830303aa2b341044303a32e2abc200831b0b421c04a32875a852b2acc07383030e060a521d7c0210046087c5598a8d296e0ebc43743bd800a087c0108023076242fc5598f39151a108c51983fd078e15141de80e7134631043be86ed052a08243a8806b2eca3c146af43c795662a3443783c701ce4d9c94843b18042008c10f8ab307610f1e5468423156628cc43783fd17dd0ef69b4929087632a34a5b8c4f004a0ebe08f8a5e874736f466283d51b250a56620802510de169c10484970939087e0108023043e1ce454c836b0bc247a414a8013002a21bc29f436b800a0daa10fc02100462a6c08f802100462a642118a5f1882169ca098e67043e0e8c0358a990042008c52f8bba8747064c0c38990872b3d7c65d43818dfe161c829434da2460b3217cd4c929a60be2169c005036109f60d882fe83a7001469741bf800a310cad38c7a804f573446a4021804e4fc40108d3d004e4fc401081bf109e10749f0843d069a))) (q (ReplayFast.packedGroup 6 0xe664ae88f8804f0ce40038c6304461e3c0138da30baa4cf46c185850a921e646d785f30e560e1c7ed88e711d2441441387b5148a3f5a1c2c3990447009c6d1800718c6088c6c894b71b4e152419c94bb087e014c58b81a117f6175431185211b3a03541c280fb1b5e17cc9f0841b2176284a1c2c0fd0db217c426e88b32d45088e19c800718c6014c58b81a117f6088c6d389b91b5e34f43c984be84470ce40038c6300a62c5c0d08bfb004e368c2ea8d9d2baa0f443ed41a1909e06c2013c00718c60ce4013970880a70ce40038c630c02014c6d180272625014e19c800718c618040298bfb03420fa2029c5d500a636442058339000e318c99e8d831a7a10c410681e31372509c6d780fd0bee1e4c3728d9d26561374473931b0f9e42f441395f114ea435a029c6d50671001e00f8bfb039a36442168409070a1e3c0038da70bc6368c2f28b8904462c5c0298d3c8bcb17d40dc8a188bc70ce41c281cd0f3236bc00f80071b4e17d43c78d91085a2fec516855d004e2e240dc949123da1fa43f790bd11da4b0c86b939d0d5e1bcc32a88728ba34ee46d14385870a2c5c0e68d91003e2fec2e887e90f9e57546ce45d1870a2c5c0e695911b21173e3c98432870b07346c8842d003e2fec19c83851712173c6d385f5037252443f487ed0fd61f3c3db87b52c6a368c2ef86230c3e14e42ff8d971b3a36bc24389c70b2e1db47ee45cf97122fec19c93b91b4617360d58ec4870b07346c8801f17f60ce40f193b91b46188c6ce85390bf2365c23985cd12c2173c8f087f10709173e2b08fb129863f622e6c7db21720e168b98d3c839b0ce40e686d5162d001600283848b970014b5045b9800a322206dc00501b5000e00280028b6f00145cc45a9800a2dca2ccc0051641164e0028b0a8b1f00145c0458b800a2a922c3c005166d14de00285368af300146a44573800a375a2b6c005167915ae0028d6a8acb001470e455f800a33d22a6c0051b3515160028b148a7b00146d6453b800a2eba296c005175914a60028afc8a4b0014681451f800a346a28dc0051a45145e0028ca28a2b001466c4501800a3322275c00515d912e60028abe892f0014708433d800a3752121c005168908f60028e02839b00146d581cd1b5e007c5fd824319ee3ab419d8d3d020600146d58d9d01aa2854290823c8487007c5fd85dd281e1f8442e94c91b39073621d801f17f6547c3f487cf0572367200fc005048636ac2f09315067a36bc6d3801f039a1e4c6c841cd867a36bc6d38243083a073200fc243067a36bcb0b8d83003e4efc6c842438732364400fc33d1b5e090c0028dab092e36443cf80051b56125c6c882e70bc24bdc19e8daf044a188469e85fd02221b946d393c9003e3e4c6c1449f800a58b46d544979a7a00146d585e125ee33dc19e898b1b5d0cf60028dab27b236442ff833d171217843cc9313262a36746d189bd1b4d0cf60028dab092e0cf46d380051b56178401092f703424d4c6c886d321761e4c7f4433d800a36ac2f085fd0c3e12ec19e4497a1c636ba0e6c05f039a34f2219c43b0bf620ec47387e9295208ac3928964800f00146d585fd17f61e3c6c887991b5e001c6d185df0aa252d4447400797f610240038b89294e0bdc69e4007800e090e58b8aab1a79001e0038bfa844706841cc849e834300146d581a118c61e7c19e41a1800a36ac2f080271b460a8c45c81a11b2e281424d8da71b3a11cc2439052804f009c24b85ad29720cf46314027800a15740f9878f1b5628b458b84b918c6009c01185f500422fec1cc8d91085a10243cc84331b5e17743dd82432c7a1ca439390d704464f4a1ccc0050f3e36aa013c0050972318c6d585df0aba07cc3c78a2d0bfa15440138d910f3a52e46d78bfb127e17742fd843b101a52d43f487db0d8208aa013c0050aa236ac2fe84b918c62c5c2ef855d03e61e3c225842d004e2fec20487991b5e17742fd839889732c5c3c784eb296e241c6c884b917f513ae0028dab004600845fd84eb09db1e7c6c844eb962e1e3c25c44bf9226367225ccd9d122634f224bc0051b56177c24b8c630546467403782e7093f078c6c84497800a36ac3cf80051b56177c2fc855d17f607cc3c78d9103c610b420485fd0aa21e646d785dd0733090ca5a87db04e90cf619e80051b5606c458b433d800a36ac2f087991b5e36443c792f719ee27d469e43158f2637b217acddf05431e4c70240b981720514b4f41b18bc243840d8428786aa296a0bcc5f10eee23a447587b50f6e05e42c7413b8bb6035409d401985ea1aac3cc828714e644ec1b180fb24d2546c35d844707d60a842ff86232626497c0f084cf257e565410581af07320c549a6801885eb1aac53982a115dd0a1e1508fb70d461aac1438a731f6e0bd45868aef15be3edc08f8b2304e612e41b1833d02223bda19ec343165d0bd6369835f269a2c345918aef04e6405419e8afe8543125c09286ab0f32127c1508f9501f6008c36c913b1aae379c08385f1152221ac40e8cc3068a273a150c2a118a60a8424f8497024a355c2818f390db2008c6b281050bea0bd4a9b42a1893e125c7db86a30d561a9c14382a10206049408f84bf1996330c29384dd0a061b6429744bf824a0d141398ef706c60d7c25cc44126e90a86092879918e230dc281975104e648bc3a7811f14ae) (q (ReplayFast.packedGroup 6 0x3434216801f17c634ac2fa853287a30d74132c01f17c634ac0e986d515fe09945ba91a91196148419d8ceb077f17d4ad1839994ce1fa403c87cf2efe082a132c265086e33aa132c1d3003e0d040038d2b037207cc5f1879f0bea0894b8d85e502ee34943fa871f03d60e943af92e705f9007e69581d3077e34343cf841d0732017c5ba8d0504ca34941eb845f003d0efe69583bf00422dd40e983d11a663edc3d343d1885a52443f587b50fd206e42fa83d11a4a15242c887932eaa143c8f643d187b60f842d591b5003d0efe0e985e11a564eac69983bf0c460e6429c8b751a2a06e42438f571c763ef21dfc78f0f290e660e98d2b00421b5468685e1275634cc311861f0a72170468e810f1a2a349450284730f26419a14ac2951a6509960e9879f083a4f6402f8d3304ca34121c2c5490f260f842a5800713fe16aa1a0cbe302fa0c1c0e98c450682177c9d58d33087617ec1c28d2b03725c6a1c2c5df275634cc9dc878f08650d065f1817d06fa07cc0d58f368673399c26291e8860f2f8c0be837d03e63cdc0d581d3135a0f8468642fb8f3e403a141c1450a09094e9c08c390515090e20993b305f508862e590ec843703fc163418f80422a24011412fa62a2d02093ce4f1d4a049c77340ff86b20d4c19d80ff19d62c3409794bb000a03f45f885dd1126149c6b2412f8a0635ec5868c53100a59f43f487cf29c22fc497880c712a2204207fc12f1af61944b258d4b06a60d640c7812f1af6270c2208ceb161a2fc4069865129c21f6c85c95c118a6563c07f8ea4831f4f64376412f8ed61bb207fc35319d61b246b240ef9a661b2470940e7999a31f2071c8a717c500460dc81bb18cd0016002884f0022216c06d89d0802308840028f39109e038c21f8005002252dc001942f0ae60f5c29e90ff07ba1452071c84f0b6e1b4c092854106723f32008c011109e0b1a008c76b024a001439680fd087e181411c88f3285e52dc427841d0bee1b9495f958f043646dc22a845906761e3c1838a3904a6277c139851f21fe04ba002c43f109e0044011802101c6039c07f95272a56181c077858f097214ec00283410b5103be07180110046213c14180ef0b32164c3728ca70ada117c1eb854481df0a0c21f80110046008407180ff2a4e54ac2f381b3109e03bc3c78243031e15e2121c0ef0f1e0a0c07380e30022008c42786e5283e14941eb8ca70abe117c1214283909e10fc00880230042038c07f95272a56181c1004243a83e146a0c7c72b07ae0e1c14188e908be1ed4875856a81df213c16940e781c600440118021087e1074073908101de063c11c40e78022008c010800301c610fc427841d08aa0d4c07f952701ce16641ee84ea81cf213c20e80e702d60e641c2818e81cf039c96f4221909e0bfa097c50113be145a071c0e301ff0044427843f0472107492b85bb2a8a443caca838505fd038e0088023004210fc427841d03b2077c07180ff24be16ec8879259007e268c32480bb29e610041df91b7078211540978ed1058a3bb425186ed0b961b4c16e8a530d3213042db8fe71e52425481986a120d104be0ef80e301fe16ec88781d913461b4c0ec81df109e038c07f85bb221e268c2db801101c6213c72785411dce3f3409782fe81c707640ef884f01c64b7c4d185b7033f1b4c7ea40e3883a10fc22a88c103be1f1c00880230042213c1108a0f0b060b3c0cf91b7008a038c35b83bf1c81038e4608221109e00440ec81df141e0b3c011802101c61f1c12182fe833f077c0ec819f0f45090e001826b22be01841f1854c8443213c008802303be1f1c460841d04421724071843f08b21e3c4cd86d30b6e3a947e68339048614a42c3856d0be610542a484e881c7004442785408023107400883d1090208842dd80ff029e4cfa008c011093e495a008c01101c603a4861884f0c8e127c07f925f0b7649640b5959d097e05544e844bf8dda172c2db86d31515127e008814713a1004621f841d043608842dd80ff0472045400881932101120621f884f083a247c1e8821b044216ec86980ff0472045412686750072036c0b143d1883a03a4071894312190c1e1838598873310fc07f80110471039e09280e7087e18ec92c4385887e268c7868607067204942a086ed0b963f3a19cc527092d09867df850b1dc9088e1308556809703ac02541ef9be2474209dd173058d03ee266803d0901014e1da86f30cf21cbc00088cd10062772013c5ff234a1872003c339000e318c300813b1b4e009c2ef89ad1b22014c58b919d1a7a4c4c9d585391b3a1e3c6d786e51b2e219c995405380a634f419c8027000e318c30093251b22102c989878f1f6e0e646d740278276369c6d180fb1b5e17cc2a480271712001c631833903de213c6c887930a96360c2218995237a108c07e8cf7142e34f20f7cda3004e2e242e68bfa81f7001c63183390f3203ec2238027171218048fc8f0d2c7e05ac0f78ec517f507be30085e1129a460445d413b8672088c2e8855d004e0f445fd893f03560e146c88339000e318ca5d80fd0446009c5c4935303de2c5c6ce80b1067604ea1c2c007070a318a029c0531b050f46111849e870b009c5c4942f227d088e0038c63067250bc6c184ed00a7009c1ed8b88804f001c631833900a62c5c0d0893f04461e3c1c28d91004e369c4dc8daf1a7a) (ReplayFast.packedGroup 6 0xa417f879f02322b040978ad1040a05dcb0587db2172015a0b4c2ff00521e7c08c8ac10bea04bc568810d167e59a42a487e529162ce2097c5e1004204ba014c19515a205a45a38b2f0f2600a20cacb2f02322b04086837d04f905a659782ff02d2043208cc10d02320f8459741699f6e096a08cc10d05fe04645a383d70655046608c8b41021a10ec0b48ad10bba5c5a0b4c10d05fe0f5c5918165883a119208cc10d02d2046459782ff0bfa04341be843d02ca2d1c2fd843b032a1e3c3a083e90eba1d64568865f02fa5c6c0d991f70761065617f8119165e1e7c17f85fd021a1d041f4875915a21c24b3041658f3a45da08cc3e1021b001c17f8119165e102c0b293f115a217740de80290f262d1c02b87e90f9e52140ca8b410bea068c3ac875f0e6e043400c8a6e821b0bfc003816502324fc456881bd165e102c2ee80290f262d1c7db8b2300ae1fa43e79485032a2d0444885f503461d64392821102ee1fbc0f9842d12362c3416f8aff05aa24944198807021a16c20d1d0bd0e121c7c3b48b3f0a925d542778b38832b0bfc0b293f115a2177408c8b2f081600a43c98b4700ae1fa43e7821102ee06f44a5940129065cbc58686d907f60fd438e80190d0a0e7c356825914762bfa0b2c119165e0bfc0b28fb7168e1e4c4f88b0c82cb2c8c560811907b62cba08cc1a305fe1e7c20c805f27da2c8c5a38b0d023224d45a0411985fe1e7c08c93cb07fa0fec4658419044a4c542df8165041619b41cf82bf00764a24ba68c4082cb0bfc08c81d527e22b442ee8417161a06cc11281771572059410a81950fb5059617f879f262a16fc9e583fd018e5d3208ccac103660bfc3cf8225077204640b28b47168207acb24843d132e26ec3fa87e9276a1c2459f887709ce2b420d1c3b9168e10ec2fd82ff0f3e070456082d72c9205943f58b410f6a0bf456893b5102610f40d1848f16450bf6b8d817702fe2cfc38f83a50afe1d643af82fd0cde1334343844c85af06dc0dc8b23121e2d020e0c3b9168e10ec2fd82ff0f3e106402f93f116462b4410281772e3622440f68b3882331c941dc8b47087617ec0d996490fde23b408c877682cb0ee45a396490fd21f3c21d85fb05fe1e7c2fe83e915a25c6ca538177167e02ce38f971c80af45cc58640298bba105c48d842d05ae070422784a126fe210442186552172238c3e794852c1600b40148b470bf61dcc9e9964928be19ec37986af00ae05940598946805310b420b82d70382113c42090b9037a0bfc0148b4129d20cae7db8b228053177401484a085af112c0de82ff18522cfc2018b470bfe4f1412d41c18bba105c00381c10f9e42f4a42960b21ae1d9c06382f102ee1c2435f8aff2a6a2c341a18aee838310b40de82ff0fd217e411582d7168e07047db889085af112c21941c183660bfc8bb8b2307660edc39c875d206a169c00c913c837b0bfc0de8799168d06f63c785dd082e0bfc48d843b0f3e2cbc2018b3f1852001c219844f26fe210442182652172238c3e78b232c92517c9e994852c1606f40e0893b07de02cc357802d06560b5a219c403167e30a4003829106760e3c6028b0c88072cbc21d85fb0bba0bfc48d85df0b9e2d0421980072d5e1dcc9e9872708060b8422084550fb62354b35970e88ab291c5864441ad5e1dcc33d85dd082e3df4227937f0e22210c35787a50f9e203445a94850a8e1b2c27788268807100c57f443385fe2cbc2e78b412c2e2c8c13286e3067610cc56094e50fd242e41c7885315fd10ce1b886330521073602f843d277a0fdc20d9217039a4c3400f41ed8bfa4d4c1f48ad1119607b45778b0d0bfa187c2de83ab04e619fc7c641ed8676189407f8aff269a1a320a1d66907ae1f843e6855d041a0df40f680d50006232c8d4833b0a42050c03c8209041605ac0d7803f1d4107b61ea966907ae0f4c3ed90b90bae07b4465833b1996189407f801f0862034c16a810083db000c1698ccb1bce52dc79c80b118fa384c5cf80fe82f31cac0bc413386e2110c20f81332ada4b7438c863503da53ea0fed25f022a25244dc8199032607f2202c8b9022a053c0a5924915d205ea1f8d42714ba053c2de919c86cf16b41b3976f02f50f4645c90e324be05ec08a814d15d10e36b4e8ddc86f718041c643418f324c4a14ad3f10fb109961b8884109f2210a00fc1d3003e311430082651f6e4cf42218d3316ea0a54686842f06821e4c4ff8be3047633ac1bd8d1c8683074c99e8b75052a3434183c3e1000d0a560e9879f000a403c183800684cb341400f8c4503a609945f180051a1a0f4c00393f107b62dd2132c1d3003e31141328d0d29761e7c36a862301fa2bfc2908d1d01aa4f7c50a42659a0a007c6228d2b03a609943ed88e3052a1e3c3cc83871a650a5668281d30c024c4c6928d1d07a6001c1ed8b7507b2326414a8d152daa101214ac6012626572c43a86ab014a1c742418bd307e1099600f8c451a563474b058177041a34140e98601057229541328d2502fe2dd49d283d9193109960e985df0dae4eac29c8294803f34ac0e985f5003e2f8c1328d0d085a0f445ba81b92de60d043f480070f9e58d469285dd2e36177c38f81770afa151c41384dd1a390f461328d0d07a210cc64c8ceb06863e7a219c3d104ca10cc57f822519d60a44b1743d184ca0f441b0843384ca))))) (q (q (q (ReplayFast.packedGroup 6 0x52c0d1815701420d5c14b81510382081404a822120ee310436381c90432078c08c42218b7e21b210cc475233a3694323411983da176408c8dde83db31ac6f48d4f1bc624d46d94119823231c20e6ce6723d1070e0e08205061e0c140a58151012a0d5c0e685bf20ee1b1c32381c2839b0c3c18281a3029605440ab8357233a18742e190770d8e070e0e481712dd507060d18157117906f60d1815727f1068e0a5835506ae036c0c1878f08ba55a445f925f039e0f64b2e418381b60d541ab833b03061bd419e81cf032b0f6416741838502073caba82c682870b6407280c509c640c2076c19b02862e1485a835701da301c1fe90f103030f7416741439e72080405985d90b6e074c20a82208167125c0808de70302384c0a184190166383407f8c7d0f3e017c6e389351ac903fe0a181011bce0bec24b40b3828604046f3849701660bec63e40b38302384c0c18dc7086a125c2fe81430202379c07f80030bf606dc3cf83e91832287c059971a8307050c0c08e130202379c07f8003092e50bc63e843b0bf61e7c0b28741183211a43ac81b30e3e5c6c0bf8e088287125c07f8003028604046f381b32e4a31f40dc8e0d0bfa06dc6e381830e821d7441b8e6728261d6432f90e4830704046f3879f092d050e0808de7092e1e7c0c08e13028631f42fd843b000e04046f380ff00060dbc60c841d0202379c07f800307ae017c6e34143800e04046f384970306125c0808de7000a306430080ff000627bc3ef8879264a382410c81431c1a50bc6e34183a6a600a20c0c49701fe000c0c0800707ae3edc6e3418182020ee46f340b382ee02cc704416987ae001a080c1011c26359437281678dda3f5a097c83b1085040607f8003092e3edc3bd40ff892e059c0808de701fe001c9f88c19025e371c21483d919964e940cc81691c2623ec63e85f90a6505a624b80ff000e4fc460c812f02ce04046e38de707b2332c9d281772c161f6c47187932c8a0e1c63e86f11c1904be07f800702ce040424b93f102d204ba0b3c0ff02ce001a080c029092e379c08081a31b8d040624b80ff000e00a40808e0d1bce0f64665818318fa06046b28e13068e0e6a0c1c49701fe001c9f88c1907b2332c21485dd081253a42fa81c30fd25c6c3e790bd02ee503ca428d1d018e096416f96b329bd06063cc84470c4614fc1f98615063a572a080cde7092e17f401481011c261e64b9780190a7e0c842de93708203125c07f800727e230640b48dc707b2332c21485dd0f26556c68e82590202065463e4101a842579cbb696de81ff0df40c084971bce03fc2fe879f0daa12ec9928029183238240a181bc81ff125c6f3837d1c1a060c6e3933d087a31f48d488cb0daa4f847db81650a420cec014841b1c2630641df8d1d0da603dc21d85dd01fe034c752810115b60ba474a41839c1a070463e800518321774207843f06d2125c46586d5135a4f840148e090836060c3898d1d01a608543ed87df0fca20ac470839307aa4fbc1748ccb264603fa0e0c4972352232c36a8521067600a40108c1907aa332c1df80fe8303001c0e681c118320f4c0c08dc6839b125c014846103474cf40d18c7c8383112c003820d03c60f4c0dec1691b8d068e24b8fb71c2606565558d64825f30646f38409092e3edc709933d18fa17ec21d81e30f260994299812f089d06060b48e0d092e4cf463e8fb71c2605940108de726da34744c58d6482d3125c0eb87412dfe399c90391e9098a3a3a0b3c49727e230649f688cb0f3e46a436a8e130676403c290802918fa35942fd8399173d04be66583431ac904666dd8df31bda070c2a485f909ba4894203410d8bfe0ff416d87c325ad036624c93350d1e0c32066c409085a08ac3f4895b0415015e9f8800280670604003402985fe015c3c7862305fe00a456f8033165e015c3c98b470f1e2ce47ca8b410c024c4c59f854924be03f4223878b0db214842f884dd2eaa162202bc033165e00a456f80cd000e015c5a0942f04b5015e0198b2f019a001c02b8ad10042099a02bc2ff00ae210c85e80cd000e4e5c59f85df0f9e2104471802915be18044f7827515822d0499e8b2306820e1c5a340cd80ae210c85e87cf1082238c0868aff02322b442ee94852c16435c96180d9019a0bac32a8aa10d862104471884300662cbc205802915be0bfc586836108564cac4038b4702ce1bdc7db8799177e2c8c120901682330bfc0148adf052a3e445a3410d883e015c42190bd0f9e00cc597810d15a2582c86b950502ee1c2459182df175104360148adf05fe27fc9f88b2307b62b0202bc033165e102c17f802915be180402b8b471f6e111c591842907a60f64227800715de0cec14a8ad10522563c32c405780662cbc17f86e30676015c59183db07a62b0400393f115a22c346aa829080af00cc59786e300522b7c17f933d15820f841f2800715de04cc148403380522b7c17f843f0066288c003403380522b7c0028ad1087e0bfc9f089ad08362cfc57f930d167100a608c8ac105fe00a43cf812f15a200cc9dc8b3f167207b40e68b2280670bfc08c8ac100521e7c0978ad1021a2d0401985df16722cfc0e69685164500ce5a085f505fe046456080290f3e04bc56888cb067646a49d5861f168e170421d816900ae06ccb8d8177041615ec033928d0c4a03fc0198afe80af) (q (ReplayFast.packedGroup 6 0x6f41ab81c107ca07d20e0c12b00921b641aa85ff0f322c041868a730786188c0ab8e5d2c2504ae024835502561b64757816c825701241aa812b0bbe4eac0b6412b86aa01240b680490db206f49b6835506ae17fc580894b025505b6bac8ca482cf0184059404d89e202ca024c0491f62059c45e8fd70a72059c6c0881f02ae0d540b681c1009a0ac4663404d903e0d5490f814f02aa055c7128e2b009a13dc727830b28de395c66341c1896a392a0b6d21f1fa501366ad811118e501269b6804b0382013402486d724ea4b048c881ab02da07b20fac54f1bf101260fa86510bfa17fc02681c1009206f49b682131fae02fcb0390008427011c02581eb195209348e9857702b6107c1b88309074107d632885fd0bfe013402481bd02964ba4bae8fd7017e40040dc8ecf0a263d4a0e1c5bd253101360e086230f320d540e1878f009206f41ab833b009a0f8c003404d9986013465241c383860704ad081f50e3e389a0fac03d234a18742e0857d1c4d070e73e81bc838314e48a7815502ae06f49b6804b0382036493a80470f824bb42b8847f0bbe18bc330875f0c2e0fb418d841f0b8e069c00d84e4838314e48a7815502ae06f49b6804b0386239423e847f0bbe19ac0e0861f0b8215f4a28896d03db107c1d041c188fa177c472914f0c2e39f42b891d307da1ba2024c04b0c0201240aa814f0a7246f411b91bf229e0ff40c18443042623942ef908101cb15444524049809218040de86d703da199c0e080e5022a060c8de41ed9c4e120c0e1c0471cf907060de81c1038624ca0e0c1bd0382070e023803d1cf9070633586610cce012445e875b066a0cb41769251028e060a024c66f009246948ce41bd8096000a0c1c3f52bad04ae0c183db179230c465e812b197d060e5e38cb1196630bc095cc9f0bc9046621681c281ff48cc7ab40d99e6e392c0fa8f56819b17ec066404b8306012c29c86230f1e08849b680ff02320d5c06c88b901663a040de800703c637b46088df30be204aa0dec96710ea08240b58ab913ae0a6483b40d98306012c29c86230f1e4db407f811906ae0cec06c8bf118a6355c6b68409038a175c0de40d98232060c10481b3009614e431188bd0f1e0d5c06c8c711bf210dc2fc8111045e1b943bc40d98306012c29c8623117a1e3c19d804daaea45b44ae8c8e8097046407f818301660d5c0258ded1bbe11cc9b6835519860134105820902d606bc02287c11ff20aa4736404b83064db407f8119067603640258d6d183e10ac10581770385012e10b818303da180499e811901fe02cc2e981c11bfa012c1aa8357080a497c12780e520ee136c10c8ca519a632dc66d85f11635086602683d91b7d07b610c811901b202cc19d81ec8433070408c80ff030602cc9b68355182a2f44026c4731bfa39b414e82b10552406c82f804d1ff1085e0e080d903064db408c83550676085c5e8920707b2301a10bc6f1016607b60e28409089e210c3e78bcd12c1070607f8355000e5ce41aa8357023203fc0c1936d03c60fc40e09445016607b42e9820b041205ac0d780450366395c61b8bd10bf203320f6c355023203fc08681c1800e085c6a68007042e1e043e0820a81b3060c9b680ff02320d541ab878f01b2078c00385fd262a16f40e081d703aa1af40f685a11cba085c3c092bd08f6207c9328e570fe5085e1ef8cc683db1e3c8a491430c7218b43918ee08383080c2d285a32cb648da06cc11901fe060c3c7835506ae082c3dc839d0382331c06c87f2838337f43c781ed05ea0704086911483db17fc7db83c31c81060e1aa835701b6073c16781830f1e117445f83d90679070e205888c837b113c420884321721f3c0e1410da56a082206cc5ff03da1e649d5881f021a06f42de921f0f020c8406c41ed8bfe1e64186894b021a397499a81bd0f01070e21696d90422031c0bb822702b50706b0991dd288a4af43c041bd842611ec1fa87888347355c63881a31be5067663885f90166137460885db1be6355c6fc819d042e4cca0d1cdf9126a36ea0cec0b31822355c6388df91be6176c17c418993ae494207fc1190312067406d82090366065c0bb835506ae0b840d185210a7203fc2ef93ab0166001c0de83bd0f924ee43c781c107be30da0e0c1c10bf647b4372971b17e1070661587051af506f66fc8d5718e21b942fb84dd037903fe2ef80fe837b04449a08c60834706240ce80db0bbe4eac0cb835723d6467431181e30f1e02cc6388df31bf20e0c6ab41898232082a07fd33d00de46746c080ff06ce355c6ef8df31bf230946dd41198346052c0a8815701420254045822120ee1b1c08c82f302e3177c2aa95f2823305440a581570346088483b86c70382028414b808b06aa0d5c08c818902d649440b89357060a0c3c8a38df103de112414496772042078cbb2839482e3068c0a5815102ae088483b86c7023206240bb81bd01420a5c04a835506ae11f40b8967703c601846f08de3248636220b8c0a102a2068c0a58157044241dc363811902d605bc0c481c1052e0b840b881c3077905c60a8814b02ae068c11090770d8e04640b5925106ae070404a80a108fa05bc0c4829706aa0e8c0b881c38bfa29c20b8c48d03da377c2a78df3169e0e0208cc1510296055c0d1822120ee1b1c0e0809506ae070c1028219039205c4224830129be) (ReplayFast.packedGroup 6 0x25b2061d669220228ba05ac5390425023606184008097151ca45400f801e023419e804b07ae14b2007c007016a003c3c7826b00524c3c025852d011a060419e400f84d600a40078419009614b4046833d07ba0b3c1ac934504022a741fd843f05025924b0b87e90aca4c64076400f809614b4046833d036606dc0dd8281001e159205ac08d067a012c29683db039d012e163808d067a03a40e780d3005202d402481d301b6012c2c5835d02660a04095819b048e02cc06e8564826707f49d2412b81a600a405a80e90092073c0e980b30b6e2872074c0b501a600a406d83b90095034e02582d30f3603a205ac0b501a603a6135808d067a073c1e9800681a700a405a81cf01d2066c0958133032a0a04069800704fa023419e82c70816582ca428177018e19940e982d5027604441d64195811a065419e413381a6001c05a81cf0096023419e84470c0e47e492f9531022a14d41ec825f059d04ae0698007016a012c046812b088e181c8fc925f2a6216e408a825f0a6904ae05a80e90502066c0698007039e0b1c2dc833f013e074c418841f04b204ec3f487cf2ae22ee2074c0d3000e527422f93cd04da02cc2db86d301d2276411e847d08e63ed2069c0b5039e02341e9833c816b4edc025c2c70402012c2b2812b0266023419e802905a61e3c1c388e7075e02d419d80d2816b023419e94fd2c82106c05a413380520b4c3c7808d067a585c14040d3825600a4169878f00961594010819b0bba105c046833d04020e1c47390bd0eca1c241d788eb1032114422980d303a6449460e82ce81a71f3c21a82d501a62e2c403821529a2001a095c20100961594046833d025604cc3c781bf058e036c80781de82670b1c095804b0aca0804046833d0266074c368843f03bf24d41404133811a0cf4100804b0aca27cc059404b858e012c07e942702220a02025c133067606fc2e5804a837f1e3c103404b837e0a04a5b804a837f4cdc10041338402172c09994b7050206fc01482d30f1e4cda0dfc2010bf6023419e8435037e1e3c98780b1059e012413981d3102e0b5420a881b103220243f788eb1fc20eec3bb41bf8402023419e93d311d623b440c87ef06660ecc7f041338b9608040e783af0f42117401486ed0bee285c828804903a502d60038b8b03a502360468007026602d41408223039e077c0148231037e066c46895908463088c0e7808d0462001a0efc08d000e088c0e78231016a0a042fc825103be066c04680db016a0a0411181cf085a04cc003873b04d21e34136939711aa42e4115822d036603f41ef83cd059e09fc04f882f02b109460ef819b0446073c05a82810266023400382010f1a09b49cb8f43058d077e05a82810446073c2168133011a001c10683e11852077c296826d2dfe29dc3a08673227a17e42834223816a0a0409982c704a2088c04680db276d09464f88200844702d4140802905a61e6c100813304e902d605a86fd039e0234003822304630f842964223ab1602d616380b503360804099808d0822001a05ac0b5000a0daa05ac12b011a036c10084430266001c5198b85058e172c0cd85f703a610e405a8774826702343c782d30052036c0998847040d04ce046878f05a600a406d8133040f02c422e4133811a1e3c169802901b602c43c79177050202341698029039e1cec8ef91e30db2077c97b813283bf073c2168565000e066c0f185dd2e2e14b2046c26b06e200a412881cf011a1e3c22e884723be11144a982810db21a44b91813383a628ec163408d84d600a4128813303360b94296808d050224bcbb8413384d600a412881cf06e204cc140842d011a0a541118297040217ecb24945f29521dd40d9872525620b1c1fa83272632210c371413386e24b4c2b282c704d600a412881cf06e210ac11181330e4a1cec1188200826709ac0148251039e10ac22185dd250245840ef81330b72563494a84a10d221c2410387568267110c8b082712502077c0ec826b005209440e7842b0506074c77c833f05aa205419886d9040e04ca141c04905321962111c8e711c60a0a099c26b0052094410081cf12e604cc0e9408d84d600a412881cf08160dc4216808d03360a5415882012c9207dcb0582f7058d0236135802904a2073c11185652de642e41f28841059e02340e98ce1058d088e11182750401088e2108371088a499c3a4909d248a0f2c34886bb00e60a24399822307410ac6135802904a2073c21689b503660dc414a82a98bf208aa14bc26b005209440e783710a5a562c75d82e5050215940cd842d136a06cca7382958fd242e4141d3191df2107c0e942518916080412882c708320dc41418281000a1acc0cd4283a2c601240e98467217a4ea4059427d8fb642e409d427593e20b1a0e0c265000506f6b5681bd038239ba133d313035509960d58e7c8427084c050828302c1098e05986c91931096ebb092551ef500c62798031109a14da127c24f09f908d633e92088113022411a8bf6849f4c24023971c8067001c0be803284833adc83784f720a5014e3408052845f48b430f42279ece07e47374217883e085c18b4219883e012464d8263042f0ffc1894213814214e40b141ed883e0dd438c83a0838312ac73a41bd896e1cd2095c5cb00971bb43d0845d1fd50126024804b06aa0d5c0e782cf07ca14b2024c12b0092))) (q (ReplayFast.packedGroup 6 0x18040d0812506760d9c14880c900de008c0f6844724be47e40e392bf2b1e0fcc87880c12f1206ba060c12506ce0a44007833b03420324037802303da5e24007860106ce049419d81a105220324037802303da111cac7933d177e0304164831724d23aba060c3670192003c19d812505220684037802303da082c1f98601088e563c878825d1e4a1e645ae406fa84e4afcaca942107fa509c0e886010efa579c10480252366029406090f1066201bc09041ed86ce0494148800f267a068419d81ed0f1e09d41948347052e36641c788e686530d9c13a81ed0f1e003c99e81a1182236ec6fc838711ce0494148833b071d09d6007933d04ea0d1c22b800684eb003c0f6878f267a0d9c0d08c111b76001c6fc96af070d07b62c2836701920494148800f06764cf4194862304b207b44fd969316a5032609280c904e90ca63119709267a0da419a832916b90da64fd862286cf4f7c0074363934e007a0d8c1b1001d0c6e400831a804f009c007435f8a72003a13fc0b504fd0d7692687cb02c10d6600785e10c0205540a7958485631aac1584179846205e21aac5fd0bbe187c2a8971d0af619ac3a6826d13ee0d521abca612dd228f21aac47f249e413c13643458bc2008498a8022848705fc121434381be1b2427f43398672169a0e7c0f7039d0d068c28c9086670ccc7e9433f9f620c147e4433d84623ef2199cfbd05f23ec2198c5bd1cce4bf43eb432d8bfa188c30f84c52ba10cae01e847d0bbe57ca0cdc5bf03350c9e1428c7084eb330c13a802884d301241344321861e4df218dc4a30921040625a8100862714c4080430f8a460402186c4b302010c162588100860712bc0804301895a040217fc4ab02010bf6254810085f3129c08042f7894a040217ac489020107762e981dc8527107c75f40538526014a031c90900c500c62588030850f4b141c641e38896078a075c0eb050d08d60a2888680b3016411a41a1824a06820d8c12503610bb6b82860e81f7198407d42eb81d62bda174c5f31589076e02481da85cb178445d803921b10b7eb058c2285b729848e942d980fe37441ed8df280ff003c4a5879900fe1ce49dc9315117a08bc7338075229634dc3aa42d79bda001c6148c10848b14742da851880ff01fc00741a99a0e09140d442cfa3ee154477a407f8c061ce43cc8fb71f2a0b5c3ae8019059e186c0ef832100fd0b3e39c87990eba0064167853e85af1ce43cc8a0d07f60fd44a582d70eba006434286ad0e3a0e9a16bc7390f3228341fd83f50eba0e7c161826c85a70d740248362859f252c3cc8739262a08bc53990e71ccd0b1e29c81c3014203c48f2819309062e52158c539014208244b381bd09b249d45b042a18c46003a14bc70d18210a0e077847901cd079e0b581e70e8246ea031c16b0f3e0a0c15081ff052e599c03190a685430a847d2879f00f61d72150c79f0ebd0a6608f802914ae3b8a14bc005151205940f542959c5a0a4c7174107820a041c61642838d561e7c00c86230162130c376835f0836116421f811f295908be2fe822e8107020c08042818a5604020e7c6d3039e039c752427fa29e5b54af1856f0e4211fc82790d480ef003c34b80770bfa44a213ec8c11cf909d61a783451aad09ce0339601119e07a2138c49b1c76082483f426d841639f4001416f82de05cc10141bfa0fe06fa101c203037d09aea9984e501820562056c00d002a02b2134c2992159097e8548e7284a302fc0dc9000848b006c00a8122847b0c0c26c8100835b17142ac90770049050e01d806b249a06b420f8259015602b41b98143004906b624e803b249a485497e9135229e08f43168639035908f62ef8551106e3aa42bd4231890e0402044c1f30111021e0438100837b135c0de8100844701d493142198f020402109c4730201081e2cb85b30b2904060c0810083fb1d041b892a70eba3f94b6982bb24550656ae296a68303003c8d482e70a7d05f63cf800e820304046ef417b8daa003a080c1011ac20604007410faf12003a080ce05020257ec6b041018052084c0be810f02021374290876b1f8e06540bd8b9c832b10bc3b5942701fa0a8498d417d801e1dac2258e01040e31d40be800306ce0a8410c8dfe82fb081c63a817b801e3584080876b054223f49958d1502fa239c9b687cf2c163052087c76b08960bd43b5819503fa003c22581c30446177c9bd810f02f5088e3b5819503fa38046ff85af043315242f9800f267a36fc080838709ba5d5447341fd801e17f407891eb038630540808a5d03fa31d20cacb9d032a084e63a8207918635820cac00f0c021b5c6ff82071c0250bc0ca4207801e35842058385182a593cb194149829247aa100c0d5020105f63008177040230540be83db1b7e110c48f82390476076408a80251a2a0a6410c800684034db468a41fd94f634546ff8e05185252d400387db11aa0914a428a072585077e2de973283a717f44db41cf88d62b5456e41bf81b2000a0cdc5c30c3d06060c08fb7000606561ed8dbe83031e6422581811372188c1e8853e8303438c2058c151f6e36fc059843118ea17e415980290a660f6466341758a225d5209dc0f1001d04e68f4800e826704e4014412b8386003a076c61d001d03a62fe800e81bb22f400740db86e210f40ba40d3881257b496187090d7e0b7c9ad81771de6) (q (ReplayFast.packedGroup 6 0x4c62c280df0112010402981b9001e042429c810d0262052a071c0410b0a014c024836701c65bcc00f87e90f9e510c059414b80921b4c7498f691ed613d4059410d80a6037c0868f57026307cc08bc075237639f2086c00f0a72188c02981f301be012426981bd0cc2010cabc875309060e9422f81911eae5bec0f441098b0a014c02081b9067a38ec7ab40cd80f6448c1e4408980a601040dc85f50b0a0c1c086808900a605ec236810900a605ec066836f1825022602981f301be05ec0078fb7021e07ac0d580891e5904360298307022e0d9c086411780921b4a086c00f21c6014c183817b03ea1bb47f14109887630441b7800681e307d43768f4c819b014c0bd8049001e2fdc6788d9308263edc0878d7d1b1645d48fe96328083010402983070199010606f817b18e203c406f800f02120dc47db82851782037c024800f08be09dc21088c901ce320c0bb815502a215242ea95df11b621e42b485670e1211c41d080410479042606f8049001e0cec5e085e108be23240738c8302aa17549b88543050a4dfa078c05301be03c4066810d02ee05fc641871f0212014c1d282bf1cf9043602983db00a605ec20b80df001e0cecb0587df0f9e21e4421810d09ce320c08787c9050a113a086c6e3021a319c3b08fb72df9043676182851f6e5972084c05301be01240bb817f2aee320a078c0df01e2320c119800681e308340bd82d3021e1bb40078585009203c429c86ab0146443426b91c5069903c6087858501e2014c06f81090296055c9268cae821307cc0fd8e7905b607e47b640f181be02fa066c0df02f631c2029c33100a60334007805700060ac45d981b3274a027c9038e3b01e1033600780531f6e000c02980cd013e003c8648c4d1766481c13681170f1a20bc0c981091cc211f40128e3b07ee0fd41fc821905760f24938814f018a1d440cd40cd819a0426158800e819b027c13692071766033408487c11c760862084c00f013e481c06f817b16060672066c09f04da481c86480cd05e61bb435286a90aa6330412540cd913e027c1368cc106ce033207cd08520de0c0c73b408d8bfa446435e87d680a7003c00180df00920cc404f8053011a14e430a8209021205ac3c384d3037a07c43309275002601b416380f8811b014c0018331013e0234084c0df041209b403a8130811b000c198809f001e09b40bb8053041206cc02486d301e2015c0cb90e3019a0d9c0778793011903c602486d302ee05ec08486ed01e203343f181e303ea4222078c04901e20b541b3410980921b4c0bb800f01be4eacbc485c9019a0d9c07380e3081610b410887db21720aa2046c04901e202341b340538006014c19840cd8f820332078c0df00920cec1b380e701c6102c216844f1082210c85c87cf2d1a08aa029c09f001e09b40bb82090366037c024833b00fe014c1b380e701de03c4071840b2c921fa485c87cf1082084423b85c914d903c6024805306ce091c046c1092175014e029814f001e14e402486d3013e08240ea826d0bfa02342f083e912fe064c5028c4100fa171433f8187059a50cc3ad859f01990236024800f0da6014c29c80df02f601fc224809f0412072c0ea85fd01e2177c3f1871727721544212818717fe02342e340f184da1f0407880cd819a39da078c10d224201ecba782cc819b418417e906e80a7012400786d300fe027c10481b304da17f42c291eb23d203c431181c30b9219fc15887c104860b043a88753019a3f9c83d83431cca396c0298e8486870c3483040cd813e037c024836701ce038c06680ee866305ec169424384da1f0411e4187a2961d442d04147830e22ea06fc359001e05ec02482d30166176c0a38003013e4e94885841702ee007c06f82150fca238412186df0c45090e1ac80b30bb601240bd800f028e000c20b82d3274a05dc04f910b003e037c10a87e110ba22e410686010a4205540a78d81066208ec0f183fd1572031426d8342828f051c059817b06b2012419d824302aa360437682ed06e6343406f833086e702cc1b980df19d634cc3728fd686e71b4c05986fb1d4a0b563c980ee8487051c0598359001e180419d86d706ea037c121845b06e61f3c1ed8c9310861b8c6ec424386b202cc06f85db02f60cec6ab8ded06ce0b54121437386b202cc1ba80df06e50dd60a3817b00921e9c6864373801e051c059835902f60cec45e862305da1e3c37d8330828f003c22191bd029e4fe40a3433180921b4c376817b03ea0d9c7644147801e180422191bd029e1b5c0a3814b06b202cc024942f003e037c99e823902f60b4c1068eab0006070473e8ca9047a1d443a9833086d736ec0fa8ded1be6329c6fc435980920dac5f18359001e17848f4801e86d70dac1b98c2b02f630445f880b30f2623f21b9c00f06b249221b5c00f1b0222f21b4c62f09c90d9e0bd8049068f343436480b2867f020c725433186e20b0415d96df07910cbe96291ab02c509f60a2827c86533f7430c833f1fa50c163a08e6685f31c7c19742e385f20b8c7d982f71f7d0b8e18282ff1f59081e118820681530b8c23180a885f33eec7d782f91f950a5e86b92c329c21dc213ad04520720be481d425d814a572c3ae820900f63fb20f6c5fd2e0d071eae281f08343105c15941219986336c5e887bb186d03061b380c880430084011406f801e) (ReplayFast.packedGroup 6 0xbce484800e85d354f400742e78ca2003a16cd725001d0b1ea5d800e85834fc400742bba37a003a158d315001d0aa6989800e854b4d2c00742a3a67a003a14ec2e7001d0a6e9b6800e850b4944007426b9196003a12ec8bb001d0936469800e849747ac0074247a34a003a122d1bf001d090e36b800e846746a4007422b8bbe003a112c5ff001d0856300800e841b1e6400742078c3e003a0eec61b001d076e30c800e8377185c00741798bc2003a0b4c30f016504be007812f013e028404a80411f7a05a436b8fc9065e0bdc7d8416980821a6c0a98169281a49748a789a72ec60c5c64c4169801e3b8c7de833300a6144c7eb412fa42a003c0508095013e010409786230dae18743c7832f065104be00780410d36054c7d4913d093a37c40978f05134e0c5c1a0414982d217e40a44169801e5e24112844b02f225843ed81692172238cb2494e5030a09449e94179844a05dc0b8c00f03e64754136805d14c205c20b4c7db21725bcc7104149801e10b42fe835502ee25843ed90b9045606cc5269232822b1ad413540f19de2003a02bc20d00ae05240b48057801e37e43008ded03ea03c400190d31b76015c15185c901663a0426e82e91be5015e02b800f0c0203c400190d31b7607443788bb3000e0f5466140f1801e37b46fc8d570dda07d408a8df301e214e48f48623016617242f0878f18224cac20b817f11ce1f3c85e82150ece13d483e40f1822a37cc0f980f0822b003c2c2836b123e110c4ac91bd03b204544eb8057001e161429c8ce7043105a60078df306f605a400186ed03ea05e41188dbb123e126c83841799bf21cac0dd81f5193a081a0b4c00f06f637e42f98d570872180486986d71b7602cc290872b03ea08c426e885e80af003c6f98d571bf210e4300805702d2000c8698dbb016607d4187817882d3003c6088df31bda15246fc85f3008207cc0bf836b123e110c37681f5093625648de82310366076407e8591207a3d244eb8885214e32a446080450f6e39c482a8eb91ffa0a941224057801e37cc6f6854926da3434059821303ba001c02b89ff06d503c6001942f1b7603c4608885b02d103c60a480031bda05fc05982130dda07d407887c120c505260078d571bf210e430085df23d64ee42a8814914da14849c58c1103ea02cc45284db082e4c6c1a480fd03b63432106c07f04190866021942c84234eac007420d801e47e40d98df30f325e24a468ded0e4a220c05941fb801e00fc460816b04e647ac8f485e122f907e62c6802283e3268c0d241d5a6e6003a0e1c00f08464dca0dac4d50431069689a800e831f1a3c089d143008201ac089416580ce056202acf85053a390a021c041007a010a002c00f27b200140d2800f25e2063c00180c70676059409280050f3e2a248d483e9004614842f381b90206201402a41a58dda02fc7eb410382064374ad1418f801e04940c74165801e04940b2818f00050596544816503e600140f5819f83f23d5a0cdc6671c4d064e86e945e83230f1c6084187850200a203ec07d0d8d05ee3e0847f06d215d2016c553087a26b43cf84190e3e0dc495387f505f206944cb875f07421cfc160802d2535033e92d80cf0afd0386355825c8087010c0b14087810e38fc72682a71c85005e9f88016805b4b74a7d401d8bae4cac47390bd2bda577c32a88ef10921f3c2fb840912e6582ca42844f005a158441384df09c21374365801d01c105d61d28f4504d9056ea228a5882af3c14652415581920d943698e431f4602041314151a31e19320a7c3eb001d052e07995c503d1014e34286ad2606234c042805282873edc0074131a2f60a6c34f412f893a18b40a9804102864b9208cc04102c5043680c905d00b23c3a084c3f5260d038e7258fb105fa3ef206fd0571ce60bf48354053903e1dfa024c5e125ee34ac87186d51be6012446480b3018e06144f68d728093001c02486d507c237ca024c0571756001c024878d297237441e98df280932eac70a85d500ae001c38985e125ee34ac20690e30082232c0c2876511ba217405a85d501661b2410983208083010408780e2808301040868053008205ec00780491f6e0b62024c0410092385402480df008229e4084805302f60cec2058185089e210c3e79633184504360bd80491be5042e286978e81c7012402080e28213003c02080490bc24eac071c6ed20023f5a024c00f0092038c2f08a6c81c7038c0bd80490f1e02246f680df18e201fc6fc843b0bf6014c0078c1102fe287cb8d8dbb03660c14536404980fe05ec0718df90092343406f8c71001e17f405984dd0bb24ea44a288d481c7003c2fe805301c639ec0aa88c9060d038e03f80e3078e01fc06f80e3050a1e3c044807f00a61e4c70d96350fb642e48b98d7a81c7102c06f807f001e0cec07181090bbe042c1c496c68217323c09786e28213038c205805301be01fc19d810919061f746474109ad8e210442190b911c61f3cb1a8a931c3617eca2f9649273a4f4c2ee8119290a06d4016810a81c7102c06f807f001e17f419d8bc118565b1c4208843296a151c2a88c1f00fe30ac47193d32172517c2fd817481134ee400740418112003c02081511192038c024819e8083003c0848539009202240298041037216140f980df021a052c530813109a606f4330957909061c7c1d2824d02b5)))) (q (q (ReplayFast.packedGroup 6 0x2ae7258fd302023ec204bce4b06063ef2016d2eb015601040dd802d022a0dbc06780d1012e156c05d826d0ae2038a04bc02d01760304b4e80e2805b02ac06780d101761b4c0a9802d029a5034033827301be06b404b81ef0665037e055814d019e00b402080d104e6054c0ed80bb03761b4c1b781ed07da1ad4b0486cd048a19a2068c1bb003605cca05836e819f02ac068802d0006475405580d1005a50340a980bb00821b4c14d8df1066600e40ed8753056e0a4c06781aa81a302ac05d81bb00824bac08a836f02de03442ad820301be15c432e81b481bf080c63480e281a302ec06085a72d3a1d440da40bb8da60a6c6f8849d0932450c0608075041206fa055c0411be2034405d80ab05c502ee02188e481571b4c32e81ef01d611fc04a40938ea203c2046c0df011a39b417b8e6e812301049258a0302c1023606f8301061a414a02cc05901d204bc152405981d204bc017848523560ccc3a885a10a7e04aa026ca57005100ee2b18d6c805f00bc01d80a501d204bc29f403b805e092c02c80b2805f024401d802f1f9202340268fd4805f00bc7d84091805e03a4033806b01260d9c2de820701220cca01dc0ab0072081404e8e8f007607cc7de91190b3e48547bc8f3701763f4a05ec17d0eb902ee1c582ab22fe1fdc8ab8f8d03163f6a055c0e9025e02ac2628fbc80d32b9c65c8c2f195a032405e402f81d204bc017824b20924a32017d2c101d204bc05d8f7501f603a409780bb007a07cc83681091e8e07fc1b38f670256132c94692c521a201a475b9073005e4072084c0e9025e02ec07d906d055600f40bb917f2b72453431340bb807a01ac26080aa813f0a7c33b409b9ee2021462540918ea2169a02cc059013e00a202cc0a52356027c04d808d02760c4c02c82c505860af47bb8faf0426024418b95c52d3e02e405d81af1e32407c7a5838b1a720c8c81f4091814a04ec046809f235603dc0304059814a46ac048805924620b8a02cc0a52356023409d80590172018202cc0a5062646ac04f828f02123ddc0868059227a0b8a02cd07d00c2407c78c80f700b20b84ba4410da0ba416c82c82e3227a05440864109814a0c4c8d582b5057e0c946b682131e1e40dc0378a5681cb02cc2938028818303a406040c588125b1a060c22b01c9023609c824b023a03140958109047a07fc18280c102660a3c0468f5e826704ec125811d02720314084823d054207fc0e6874d018204cc18280e9025e0374119878f005202cc194882519862f4406485432bc100be01783b3111104ce0ff80e9025e00e411b82492b2a06ba060c11d04960314084823d03fe4d5c150878f027204cc1948f9f104a0302099c0e902d208f2084c2a10da604743a881cd03fe0424185831102c604ca084c2a10ea207340e5811d03fe04ac07491e70496088409d813525c206bc08c91b9021104d61508751039a075c0e5811d03fe04ac07485a100ea04e48f386d30466066420f82690052092c06285c90d7e04d41408fc8826b0374150878f0256443404680c91c82330c2a1937e823b0a8409a8753023a092c09a87090416066c0a3418b876a0f9a0b4c12f0051051e06e82a10466579ca3680e9025e1e3c09c85c902560ca4052808d1ebe330c01485430192128208ec11d041603a409793570da609647cf80c1005104d608e820b040a092c0cd80e9025e04ac64082a1074a04d401d875b0da6167c12c9466826b03a409a411d841603a4150812b023a04d63a892150b41047612581390542082c0cd878f0652082c102824b033613442cf875b2a9a5012084c135005103160239150817703dc05d90ae814301f404580410239022e03e8041036a453c168808b00fa06d48a7826d04121f04634924f25da435431680f90142098c1cb919f04a5028603e820904da05ac020831702120bac62486d103c6094c18c408b80fa06d41878197041501f604580a1025e1704074849b005a01f40a382e3061e065c195407d825e0894020807d018a09ac0fa40c5828e022c050812f01d2126c2dd8041018a078a0a3d25d005a022c050812f01d2126c04acfb11f7a0bdc7e4407d805a0a8403e809f014209340b4907c80fb00b404580a1025e03a424d82e7210e41f417f9070805b04bc2e185bb005a054c04a80a1013e1a6c0a3807c805b00b409781bb2e56022c05080e90936085411285bb008206740c580c584fe0cca016c09f025e06ecb95809501421a6c0748215044a170c02980850d5a1a2c343802d034601047828fdb174635cc3958d4a810b197c0428758805b054c04a80a1013e1a6c92283cd018a0724363400f805a003a0a3c147001d014e029800e802f005c007436fa716003a046c08d001d0126024800e86d7232400743298652003a196c32d001d0d561aa800e868b0d140074369ae6a003a19cc339001d0d9e3eb800e86570cac0074359a4c2003a0f6c1ed001d09fe13f800e869b2924007406380c6003a172c2e5001d09ce139800e845f08bc00741df83be003a127c24f001d099e133800e83a7074c00740b5816a003a0e6c1cd001d0d26775800e868726b400742fb85f6003a1a0c9ff001d0cc673d800e83130624007432f9d5e003a110c221001d0c861bd800e833b067400740198032003a13bc277001d0c3e502800e83c3078400742fd87d2003a17cc77f001d) (q (ReplayFast.packedGroup 6 0x2dc3a080e51986150c0148c37019255ea021c02d00fa00e40178339014a081410680b70eb64b2c011858d098a448c07283cd2a9201a47ed83b71ea900e603e853f017500b603e8285042a08e41fa802d02f2005caa2402d850a02e48fc802f0f1e02dc01680a505a6039401480b301923acc06a84dd17e24f0c615402d805e02dc1028039042a0a1411c87bf005a0164011804306c20afc0c14043805e00b41028039050a1efc032821504720a8c05b84950522010c89094790ffd01660448058808702dc148858500861d4492587fe808702dc164914f286603041e7875a805f005406b822b021200bc01182a1040a010c7d4858d01be1bb440f94630f061aec3af831d16b9035e10382e7008700bc08480d7023e02dc10282a105a6008c02194751e0a037c3af92cb230a329206fc4cf1cb9035e1428065042a08e41fa8109054654948fc80b705a600bc011834501720a8410293e3098a133c2c683350ebe4b2c5dc918501ae037a017c02f05621214850404380861d72084c0a5054902de119826b021201f408680a5016e05f4084962900fa0a62086c10900fa14fa044c02f090a03a41158551011249041b481ff23910426104820b016a08cc031853e812f025c7e940b5808202d4009410180663a4207dc43d216503e618a8e1a81eb214480d401f803e006437640eb8082066c8a895291a0e057206fc35b06963aca06bc0d7158d02ee00981871f9102b679e80f504b902ae0088dd1036e321a050c08d0309025602082c5015d012602480228123110c06f8238811b000c0dc83268117001c1f082d6810f4c9c456405382f203ca01dc0090a7d004e009803b249a3ef400f80091fa60bfc7e44043a496163200fc01324ba007a01ec5512dad00ee009801f235600241254013803e002402181190076004c92d81bc807708ac962401f8012010400f82a1025600ec04681610232024407487510b4a2304136403b8012025490a801f80120b8c15080130f1e0ca200ac0090541004e004804101da03a41ae4009802600241af8015007a46ac23f810f2205005600a80090076022c1af80f90202010400980fb0006453c18b82d1010e098a00ac01306be0052009c0090dda0284056801306be002405080ad00fe007c342808b0202010407182b7134d004e00482e70dda0d7c10682fd00fe014c04580130202010418b89990586078c133826c814300ec004408b8012011e6f891fe807704041af818e802b4974330812e80270a7402b8c710a4202cc26e80090db214bc6ab400981660a7400a84dd00ae31c401d808b014202ac1af914f00121e3c0808521008204942ec80470112043c6f98df904624ccc009903a808f0d7c020828723565a741a380f8802b00ec04580a101560d7c004878f053a04040208015011201fc14391ab2d3a0b5407c4015a29e0054143969d06c50056087833d0309004e7fd906d0ff63ada004c03b0156022c050800902020104009800b007a056409181010156004c023825d00820d7c01d808b014203ec001914f007a021c14e80b300ae0b446528bd12cf20f8464c8217000d004e0808041007602ac04580a100120d7c8a7847f08fa2394317822b062e269c0098c45042a33ac00a8ecb13ae15540844015823a3c12009c04106be02ac8a7810111ca0c5c4d3829d1a1a11f401d808b014203ec001801306d60c1a009c29d1a1a02cc1af814917c5002607d800306be0404004847d002615442b8817100120054020818913ae0592009c35f001211f4115801308fe19ac2be8fdd037605ea055c08b014200ec05640a182020d7c089408b81421a541af913d0c5a00ec04580ab015a11ec634847f05d200f405d40ad86be0cca055c35f014244f401d86950c5a02ac23d833281570d7c89e808b05d202b4115821506be053411b80eb04e6003423f8f308143010405080ab029a3c12055c03b0c5a0d7c05580ad825e06d2055c101008218b41af820f00760d7c055847b18d20d52050c03b06be0104056807d0142397c65240ad9be200ec080835f008202b40a6810d229e0b2c18b8e57134e3262056c04102020d7c056813b041e18b4099413b808237c4316803b016604041af812508f635b41098f1120be418480d90631d6a40e417887d282670a746ab800306be093c38f8306815b00ec34c80411be202cc080835f024a1cf46b9823120da09048378f1320e2407481d914f13261f4a01dc03b0d160a7402080ad029a01f400186a51e0a355c1f28ca4815b00ec316835f025e0d7c34480e2807704cc020810106be1ab4330803b02b24abc071403b86be04cc356865f0082040485186630cc25cb490a814d06be07bc080804100fa02b401d921106c500ee17290a71e0a00ea099c133029a4854a5641359aae314c6b989bd1ad904ce080804102b24abc354835f01c604be634826c822b17e411891412a6d040608a810102a60d7c07192b5041203fc001411d851a0aea08ac10102a604361af80aa82130dbc103410186be04040a9809725763f4a080d1950c5e4304962862901d202242a8836e81f70d7c04540f19e7a1b4a075d2e928ee00e406fc44303b21c1a068d1450051033e530918281830a441b0827481772984101402d805a02ec6f8849d0176218404a40bb9be209b4976802d047a02343a88499256a0732016c02d0a7d) (ReplayFast.packedGroup 6 0x4016800d000200cc00a800301d239f4138907f225244ac74f4033802a000c074821504ee063469f80ff005b03a401640018012003400a8077000603a410a800104ee063469f80ff249a4854bae84c514120f3400dc0e501563d52000c009001a005403b800301d208540008a6103d601d469f807b1c7645f48b091291cfa0fd431b975d098a009cafb8e9b2bb60d5c0b3400181fe00241be807701d2085492692152eba131450492391fb619c47e991d5073a429c7af918d1efe194c34e88af115a45344518257000200d407a400d800600340d591d50036005407480750065003600180371cfa002401b85bb1e7a006c00a8077242a01ac00680a706c20dfa01bc01b002a03a44ed8033a25218e4316872280370054074801b0066276c894912b1d3e126a019c015000603a42dd8f3d043a00dc06c802da49a4854bae84c514121d6a00dc015000603a410a81ab23aa01ec71d8f41004e39f200ac02d037603a400a8fdd042a08940508f56802b005400d802d001206ec10a800301d216ec2e0803105b64ba438f926b0ebe00a4264833e8063002407482150b820d6473e84cb019d00b600480e51f91006e00d8009042a03a418f975f1f79006e00a80e9042a29848be80031cfa03a410a8a6103d600cc01681bb0756009c267828f1f7a1d741e28fb11f1a3f4c043809e802b006c00a803301d20854530803106f200b60dd802d2dee1d7a018c015006608540748a610b76134c0da81bb0d56473401b8f3d2de200741698055006100de00480e9042a1d1a019c00901d2085453080cf01c65b4404b4015801203a410a8033019e005400140338036000c73e800901ca1704a4f80e9042a2984b788fc9037600c41478a4b1c8100c61128fdd0fe61aac7d295ca8037002407482150b762984974805d003602b2017c0e90b3a5c543ae402d8992013a013c0092cbe017200fc009023d00760648012802b0cfc01440138052002600f8013005e005401380a30ea202d400180090256023c94a84cd005a0074020803125d235e40f581e906b2057c1bb946907920fd4afb81d500663cda018c0b5003e004c0178015004e000c2638751008e00b400e80091fae16348008049044a090a013c013005e028c02b8031098202bc01b8009003e199c04c80270a123efc157816c806f02bc02085091f3500c6020802f024a02bc0308037028a3e647d080311d3100de00f802d00c200dc6f89220806f00bc030814500ae142474e8fbf006e3eb2030c0570216004c01780a30082007c004815f28d2096c023802d2246055a02bc01f008e3f5a017c057003e002402081611c9200bc0388e470a12394493481bc805f0074004804102c22a1c0b1402d801203a4198824b003a02d4020802d02c200bc0d48202805b004c004812b054200b42638092805b004c051801f1be25cb4004824b003a03ac36982a10f1e03a419886bf008202cc016918528d20244157808c805b32945e88c37005a046c8b9405780ae01e40174057816a067c001401f8172015c0cf801f1c95015e00f802f818202e200fc0610026002405980af005e1334263801f155a257c2868056805f02bc0098061018613041308061015e004c06184c1001203740178edf0a121bb4774402f80fa018405780130186130466a8009005e04e405a800305e6028c00e81250a1604c47c4808b1efe289c96094c522c9022e1538c370116044404e408b87c2330a017c013011e030c05980b50006002406e82f3008201840af80990146007411582470c5a440c01782891e0a04d2017c22b02f2004c26080b500060024150878f02560d9c0fd802f0115030e05780b301863f7c2788fb28187002400984d1015e02cc030808f014601f47ea801309e23b7409892ab1f0d0186059800901ba004c0a28061098202bc06185090dda3f8c27a8ea681873f0427a8e9c80fb01047cf405789e23b9a00ec00901ba0a843c7807d016a000c00982f301860bb4190812500ae09e4521801d07b63732061cd4b07b6015a03ec0130012247c03e942f01320862060c0090082058413e8162807b00f41b340bb8d060c6a05cc0b5000502be0048fc8813b195c1778351289a08fa048c00900823e747cc84f31d3102367e58fb309e63a8a044c0b7000500de09b8030801b003401b82e481030204199809504d502060018013019e02bc19982bd0586008c147808102860f3404487510e9e0234833900720ea40b48498035216d02261d583cd1ece3d947ae8f610e9e00d48fd90cf1edd02060098023015e0ccc15e82c3012a0a3c0f580ab1ece3d947b18f5d1ec20bd432d80810ffa453497182551d260b84aee4081802602bc147827b21e901f610a809080cb000c0408028809301246118e15190e35cc0bf91730fd21f3c16f405b85a63e7a02cc0b70721010e16c804c807310640fe402fa58205d2016c00717a2030c6674017841200e404e80a500fa00bc00b92850ea20ce40fc401780861c9401c80a500fa02dc02c802d02f2008416080170e82016c1b287b3230900b6017820d040a05dc03e802d0f1e00a40598065186a1f6c3e788e3108602241a78068811302dc63894a91bf101a620480c51a62323a032c0b7182230ac3fc8bc080b31c94017820d0072029403e802d00b2008405b812100510166017820d0072029403e802d00f2))) (q (q (ReplayFast.packedGroup 6 0x440198015000601bc0248047808e3eaa024c01300de003c16980e1008f083402080b2807b004c03780a500b500ce00a8045000200ec076402d802a00f2008c011006600b201ec03b1f9100ce009800f040202cc2ed95d50fc221749d386bf007900b600780178166004c4ef8d568023004c00895fb17e1005600480e48023003c608400d802200343b582ac801b004400a8013001e00346384015802610ecb3e8105082e1fa499b9339124e1f3c85e86e10db6004c86b86f3006500460098009001e00446088c2b178217e4087807f2b22307c01187f1105a02ca008c0130012004400780150422083403f8143002e02cc06a8eab00a6071a00ac0131bf2323c216951f12f642e46998841005a0cec03440118026003c0018015002237e46158c8f085a547c4bd83e107b61fa4699800714fa376200ac76b055a004c3b58003001e0054638842f0bba0f84aad800707b6311420f8c672a0a26044218ad700d10056009841708760052008c009041a01fc0a1802303d60042022cfdd03b63f22021c4fb0025010600080130082109c23780cb0475010600995e1185500f6009842f12265754af087db0fca0cec4be801d2172238486b8709290e001c1f0800300de005c74b8c5280731ae4373403783a2005a01ac0090e8d00ce15c829680231614008402f82f24732014c17901e1009e10f8e8e804302dc0d8401b8bba034a008c0ab1eb5003e000817d0552002400780fd058e0132007c0010012004405e801b006600bc0be8089001e0bf405b8027087e0bec058958f06a60082013c009075240345f086ed1e4600a450080b301aa3a2a00dc01b02fa06040448033065a036200dc009000205f401782fd0036189407b401b800200240178089006605f416c82fd00360d4c08f8b272106040401381290051006e000808902fa0b6400d403380020024017817d002202f43af8181001e0bf405b8063035641fc4df82d9073a46b45a982cd06a6429c8c6800100c605f417e8035006602ca01ac009008500ce00480d11d1500be0008009002202f40be875f0302003c17e80b7005e018c83f927525960b642c181b50d2644648948e5700fe00a4083811f0dda05b4791402f811239f4004800f016e00bcb0f9227058d00be00480b701120b64017403180120132017d623009a009e76981f71d9900460c08089002239f426782328023000400481810d5605f404482fd016e018c83f858301ca0044261825e80230004004818100c60b64008858502fa022405b86ab05fa41fc2c180b300261a8c007828b137e089c028803d008a46e40138031009a3a2a013c00905b206040268e2f052a38a41d980ba80230004004817d0302018c04480b70d560bf483f858305b2003c01180111c6e0604031819f0111003e05b8003000205f40078741017a009c88482cf004e00bc0be800f0e82442405e80b7012a0af407d402f800202dc0be82fd001e1d04013910900720992013c17d001e1d0405e80850eb2009c01c86ad0d120ba413740278002003c0be8741017a009c0f280850eb210f4019834903be00bc391815b0e8900ce0be800f0e8202f4261822e805f4a9c8b38fe4804f169c0e984c30135003e01780010012009c007808902fa0bf405b80f701e60db406d8cb5032a0362017c17d066e00ba018c0d50b0100be0008027001e02240be801b85fa002401186d300363b0407381b91d25006e004801a804f00040048089087a05f417e80b7058e0d0c17d84590382099c20d82350043040400dc2290051003e044800f1cfa00840be802f016e050c03c8027099e0db488495cb078a006c19d8001001205f417e80b7063e002436986ed016601347918f21005202fc077914503250086000817d005e02dc1a48021004e019c88486ab2b9644ac7c74021800205f41a4802f016e29841bc802100ea37c4894402f801200ba010c009000205f417e80b702962984010848302cd00be05b80cf0112003c73e4021887a05f4042875f017a19ac1e080cd0369003e00080b714c205f417e82db001e45f200dc36d254e0dfa002c2a9000300240748023001200a4004801b037603a40008089016e08540028083005e392c05880cf010202548ea80210aee1d7a002c009003606ec0008089016e08542dd85c101620cec0028033006247540cf8e4b0996413c93581a70166597c1a9821b039e451408140318002022405b8063006100ce0048001003606ec058800501d2022405b8215004207ac031814b00be4ef4059841b228a0402010c001003606ec0588005011202dc8ea81ab277a085400080b701d207ac04480111ead006e1198001801200a410a800118e20894647800dabf6314a000c009001a089423680e9000200840118215009a53fc85c87ef108223b400d88a9266e07d4034833b005a0a4200dc0130036003600480290012089410a89ab01d2000401086ed023e00345008ee8801b00cc0048225042a26ac376811f001900ce0048215044a11b42f389ab045a1fa43e795d5016500b63f495730236001a00dc43b0012000411280e90042064420b8015856602ca006c1f51dd100060068001002a01dc00180e9042a16ec2e0802d249a5d742628a090af64ba41e6800901d2085400d402d802a000c0748215022e03fa006c015000603a43449215225201d407f4001802a) (ReplayFast.packedGroup 5 0x2a401680190286005478c8ed31e3e3bec71984bd1e2202ac0154005800a00b4006878f2211001e0018585001a1e3c111807b05f10016007801a800300343c78005005a006400381b500120cbc223881f0906002c0004007800e002600f80311dc5001e016800f007a0102001c0150022000c0f9800f004601fc006878f0086004c0c88179029e005c1938031038a00ec01787ed0f9a009401483e1018e01e4004800725521fcc35580452b961d747d2839d00722d4a009c00d004601fc02180b3002a000c00980fd006230841ed921a8023003c011807f001a1e3c6fc85f7002a02cc6ab81f5007e261c43283270f9e053c01981908007000c007802300fe003401b8327004206443c782a1004e02cc20b80110a8600d201bc0370045010e3c98042808b1aacafc400980120192009c9cd002500860108012808300240f0403f9522004a01cc0091e15008e0048022806b0acc00940338572004a017d51f0025000600480012a5500a60a08012804b04fc009401d8002081a00bc00103b9004600480130166176c06a8c7101ca01640088df908760682008c009002613742fc807f0286008c6dd9537022a1fb400c813c801b004c006801d0042000c008800f002e359c6384017801a005c7ab8013003a008400181b70b5500760048013002e008400181790022084408f86ed003a48347eb80bf04a2212a00ec001002605e4076803b0042000c00b84c501fd005e0008009002605e4076803b0022084400781b3002e1314033802502d64ba40f880330da60072012c0010012004c0088017004205e4076803b098a06cc108800f038609740148035006600761b0897d1f45005e00080130042000c0bc80ed00760044108800f002e0074012802e80670004077828301ce17dc392964901660ba42d087f1009654e2017c00902aa004a012c00900261b4c0d980030d5606d473e92751e821c940f382832c9a01b4093401d800205e4076803b001e06940e1816b03e201cc00d86ab059a0c24b45401b803a016a00bc075002e070c0b581f0802f000400980090da601d403d817901da00ec261802100060044108800f1cfa1d6c0b591bb0926166c2e391110072005c01f83610259005e0098009004200943d682dd0c9e00ba008c0130042000c008800f002e0f6c1f085ab0682001a008c01302f20844010800f000637e405980132a8634cc1a68d66801b003c008800d1bf2005400d400d8022003400a8c2b00370114108400d8022003401981f3003600240f08042803700240f98409002a003c02381e105a60d8402086c5089e0f844218d9f0f9e42f400d4047802a011a019c013001a)) (q (ReplayFast.packedGroup 1 0x74000800f000600340bc85c9045602cc0c880f9000a00cc0594005961e1f6a000c0010006161405480310002000c2c28005225601ac2f680072246) (ReplayFast.packedGroup 0 0xd0f1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41213 : (runProg 6 (evenMask 217) (s41213,get4 s41213 0) p41213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h80 h87 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have good : Claims4 f s41213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R (R Z7548 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R (R Z612 u80 80) u92 92),(R (R (R Z4405 u56 56) u87 87) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5129 u102 102),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2412 109),(R (R Z5775 u56 56) u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z158,Z3718,(R (R Z7802 u44 44) u108 108),Z158⟩,⟨Z971,(R Z4603 u102 102),Z971,Z971⟩,⟨Z1762,Z5292,Z1762,Z1762⟩,⟨(R u49 Z2590 49),Z6873,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z306,(R Z3996 u87 87),Z306,Z306⟩,⟨Z1122,Z4812,Z1122,Z1122⟩,⟨Z1949,Z5448,Z1949,Z1949⟩,⟨(R u113 Z2928 113),Z7106,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,Z4195,Z475,Z475⟩,⟨(R u28 Z1310 28),(R Z4974 u87 87),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2187,Z5593,Z2187,Z2187⟩,⟨Z3246,(R (R Z7408 u16 16) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7607,(R u65 Z31 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4442,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),Z5178,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2485 u80 80),(R (R Z5859 u56 56) u120 120),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z185,Z3764,Z185,Z185⟩,⟨Z999,(R (R Z4680 u56 56) u120 120),Z999,Z999⟩,⟨(R Z1817 u103 103),(R Z5333 u87 87),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R (R Z4036 u56 56) u120 120),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1152,Z4844,Z1152,Z1152⟩,⟨Z2030,Z5488,Z2030,Z2030⟩,⟨Z2992,(R (R Z7153 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z503,Z4251,Z503,Z503⟩,⟨(R Z1355 u92 92),(R (R (R Z5025 u56 56) u102 102) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2236 u108 108),Z5632,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7428 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,Z7662,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4488,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),Z5216,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1028,(R (R Z4747 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1848,Z5368,Z1848,Z1848⟩,⟨(R u62 Z2742 62),(R (R Z7017 u44 44) u108 108),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4087 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1204,(R (R Z4890 u56 56) u120 120),Z1204,Z1204⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z5521 u87 87),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3035 124),Z7224,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z529,(R (R Z4300 u56 56) u120 120),Z529,Z529⟩,⟨Z1402,(R (R Z5069 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u109 Z2318 109),(R Z5673 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R (R Z7456 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3679,(R (R Z7749 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z924,(R (R Z4540 u56 56) u120 120),Z924,Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z6809,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z3879,Z270,Z270⟩,⟨Z1095,Z4783,Z1095,Z1095⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5420 u87 87),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u39 Z2804 39),(R (R Z7074 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z404 u80 80),Z4142,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z4938 u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2146,(R (R (R Z5547 u56 56) u87 87) u120 120),Z2146,Z2146⟩,⟨(R u62 Z3169 62),(R (R Z7325 u44 44) u108 108),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z556,Z4347,Z556,Z556⟩,⟨(R u28 Z1425 28),Z5097,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u109 Z2359 109),(R Z5718 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R (R Z7478 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z7552,(R u65 Z19 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4419 u87 87),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1503 29),Z5137,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R (R (R Z5798 u56 56) u102 102) u120 120),Z2435,Z2435⟩⟩,⟨⟨Z165,Z3733,(R (R Z7823 u44 44) u108 108),Z165⟩,⟨(R Z985 u87 87),(R Z4619 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1773,Z5302,Z1773,Z1773⟩,⟨(R u113 Z2604 113),Z6893,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z314,Z4002,Z314,Z314⟩,⟨Z1133,(R Z4819 u87 87),Z1133,Z1133⟩,⟨(R u39 Z1983 39),Z5457,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2946,Z7113,Z2946,Z2946⟩⟩,⟨⟨Z488,Z4208,Z488,Z488⟩,⟨Z1317,(R (R Z4987 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2204,(R Z5599 u102 102),Z2204,Z2204⟩,⟨(R Z3260 u125 125),(R (R Z7414 u16 16) u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R (R Z7615 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4451,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5186,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),Z6732,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z189,Z3771,Z189,Z189⟩,⟨(R u28 Z1003 28),(R (R Z4695 u56 56) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1822,Z5347,Z1822,Z1822⟩,⟨(R u124 Z2669 124),(R (R Z6943 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z356,Z4050,Z356,Z356⟩,⟨Z1161,(R Z4850 u102 102),Z1161,Z1161⟩,⟨(R u39 Z2035 39),Z5494,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3016,Z7163,Z3016,Z3016⟩⟩,⟨⟨Z507,Z4264,Z507,Z507⟩,⟨(R Z1359 u92 92),Z5042,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2240 u108 108),Z5642,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3320,(R (R Z7432 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R (R Z7671 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4499 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1604 u87 87),(R Z5222 u87 87),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u113 Z2521 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,Z3854,Z249,Z249⟩,⟨(R Z1037 u92 92),(R Z4754 u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1856,(R Z5385 u102 102),Z1856,Z1856⟩,⟨(R u62 Z2754 62),Z7027,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z383,(R (R Z4107 u56 56) u120 120),Z383,Z383⟩,⟨Z1212,Z4906,Z1212,Z1212⟩,⟨(R u45 Z2084 45),(R Z5527 u87 87),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3044,Z7261,Z3044,Z3044⟩⟩,⟨⟨Z541,(R Z4314 u87 87),Z541,Z541⟩,⟨(R Z1408 u92 92),Z5077,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2329,(R Z5679 u102 102),Z2329,Z2329⟩,⟨Z3384,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,Z7759,(R u65 Z117 65)⟩,⟨Z931,Z4562,Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5257,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6823,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z284,Z3883,Z284,Z284⟩,⟨Z1102,Z4788,Z1102,Z1102⟩,⟨Z1928,(R Z5426 u87 87),Z1928,Z1928⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7078 u16 16) u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4155 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1255 29),Z4951,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u44 44),(R Z5566 u87 87),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7370 u44 44) u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z560,(R (R Z4354 u56 56) u120 120),Z560,Z560⟩,⟨(R (R u28 Z1438 28) u60 60),(R Z5103 u87 87),(R (R u28 Z1438 28) u60 60),(R (R u28 Z1438 28) u60 60)⟩,⟨(R u45 Z2383 45),(R Z5724 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3462,(R (R Z7482 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,(R (R Z7571 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R (R Z694 u13 13) u16 16),Z4424,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5144 u56 56) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2459 u16 16),(R (R (R Z5807 u56 56) u102 102) u120 120),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z175,Z3739,(R (R Z7829 u44 44) u108 108),Z175⟩,⟨Z990,Z4656,Z990,Z990⟩,⟨Z1789,(R Z5313 u87 87),Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4016 u102 102),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1140,Z4826,Z1140,Z1140⟩,⟨(R u39 Z1993 39),Z5466,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u62 Z2964 62),(R (R Z7130 u44 44) u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z495,(R Z4220 u102 102),Z495,Z495⟩,⟨Z1327,Z5001,Z1327,Z1327⟩,⟨(R Z2211 u44 44),(R (R Z5604 u56 56) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u62 Z3267 62),(R (R Z7418 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,Z7622,(R u1 Z42 1)⟩,⟨Z767,(R (R Z4455 u56 56) u120 120),Z767,Z767⟩,⟨(R u29 Z1564 29),Z5197,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6736,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z193,Z3797,Z193,Z193⟩,⟨(R u28 Z1009 28),(R (R Z4718 u56 56) u120 120),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1830,Z5356,Z1830,Z1830⟩,⟨(R u49 Z2688 49),Z6974,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z363,Z4062,Z363,Z363⟩,⟨Z1170,Z4858,Z1170,Z1170⟩,⟨Z2043,Z5502,Z2043,Z2043⟩,⟨(R u124 Z3026 124),(R (R Z7189 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z511,Z4272,Z511,Z511⟩,⟨(R u28 Z1364 28),(R (R Z5053 u56 56) u120 120),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u45 Z2299 45),Z5653,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,Z7684,(R u1 Z90 1)⟩,⟨Z894,(R Z4519 u102 102),Z894,Z894⟩,⟨Z1641,(R Z5230 u87 87),Z1641,Z1641⟩,⟨(R u49 Z2525 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z260,Z3866,Z260,Z260⟩,⟨(R Z1041 u92 92),(R (R Z4764 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1865 u108 108),Z5402,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7056,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z391,Z4123,Z391,Z391⟩,⟨(R Z1224 u56 56),(R Z4912 u102 102),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2110 109),(R Z5535 u87 87),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3083 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z545,Z4323,Z545,Z545⟩,⟨Z1412,(R (R Z5084 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2333 45),(R (R Z5694 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3399,(R (R Z7467 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R (R Z7778 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z936,(R (R Z4575 u56 56) u120 120),Z936,Z936⟩,⟨Z1712,(R (R Z5264 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2575,Z6852,Z2575,Z2575⟩⟩,⟨⟨Z294,Z3974,Z294,Z294⟩,⟨Z1111,(R Z4799 u87 87),Z1111,Z1111⟩,⟨Z1936,Z5432,Z1936,Z1936⟩,⟨(R (R Z2839 u87 87) u103 103),(R (R Z7088 u44 44) u108 108),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4171,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R Z4957 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z5572 u87 87),Z2171,Z2171⟩,⟨(R Z3233 u61 61),(R (R Z7398 u16 16) u80 80),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z564,Z4368,Z564,Z564⟩,⟨(R u29 Z1477 29),(R (R (R Z5111 u56 56) u87 87) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5738,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3467,Z7496,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z7589,(R u65 Z27 65)⟩,⟨Z715,Z4431,Z715,Z715⟩,⟨(R u93 Z1527 93),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,(R (R Z5843 u56 56) u120 120),Z2475,Z2475⟩⟩,⟨⟨Z180,Z3759,Z180,Z180⟩,⟨(R u28 Z994 28),Z4670,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1812 u103 103),(R (R Z5323 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2626,(R (R Z6934 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z347 u87 87),Z4032,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1145,Z4837,Z1145,Z1145⟩,⟨(R u39 Z2000 39),(R Z5475 u102 102),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 Z2976 124),(R (R Z7145 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z499,(R (R Z4238 u56 56) u120 120),Z499,Z499⟩,⟨Z1350,Z5007,Z1350,Z1350⟩,⟨Z2215,(R Z5619 u102 102),Z2215,Z2215⟩,⟨(R u124 Z3296 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,(R (R Z7645 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4475,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),Z5207,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6766,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1021,Z4736,Z1021,Z1021⟩,⟨(R Z1840 u44 44),Z5362,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2719 113),Z7005,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,Z4074,Z372,Z372⟩,⟨Z1174,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1174,Z1174⟩,⟨Z2074,(R Z5514 u87 87),Z2074,Z2074⟩,⟨(R u124 Z3031 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z519,Z4288,Z519,Z519⟩,⟨Z1374,Z5061,Z1374,Z1374⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5658,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3337,(R (R Z7452 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z7742,(R u1 Z100 1)⟩,⟨Z920,Z4535,Z920,Z920⟩,⟨(R (R Z1655 u80 80) u92 92),Z5237,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2531 49),Z6800,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z264,Z3875,Z264,Z264⟩,⟨(R u93 Z1076 93),Z4771,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),Z5411,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,(R (R Z7069 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z400 u80 80),Z4130,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1244,(R Z4923 u87 87),Z1244,Z1244⟩,⟨(R u109 Z2122 109),(R Z5541 u87 87),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7302 u16 16) u80 80),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z550,Z4332,Z550,Z550⟩,⟨(R u28 Z1418 28),Z5090,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5704 u56 56) u120 120),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3434,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R (R Z7797 u44 44) u108 108),Z141⟩,⟨Z955,(R Z4595 u102 102),Z955,Z955⟩,⟨Z1753,(R Z5279 u102 102),Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R (R Z6865 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3990,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1118,(R Z4804 u102 102),Z1118,Z1118⟩,⟨Z1945,Z5442,Z1945,Z1945⟩,⟨(R u49 Z2907 49),Z7099,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z460,(R (R Z4176 u56 56) u120 120),Z460,Z460⟩,⟨(R u93 Z1293 93),(R Z4966 u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u108 108),(R Z5580 u87 87),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3242,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u28 Z573 28),(R (R Z4385 u87 87) u102 102),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u93 Z1486 93),Z5122,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z5749 u56 56) u120 120),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3495,(R (R Z7524 u44 44) u108 108),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3506,(R (R Z7549 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4406 u56 56) u87 87) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,Z5132,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z159,Z3719,Z7808,Z159⟩,⟨Z982,(R (R (R Z4606 u56 56) u102 102) u120 120),Z982,Z982⟩,⟨(R Z1763 u102 102),(R (R Z5294 u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2591 49),Z6874,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z308,Z3997,Z308,Z308⟩,⟨Z1124,(R Z4813 u87 87),Z1124,Z1124⟩,⟨Z1950,Z5449,Z1950,Z1950⟩,⟨(R u113 Z2934 113),Z7110,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,Z4202,Z478,Z478⟩,⟨(R u28 Z1311 28),(R (R (R Z4975 u56 56) u87 87) u120 120),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R Z2188 u108 108),(R (R Z5594 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3255,(R (R Z7410 u16 16) u80 80),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,Z7608,(R u65 Z32 65)⟩,⟨(R Z722 u77 77),Z4443,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1534 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z5865 u56 56) u120 120),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z186,Z3765,Z186,Z186⟩,⟨(R u28 Z1000 28),Z4691,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1818,(R Z5335 u87 87),Z1818,Z1818⟩,⟨(R u124 Z2662 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4046,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1154,(R (R Z4845 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u39 Z2031 39),Z5489,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2997 u126 126),(R (R Z7154 u44 44) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z504,Z4254,Z504,Z504⟩,⟨(R Z1356 u92 92),(R Z5028 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2237 u108 108),(R (R Z5634 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3317,(R (R Z7429 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,Z7663,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4495,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5217,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1031,Z4750,Z1031,Z1031⟩,⟨Z1850,(R (R Z5369 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u62 Z2743 62),(R (R Z7019 u44 44) u108 108),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z379 u16 16),Z4094,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1206,(R (R Z4894 u56 56) u120 120),Z1206,Z1206⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5523 u87 87) u102 102),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3038,Z7225,Z3038,Z3038⟩⟩,⟨⟨Z531,Z4310,Z531,Z531⟩,⟨Z1403,Z5073,Z1403,Z1403⟩,⟨(R u109 Z2319 109),(R Z5674 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R (R Z7457 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z113,Z3680,(R (R Z7750 u44 44) u108 108),Z113⟩,⟨Z926,Z4551,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5243 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z275,Z3880,Z275,Z275⟩,⟨Z1098,Z4784,Z1098,Z1098⟩,⟨(R u109 Z1917 109),(R (R Z5422 u87 87) u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2805,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z2805,Z2805⟩⟩,⟨⟨(R Z405 u80 80),Z4144,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z4943 u102 102),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2156,(R (R Z5552 u87 87) u102 102),Z2156,Z2156⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7336 u44 44) u108 108),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z557,Z4351,Z557,Z557⟩,⟨(R u28 Z1427 28),(R (R Z5098 u56 56) u120 120),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u109 Z2362 109),(R Z5719 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3456,(R (R Z7479 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z7557,(R u65 Z20 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4420 u87 87),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5139 u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2456 u44 44),(R Z5801 u102 102),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z172,Z3735,(R (R Z7824 u44 44) u108 108),Z172⟩,⟨Z986,(R Z4620 u102 102),Z986,Z986⟩,⟨(R u39 Z1782 39),(R (R Z5303 u56 56) u120 120),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2605 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4004,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1134,(R Z4821 u87 87),Z1134,Z1134⟩,⟨(R u39 Z1984 39),Z5459,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u62 Z2952 62),Z7114,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z489,Z4211,Z489,Z489⟩,⟨(R u28 Z1321 28),Z4990,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2205,Z5601,Z2205,Z2205⟩,⟨(R Z3261 u125 125),(R (R Z7415 u16 16) u80 80),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R (R Z7616 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4452,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5189 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z190,Z3773,Z190,Z190⟩,⟨(R u28 Z1004 28),(R (R Z4696 u56 56) u120 120),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1824,(R (R Z5348 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u124 Z2674 124),(R (R Z6945 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z357,Z4051,Z357,Z357⟩,⟨Z1164,Z4852,Z1164,Z1164⟩,⟨(R u39 Z2037 39),(R (R Z5495 u56 56) u120 120),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3018,Z7166,Z3018,Z3018⟩⟩,⟨⟨Z508,Z4266,Z508,Z508⟩,⟨Z1360,(R (R Z5043 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2241,(R (R Z5643 u56 56) u120 120),Z2241,Z2241⟩,⟨Z3323,(R (R Z7433 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z87,Z3620,(R (R Z7672 u44 44) u108 108),Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4500 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R Z5224 u87 87),Z1606,Z1606⟩,⟨Z2522,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z251,Z3855,Z251,Z251⟩,⟨Z1038,Z4755,Z1038,Z1038⟩,⟨Z1857,(R (R (R Z5386 u56 56) u102 102) u120 120),Z1857,Z1857⟩,⟨(R Z2757 u56 56),Z7033,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z385,(R (R Z4108 u56 56) u120 120),Z385,Z385⟩,⟨Z1213,(R Z4907 u87 87),Z1213,Z1213⟩,⟨(R u45 Z2095 45),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3051,(R (R Z7265 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z542,(R Z4315 u87 87),Z542,Z542⟩,⟨(R Z1409 u92 92),(R Z5079 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2330 45),Z5687,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3393,(R (R Z7462 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R (R Z7769 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z932,Z4564,Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6824,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3884,Z285,Z285⟩,⟨Z1105,(R Z4790 u102 102),Z1105,Z1105⟩,⟨Z1930,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1930,Z1930⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z7079 u16 16) u80 80),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4162,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1266 29),(R Z4952 u87 87),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2161,(R Z5567 u87 87),Z2161,Z2161⟩,⟨Z3211,(R (R Z7378 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z561,(R (R Z4355 u56 56) u120 120),Z561,Z561⟩,⟨(R (R u28 Z1439 28) u60 60),(R (R Z5106 u87 87) u102 102),(R (R u28 Z1439 28) u60 60),(R (R u28 Z1439 28) u60 60)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5733,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3463,(R (R Z7485 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,Z7572,(R u65 Z24 65)⟩,⟨(R (R Z695 u13 13) u16 16),Z4426,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),Z5147,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R (R Z5813 u56 56) u102 102) u120 120),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z176,Z3741,(R (R Z7831 u44 44) u108 108),Z176⟩,⟨(R u28 Z991 28),(R (R Z4657 u56 56) u120 120),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1799,Z5316,Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z321,Z4023,Z321,Z321⟩,⟨Z1142,Z4827,Z1142,Z1142⟩,⟨(R u39 Z1996 39),Z5467,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 Z2965 62),(R (R Z7138 u44 44) u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z496,Z4226,Z496,Z496⟩,⟨Z1332,(R Z5003 u102 102),Z1332,Z1332⟩,⟨(R Z2212 u44 44),Z5607,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z3268 62),(R (R Z7419 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,Z7623,(R u1 Z43 1)⟩,⟨Z768,(R (R Z4456 u56 56) u120 120),Z768,Z768⟩,⟨(R u29 Z1565 29),(R Z5199 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1016,(R (R Z4719 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1831,Z5357,Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R (R Z6975 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,(R Z4065 u87 87),Z365,Z365⟩,⟨Z1171,(R (R Z4864 u56 56) u120 120),Z1171,Z1171⟩,⟨Z2045,(R (R Z5505 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u124 Z3028 124),(R (R Z7190 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z512,Z4274,Z512,Z512⟩,⟨(R u28 Z1368 28),Z5057,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2302 45),(R Z5654 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,(R (R Z7447 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,(R (R Z7734 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z905,Z4525,Z905,Z905⟩,⟨Z1647,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1647,Z1647⟩,⟨(R u49 Z2526 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1042,Z4768,Z1042,Z1042⟩,⟨(R Z1866 u108 108),(R (R Z5404 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7061 u44 44) u108 108),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z392,Z4124,Z392,Z392⟩,⟨Z1238,Z4916,Z1238,Z1238⟩,⟨(R u109 Z2115 109),(R Z5536 u87 87),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3089 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z546,Z4324,Z546,Z546⟩,⟨(R u28 Z1414 28),Z5087,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2334 45),Z5697,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3417,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R (R Z7779 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z941,(R (R Z4576 u56 56) u120 120),Z941,Z941⟩,⟨Z1723,(R Z5268 u102 102),Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3979,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1114,Z4800,Z1114,Z1114⟩,⟨Z1937,(R Z5434 u102 102),Z1937,Z1937⟩,⟨(R u49 Z2895 49),Z7090,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4172,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z4961,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2179,(R (R (R Z5573 u56 56) u87 87) u120 120),Z2179,Z2179⟩,⟨(R Z3234 u61 61),(R (R Z7399 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z565,(R Z4369 u87 87),Z565,Z565⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5114 u87 87),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2394 45),(R (R Z5739 u56 56) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3488,Z7500,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,(R (R Z7590 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z4432,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),(R Z5164 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u108 108),(R (R Z5849 u56 56) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z181,Z3761,Z181,Z181⟩,⟨Z996,Z4671,Z996,Z996⟩,⟨(R Z1813 u103 103),Z5326,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6936 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4033 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1146,Z4838,Z1146,Z1146⟩,⟨(R u39 Z2001 39),(R Z5476 u102 102),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2986 124),Z7147,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z500,(R (R Z4239 u56 56) u120 120),Z500,Z500⟩,⟨Z1352,(R (R Z5008 u56 56) u120 120),Z1352,Z1352⟩,⟨Z2230,(R Z5620 u102 102),Z2230,Z2230⟩,⟨(R u124 Z3297 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R (R Z7653 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4476,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1569 29),(R Z5208 u87 87),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6770,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1022,Z4738,Z1022,Z1022⟩,⟨(R Z1842 u44 44),Z5363,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2720 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4075,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1201,(R Z4875 u102 102),Z1201,Z1201⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z5516 u87 87),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3032 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z522,Z4292,Z522,Z522⟩,⟨Z1376,Z5062,Z1376,Z1376⟩,⟨(R u109 Z2313 109),(R (R Z5659 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R Z7453 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3674,Z7743,(R u1 Z101 1)⟩,⟨Z921,Z4536,Z921,Z921⟩,⟨(R Z1656 u80 80),(R Z5238 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z265,Z3876,Z265,Z265⟩,⟨(R u93 Z1077 93),Z4773,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R (R Z5414 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u39 Z2801 39),(R (R Z7070 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4134 u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1248 u87 87),Z4924,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2133,(R (R Z5542 u87 87) u102 102),Z2133,Z2133⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7306 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z551,(R Z4335 u102 102),Z551,Z551⟩,⟨(R u28 Z1419 28),(R Z5093 u102 102),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 Z2338 45),(R Z5708 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z146,Z3712,(R (R Z7798 u44 44) u108 108),Z146⟩,⟨Z959,(R Z4596 u102 102),Z959,Z959⟩,⟨(R Z1759 u102 102),(R Z5280 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2586 49),(R (R Z6866 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3991,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1119,Z4806,Z1119,Z1119⟩,⟨Z1946,Z5444,Z1946,Z1946⟩,⟨(R u49 Z2908 49),(R (R Z7100 u44 44) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z470,Z4187,Z470,Z470⟩,⟨Z1304,(R Z4967 u87 87),Z1304,Z1304⟩,⟨(R Z2184 u108 108),(R (R (R Z5583 u56 56) u87 87) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3243,(R (R Z7405 u16 16) u80 80),Z3243,Z3243⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4387 u87 87) u102 102),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u93 Z1489 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z5754 u102 102),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3498,(R (R Z7532 u44 44) u108 108),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R (R Z7550 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z4407 u56 56) u87 87) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1501 29),Z5133,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z5785 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z160,Z3721,(R (R Z7818 u44 44) u108 108),Z160⟩,⟨(R Z983 u87 87),(R (R (R Z4607 u56 56) u102 102) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1765,Z5297,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6875,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3998,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1125,(R Z4815 u87 87),Z1125,Z1125⟩,⟨(R u39 Z1980 39),(R (R Z5450 u56 56) u120 120),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2939 113),(R (R Z7111 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z483,Z4203,Z483,Z483⟩,⟨Z1315,(R Z4978 u87 87),Z1315,Z1315⟩,⟨Z2189,Z5597,Z2189,Z2189⟩,⟨(R Z3258 u125 125),(R (R Z7411 u16 16) u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R (R Z7613 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z724,Z4447,Z724,Z724⟩,⟨(R Z1552 u126 126),Z5182,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6716 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z187,Z3767,Z187,Z187⟩,⟨Z1001,(R (R Z4693 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1819,(R (R (R Z5336 u56 56) u87 87) u120 120),Z1819,Z1819⟩,⟨(R u124 Z2663 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z353,Z4047,Z353,Z353⟩,⟨Z1155,Z4848,Z1155,Z1155⟩,⟨(R u39 Z2032 39),(R (R Z5490 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2999,(R (R Z7157 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z505,(R Z4260 u87 87),Z505,Z505⟩,⟨(R Z1357 u92 92),(R (R Z5038 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2238 u108 108),Z5638,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,(R (R Z7430 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R (R Z7667 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4496,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3850,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1034,Z4751,Z1034,Z1034⟩,⟨Z1851,Z5372,Z1851,Z1851⟩,⟨(R u62 Z2751 62),(R (R Z7021 u44 44) u108 108),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z380,(R (R Z4105 u56 56) u120 120),Z380,Z380⟩,⟨Z1207,Z4897,Z1207,Z1207⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5525 u87 87),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3041,(R (R Z7231 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z536,Z4312,Z536,Z536⟩,⟨Z1406,(R Z5074 u87 87),Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R Z5675 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3361,(R (R Z7459 u16 16) u80 80),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R (R Z7751 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z927,Z4552,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5249 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6813,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨Z1099,(R Z4785 u87 87),Z1099,Z1099⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5424 u87 87),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u39 Z2807 39),(R (R Z7076 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1253 u120 120),Z4946,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2157 u44 44),(R (R (R (R Z5555 u56 56) u87 87) u102 102) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7355 u44 44) u108 108),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z558,Z4352,Z558,Z558⟩,⟨(R u28 Z1430 28),Z5101,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z5720 u102 102),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3458,(R (R Z7480 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z7563,(R u65 Z21 65)⟩,⟨Z671,Z4422,Z671,Z671⟩,⟨(R u29 Z1505 29),Z5141,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R Z5803 u56 56) u102 102) u120 120),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z173,Z3737,(R (R Z7826 u44 44) u108 108),Z173⟩,⟨(R Z988 u87 87),Z4651,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u39 Z1783 39),Z5306,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2612 113),Z6896,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z317,Z4007,Z317,Z317⟩,⟨Z1135,(R (R (R Z4822 u56 56) u87 87) u120 120),Z1135,Z1135⟩,⟨(R u39 Z1987 39),(R (R Z5460 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 Z2953 62),Z7116,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z491,Z4215,Z491,Z491⟩,⟨(R u28 Z1322 28),Z4997,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2209,Z5602,Z2209,Z2209⟩,⟨(R Z3263 u125 125),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R (R Z7617 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z4453 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R Z5194 u87 87),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6734,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z191,Z3793,Z191,Z191⟩,⟨(R u28 Z1006 28),Z4706,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1825,Z5352,Z1825,Z1825⟩,⟨(R Z2677 u120 120),Z6954,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z359,Z4055,Z359,Z359⟩,⟨Z1167,Z4854,Z1167,Z1167⟩,⟨(R u39 Z2039 39),Z5498,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3021 u60 60),(R (R Z7173 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z509,Z4268,Z509,Z509⟩,⟨(R u28 Z1362 28),(R (R Z5047 u56 56) u120 120),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u45 Z2297 45),Z5646,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3324,(R (R Z7444 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7678,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z4511,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u28 Z1624 28),(R (R Z5226 u87 87) u102 102),(R u28 Z1624 28),(R u28 Z1624 28)⟩,⟨(R u49 Z2523 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z255,Z3857,Z255,Z255⟩,⟨(R Z1039 u92 92),Z4756,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1860,(R Z5389 u102 102),Z1860,Z1860⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7046 u44 44) u108 108),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z386,Z4118,Z386,Z386⟩,⟨Z1215,Z4908,Z1215,Z1215⟩,⟨(R u45 Z2096 45),(R Z5531 u87 87),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3079 124),(R (R Z7274 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z543,Z4318,Z543,Z543⟩,⟨(R Z1410 u92 92),Z5081,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z5689 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3395,(R (R Z7463 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R (R Z7776 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z933,Z4568,Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5261,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z287,Z3885,Z287,Z287⟩,⟨Z1107,Z4794,Z1107,Z1107⟩,⟨Z1931,(R Z5430 u87 87),Z1931,Z1931⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z7080 u16 16) u80 80),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4163,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1267 29),Z4953,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2162 u44 44),(R (R (R Z5568 u56 56) u87 87) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3216,(R (R Z7379 u44 44) u108 108),Z3216,Z3216⟩⟩,⟨⟨Z562,(R (R Z4356 u56 56) u120 120),Z562,Z562⟩,⟨(R u29 Z1470 29),(R Z5109 u87 87),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),(R (R Z5734 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3464,(R (R Z7494 u44 44) u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z7573,(R u65 Z25 65)⟩,⟨(R Z696 u13 13),Z4427,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5153 u56 56) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z5839 u56 56) u120 120),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨Z178,Z3756,Z7833,Z178⟩,⟨Z992,(R (R Z4659 u56 56) u120 120),Z992,Z992⟩,⟨Z1800,(R Z5318 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,Z4026,Z328,Z328⟩,⟨Z1143,Z4833,Z1143,Z1143⟩,⟨(R u39 Z1998 39),(R (R Z5469 u56 56) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2970 u60 60),Z7140,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z497,Z4227,Z497,Z497⟩,⟨Z1341,Z5005,Z1341,Z1341⟩,⟨(R Z2213 u44 44),(R Z5608 u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3274,(R (R Z7420 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7632,(R u1 Z45 1)⟩,⟨(R (R Z771 u77 77) u80 80),Z4467,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1566 29),Z5203,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3810,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1018,(R (R Z4720 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1834,Z5358,Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z4070,Z366,Z366⟩,⟨Z1172,(R Z4869 u102 102),Z1172,Z1172⟩,⟨Z2048,(R Z5509 u87 87),Z2048,Z2048⟩,⟨(R u124 Z3029 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z513,(R Z4280 u102 102),Z513,Z513⟩,⟨(R u28 Z1369 28),Z5058,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2303 45),Z5656,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R (R Z7448 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3654,Z7737,(R u1 Z92 1)⟩,⟨Z906,Z4527,Z906,Z906⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5234 u87 87),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2527 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z262,Z3873,Z262,Z262⟩,⟨(R u29 Z1044 29),Z4769,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1868 u108 108),Z5407,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7067,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z395,Z4126,Z395,Z395⟩,⟨Z1239,(R (R Z4917 u56 56) u120 120),Z1239,Z1239⟩,⟨(R u109 Z2116 109),(R Z5537 u87 87),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7299 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z547,Z4327,Z547,Z547⟩,⟨(R u28 Z1415 28),(R Z5088 u87 87),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5698 u56 56) u120 120),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3427,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R (R Z7781 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z953,Z4588,Z953,Z953⟩,⟨Z1735,(R (R Z5273 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2577 49),(R (R Z6863 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3983,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1116,Z4801,Z1116,Z1116⟩,⟨Z1940,Z5438,Z1940,Z1940⟩,⟨(R u49 Z2901 49),Z7094,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4174 u56 56) u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1287 93),(R (R Z4962 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,(R Z5576 u87 87),Z2180,Z2180⟩,⟨(R Z3235 u61 61),(R (R Z7402 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z567,(R Z4370 u87 87),Z567,Z567⟩,⟨(R u93 Z1484 93),Z5115,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R (R Z5743 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,(R (R Z7505 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3543,(R (R Z7598 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z719 u77 77) u80 80),(R Z4434 u102 102),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1529 93),Z5173,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5853 u56 56) u120 120),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3762,Z182,Z182⟩,⟨(R u28 Z997 28),(R (R Z4678 u56 56) u120 120),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1814 u103 103),(R Z5328 u87 87),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2652 u60 60),(R (R Z6937 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z4034 u56 56) u120 120),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1147,(R Z4840 u102 102),Z1147,Z1147⟩,⟨(R u39 Z2002 39),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2987 124),Z7148,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z501,(R (R Z4240 u56 56) u120 120),Z501,Z501⟩,⟨Z1353,(R (R Z5017 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2232,(R (R (R Z5621 u56 56) u102 102) u120 120),Z2232,Z2232⟩,⟨Z3300,(R (R Z7426 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,Z7656,(R u65 Z65 65)⟩,⟨(R Z776 u77 77),(R Z4479 u102 102),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1580 93),Z5209,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,Z4739,Z1025,Z1025⟩,⟨Z1845,Z5366,Z1845,Z1845⟩,⟨(R Z2731 u125 125),Z7011,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z375 u16 16),Z4078,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1202,Z4884,Z1202,Z1202⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R (R Z5517 u56 56) u87 87) u120 120),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u124 Z3033 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z524,Z4296,Z524,Z524⟩,⟨Z1386,(R Z5064 u102 102),Z1386,Z1386⟩,⟨(R u109 Z2314 109),Z5662,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3340,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,Z7744,(R u1 Z102 1)⟩,⟨Z922,(R (R Z4538 u56 56) u120 120),Z922,Z922⟩,⟨(R (R Z1657 u80 80) u92 92),Z5240,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2549 113),Z6805,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z266,Z3877,Z266,Z266⟩,⟨(R u93 Z1088 93),(R Z4775 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5418 u87 87),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2802,(R (R Z7072 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z402,(R Z4136 u87 87),Z402,Z402⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z4928 u102 102),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2136,(R Z5544 u87 87),Z2136,Z2136⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7313 u44 44) u108 108),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z554,Z4342,Z554,Z554⟩,⟨(R u28 Z1421 28),Z5095,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5712,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3452,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z147,Z3715,(R (R Z7799 u44 44) u108 108),Z147⟩,⟨Z960,(R Z4599 u102 102),Z960,Z960⟩,⟨(R Z1760 u102 102),(R (R (R Z5281 u56 56) u102 102) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z6868 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,(R Z3994 u87 87),Z300,Z300⟩,⟨Z1120,Z4808,Z1120,Z1120⟩,⟨Z1947,(R Z5445 u102 102),Z1947,Z1947⟩,⟨(R u113 Z2921 113),Z7102,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,Z4188,Z471,Z471⟩,⟨Z1307,(R (R Z4970 u87 87) u102 102),Z1307,Z1307⟩,⟨(R Z2185 u108 108),Z5587,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3244,(R (R Z7406 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4394 u87 87),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1490 93),Z5126,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,Z7535,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R (R Z7551 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R (R Z615 u92 92) u108 108),(R (R (R Z4408 u56 56) u87 87) u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R Z5796 u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z161,Z3722,(R (R Z7819 u44 44) u108 108),Z161⟩,⟨(R Z984 u87 87),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u39 Z1770 39),(R (R Z5299 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3999,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1132,(R (R Z4817 u87 87) u102 102),Z1132,Z1132⟩,⟨(R u39 Z1981 39),Z5453,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2942 u125 125),Z7112,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z486,Z4207,Z486,Z486⟩,⟨Z1316,Z4980,Z1316,Z1316⟩,⟨Z2203,Z5598,Z2203,Z2203⟩,⟨(R Z3259 u125 125),(R (R Z7413 u16 16) u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3559,(R (R Z7614 u44 44) u108 108),Z35⟩,⟨(R (R Z745 u13 13) u16 16),Z4449,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1553,(R (R Z5183 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6726,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z188,Z3769,Z188,Z188⟩,⟨Z1002,(R (R Z4694 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1821,(R Z5339 u87 87),Z1821,Z1821⟩,⟨(R u124 Z2668 124),(R (R Z6942 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z354,Z4048,Z354,Z354⟩,⟨Z1158,Z4849,Z1158,Z1158⟩,⟨(R u39 Z2034 39),Z5493,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3011,Z7158,Z3011,Z3011⟩⟩,⟨⟨Z506,Z4262,Z506,Z506⟩,⟨Z1358,Z5041,Z1358,Z1358⟩,⟨(R Z2239 u108 108),(R (R Z5639 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3319,(R (R Z7431 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R (R Z7670 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4498 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),Z5221,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3852,Z247,Z247⟩,⟨(R Z1036 u92 92),Z4752,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1854,(R (R Z5378 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u62 Z2752 62),Z7022,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z382,(R (R Z4106 u56 56) u120 120),Z382,Z382⟩,⟨Z1209,(R (R Z4900 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2083,(R Z5526 u87 87),Z2083,Z2083⟩,⟨Z3043,(R (R Z7258 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z539,(R Z4313 u87 87),Z539,Z539⟩,⟨(R Z1407 u92 92),Z5076,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R (R Z5676 u56 56) u102 102) u120 120),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3380,(R (R Z7460 u16 16) u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R (R Z7753 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z930,(R Z4556 u102 102),Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5254 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6817,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1101,Z4787,Z1101,Z1101⟩,⟨Z1925,(R Z5425 u87 87),Z1925,Z1925⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7077 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,(R (R Z4948 u56 56) u120 120),Z1254,Z1254⟩,⟨(R Z2158 u44 44),(R (R Z5558 u87 87) u102 102),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7363 u44 44) u108 108),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z559,(R (R Z4353 u56 56) u120 120),Z559,Z559⟩,⟨(R (R u28 Z1437 28) u60 60),(R Z5102 u87 87),(R (R u28 Z1437 28) u60 60),(R (R u28 Z1437 28) u60 60)⟩,⟨Z2382,(R (R (R Z5721 u56 56) u102 102) u120 120),Z2382,Z2382⟩,⟨Z3460,(R (R Z7481 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z7570,(R u65 Z22 65)⟩,⟨(R (R Z693 u13 13) u16 16),Z4423,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1506 29),Z5142,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z5806 u102 102),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z174,Z3738,(R (R Z7828 u44 44) u108 108),Z174⟩,⟨Z989,Z4655,Z989,Z989⟩,⟨Z1785,(R (R Z5309 u56 56) u120 120),Z1785,Z1785⟩,⟨(R u113 Z2613 113),Z6900,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4015 u102 102),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1136,(R Z4825 u87 87),Z1136,Z1136⟩,⟨(R u39 Z1989 39),Z5463,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u62 Z2963 62),Z7129,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z492,(R Z4219 u102 102),Z492,Z492⟩,⟨(R u28 Z1323 28),(R (R Z4998 u56 56) u120 120),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2210 u44 44),Z5603,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3264,(R (R Z7417 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,Z7618,(R u1 Z41 1)⟩,⟨(R Z750 u13 13),(R (R Z4454 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1557 29),Z5196,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z6735,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z192,Z3794,Z192,Z192⟩,⟨(R u28 Z1007 28),Z4707,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1828,(R Z5354 u102 102),Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z6963,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,Z4058,Z360,Z360⟩,⟨Z1169,(R (R Z4855 u56 56) u120 120),Z1169,Z1169⟩,⟨Z2041,(R (R Z5499 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z3023 u60 60),(R (R Z7181 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z510,Z4270,Z510,Z510⟩,⟨(R u28 Z1363 28),Z5050,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u45 Z2298 45),(R (R Z5649 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R (R Z7445 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,Z7681,(R u1 Z89 1)⟩,⟨Z883,Z4512,Z883,Z883⟩,⟨(R Z1630 u16 16),(R Z5229 u87 87),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2524 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z256,Z3861,Z256,Z256⟩,⟨(R Z1040 u92 92),Z4757,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1863,(R (R Z5399 u56 56) u120 120),Z1863,Z1863⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7053 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z389,Z4119,Z389,Z389⟩,⟨Z1218,Z4910,Z1218,Z1218⟩,⟨Z2107,(R (R Z5533 u87 87) u102 102),Z2107,Z2107⟩,⟨(R u124 Z3080 124),(R (R Z7275 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z544,Z4319,Z544,Z544⟩,⟨(R Z1411 u92 92),Z5083,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5692,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3397,(R (R Z7464 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R (R Z7777 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z934,Z4572,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3886,Z290,Z290⟩,⟨Z1108,(R (R Z4795 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1934,Z5431,Z1934,Z1934⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z7081 u16 16) u80 80),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4168,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1278,Z4954,Z1278,Z1278⟩,⟨Z2170,(R Z5571 u87 87),Z2170,Z2170⟩,⟨(R Z3232 u61 61),(R (R Z7380 u44 44) u108 108),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z563,Z4367,Z563,Z563⟩,⟨(R u29 Z1474 29),(R Z5110 u87 87),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),Z5737,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,Z7495,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,Z7577,(R u65 Z26 65)⟩,⟨Z714,Z4430,Z714,Z714⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5159 u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2469,Z5842,Z2469,Z2469⟩⟩,⟨⟨Z179,Z3758,Z7845,Z179⟩,⟨Z993,(R (R Z4660 u56 56) u120 120),Z993,Z993⟩,⟨Z1811,Z5320,Z1811,Z1811⟩,⟨(R u113 Z2617 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z4031,Z331,Z331⟩,⟨Z1144,(R (R Z4834 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u39 Z1999 39),(R Z5474 u102 102),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2975 124),Z7142,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z498,Z4235,Z498,Z498⟩,⟨Z1343,Z5006,Z1343,Z1343⟩,⟨(R Z2214 u44 44),(R (R Z5613 u56 56) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u62 Z3280 62),(R (R Z7422 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7644,(R u65 Z62 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z4470,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5204 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3813,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1019,Z4733,Z1019,Z1019⟩,⟨Z1837,(R (R Z5359 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z369,Z4071,Z369,Z369⟩,⟨Z1173,(R Z4871 u102 102),Z1173,Z1173⟩,⟨(R Z2056 u56 56),(R (R Z5512 u87 87) u102 102),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z3030 124),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z518,Z4286,Z518,Z518⟩,⟨(R u28 Z1370 28),(R Z5059 u87 87),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2306 45),Z5657,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R (R Z7449 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,(R (R Z7741 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z907,Z4534,Z907,Z907⟩,⟨(R Z1654 u92 92),Z5236,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2529 49),Z6793,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z3874,Z263,Z263⟩,⟨Z1065,(R Z4770 u87 87),Z1065,Z1065⟩,⟨(R Z1869 u108 108),(R (R Z5408 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7068 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z398,Z4128,Z398,Z398⟩,⟨Z1241,Z4920,Z1241,Z1241⟩,⟨(R u109 Z2121 109),(R (R (R Z5538 u56 56) u87 87) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z548,Z4331,Z548,Z548⟩,⟨(R u28 Z1416 28),Z5089,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u45 Z2336 45),Z5701,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3430,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,Z7787,(R u65 Z130 65)⟩,⟨Z954,(R Z4594 u102 102),Z954,Z954⟩,⟨Z1737,(R Z5278 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R (R Z6864 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3988,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1117,Z4802,Z1117,Z1117⟩,⟨Z1943,(R (R Z5439 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2902 49),Z7095,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z459,(R (R Z4175 u56 56) u120 120),Z459,Z459⟩,⟨(R u93 Z1292 93),Z4965,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,(R (R (R Z5577 u56 56) u87 87) u120 120),Z2182,Z2182⟩,⟨(R Z3237 u61 61),(R (R Z7403 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u28 Z568 28),(R Z4378 u87 87),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u93 Z1485 93),Z5116,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5746,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3493,Z7507,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3545,(R (R Z7605 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R (R Z720 u77 77) u80 80),(R Z4435 u102 102),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5856,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z184,Z3763,Z184,Z184⟩,⟨(R u28 Z998 28),(R (R Z4679 u56 56) u120 120),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1815,(R Z5329 u87 87),Z1815,Z1815⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6938 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R (R Z4035 u56 56) u120 120),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1151,Z4842,Z1151,Z1151⟩,⟨(R u39 Z2003 39),(R Z5480 u102 102),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2988 124),(R (R Z7152 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z502,Z4250,Z502,Z502⟩,⟨(R Z1354 u92 92),(R Z5024 u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2235,(R Z5624 u102 102),Z2235,Z2235⟩,⟨(R u124 Z3309 124),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R (R Z7660 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4487,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5213 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1027,Z4746,Z1027,Z1027⟩,⟨Z1847,Z5367,Z1847,Z1847⟩,⟨Z2734,Z7012,Z2734,Z2734⟩⟩,⟨⟨(R Z377 u16 16),Z4082,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1203,(R (R Z4885 u56 56) u120 120),Z1203,Z1203⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5520 u87 87),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3034 124),Z7202,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z525,(R (R Z4298 u56 56) u120 120),Z525,Z525⟩,⟨Z1400,Z5068,Z1400,Z1400⟩,⟨(R u109 Z2315 109),(R (R Z5668 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3341,(R (R Z7455 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,(R (R Z7748 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z923,(R (R Z4539 u56 56) u120 120),Z923,Z923⟩,⟨(R (R Z1658 u80 80) u92 92),Z5241,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2550 113),Z6806,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z267,Z3878,Z267,Z267⟩,⟨(R Z1091 u87 87),(R (R Z4780 u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5419 u87 87),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u39 Z2803 39),(R (R Z7073 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z403 u80 80),Z4138,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z4933 u56 56) u120 120),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2145,(R Z5546 u87 87),Z2145,Z2145⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7323,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z555,Z4343,Z555,Z555⟩,⟨(R u28 Z1424 28),Z5096,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2356 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R (R Z7474 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z148,Z3716,(R (R Z7800 u44 44) u108 108),Z148⟩,⟨Z970,(R Z4600 u102 102),Z970,Z970⟩,⟨(R Z1761 u102 102),(R Z5284 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2589 49),Z6869,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z303,(R Z3995 u87 87),Z303,Z303⟩,⟨Z1121,(R (R Z4809 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1948,Z5447,Z1948,Z1948⟩,⟨(R u113 Z2927 113),Z7104,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z472,Z4192,Z472,Z472⟩,⟨(R u28 Z1309 28),(R Z4972 u87 87),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R Z2186 u108 108),(R Z5589 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3245,(R (R Z7407 u16 16) u80 80),Z3245,Z3245⟩⟩,⟨⟨Z593,(R Z4403 u87 87),Z593,Z593⟩,⟨(R u93 Z1493 93),Z5127,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R (R Z5770 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3503,(R (R Z7547 u44 44) u108 108),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41213 ok41213)
