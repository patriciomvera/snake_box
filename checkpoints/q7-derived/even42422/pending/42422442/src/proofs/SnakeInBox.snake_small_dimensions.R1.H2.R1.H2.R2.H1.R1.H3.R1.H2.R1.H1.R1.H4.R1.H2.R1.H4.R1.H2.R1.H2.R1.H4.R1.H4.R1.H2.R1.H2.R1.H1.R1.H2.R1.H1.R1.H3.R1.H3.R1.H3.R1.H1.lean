import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s39648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 114359276273686) (lf 57349)) (node (lf 8486285992611741450374) (lf 900814494413422636) (lf 17181818990) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 8855401009271242670104) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 138001997414448) (lf 1990887) (lf 1990887))) (node (node (lf 9740205152083657170948) (lf 3342663) (lf 140753863868448) (lf 9740205152083657170948)) (node (lf 130304812884109) (lf 109964249645128) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035945575462789314) (lf 9298077839840896450600) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789388457) (lf 6124949611188743929864) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12147925139) (lf 3408249) (lf 1153035864956862502) (lf 12147925139)) (node (lf 134702322573477) (lf 11274928168) (lf 134702322573477) (lf 134702322573477)) (node (lf 1062963875027648652) (lf 918834384776822838) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131957436268718) (lf 8707754990291166740488) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 221203) (lf 16107724912) (lf 1153049060304551992) (lf 221203)) (node (lf 3825639449) (lf 16912449614) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 1130511268139532302) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259798) (lf 828740400520232974) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 1071946878649925664) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 918829992434565166) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738221944865) (lf 7084333437505344225310) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315693605) (lf 1130534360702631992) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3342675) (lf 7305739405685070168100) (lf 9597722763)) (node (lf 96218744414351) (lf 117653516173379) (lf 96218744414351) (lf 96218744414351)) (node (lf 12101532530700077023300) (lf 864785691690139692) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15772246187) (lf 882780298318970888) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447000599) (lf 3408255) (lf 1071957873766367280) (lf 47832447000599)) (node (lf 65424767508519) (lf 98967723868206) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750412361) (lf 8855355999663247949896) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 8781695088973470040072) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 999903581552427150) (lf 918817891968114712) (lf 127556503011396) (lf 999903581552427150)) (node (lf 7084382990303170461848) (lf 9297870665461944008728) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778267) (lf 1130537656821645332) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 127552879132686) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 12348489760) (lf 11074183301)) (node (lf 128105521160357) (lf 1008905283517022260) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 1080950779504345118) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 16845946950) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891447050372) (lf 3490145) (lf 127554355527716) (lf 918828891447050372)) (node (lf 62125695672361) (lf 94568200896536) (lf 62125695672361) (lf 62125695672361)) (node (lf 1044949476249731208) (lf 864786791201767470) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127639757) (lf 6789149491433807593480) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532423) (lf 11677319203) (lf 15972810800) (lf 118208171532423)) (node (lf 101717107859607) (lf 123157382692916) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159329734856) (lf 1130504670667014152) (lf 123159329734856) (lf 123159329734856)) (node (lf 1153054011597586640) (lf 1153030365653811212) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 29140078370853) (lf 810734798842003486) (lf 129755660517446) (lf 29140078370853)) (node (lf 1548467) (lf 7379481339386699038744) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 138002668584992) (lf 794719) (lf 794719)) (node (lf 210014103650366) (lf 101165002326036) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1044949469739221024) (lf 13355786375)) (node (lf 15772016811) (lf 918839882200670272) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 7895990182247599030312) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 16846323828) (lf 16577781959) (lf 16577781959))) (node (node (lf 95668115988618) (lf 3195245) (lf 1098969576328527910) (lf 95668115988618)) (node (lf 16308920467) (lf 100066161770526) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947084) (lf 7379562419573154644020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 8560117987306438590472) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18143619751945) (lf 13691543628) (lf 8560172056890246201400) (lf 18143619751945)) (node (lf 1515577) (lf 131954281152576) (lf 1515577) (lf 1515577)) (node (lf 16443285653) (lf 1130504670935449612) (lf 16443285653) (lf 16443285653)) (node (lf 139104664576181) (lf 9529720846) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368103) (lf 1134996726899245086) (lf 8781713142954398154832) (lf 1368103)) (node (lf 8389107757) (lf 7896026202248525037592) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600452128) (lf 1130537657895387172) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326211) (lf 6789140491931134230550) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 127553416003606) (lf 1204357)) (node (lf 26940786663461) (lf 94563235029036) (lf 1153052362329145452) (lf 26940786663461)) (node (lf 516143) (lf 6420223629252828135454) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 138004547862576) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 3375437) (lf 91270471270436) (lf 92919001325701)) (node (lf 1062952877763674252) (lf 1080973874818842696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1035945575395639430) (lf 7084333445201925619756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 639585917098639368) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10268876933) (lf 3539321) (lf 135251071254566) (lf 10268876933)) (node (lf 101716973625493) (lf 138549740404776) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028197556239) (lf 1135007169977630774) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 8560226073697495678984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1540244) (lf 734173610880778264) (lf 108864805060676) (lf 1540244)) (node (lf 3825541145) (lf 131956428636256) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 1130531059349127182) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805122822326) (lf 1071934784022118414) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 936839987327189024) (lf 2483101701)) (node (lf 31339370061833) (lf 1080959579020197934) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779568160) (lf 7527082316872943042590) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 140754334187576) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3473751) (lf 9076626836764408348708) (lf 13624270987)) (node (lf 1071961176664260774) (lf 131954482479182) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 110514274869385) (lf 9298059827641410191404) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 1044909887320227848) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615582834835) (lf 3539327) (lf 936856480001851440) (lf 100615582834835)) (node (lf 65424633159703) (lf 112161863598126) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843418185) (lf 9298122893429356281928) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 76969035431948) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 53330676293657) (lf 1008889885857701912) (lf 135253084520516) (lf 53330676293657)) (node (lf 864792845495894168) (lf 7379454317788934766616) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827019) (lf 137998776008726) (lf 1827019) (lf 1827019)) (node (lf 1711436585663037500) (lf 135249460641806) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1006706695) (lf 3375413) (lf 936856480001851424) (lf 1006706695)) (node (lf 1044936279962468516) (lf 1080971125033140276) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1614019) (lf 6641602578033813061672) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1130537660177088582) (lf 7449927751) (lf 7449927751))) (node (node (lf 43433863536651) (lf 3195235) (lf 135250937036836) (lf 43433863536651)) (node (lf 11216124826914795126824) (lf 105563317338136) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 99740291179273090748661770) (lf 8855337970971087274030) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057823917) (lf 8707610875103090622472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7895918115861830975622) (lf 12080930868) (lf 1071984262045827120) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 109963377180726) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898653896) (lf 16845438984) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16443662547) (lf 17181016076) (lf 16443662547) (lf 16443662547))) (node (node (lf 88255274378863047984037892) (lf 864777994370547742) (lf 17181491270) (lf 88255274378863047984037892)) (node (lf 1564843) (lf 8264925054926368129048) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 138004682096672) (lf 6376054815) (lf 6376054815)) (node (lf 141304224555201) (lf 108861583835156) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 15570108448) (lf 11208417415)) (node (lf 26941055131685) (lf 963875884313002048) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931077) (lf 8264952085320225423400) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 1130533264412213352) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3211631) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 64324987412517) (lf 10603839518) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306155323595) (lf 9298059832039456702516) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584211023) (lf 1153022668803866632) (lf 7584211023) (lf 7584211023))) (node (node (lf 10330428900450345598996) (lf 1335374) (lf 9076689898154307928120) (lf 10330428900450345598996)) (node (lf 3825655861) (lf 117661166649416) (lf 3825655861) (lf 3825655861)) (node (lf 134154513055892) (lf 16845471756) (lf 134154513055892) (lf 134154513055892)) (node (lf 1135041812513980596) (lf 738668407435853838) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88859811084653856798556166) (lf 783718705078321192) (lf 1153052360450097232) (lf 88859811084653856798556166)) (node (lf 16980123837) (lf 7527136356769936703512) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668560) (lf 1130511269750145062) (lf 140752589668560) (lf 140752589668560)) (node (lf 3482023) (lf 9076536757075279380502) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 17181098006) (lf 1204359)) (node (lf 31339370061863) (lf 1135001675037114412) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575583) (lf 756691604051656734) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 138005219033136) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803497552822404) (lf 3490125) (lf 891802890870849572) (lf 900803497552822404)) (node (lf 26941189316623) (lf 112163272900684) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 7084360466799689891884) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992018976014504) (lf 666607514862911496) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1482901) (lf 3391869) (lf 1153052357631524902) (lf 1482901)) (node (lf 6936804533563976614036) (lf 105564659515436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364581849158054887438) (lf 8855337980866691924032) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856913457) (lf 1153035862943596552) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18144022421519) (lf 783715955561054232) (lf 9002902928456405270596) (lf 18144022421519)) (node (lf 101717107974297) (lf 6420178589958019465240) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 1130493676355878932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986815033) (lf 8781478919489890746382) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 114354578391072) (lf 4630814725)) (node (lf 89464347826477860678582308) (lf 864790095440904244) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197744825) (lf 9297978755151535980574) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 16845930564) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217674757) (lf 3391835) (lf 8560172045895129923620) (lf 42334217674757)) (node (lf 8781505959233624260750) (lf 1080981571400237142) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035269) (lf 7527082325669036064814) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792429613) (lf 738665108900970504) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118208171548823) (lf 10603487262) (lf 13288128560) (lf 118208171548823)) (node (lf 93696104703966975552176150) (lf 131953073193006) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12396716465226540220488) (lf 1080981565829988430) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419363537) (lf 6789140486433576091660) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 319523) (lf 1135014318682636312) (lf 1153051260133146692) (lf 319523)) (node (lf 499755) (lf 7084324427007554584600) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 16845553686) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 1153052356020912142) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 1107993268392067104) (lf 1543626759)) (node (lf 1044936279962452104) (lf 900827140072210486) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1613893) (lf 774711500119310376) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1130531063778312272) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879698046982) (lf 3342691) (lf 1153051257985663012) (lf 9961448981879698046982)) (node (lf 3691421747) (lf 117657945423896) (lf 3691421747) (lf 3691421747)) (node (lf 1053954476615417994) (lf 1008901980485697582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 936823494652854280) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026205551422750854) (lf 12214362166) (lf 140753326932016) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 123157516910646) (lf 135802505322647) (lf 135802505322647)) (node (lf 1990867) (lf 1130537656016338952) (lf 1990867) (lf 1990867)) (node (lf 16309182643) (lf 8781325797102559870990) (lf 16309182643) (lf 16309182643))) (node (node (lf 125905692598437) (lf 918823944785068062) (lf 1153051260267364422) (lf 125905692598437)) (node (lf 2056363) (lf 7084360455804573614104) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 137999715532836) (lf 15101321431) (lf 15101321431)) (node (lf 141304157438144) (lf 17181081620) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1122313) (lf 3178821) (lf 16509747232) (lf 1122313)) (node (lf 59926672416781) (lf 1080971125838446656) (lf 59926672416781) (lf 59926672416781)) (node (lf 98530627489893313900199942) (lf 7527136365566029725736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161833) (lf 1130537662727225452) (lf 7584161833) (lf 7584161833))) (node (node (lf 945853788350218387) (lf 3342703) (lf 8560172046994641551398) (lf 945853788350218387)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323589) (lf 9298167918430513791028) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960495) (lf 8560172030501967134728) (lf 7449960495) (lf 7449960495))) (node (node (lf 101715094462601) (lf 14362001475) (lf 8707800052675719594040) (lf 101715094462601)) (node (lf 31339772715033) (lf 13690847308) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426781003799) (lf 1130537656284774412) (lf 65426781003799) (lf 65426781003799)) (node (lf 974935) (lf 8560027918612425900046) (lf 974935) (lf 974935))) (node (node (lf 96218610196615) (lf 92369916117032) (lf 130857453863016) (lf 96218610196615)) (node (lf 1548461) (lf 900803493592891416) (lf 1548461) (lf 1548461)) (node (lf 17181712592) (lf 1130531060959739942) (lf 17181712592) (lf 17181712592)) (node (lf 3178761) (lf 10066722838) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335435) (lf 3244321) (lf 828752495148040224) (lf 1335435)) (node (lf 57728185999399) (lf 864786790262095907) (lf 57728185999399) (lf 57728185999399)) (node (lf 864796144030826654) (lf 7379472335485979164702) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258181) (lf 1130517868027969592) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812294652502148) (lf 3539279) (lf 1071946878650023972) (lf 900812294652502148)) (node (lf 61026049777679) (lf 1080976073842098252) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 9297969755648862617644) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 82472499068936) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238247673875) (lf 3506557) (lf 936849882931986480) (lf 30238247673875)) (node (lf 9002857884217955877012) (lf 117659287601196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712209) (lf 963875879145553984) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 134149546344456) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 104464276177038) (lf 864780748853870616) (lf 8707800059272789360708) (lf 104464276177038)) (node (lf 106115288703145) (lf 7379409281792660979736) (lf 106115288703145) (lf 106115288703145)) (node (lf 761939) (lf 1130512368053829652) (lf 761939) (lf 761939)) (node (lf 206716105818168) (lf 114358739402766) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 134148203610144) (lf 13221568645)) (node (lf 101716168335497) (lf 918833290969448500) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151800) (lf 900806792127774750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 1130537660042870852) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 3375457) (lf 8781541981979301953572) (lf 112711552835723)) (node (lf 35737416622121) (lf 1135039058432458864) (lf 35737416622121) (lf 35737416622121)) (node (lf 936859236700815496) (lf 7896026214343152943150) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110016824868412175078228012) (lf 8560027915313891016712) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 100615985488019) (lf 11275624488) (lf 1071971067906097200) (lf 100615985488019)) (node (lf 135802102669491) (lf 109963242962996) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579145) (lf 1130481580922486792) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314385) (lf 828739301008605196) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1368227) (lf 878296495940796446) (lf 8781587036667273412678) (lf 1368227)) (node (lf 516123) (lf 8855211858086892765208) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 137999849668640) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703804) (lf 9932374036) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4765048839) (lf 3227961) (lf 1044943972181000224) (lf 4765048839)) (node (lf 11745468587) (lf 1008906383028650038) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 6715398561528040243240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1130538760359821392) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3309929) (lf 891803990382477350) (lf 96217938911367)) (node (lf 12148170899) (lf 92369580261406) (lf 12148170899) (lf 12148170899)) (node (lf 59928820162573) (lf 8855446057362144362542) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 140746615554056) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 31337759301653) (lf 13087801408) (lf 140753863868464) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 112163071557696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309182611) (lf 137998104789004) (lf 16309182611) (lf 16309182611)) (node (lf 8389566565) (lf 747675606019473422) (lf 8389566565) (lf 8389566565))) (node (node (lf 8412526040113757855906) (lf 86866653634590) (lf 135253889826896) (lf 8412526040113757855906)) (node (lf 4362575917) (lf 7084369463003828371480) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 16845668388) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 828744798566613014) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061028098481635332) (lf 3342661) (lf 1099008059235991584) (lf 9740061028098481635332)) (node (lf 90673421238059478307651596) (lf 918844286085726280) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 7896107275837910876200) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 1130538762373087342) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516071190675) (lf 3457393) (lf 108862791794726) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 100066832859176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1062963875027697860) (lf 8265006136212335362102) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192058031) (lf 1153029265873731592) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828746454143238280) (lf 15033983072) (lf 129754720993336) (lf 828746454143238280)) (node (lf 35737953542169) (lf 138552156323916) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104422856248672278) (lf 1130493675953225742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896983) (lf 7674593210272011567118) (lf 7986896983) (lf 7986896983))) (node (node (lf 127005875364007) (lf 810742501865848876) (lf 134156257230956) (lf 127005875364007)) (node (lf 4362592311) (lf 8855355973274968883224) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1130538757541249062) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 8781478923887937257494) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 8560226081394077073430) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 900814488306475052) (lf 17181868148) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 8855446045267516456984) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 138002668585008) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3424585) (lf 747687701318516772) (lf 92919001325703)) (node (lf 846771849111306380) (lf 963880277192015939) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 963880284776317062) (lf 1080956277062484008) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108474212521) (lf 8559919828922833928200) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268876933) (lf 3424633) (lf 127554489745446) (lf 10268876933)) (node (lf 134702322573461) (lf 117659019165736) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028331806791) (lf 7896125297933001785398) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957436235950) (lf 9002902895471056437256) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12684796045) (lf 16912769148) (lf 9076897063737167347768) (lf 12684796045)) (node (lf 35737953443865) (lf 123159664394326) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116164759) (lf 1130512367651176462) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928259766) (lf 936826793187737614) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1098968476816801824) (lf 1089541)) (node (lf 31338833158153) (lf 107214061289518) (lf 31338833158153) (lf 31338833158153)) (node (lf 35737953509409) (lf 7527055295275178770462) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564517) (lf 1130537659237564472) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3359063) (lf 101166076067876) (lf 11476770955)) (node (lf 105015105872015) (lf 117660831105102) (lf 105015105872015) (lf 105015105872015)) (node (lf 12101532526851584983048) (lf 7527172396562072010796) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9224444023324234301610) (lf 891787497707929608) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650327047) (lf 3441023) (lf 1098979471933243440) (lf 30238650327047)) (node (lf 65424767508503) (lf 100067235512366) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843434569) (lf 963880277192065096) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 1153049057083326472) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 35736342749209) (lf 918841536568459288) (lf 129755526299716) (lf 35736342749209)) (node (lf 864792845495992488) (lf 6641584554839210524696) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 1130538756333289492) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 129751902421006) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 1044936275599491104) (lf 13221666949)) (node (lf 128104447385737) (lf 1008905279020490804) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 1134993975838097438) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1130531063107223622) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3514795) (lf 129753378816036) (lf 1171471)) (node (lf 62126769446957) (lf 95667712540696) (lf 62126769446957) (lf 62126769446957)) (node (lf 1663051) (lf 9298023799943902789678) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 7674593206973476683784) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 11678277678) (lf 16509747248) (lf 118209782210711)) (node (lf 135802102669479) (lf 131953475846196) (lf 135802102669479) (lf 135802102669479)) (node (lf 131955422757064) (lf 1130511267736879112) (lf 131955422757064) (lf 131955422757064)) (node (lf 1990771) (lf 114358605185036) (lf 1990771) (lf 1990771))) (node (node (lf 29140078338053) (lf 819744752982736926) (lf 130855172161606) (lf 29140078338053)) (node (lf 1548459) (lf 7527055291976643887128) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 2056224) (lf 6510338079) (lf 6510338079)) (node (lf 1720439936224313406) (lf 1153022669609173012) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 1062963868517138464) (lf 10134610055)) (node (lf 15771984011) (lf 918841539252813888) (lf 15771984011) (lf 15771984011)) (node (lf 15369576645) (lf 8855220874082240544808) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 16846340214) (lf 16577781927) (lf 16577781927))) (node (node (lf 95668115988614) (lf 3244397) (lf 1107976775717486630) (lf 95668115988614)) (node (lf 8929043885775664726162) (lf 105563719991326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939107644646129676) (lf 8265006135112823734324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 8707691939896383438856) (lf 1957999) (lf 1957999))) (node (node (lf 31338296188949) (lf 13690830915) (lf 1153029269094957112) (lf 31338296188949)) (node (lf 35737953558581) (lf 138551351017536) (lf 35737953558581) (lf 35737953558581)) (node (lf 16376283332) (lf 1130511268005314572) (lf 16376283332) (lf 16376283332)) (node (lf 16980549861) (lf 1071934784021987342) (lf 16980549861) (lf 16980549861))) (node (node (lf 30239724216359) (lf 1134993975838007326) (lf 9003074071839315427408) (lf 30239724216359)) (node (lf 12953559221) (lf 8855256894083166552088) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457250336) (lf 1130538757407031332) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 129752439291926) (lf 1335429)) (node (lf 31338833174565) (lf 1008900885470511148) (lf 9076897093423981297774) (lf 31338833174565)) (node (lf 516127) (lf 7084306415907579953182) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 138004682096688) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3391821) (lf 8560036937906308562980) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 1135017068199903304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1646665) (lf 7379481350381815316524) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 78074452492296) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12147957909) (lf 3187075) (lf 17181229094) (lf 12147957909)) (node (lf 134702591025317) (lf 95669054717996) (lf 134702591025317) (lf 134702591025317)) (node (lf 61028197523471) (lf 9298167919530025418806) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946257) (lf 8707800026287440527368) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1540236) (lf 711652308504789016) (lf 8560181070686570725444) (lf 1540236)) (node (lf 94298575369917379513745432) (lf 138553498501216) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1108007568553951430) (lf 1130533258372415502) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1112522164304265398) (lf 1107963581577953294) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 1071947978161569824) (lf 4630585349)) (node (lf 57728186064937) (lf 1080971124630487086) (lf 57728186064937) (lf 57728186064937)) (node (lf 11806208975238779502624) (lf 810734799580200990) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15638241477) (lf 1130512371275055172) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3490135) (lf 1153022670682914852) (lf 13624500363)) (node (lf 1071952929991475342) (lf 138549404860494) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128107132035271) (lf 7896125292435443646508) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930637) (lf 1062924286098145288) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118207768879251) (lf 10939990040) (lf 13153894448) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 11677581358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192781) (lf 9298167929425630068808) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 828739301008474124) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1297089471455674392) (lf 1080947480969371672) (lf 17181474884) (lf 1297089471455674392)) (node (lf 864792845361676440) (lf 756688305516773400) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056415) (lf 1130504671606538262) (lf 2056415) (lf 2056415)) (node (lf 1711436585662906428) (lf 17181032462) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 13153894432) (lf 1543577607)) (node (lf 1044928033423917192) (lf 1135006073083625524) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630403) (lf 7084324435803647606824) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1130538759688732742) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 3228003) (lf 17181212708) (lf 25840603750407)) (node (lf 11216124835161333678120) (lf 109961363914776) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15772262603) (lf 7896125293534955274286) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 1153012773199069192) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7896026205551489900690) (lf 12080144436) (lf 1099005860212703280) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 112162400469046) (lf 135801968418967) (lf 135801968418967)) (node (lf 7718232147) (lf 1130531058946473992) (lf 7718232147) (lf 7718232147)) (node (lf 16443662515) (lf 6051207674188580175886) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414891845003001860) (lf 878307491057238046) (lf 8707908146763358076998) (lf 88255274414891845003001860)) (node (lf 2056383) (lf 8855220865286147522584) (lf 2056383) (lf 2056383)) (node (lf 778319) (lf 138005219033120) (lf 778319) (lf 778319)) (node (lf 141303419248833) (lf 1153030366190682132) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 15838576672) (lf 13355901063)) (node (lf 59926403964965) (lf 963877535526600768) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 7084369471799921393704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161895) (lf 1130534363923857512) (lf 7584161895) (lf 7584161895))) (node (node (lf 14161191059) (lf 3244399) (lf 9076626837863919976486) (lf 14161191059)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082829) (lf 7896125296833490157620) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 7305793433487435923464) (lf 7584210991) (lf 7584210991))) (node (node (lf 10330428900450345582600) (lf 639043) (lf 1153030368606601272) (lf 10330428900450345582600)) (node (lf 35737953558569) (lf 123158724870216) (lf 35737953558569) (lf 35737953558569)) (node (lf 16376168596) (lf 1130531059214909452) (lf 16376168596) (lf 16376168596)) (node (lf 2023543) (lf 6789140487533087719438) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 810740302842593320) (lf 1153055658985029712) (lf 88859811120682653817520134)) (node (lf 12685058221) (lf 864774696573861912) (lf 12685058221) (lf 12685058221)) (node (lf 15101313232) (lf 1130512369261789222) (lf 15101313232) (lf 15101313232)) (node (lf 3514795) (lf 8560036930209727168534) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1153056754604359702) (lf 1335431)) (node (lf 26940786663433) (lf 810743601377476654) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292335) (lf 6420241643651337650206) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 17181925424) (lf 1876069) (lf 1876069))) (node (node (lf 900812293645844612) (lf 3359055) (lf 11006246948) (lf 900812293645844612)) (node (lf 61026184060967) (lf 963882476215304259) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 7379508371979579588652) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 6789068426640514777096) (lf 1925227) (lf 1925227))) (node (node (lf 12147925125) (lf 3416479) (lf 9076897053841562697766) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 109962706092076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100949364644900102929465358) (lf 9298059838636526469184) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856716849) (lf 127552476479496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86441664369572614550798358) (lf 810737553325326360) (lf 1153030369411907652) (lf 86441664369572614550798358)) (node (lf 106115288719529) (lf 6641539518842936737816) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553853078) (lf 81367081902100) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852597305) (lf 1153022669206519822) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 393248) (lf 9463472261)) (node (lf 101716168335525) (lf 864790088998453300) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728441) (lf 7527136360068471586846) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 1130531062973005892) (lf 15906676901) (lf 15906676901))) (node (node (lf 1207006482449645572) (lf 3473755) (lf 108862657576996) (lf 1207006482449645572)) (node (lf 26941189365801) (lf 1135024762163740739) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912455598217) (lf 810743595673223214) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 6789140484234552836104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615582834823) (lf 10940039198) (lf 1044943972181000240) (lf 100615582834823)) (node (lf 93696104730989123407757334) (lf 138550143057966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396716473473078771788) (lf 1135024762163740750) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 141303419347177) (lf 7305649320498383061004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 352291) (lf 756694358199435294) (lf 114362497499206) (lf 352291)) (node (lf 499739) (lf 7379472332187444281368) (lf 499739) (lf 499739)) (node (lf 137453853360330) (lf 1130531059885998102) (lf 137453853360330) (lf 137453853360330)) (node (lf 141304224653501) (lf 6789077440436839301140) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 140750642249760) (lf 2617368583)) (node (lf 1400875) (lf 963870386754863158) (lf 1400875) (lf 1400875)) (node (lf 42336097181701) (lf 7895981175048344272936) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040927463) (lf 1130533262801600592) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961593105863866925062) (lf 3178857) (lf 9076897052742051069988) (lf 9961593105863866925062)) (node (lf 3557187603) (lf 123155503644696) (lf 3557187603) (lf 3557187603)) (node (lf 1679437) (lf 1080959575597367342) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 9127198728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 13087719478) (lf 1108016358136594480) (lf 1253401)) (node (lf 135801968320663) (lf 131953610063926) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728659) (lf 1130538755527983112) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 9076473702282449567758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517413499013) (lf 918821190502998046) (lf 127557308317776) (lf 99517413499013)) (node (lf 1126004373065187498) (lf 7379508360984463310872) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101321375) (lf 1130504672546062372) (lf 15101321375) (lf 15101321375)) (node (lf 141303352131776) (lf 1153049057888632852) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 40133852209159) (lf 3195205) (lf 2097184) (lf 40133852209159)) (node (lf 59926403915789) (lf 1135012670153392192) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217785703672605851654) (lf 864783492666884136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 140754334613612) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 3375473) (lf 8707745999584586399782) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 94569274638376) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 7379562420672666271798) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 8707745983091911983112) (lf 7449731119) (lf 7449731119))) (node (node (lf 101715094446217) (lf 14362894422) (lf 9076734934150581715000) (lf 101715094446217)) (node (lf 3825655849) (lf 117661435084876) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 1130538755796418572) (lf 65426780905495) (lf 65426780905495)) (node (lf 974903) (lf 8781388847497343172622) (lf 974903) (lf 974903))) (node (node (lf 127005338443943) (lf 963862685005930536) (lf 135255500439656) (lf 127005338443943)) (node (lf 16980091053) (lf 918817892102406168) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1130533259983028262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 1107967979624464406) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 891802890870751264) (lf 1597579)) (node (lf 57727112241161) (lf 864786796906020910) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 7527046288075924013086) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 16845832248) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3178833) (lf 1098968476816900132) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1135019267223158860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535120437257) (lf 7084369473998944649260) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 8781325793804024987656) (lf 15906726091) (lf 15906726091))) (node (node (lf 17044108140551) (lf 3539325) (lf 12348489776) (lf 17044108140551)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535523156041) (lf 1080969471202017344) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129454063665) (lf 135249057988616) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122056462221454) (lf 864774695835664408) (lf 8781587035567761784900) (lf 122056462221454)) (node (lf 106115288703129) (lf 7526983234382605828120) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 16845537300) (lf 761931) (lf 761931)) (node (lf 206716105719864) (lf 8707800029585975410702) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 135247849455648) (lf 10000375941)) (node (lf 128105521160359) (lf 918833285130903604) (lf 128105521160359) (lf 128105521160359)) (node (lf 140750441922748) (lf 8855337962174994251806) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041038983332) (lf 1130538759554515012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11610988677) (lf 3408225) (lf 9076689887159191650340) (lf 11610988677)) (node (lf 62125695688745) (lf 1135039055815114819) (lf 62125695688745) (lf 62125695688745)) (node (lf 8560226109437932765320) (lf 8855256906177794457646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091627) (lf 8707601867903835865096) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118208171532435) (lf 11544059948) (lf 140751447654448) (lf 118208171532435)) (node (lf 105015777091751) (lf 112162266251316) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353741) (lf 1130493675550572552) (lf 132506252353741) (lf 132506252353741)) (node (lf 1153054011731837160) (lf 9395634188) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1400995) (lf 783715955963707422) (lf 9002947965552190685254) (lf 1400995)) (node (lf 417835) (lf 6641611576436974796824) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 16844718112) (lf 1826911) (lf 1826911)) (node (lf 210014640652382) (lf 140747420729364) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 1071965570347876384) (lf 9597689991)) (node (lf 11611234443) (lf 1080963977066709046) (lf 11611234443) (lf 11611234443)) (node (lf 11953940559313576148996) (lf 7084333443002902364200) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 16846225512) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 3342697) (lf 936839987327270950) (lf 783713206178758790)) (node (lf 16308936883) (lf 94568603549726) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947140) (lf 7084369478396991160372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855504637150434525356) (lf 7231952413996934955016) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18143619768329) (lf 13423108168) (lf 140753998102576) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 12885540928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443400389) (lf 1130493675819008012) (lf 16443400389) (lf 16443400389)) (node (lf 8389566517) (lf 78068547059726) (lf 8389566517) (lf 8389566517))) (node (node (lf 8412490009117514285188) (lf 963857187447791646) (lf 17181573200) (lf 8412490009117514285188)) (node (lf 8389140541) (lf 7379517368183718068248) (lf 8389140541) (lf 8389140541)) (node (lf 53332555735073) (lf 1130531060825522212) (lf 53332555735073) (lf 53332555735073)) (node (lf 3219847) (lf 10066591766) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152082650513412) (lf 3162439) (lf 140753326932000) (lf 9740205152082650513412)) (node (lf 90673421238057828838834188) (lf 918844280247222339) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118210990497927) (lf 8855337967672552390696) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404841) (lf 1130538762775740532) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268876947) (lf 3482023) (lf 8560226090190170095654) (lf 10268876947)) (node (lf 101716973740197) (lf 105564391079976) (lf 101716973740197) (lf 101716973740197)) (node (lf 936861435992506508) (lf 9298023804341949300790) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957436268774) (lf 7674737322161552801800) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 101165338640520) (lf 16107044899) (lf 130854232637496) (lf 101165338640520)) (node (lf 4362543157) (lf 14362001486) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248573974) (lf 1130494775464869902) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 91268994875406) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005338427527) (lf 819749701120606252) (lf 135255768875116) (lf 127005338427527)) (node (lf 4362592303) (lf 963853888912998424) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 140754334040102) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 9076626829067826954262) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 8781587010278994346006) (lf 1106053)) (node (lf 8486322024707295297670) (lf 918828892922937388) (lf 17181884534) (lf 8486322024707295297670)) (node (lf 516151) (lf 9298167903037351002136) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 2056240) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3490121) (lf 6789149506826970382372) (lf 110511187370119)) (node (lf 1062952877763674276) (lf 963880284506996808) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1035937878814244998) (lf 1134999473396236328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789159081) (lf 8707493781512778776584) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12147957909) (lf 3449251) (lf 129753513033766) (lf 12147957909)) (node (lf 103916265447589) (lf 123156577386536) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523106831) (lf 963870381587415094) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407344877742) (lf 1153030365385375752) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12617678988) (lf 16912449603) (lf 1153056756886061112) (lf 12617678988)) (node (lf 4362543145) (lf 131955757547606) (lf 4362543145) (lf 4362543145)) (node (lf 135804653068487) (lf 1130517865209397262) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928128694) (lf 9529851918) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 872488965) (lf 3162407) (lf 140748494503968) (lf 872488965)) (node (lf 57728185999397) (lf 1008901984982138926) (lf 57728185999397) (lf 57728185999397)) (node (lf 96716463925156082222497824) (lf 783713201815928862) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778560549) (lf 1107986671322202139) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3408215) (lf 8560118002699601379364) (lf 13624254603)) (node (lf 131403384938639) (lf 123151745400899) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614661) (lf 900814488709169196) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 936823494652723208) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3473791) (lf 1107986671322202160) (lf 47832447049751)) (node (lf 65424633258023) (lf 105564793733166) (lf 65424633258023) (lf 65424633258023)) (node (lf 62128917192783) (lf 1008916274136858696) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 8781713103371979554824) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 53328528793625) (lf 83568118751256) (lf 130855037943876) (lf 53328528793625)) (node (lf 864792845495992472) (lf 6715371531134182948888) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12765570287955020955674) (lf 1130493676490096662) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2072701) (lf 130851414065166) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 140749836845088) (lf 13221798021)) (node (lf 128105521160329) (lf 1080962877555081268) (lf 128105521160329) (lf 128105521160329)) (node (lf 614467) (lf 9298167906335885885470) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1130533262130511942) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750411) (lf 3539297) (lf 130852890460196) (lf 25840603750411)) (node (lf 62126769446953) (lf 98966247473176) (lf 62126769446953) (lf 62126769446953)) (node (lf 5302231115) (lf 7527172397661583638574) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091621) (lf 91268592222216) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118209782145159) (lf 11677491246) (lf 2097200) (lf 118209782145159)) (node (lf 135802102669463) (lf 138550545711156) (lf 135802102669463) (lf 135802102669463)) (node (lf 131956429430988) (lf 1130512367248523272) (lf 131956429430988) (lf 131956429430988)) (node (lf 7986913395) (lf 127552744914956) (lf 7986913395) (lf 7986913395))) (node (node (lf 55528894341157) (lf 878301993499017246) (lf 134153707094086) (lf 55528894341157)) (node (lf 2056381) (lf 783709903281045528) (lf 2056381) (lf 2056381)) (node (lf 6376054863) (lf 138004279394336) (lf 6376054863) (lf 6376054863)) (node (lf 141304224686305) (lf 107762072190996) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 1071971067906097184) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 105564055650368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490495621) (lf 6715425583125804515368) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 2097179) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 3309933) (lf 140748628820006) (lf 783713206178758790)) (node (lf 1482805) (lf 109961766567966) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114897932) (lf 9298023803242437673012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211051) (lf 8781478916191355863048) (lf 7584211051) (lf 7584211051))) (node (node (lf 31337759285257) (lf 13691805772) (lf 7674737348549831868472) (lf 31337759285257)) (node (lf 31339772813353) (lf 112163608428616) (lf 31339772813353) (lf 31339772813353)) (node (lf 14094467220) (lf 1130512367516958732) (lf 14094467220) (lf 14094467220)) (node (lf 139104664461493) (lf 140747018076174) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88858040197222780681601030) (lf 1135014319085289502) (lf 1153051260938453072) (lf 88858040197222780681601030)) (node (lf 12953559213) (lf 9297978751853001097240) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323032608) (lf 137999849750566) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3416479) (lf 90170020102166) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 130851950936086) (lf 1597573)) (node (lf 22542605918217) (lf 1080958479508570156) (lf 1153056760509939822) (lf 22542605918217)) (node (lf 12953575607) (lf 7379454321087469649950) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 138005084799024) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 3440973) (lf 1153012775078117412) (lf 110512261243017)) (node (lf 1062952877763625100) (lf 1135017070347386952) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535120453701) (lf 8855220876281263800364) (lf 44535120453701) (lf 44535120453701)) (node (lf 1049465172316979368) (lf 8559928836122088685576) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147925125) (lf 3219847) (lf 1153049059096592422) (lf 12147925125)) (node (lf 134702591025301) (lf 98967589650476) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929465414) (lf 7527172407557188288576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946225) (lf 8781587002582412951560) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12617678988) (lf 756694357796782104) (lf 8707755023276515573828) (lf 12617678988)) (node (lf 106115288719541) (lf 138554572243056) (lf 106115288719541) (lf 106115288719541)) (node (lf 999917328870719638) (lf 1130534357884059662) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986913385) (lf 140747018207246) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 140748628738080) (lf 2483134469)) (node (lf 57727649128457) (lf 1135002774548742190) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238511067168) (lf 7527091324072197799966) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638241445) (lf 1130517868833275972) (lf 15638241445) (lf 15638241445))) (node (node (lf 909820592747806859) (lf 3539287) (lf 7305793448880598712356) (lf 909820592747806859)) (node (lf 1071961176664260750) (lf 138546787237955) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912455614601) (lf 8855355984270085161004) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930605) (lf 1071931485487104008) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87421443301511) (lf 10201096216) (lf 1044942872669356080) (lf 87421443301511)) (node (lf 93696104730989123407855654) (lf 117659421818926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192777) (lf 1135019264605536332) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 1062926485121400844) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1297089473536073752) (lf 1134996726496591896) (lf 8707908145663846449220) (lf 1297089473536073752)) (node (lf 516157) (lf 8855193843688383250456) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130511268676403222) (lf 1728715) (lf 1728715)) (node (lf 1711436585126035516) (lf 1153049057485979662) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 1044942872669356064) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 864791194952532022) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663171) (lf 7379472340983537303592) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 140754334302278) (lf 7986798663) (lf 7986798663))) (node (node (lf 43432789794823) (lf 3260771) (lf 8707908128071660404772) (lf 43432789794823)) (node (lf 11216124835161333661736) (lf 112160387203096) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 13758980235) (lf 9298077843139431333934) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 828737101985349640) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7896026202252887867526) (lf 13087703092) (lf 140753058463792) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 12214452278) (lf 105015642742935) (lf 105015642742935)) (node (lf 12470512451469747699730) (lf 1130533257969762312) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880275) (lf 82472901722126) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517413531813) (lf 900806791725080606) (lf 1153049061244076102) (lf 99517413531813)) (node (lf 1466539) (lf 9297942723055982067736) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 17181925408) (lf 6375989279) (lf 6375989279)) (node (lf 141304157569248) (lf 127553281785876) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 15972810784) (lf 13356032135)) (node (lf 26941055082509) (lf 1008911876090257472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 7379517376979811090472) (lf 1630279) (lf 1630279)) (node (lf 7584161893) (lf 1130538761970434152) (lf 7584161893) (lf 7584161893))) (node (node (lf 12013723795) (lf 3285391) (lf 1153022670817132582) (lf 12013723795)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 112713566560397) (lf 9298077846437966217268) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856700463) (lf 7674728314962298044424) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84122774184073) (lf 1597518) (lf 114361557975096) (lf 84122774184073)) (node (lf 35737953558553) (lf 131954818023496) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 1130533258238197772) (lf 1761367) (lf 1761367)) (node (lf 974963) (lf 7305649321597894688782) (lf 974963) (lf 974963))) (node (node (lf 88859811120685952352403462) (lf 819747502097350696) (lf 1153056758496673872) (lf 88859811120685952352403462)) (node (lf 1548469) (lf 8855301930079440338968) (lf 1548469) (lf 1548469)) (node (lf 17181712606) (lf 1130517866820010022) (lf 17181712606) (lf 17181712606)) (node (lf 3547567) (lf 9076545764274534137878) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 747687700647411744) (lf 1597575)) (node (lf 57727649128487) (lf 819750800632234030) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819292319) (lf 6641602572536254922782) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 1130511270958104632) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793297612932) (lf 3457359) (lf 1044925280483147812) (lf 7379454317793297612932)) (node (lf 61026184060943) (lf 1080976071694614604) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453641) (lf 7527082324569524437036) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 81372987424776) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3441021) (lf 882806686598234160) (lf 1237015)) (node (lf 9002857885867424759956) (lf 112161729380396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364644900102929432590) (lf 918839882334961728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 129751499767816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86441664369572614550798350) (lf 878300893584719896) (lf 114362363281476) (lf 86441664369572614550798350)) (node (lf 106115288719513) (lf 6715326495137909162008) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 1130504671472320532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716105818216) (lf 107761669537806) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 129749620228128) (lf 10000343173)) (node (lf 92919941079177) (lf 878307492533633076) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624304824) (lf 864777995108745246) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 1130533261996294212) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988683) (lf 3490139) (lf 8560181053094384680996) (lf 11610988683)) (node (lf 35737416622125) (lf 1080987063388209219) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595131529) (lf 7379517380278345973806) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016824881924623630630988) (lf 7305649318299359805448) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118207768879239) (lf 10603749406) (lf 13959299120) (lf 118207768879239)) (node (lf 101717107957927) (lf 100067638165556) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396716473473078755400) (lf 1080987063388209230) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057856721) (lf 90169349013516) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 417827) (lf 774708756708950046) (lf 8560226107782356140102) (lf 417827)) (node (lf 516147) (lf 7527046284777389129752) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1130534358420930582) (lf 6510321741) (lf 6510321741)) (node (lf 1153060609606975676) (lf 82473304375316) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 936857579513495584) (lf 4764852231)) (node (lf 3154485291) (lf 963870381587324982) (lf 3154485291) (lf 3154485291)) (node (lf 55530505150469) (lf 8855211866882985787432) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577798375) (lf 1130534362313244752) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105864873598982) (lf 3211625) (lf 828753594659766310) (lf 9961593105864873598982)) (node (lf 7717953587) (lf 131951596797976) (lf 7717953587) (lf 7717953587)) (node (lf 59928820162629) (lf 1135002771931119662) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1044909887320358920) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 18143619768341) (lf 12886237248) (lf 140753461166128) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 138550679928886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 140754333794312) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 1153003977508569102) (lf 2007157) (lf 2007157))) (node (node (lf 125906229502117) (lf 918841536971112478) (lf 129756331606096) (lf 125906229502117)) (node (lf 1548349) (lf 810731501045317656) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 1130511269615927332) (lf 14967038111) (lf 14967038111)) (node (lf 1157563658807279808) (lf 1153051256911921172) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 40133852209157) (lf 3227973) (lf 140753058463776) (lf 40133852209157)) (node (lf 90671650296583557193433100) (lf 1135012667535679552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 8265006128515753967656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047028777) (lf 1130537662861443182) (lf 7047028777) (lf 7047028777))) (node (node (lf 29138736029701) (lf 3408241) (lf 8781532975879558823974) (lf 29138736029701)) (node (lf 93091568025198314593337380) (lf 95668786282536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 7527136373262611120182) (lf 130306155323533) (lf 130306155323533)) (node (lf 110620845065368920025317422) (lf 8781532959386884407304) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84122707067016) (lf 15033720928) (lf 1153035866164822072) (lf 84122707067016)) (node (lf 3825655833) (lf 123158993305676) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856248672326) (lf 1130485979371716622) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986798679) (lf 9076536752677232869390) (lf 7986798679) (lf 7986798679))) (node (node (lf 100616656707719) (lf 1134999476013858856) (lf 17181769832) (lf 100616656707719)) (node (lf 2072765) (lf 7896125281440327368728) (lf 2072765) (lf 2072765)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 101165136543766) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335443) (lf 3195173) (lf 11006148640) (lf 1335443)) (node (lf 31339370061861) (lf 900815593925050414) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356228145) (lf 774706002561171486) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 1130531062167699512) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 3244369) (lf 140748494602276) (lf 2885804043)) (node (lf 91277957943850287122169870) (lf 1135019264605519939) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729259970569) (lf 819749695416352812) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 738665108095631368) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650343447) (lf 3359103) (lf 1044936275599491120) (lf 30238650343447)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 53331750412365) (lf 1135012667535769664) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 17180983304) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 122058542669974) (lf 878307490654584856) (lf 9002947964452679057476) (lf 122058542669974)) (node (lf 101716973658265) (lf 711652309242986520) (lf 101716973658265) (lf 101716973658265)) (node (lf 761883) (lf 1130533258775068692) (lf 761883) (lf 761883)) (node (lf 206715971502136) (lf 8781587005880947834894) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 11074117765) (lf 3506479) (lf 17180262432) (lf 11074117765)) (node (lf 128104447402121) (lf 98961281540148) (lf 128104447402121) (lf 128104447402121)) (node (lf 140750441922744) (lf 7896125284738862252062) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 140754334285892) (lf 1892455) (lf 1892455))) (node (node (lf 13758472325) (lf 3440993) (lf 1153030367264423972) (lf 13758472325)) (node (lf 62126769446959) (lf 86871619387416) (lf 62126769446959) (lf 62126769446959)) (node (lf 1044945627757707400) (lf 7379562416274619760686) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057873101) (lf 8781388844198808289288) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 11543273516) (lf 15570108464) (lf 118209782145171)) (node (lf 105015777091735) (lf 12080234548) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353737) (lf 1130494775062216712) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 8707691942095406694412) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1466531) (lf 878297595452440606) (lf 1153035867104346182) (lf 1466531)) (node (lf 11584834534455200006170) (lf 6715398552731947221016) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338135) (lf 138001863180320) (lf 6510338135) (lf 6510338135)) (node (lf 210014640652350) (lf 828743699055116308) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 140750776483872) (lf 10134560903)) (node (lf 15772000427) (lf 1080971125167358006) (lf 15772000427) (lf 15772000427)) (node (lf 11953940561512599404548) (lf 7379481348182792060968) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 16846258284) (lf 16040911047) (lf 16040911047))) (node (node (lf 86871016292486) (lf 3457387) (lf 11140464678) (lf 86871016292486)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 100344237589254090412032012) (lf 7379517383576880857140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368015970476) (lf 7674674271766769500168) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 31338296188951) (lf 13422362691) (lf 7674728341350577111096) (lf 31338296188951)) (node (lf 9076653869361651826838) (lf 117660629778496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14161584277) (lf 1130494775330652172) (lf 14161584277) (lf 14161584277)) (node (lf 68727329300533) (lf 891790796242812942) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8412526037914533249156) (lf 1008895937332641822) (lf 8781695128555888640080) (lf 8412526037914533249156)) (node (lf 4094074925) (lf 7527091320773662916632) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1130533259848810532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260675) (lf 6125057705276382412822) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605869319544422404) (lf 3227975) (lf 1108016358136594464) (lf 79791760605869319544422404)) (node (lf 130303739125901) (lf 918844288233209928) (lf 130303739125901) (lf 130303739125901)) (node (lf 127007083520135) (lf 9298059825442386935848) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608430249) (lf 140754334679156) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12147925139) (lf 3252619) (lf 8707800042780114944038) (lf 12147925139)) (node (lf 101716973740181) (lf 109962437656616) (lf 101716973740181) (lf 101716973740181)) (node (lf 1062963875027697804) (lf 900819986267308086) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1080995317913796782) (lf 108860778528776) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 101165338624136) (lf 16107462768) (lf 135252279214136) (lf 101165338624136)) (node (lf 31339638497305) (lf 15033172046) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038389123694614) (lf 137998239137806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805995245751) (lf 8560036925811680657422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6715398561535624495238) (lf 864785697394393132) (lf 17181802604) (lf 6715398561535624495238)) (node (lf 4362592287) (lf 1080947480969461784) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 138001057775664) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 107762206408726) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 1138821) (lf 3490073) (lf 9076734915458884042774) (lf 1138821)) (node (lf 1384489) (lf 918841537910636588) (lf 8781713156148537688168) (lf 1384489)) (node (lf 4228243487) (lf 9298239960631389061144) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 138004279394352) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111943) (lf 3244363) (lf 7305658340891777351716) (lf 110512261111943)) (node (lf 1062944631225090188) (lf 1080973872671359048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8486466154191170060422) (lf 6641611587432091074604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 6124958618387998687240) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1253525) (lf 3506553) (lf 130853024677926) (lf 1253525)) (node (lf 103916265447573) (lf 131952670539816) (lf 103916265447573) (lf 103916265447573)) (node (lf 61028331806735) (lf 1080963973643878454) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974385) (lf 114358336749576) (lf 1974385) (lf 1974385))) (node (node (lf 1212556) (lf 16913031292) (lf 7674737355146901635140) (lf 1212556)) (node (lf 4362543129) (lf 138552827412566) (lf 4362543129) (lf 4362543129)) (node (lf 122609976533143) (lf 16845488142) (lf 122609976533143) (lf 122609976533143)) (node (lf 1112522164304265398) (lf 1044913185855242254) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 91262686642208) (lf 1409359877)) (node (lf 57727112224777) (lf 1008901980485607470) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806208975238779568176) (lf 9297942726354516951070) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1130538758749208632) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3424599) (lf 8707691955289546227748) (lf 11476787339)) (node (lf 855780147877691534) (lf 131948912164931) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128106595147973) (lf 8855337969871575646252) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712109) (lf 9127067656) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 87421443301523) (lf 3506559) (lf 140749836845104) (lf 87421443301523)) (node (lf 65424633258007) (lf 109962840309806) (lf 65424633258007) (lf 65424633258007)) (node (lf 53331750395977) (lf 1080973869248528456) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 738667307118886924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 53330676293663) (lf 963853888912908312) (lf 134153572876356) (lf 53330676293663)) (node (lf 833265998702641304) (lf 7084306412609045069848) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (node (lf 1711436585663037532) (lf 134149948997646) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1105927) (lf 3326257) (lf 891820483057057824) (lf 1105927)) (node (lf 828755251310133384) (lf 1080962874132160564) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 680003) (lf 6420241649148895789096) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 1130534361642156102) (lf 7986864231) (lf 7986864231))) (node (node (lf 43432789794827) (lf 3162467) (lf 134151425392676) (lf 43432789794827)) (node (lf 91882494649641645491191848) (lf 100065759117336) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7181295691) (lf 900815588220796974) (lf 7181295691) (lf 7181295691)) (node (lf 132507057823949) (lf 8560036922513145774088) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6715326495144419672198) (lf 13087653934) (lf 1062977062656868400) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 105565330604086) (lf 100617327796375) (lf 100617327796375)) (node (lf 131956429430984) (lf 1130517864806744072) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577896691) (lf 129751768203276) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274414894044227608610) (lf 864780749256523806) (lf 135253218738246) (lf 88255274414894044227608610)) (node (lf 1564851) (lf 7895990173451506008088) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 138004547862560) (lf 778327) (lf 778327)) (node (lf 141304224686273) (lf 1153029266679037972) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 140751447654432) (lf 13355835527)) (node (lf 1417261) (lf 105558351306816) (lf 1417261) (lf 1417261)) (node (lf 15369609413) (lf 7084360464600666636328) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266164902) (lf 2097403) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3342701) (lf 101166210285606) (lf 10134659219)) (node (lf 31339638579237) (lf 112160789856286) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724082885) (lf 7527172400960118521908) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897071) (lf 9076626821371245559816) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 31338296188937) (lf 639011) (lf 108863999754296) (lf 31338296188937)) (node (lf 31339772813337) (lf 13422411848) (lf 31339772813337) (lf 31339772813337)) (node (lf 16376283284) (lf 1130517865075179532) (lf 16376283284) (lf 16376283284)) (node (lf 16980549813) (lf 6125057700878335901710) (lf 16980549813) (lf 16980549813))) (node (node (lf 88859811120685952419553314) (lf 774711505823563816) (lf 9076870055333542608976) (lf 88859811120685952419553314)) (node (lf 1581245) (lf 7379562404179991855128) (lf 1581245) (lf 1581245)) (node (lf 141302345490641) (lf 1130504672680280102) (lf 141302345490641) (lf 141302345490641)) (node (lf 3449251) (lf 8560027923010472411158) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 135249997512726) (lf 1138823)) (node (lf 57727112241189) (lf 1080971124496269356) (lf 1153056760912593012) (lf 57727112241189)) (node (lf 12953575599) (lf 7527028273677414498334) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 135247849455643) (lf 1990819) (lf 1990819))) (node (node (lf 756688309476966532) (lf 3457357) (lf 828752495148138532) (lf 756688309476966532)) (node (lf 1433647) (lf 112155421147203) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 9297942734051098345516) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110232232) (lf 8707502788712033533960) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1220741) (lf 3375485) (lf 1153051258119880742) (lf 1220741)) (node (lf 134702322458773) (lf 100067101294636) (lf 134702322458773) (lf 134702322458773)) (node (lf 100948774286038799349235726) (lf 7896107289032050409536) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913489) (lf 9002947931467330224136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 774708756306296856) (lf 8781541999571487998020) (lf 1302559)) (node (lf 101717107974313) (lf 6346391613663047041048) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553951382) (lf 1130538755930636302) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986913337) (lf 101164599672846) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 108856349163552) (lf 2483200005)) (node (lf 57728185999369) (lf 819754099167117364) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208974138999439392) (lf 819741998834958366) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16443613413) (lf 13153894427) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3359067) (lf 107763145932836) (lf 1155085)) (node (lf 1071961176664227982) (lf 1080981565829988419) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 128106595147913) (lf 7084360467899201519662) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 6125057697579801018376) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985504407) (lf 13087473688) (lf 936857579513495600) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 123156980039726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396644407632502292552) (lf 9298122895628379537484) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507192074449) (lf 140746883858444) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 303139) (lf 1134990677303123992) (lf 1153049061109858372) (lf 303139)) (node (lf 499763) (lf 6420241640352802766872) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1130512368188047382) (lf 2056403) (lf 2056403)) (node (lf 14020088509751603462204) (lf 8781713106670514438158) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4764803079) (lf 3522869) (lf 1071964470836232224) (lf 4764803079)) (node (lf 1044936279962468488) (lf 864791188510081078) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728707) (lf 7527046293573482151976) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 16846028880) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863667727) (lf 3309923) (lf 1153049058962374692) (lf 43433863667727)) (node (lf 1466419) (lf 10201186328) (lf 1466419) (lf 1466419)) (node (lf 15772246155) (lf 963865983540903982) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 891787497708060680) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026205551489900678) (lf 12215148598) (lf 1071986461069115440) (lf 7896026205551489900678)) (node (lf 135802505322663) (lf 117659958689846) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761491) (lf 1130534357481406472) (lf 1761491) (lf 1761491)) (node (lf 16577880243) (lf 8559964868217642598414) (lf 16577880243) (lf 16577880243))) (node (node (lf 95119098552453) (lf 900827138461597726) (lf 8781713137456840015942) (lf 95119098552453)) (node (lf 2056371) (lf 6715425574329711493144) (lf 2056371) (lf 2056371)) (node (lf 778271) (lf 1130494776941264932) (lf 778271) (lf 778271)) (node (lf 141304157569216) (lf 129752305074196) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 16375513120) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 1080969471201927232) (lf 59926672416805) (lf 59926672416805)) (node (lf 47834058006599) (lf 7896026211044618059816) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161865) (lf 1130534364192292972) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161207443) (lf 3309935) (lf 107763280150566) (lf 14161207443)) (node (lf 64325255864341) (lf 131951999451166) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886871693) (lf 1135006070466002996) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960527) (lf 107761266884616) (lf 7449960527) (lf 7449960527))) (node (node (lf 101715094462613) (lf 14362001443) (lf 8560226100085774745656) (lf 101715094462613)) (node (lf 4362543159) (lf 138551887888456) (lf 4362543159) (lf 4362543159)) (node (lf 65426781003847) (lf 1130534357749841932) (lf 65426781003847) (lf 65426781003847)) (node (lf 974951) (lf 90169483231246) (lf 974951) (lf 974951))) (node (node (lf 100617059377319) (lf 900812295390167080) (lf 129757942218856) (lf 100617059377319)) (node (lf 16980091061) (lf 9298023787849274884120) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668560) (lf 16845684774) (lf 140752589668560) (lf 140752589668560)) (node (lf 3383707) (lf 828744798566744086) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 3211553) (lf 90163174998048) (lf 1204363)) (node (lf 31338833174537) (lf 878301994572759086) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819226783) (lf 6715389548831227346974) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 1130512370469748792) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812294652502150) (lf 3490127) (lf 1062939679261065252) (lf 900812294652502150)) (node (lf 61026049810471) (lf 1080976068271767619) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259986953) (lf 810742496161595436) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164705535279146) (lf 6789077433839769534472) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 17044108140563) (lf 3473789) (lf 891813885987192880) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 11543363628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100949364644899552838074382) (lf 7896125303430559924288) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695729) (lf 130851011411976) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86441664369572064459407374) (lf 819744752580083736) (lf 8560226106682844512324) (lf 86441664369572064459407374)) (node (lf 101717107875993) (lf 7084261376612771282968) (lf 101717107875993) (lf 101717107875993)) (node (lf 778333) (lf 1130511268542185492) (lf 778333) (lf 778333)) (node (lf 1693418338862825528) (lf 108861181181966) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11074084997) (lf 3506477) (lf 130849266073632) (lf 11074084997)) (node (lf 128104447402149) (lf 900818886352986164) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620231151800) (lf 7527172388865490616350) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 1130534361507938372) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758472331) (lf 3318163) (lf 8707755005684329529380) (lf 13758472331)) (node (lf 62125695688749) (lf 1135030259721961539) (lf 62125695688749) (lf 62125695688749)) (node (lf 1044949476249747652) (lf 819750794927980590) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110016382146554406048989228) (lf 90169080578056) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118209782161559) (lf 13087522846) (lf 1044949469739221040) (lf 118209782161559)) (node (lf 101717107957911) (lf 105565196386356) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 1130480481410842632) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347153) (lf 8560036924712169029644) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1351843) (lf 774706001822973982) (lf 8707800060372300988486) (lf 1351843)) (node (lf 516139) (lf 774702704026288152) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 1130538756467507222) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606910140) (lf 828743699054985236) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 2617434119) (lf 3522871) (lf 13288128544) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 963877534855512118) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11953940561512800755778) (lf 9297933724652820332584) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638257863) (lf 1130537660848177232) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3228009) (lf 882796790993518630) (lf 96217938911371)) (node (lf 12282405043) (lf 138548666662936) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 8855401021365870575662) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 1062924286098276360) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13745439023113) (lf 12885450816) (lf 1108019656671526960) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 109964048269376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 1130484879725854732) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415221) (lf 738668406630514702) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6641602578041397330052) (lf 89620801503262) (lf 130855843250256) (lf 6641602578041397330052)) (node (lf 4362575925) (lf 8855247886883911794712) (lf 4362575925) (lf 4362575925)) (node (lf 123160269340830) (lf 1130512369127571492) (lf 123160269340830) (lf 123160269340830)) (node (lf 3187075) (lf 1153052356423565332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 1071986461069115424) (lf 40134926082057)) (node (lf 90673421238059478307651620) (lf 1135014321366990912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821735768159698950) (lf 900812289685913640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807456308923179341512744) (lf 1108016358136594459) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268876947) (lf 3441009) (lf 7674737338654227218470) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 98967321215016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886822541) (lf 864791189248278582) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 9002893888271801679880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101165338640532) (lf 15033172035) (lf 127555697705016) (lf 101165338640532)) (node (lf 35737953542185) (lf 131955086458956) (lf 35737953542185) (lf 35737953542185)) (node (lf 12617996332616565440534) (lf 137998239006734) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986667575) (lf 747675606690611214) (lf 7986667575) (lf 7986667575))) (node (node (lf 100617059360903) (lf 783720904101576748) (lf 130857722298476) (lf 100617059360903)) (node (lf 1564735) (lf 8265060162915189489688) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1130537658029604902) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 8560117995003019984918) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597587) (lf 3227941) (lf 1062939679260966944) (lf 1597587)) (node (lf 26940786647049) (lf 900827139535339566) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356162593) (lf 6641611579735509680158) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315693637) (lf 1130533261190987832) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033287691) (lf 3277139) (lf 7231952429390097743908) (lf 5033287691)) (node (lf 91277957943850287122137102) (lf 1135019269370642508) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729796874249) (lf 7379562415175108132908) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 828737101985218568) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836387863) (lf 3383707) (lf 1062950674377408560) (lf 47830836387863)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843434573) (lf 918844280381472840) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 8707908112678497615880) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 122058542669966) (lf 900803493190197272) (lf 1153035866970128452) (lf 122058542669966)) (node (lf 106115288604825) (lf 8855148807692109463576) (lf 106115288604825) (lf 106115288604825)) (node (lf 778315) (lf 1130534358286712852) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 1153035863346249742) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 936849882931986464) (lf 13221601413)) (node (lf 101716168319113) (lf 963869282075697204) (lf 101716168319113) (lf 101716168319113)) (node (lf 140750441906360) (lf 9298077834343338311710) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 1130517868967493702) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758734477) (lf 3473761) (lf 114360215797796) (lf 13758734477)) (node (lf 35737416605737) (lf 92369177608216) (lf 35737416605737) (lf 35737416605737)) (node (lf 1044949476249747592) (lf 7527136368864564609070) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057873069) (lf 747672308155727880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488007) (lf 13087637548) (lf 15838576688) (lf 100615985488007)) (node (lf 135802505339063) (lf 117659824472116) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898653896) (lf 137997836484616) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1153054011731804368) (lf 108861046964236) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1351717) (lf 810737553727979550) (lf 127556637229126) (lf 1351717)) (node (lf 1564861) (lf 7084333434206809341976) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 138001997414432) (lf 6510338127) (lf 6510338127)) (node (lf 210014640521278) (lf 140747420860436) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 13959299104) (lf 11208302727)) (node (lf 11745452171) (lf 1135007172595253302) (lf 11745452171) (lf 11745452171)) (node (lf 13758963909) (lf 783718699374067752) (lf 13758963909) (lf 13758963909)) (node (lf 16040911015) (lf 16846274670) (lf 16040911015) (lf 16040911015))) (node (node (lf 95667109314694) (lf 3178861) (lf 1044926379994775590) (lf 95667109314694)) (node (lf 16308953267) (lf 98966650126366) (lf 16308953267) (lf 16308953267)) (node (lf 100344827885064449117683724) (lf 8264961099116549947444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 101164197019656) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759301641) (lf 13423370312) (lf 107764488110136) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 123158187999296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443400341) (lf 137998104920076) (lf 16443400341) (lf 16443400341)) (node (lf 16980549875) (lf 936826793187606542) (lf 16980549875) (lf 16980549875))) (node (node (lf 8412526040113556504708) (lf 1080950779504255006) (lf 1153049061915164752) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 819738700300075032) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348640) (lf 1130534359360454692) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293443) (lf 738672805482364950) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205152083657170950) (lf 3293511) (lf 140753461166112) (lf 9740205152083657170950)) (node (lf 130303739076749) (lf 109962102161480) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023044231) (lf 918826688195428392) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388489) (lf 140754334695542) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220755) (lf 3375481) (lf 8781587019075087368230) (lf 1220755)) (node (lf 134702591025331) (lf 112161460944936) (lf 134702591025331) (lf 134702591025331)) (node (lf 1062962225558880396) (lf 7896107283534492270646) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317913796782) (lf 8560181037701221892104) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253979) (lf 16107044931) (lf 17181376568) (lf 253979)) (node (lf 3825639465) (lf 16107044942) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 1130504671069667342) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 1153012773601722382) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8486322024707362447522) (lf 878307491996762156) (lf 135255903092846) (lf 8486322024707362447522)) (node (lf 532543) (lf 1134990677303214104) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 138001863180336) (lf 1925351) (lf 1925351)) (node (lf 3211535) (lf 108861718052886) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p39648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9622f84faa64705fc201811d03254c860bf8407019e065298fc7630ebe184298ec7710f754c6e1f086b30f591f6e2f087b78856139646088c310d5137e26f859b09c910fe3cf87b50f6e1d1c3178610887b06dc01b8637061608fc0ee4099887e0efc21e40978132001404b47d980061f6c3ec53198d3e134298bc0a509d6030298ac5830b6512260358488a6271784988c7c1261f48b445c4805920a2012244c44b0b121984244530da2361e448a1530b83720d0411d8202a613186c0e453078ab616ca982c2df07a544263c89108a6070b5c1ab530181ce053297fcfa91f421e447c752fd889206dc0228020a5f7153c2d952f984b20a0a97bcd8d0b654bd631c804508d521de45b8876a5e7243440e52f186c62e8a977c4ab25db195c974482381d20f4a3f1c7e310454bae05480dc8907112c24152e988961212973c65d0cca0aa2970c44b25c14b560e7802090174b5440552e58dc60ab2408c7e91021495600b8146912b495444a52e38d321bea970c66509094b7e3318202840b06e410252dd81da051a96dc0e7028d4b6629b85eaa5af0fc421752d5923e22e2969c10f01fe0082084c0fb02120082968c6070ed14b3e12c82aca59b1984965c44b09114b2646385e0a58f112c3328488a4cb0f9c21d52538a6e13ea3fdc8fd0ff5238e1f4843a9127247c449484f91fa238a3f6c7ed109d2a2e3cf87b690e72434439491d8cca080a451c91f11451fa63f4889491bf244c41948c7a47222ea455c8c31155229e3f388a690770f9c0c547ef90ee22dc41047eb87ca4a4a3ebc873121a235214fc53b0a6e179c28c87eb15162db414f87c90fae2c9c20486eb16ce2dbc2e587c1123a1fbc47987210d5a494a3ebcb27056e494a14fc7cf053e2d5c35cc2bd164d0a7e07184d3053e2d9a263c3f503150a7e14f80c324ca2c9a14fc29f07fe102465e429f8dd2172c3e0891d0fde23cc39087230cda19ac33889250fd2225441d87a50a2a144c2638b2708860a7c14e81b100b2095435c88df0fae209443d88c703d611d42f9831d0ee615b43a1878523fd497e3ad83df0f552a2e29d853716da497c54592bf87c61a4295dc3e708692a2e95d85370a761fac92f87c907ce4afc21a83930d1e487494b818b09ea2c4c5458c7d8d5a44fa545ca8b19d231f40eb92c58ce2070484a52c38d321b6295dd25f07ce1fac92f92bb06c210d295dc53724be1f2495d52c1a54e1c8295fc3e7086a0d845b692bf24520e4c95dcb6716de2ce495d8b48a57f2bf490e82c116251d263d087490b654af632d86faa577172c0c4875b07be10143b982d101e61efc17b891d123e212295cc25905514ade32a8686a56b17d43c1469182220622347c68f0bea1a42959c6010c0e1bea958c5f50bee1bea957c5cb24814ab632d8782a5571ba495192a98e464a9e48e891f11e523e63f488f8a54b48b448752a38b961ba43dd52a187ca10d294fc39f08694a661cd9226a4bf1fac29d85370bce1f3c94f8b5716da4a643cf9277243a0fd40c58189252e4a5427580b70b6603ac010927d16ce2c4c57285cb0dd20f641ff81a30f822b2c48e81050fde497c59c529f8a7614dc5ab8b6d253248745b38b1307b2488a94ec35f25370f341585299a43a49aa94bc0bd03154a560dd81bd07a54a469488428a52709641445291a43e1f02911c6e9244549ae9358b6ca51f0f0c154528d8f3e0fcc36a87b8a51719c4391528980c60372943c3f924a14a169338426a5070fac12c81cd250213d41425281839a0fac141527f87b60f64654527d81b2067a93dc0ef033949e6432884b9226212a93bc44d089e16ca4adc95f12b6008293ac36905a20bda939c3db07fa0b0c938c6ad24d149be16b926d84b20fac1e9526b85862c4a934c37b0eb6109c3d49267a4722192932c19f24c12f4e1c3837b17a5498e1f68105031149865b380cf15c94946168832ea49b04bc0ce4bb39036204e48588248fd714ec29b924d16ce2db41fb83bf0dd2172c3e0891d124e1fbc3f5886310264944207841708262d5c5728b4902fe064c1b7811d085a10a41618bb2a4a32d9c5b680e30dd241b2381c7bf0e03487c21640e38e0217fc38140e181c2003c071524d8a7614dc2f38519249a494292fc37b10c6109a92ec929084e21b63f6886c907f1fb441f525b8dd61dcc3de52598dd2172c3b987baa4af1f5c46385f2a4ab23ec4924bb387ae2eca928c3f716da2d5c5b3925115ca105420b8b49164e0dbc3b986ed057a172c3e1891d0fde218c21383d924a748745895251877e068c2178acaa49f020c099817aa49b0fdc1e58411081a103c5b68b6715ca2d2459385cd0dd205fc06787c1124a249c3f487eb112a204c2898197098604942d9854f16d1492e3e09249853a2494923c8fb1075491637592438b9e1f02920c6e90f812ece90e818917660414649523f881e1f3a41cc91f107148f60738020a477153c2b352399226244291bc863246b247c40552338b9a05fc374840b0f820654918c927245f230c409522d923e2472915c59b0a2548a61cc922787c610d2912c3eb0509488e1ff85cb0f824886215921f923a247c431521d817e486e1f8818aa43314942df85e0a42f0fd4217c107031110b621783ad085948560bf85c307fa064a909c2bd0dda1c8a2f2c4cb09f1178e2f285970bc548461b683f90859) (ReplayFast.packedGroup 6 0x6e49aa536180b24d8298cc44d26314c862e69320a657089499552a1881e4a823a9c7a10ea509960dd8264840306e410041ff837207fa268c44d09a148560d3921483bf06dc0ef41dd836e07720ecc1b703b1076e0db81da83fb06e40fe46a38f461a8a3dac79f0f69121e225848685c706f417141d7836e075a3dcc79f0f7111ae224846a86a701a41a9490d8cc22432985c06926154bd622492f4a8b313cc2355457879a0f241ab54558a9e162aa29c1270041247638386fa851b08e448e4287850e0f0c146545180c24b2a9a7c215269d513e030944d8cba4ba2a25c6990dad4ffe31893fea4df104c93753f380be08e49f9482d90c220b2a19c22b2865501e10c9406a8930cd41e954478cb61e029a7c1b105261c449a75313a69619da96fc5c126250d4e0dc835325bd4f4e9e98676a7e706e49f9544580da4b1aa21c1b1053207a222dc44108b507ae0d881eaa80f06c43229406a7c306c4a14829927c124760dc891c8b2706c42c9491d86822472a20c0a50b6550fe03392caa87b186431f87110ced50ee013807aa7e7198c9f954398cc61e02a1bc69b0b651fde46c88b70fee01ea46dc7f911b619daa1ac8db0ff150ce38b86768aff16142bf5431905a17cc43088d0921b112c0358589090d232634a86f50be623a448688c89217195c242c44b00c21212470c90d11c11ff648587fc91d723f4475542f904a0b22165c1b1059523c637a882d10c223c2a16c0390121216e48f885b077950ae2a980f0a7eb195c9fa4bc197322f0420b8198a85319242858472a84f10440cc5425806a0242a11c7470f0550862258657095e1212a0fc1b9123950760b68094a837153c2b254198c521cb499e54178baa5056208819ea82700d40198186a8231954344540f87ce0612a06c3cd054d21060198092859707a4165882590822092a05c3c3054d502625a93f8a80f0c7c0f553ff889200fc9ff4307861a0eaa17ec30705fa0f4a140c2810db14d9e0d89366a80b1a5435b5403866e0f4aa00c28f01bd4f362218329279a4f8c9eed3dd10fd4ffe27b846aa7eb18ac9fa457f8afe16ca9fec74b07a50d3e3d887ce86930d241a783d2840706e410153fb8cae129c9fcc62b0d1923be43f86f5116e23ba9fbc1b1009a4d9e327936681031a6436d407f80fe000404053f5894e1a1a9f9c34304054fc60b79300a7df1c9c9f6c6530dfd4fae220802b08b54fa613083d2a7cf06c4327832903d54f963a38780a7c706c432881eaa617196498553e190fe4f740f453df8ada1e129eec8b710554f6e2d484f8a7b3196c95686070df94f5e32d878b27ab181c38253d3a676234a2c9c29303d116462c885a70b254b8603692e0a7a3153c2c753cf8e8e18d430853bb86524eea9e6c64d0ae611d21aec8b70fed0d6e1ad83c706b94f2e0199388a79318a4346532b835e4caa9ddc1b127754f1e0d8829103d24f1606893c39052200647e8800a78300240028146a77f00140a453bd8362085c0f4935700f94eee322805703d5120622584808637019c242431786360f0418b53b98ba217aa48ec06d12394ede083856699cb12c431586869923326467283e1192132661ed83d707b232629dad041029f05947dc414b829e00440a553b386ee1b829d8c1b7007a075a9d7c37d06ca0ddc5ec46e187120e145e846dd8dc217dc36e53ad8a6e14029d5c917106b23ec41a53a98f9e17c29d3c25505394e9631c81dea74703c401053a18aba16ca9cfc7470ed14e763a386350ed14e6e1df93998ba6067a9cbc33f06720f4a7d3c41306a93e3e7d38f8ea72b039c0a453938bea17dc37e4fa79f421e4c7d353918c6213dc3705387a3ae474c38491d491b7218446d4833a70e20ca9c7c11106294e3605080dea717028406d5389814203023c4c79f0fa11e163c286010f114e1e4898920a4f749ec2d9538581fe06229c1c40f259d4e061e48284a6ff0fc4142485f92520ef4437885ea6fb0cbc4918855920a21529bdc55901fe159a9bcc56103114dde2fa86fca6eb1e0c3c083530b194dce1a2858ca6e3103c37e536f8ba617aa9b6c0a101b94c36986913ca6d706ec12d802090f7013c43d53698ca61bea9b3c32103d54d962078434a6c7004c30853618ca211ce2218472a6bf197437d535d8886016423a535b85ae0f4a9acc1b90cbe18429abc8130fe14cfe24a933ea6ab08e432f805f04014d0632f9340a6a70a3c071535180f6207640e890d0fe5211647e8844a69f19dc0f4934b9026234a420c90b10814cfe99f934b00f54d3699d889a90f7110c239807b10f64d2e48587f0a693004400b80dca68f1e3472c5345893e124c6a2534384b20a9a711c50516cd368671182eb1b414d0639486fa8e9b18443d0874d0b654cfe22181b1104a21ec0f5877708e94cf6329868892230fec21347e592221f9445d85de920724543cc87e78fce240a22cc44108b14cee485887a839306bc0e4533980ba024299bcabf070e2bea7d9c16102b6059c7d95335854e1bfa999cad1158e049455e533187be1ea2996c6530d0d48fe24c8b6c85ff1ca431787b10db21f3c3e683e5265a17ac13e85ab01c64acc91f92a10ed20bfc1e9532f8882186424c8458a65b1f3c1f280e3256648fc95082590ed20c2c141532b85d6186c01781caa6531d9c3da5327898a16d426e524d882a49323dbc7b70bbd)) (q (ReplayFast.packedGroup 6 0x191484990af28ca1c6c7b540b38f22432432281eb0f26204c86388d30e8e518ca23870f218902567b787fb1c46520c3fd805f090e42ec7118533217e3f945cc8095004600e401988cb01652ea69a68530816742d485680b31e652e662998e2321761fec7f2805f090e08e45d48b98820304040784b99a1222e648504bdb8e8e511a5ccd01b032205742118b99284e2f9a3fdcf6f0ff6388c29990bb1fca2ea685f88cb8a0a232c5f847fb9c4642fc29990bb0ff62ea49e790b90ff64f3c84385331c4642fc85d8ba91fc631dc80d819111962f6a5d4d3cf040e09145d485051fba2f0412290851eae05745f84bc180aa5164a3c908e975309149e79087212242841488fe3203606440ae8bc09197348c090811f19fa51ec61c47fba176388c29987fb1e963d9c7b88f69042a2ea43fd8f671196092263cc1eb27ba11d2465c5332176388ca0488cb1ed931b6090847491973d2c7b88f69042a232c7ba8acb16d2522408f833f03322b923fdce230ff6025a5edcb99178206640f1841517b52ea6636947b17511feea0490bb0a661fea482c5310cee134c85b47fba17e30341038b670a0a42d4843901b0ff6424432281911e66026c4824c0d9fc614147f34ba9975231e408f8c0c98db2ea463c812118d952265b481211691521e14881e8a90b08f404a5483847a025aa40c3bf06bd51fe01c933f8c5611aa85cd0b926ea42f285dcf6f1c4642ec85f9409267e51f61228096a17714cc71190a31fca40740c88fe5203a057455e8199212610442118ac89fc3066420a841703f93f7e1f381889c47388c7b74fdd80aa3f847ee8fdf0422516285bc61308d5388ea0490bb1c453f9e7f38fdc8ff71fec85b4fe780a63f8c7f38fdf042a5162711ce23217d51ee20a8198a8f30c7ca305109969204945b450bba17e42ec884547795d20664a3ac3bf031151ce3968686a17742ec7b7534b999e049465b532f8caa4f9285dd409269605cc851810b217e14cc7f2901d03224cfc997819928261054208878528e214842828b51064642eaa38cb3d06f62d6a9a5d4090a6642fc80e8177267e3f940c8824528e24d2c85c547195d20664a37c3bf085d51b62b285ad09f551ae2d485ea90eb227443a5109a63a018488490af09324302a34c46b0c6a159a911c2c32445504e2e9819a9c47388c8595327a64e428a85cc5070a0a42e2a04c06109054f3e0309108a697194ca04532fa17e2ba429185210a0e14145778aed21721cb42f8529d899a02b293ecdd70b65427e209929c8ff742d48438215212114cea0985328167026c26b932f10ea1fec0594f6ba696518a299c05d217e49f424193cf0a6602540b890a28a67081c11e8245211e42147b590a10ca2014c148850503d251649e18829091a200444e909f01a618ac04d846b1e62134c27b90a720321c6429982caa79f017485f927d09064f3ca348090a61321cc22d50b7a16a3db4843909126121914a32881311a619dca318615215a4ffc85b546982e23dac71190a08a67069c29954678c8611caa32c053052219140f454638c3219da9e1c053052207a49e180d4a8c34d84a2fd3dd27c549f693e901c9eaf081c11e8f56a65f135c9974f579eae406c80a901700aa5166328829126534ca49b054338c6211aa866c71b0e3243329f0c41306ad49f602e927d01254dd6396868e9ee73dcc7b68507217149f602e8483217e4dd493e823d279f0174241933f217d4f36a2e865105224ca2996d2b126594f1e9599446a4fb42fc02e848324f94ef63e58098a4fb0d8402e90b321263dbc211850524f94ece1f6818aa6eb42cc5b385051edd3dce28285031ee54d3e06993c303d14cfe859849321814ca6440882d03d14c9e99390950422422a993c2190456420a98ed0b3091a42ba984d0910e3642d2943c31d029549f6849820704924224884829100a642cc32882cb03d21c64414882b2186200443f80d308e6026c2468f3527fe42ba243c665090d442632b8486923f193c99f49138cc64dd2482c053278d23f602693bc91f719149a748ed8c2a50ca46ec64927c10bfe34c82fe91a3442487348cf88925162466c449279d232e02c93cc9187106c9d948c1835e4c220a7c167029d22de3cf9328916b171c98e48b38a3a4c9a0cac17f0329071e0d781c6839706bc0e544578882115a22ec44108b922c61b19286832f05fc0cb419382fe064a0f6c1b103d907960d881e488eb110c23a41e9836207a20f3c1b103cd21be20b927c88e3110c2384477888611da42bc86f10ad20564378814901321bc404485d9186217244bc8c3118122464618896910b230c448486191862212403c8c3100d1f8643087e0908f218442347f990c21fe23efc8b70fbd21fe45b887e900722dc401469791f61a5a447c8fb111d20be47d882e91072414441484d920a2132418c91310610ef648983bc9117244c4454887923e221a428c91f10a11f7647687dc899323f4264489d91fa227240cc8fd10311a5e46e86968be723442f948af919e17ca450c8cd0be5227e46585f28b4b22cc2d24887915e169242ec8b50b4920c645885a48a9b22842a647dd913e1532264c88709910ef642e83bc84af20c412b40038fba000a3efc7df00051f863f08002a8bb194402c850508e5516e32e8480a8530154a1453e380b24f8a18dc44b06354e960db93a4a6ab) (q (ReplayFast.packedGroup 6 0x1314374851f0bde1f243e08b6f124216e4355888b09c122662e7840b0f9617bc21d8b670a32103c20684c5164e2d2493086f3023a22627a9c8110a253d465b285d1119a2da45b394e91692052c3bd8f570f9610ec20780e1164e49843798f5127ae3d4a7abcb6916921dec5b38b6516da150c374851f200e401432d8f56a9d32d9c206843508760e4c3e585e70d1e2bf45b686710a3e474aa73cae503462b2a926c5d3249953969d58276a9871dec16894c2a9c70fa4a5f54e188161efca6fd231032953763308480912b225428654db8b961314a6954d98de61f02a67d4cf0a19226644c8512a9af2484a6ad23924bd534e3e088950a2553461e68284a7034e0421a54cf912a1f0aa66c7732419532e95287aaa9931e64a63c7e7124553164428926a987217c3e154c181e60622a5fc40f087552f6237857aa97703cc7ef54b98ef61efaa5bc5cb296b1014a59c7730f7d52c62d38562a95f17442f654ad83c20aa244cc811032d20fe41f8898a9571f9c48a48ab9156249aa54c6610909529e4428918a94b18dc0ec54a3881a4992a50c28304ba1b5aa4fc5670ac652760219432a93718bc3b486070dad489e206838d244d526602081d6a92f102c0cb87bf292b04543b58358a92707bc153549187261a3aa47c06b0905523620683950871522e2099449056152260b69394a9072b3c56180cf157951ee01b81daa47b018c91e54798ca207a2a3bc0e905c551ce15280dea8bb17540ce545980760302a10c067289931e62b6831d18f1501e38380e2a61300ac984807ca803212417b53d3807a076a9e7c72f19c942e602090b88e971d2c17153cd808218dc18781dca7872ff428e8c02a6ab186c0165309a6121fca9a6c0a526314b1e32184970052186c46d5287805601f2863c61b0c7e1c44711802c91b7236c03d50c587e20622239c63f0e1e140c23950bb8c5612c4467c03f119d164e3258592a173090431690b786120772311c2ed0c4542d631284588c47188c0e5487b8c920094281887aa143132c351508785ae0d6280dc0630a613f9e9ab81e89fc7081c3474fe180be023a7eec71b092619da239d3d308e51f5e22c87d70ced00b6016826d03913dd602b831f03d53dc631b81dc9edf0b5c20983589edb103c9144e23a5e6235433b4d198b4e17aa5edc0590ca2164a5d4c51d159d2416329947288b718940e487ef08b50806101820103ba49bc0ed48dd8c720772466cb691596047c572489d856a2b0244dc5d527a1220601c84b3012521f631c81da90030184a1047fd86c20d6c18f8c6e8eeb0fb40c4469d8062116a349c645043607a2326c65100b20a4c28193288a63194402c8813280207a2238c6cf0e790d4e321849308e621f499d889d11a6241204ac0951edd0bfe1ca8434851b0f4c13ec27d0d3a0bfa06ac5df106222ea059c2610c21025680e80b306a64fcc1468055217e141404a848b0a62035443e847308e21dd486440d580be08e432c8201051e200406a4531a17e0d4c14680550a0a02cc04a848b2182424c321847310fa200406a828f052a4d5486240d59eda03547f2818f02e20d040a54353a03a42fc14685050166017c04a848b11021a4c32c84b50402080c14784130c9a0d4c7f088cd173242bc8498fe521863db426a87190ffa226c29848cda17e141415683c3086a428c8498fe50846064461a464d812a122c14688810d2612d485f80550a0a23345cc90af2192424c861864d09aa1c645d48472919b02cc14688810d26017c32c82030402104c85f8505055a0f0c21a90a32192424c21187711a311a4e14680b30d260252440c28d0166025411e869380aa42fc282846d0372122c25b90a32182424c3c887930c861c6c86490c708e6198c4668bdb10fa1a4c86288eb052a1bd23fdc5ff0dad0a3604a87fb11ba22042288669051a12da17fc0a304c90a3685f871b0166017c04a848b0cca388c80e8f7121460a3411c93f31fca507c10090c906760a3c3c68f6d218e432c3fe889b0a62134c26a90c305fe18bc3d882ad04c2096436f4f718f221e4c86493e5218d3db60288f70910342cc25790c08ff702cc02f92c7212102ce0598f6e8a67104421d40b3a11242fc29980550a0a02cc04a848b0ca2517443e8881100220b4849829101aa1fec80e81911fc91fee3fd80d48a67422404a8533095e42ca7b3c5eb181b169c2b24bc1a5624cf2299c095217e2374228848b2126430410a85328ff7063c94381ec8167422485f80950916014c05981710ff612bc859850528ba21f44008f749733194c31387270d111fee0598171012a42fc7b380b302e242fc849901d21823db47f28645042a06449e140b3812a122c05984af1732424c10890a28167122c85f9327016611b42828bc10ff63032059c053217e122c46e87fb01663f927bad093203a3f941488f71832203527b6d0b300c2388a7b3c0550a0a122ca2e8881105a430480e8fe50322501c7b390a28167430499390a3063e02ca7b5c8750a61237685984a9215d1fee24581712182422499390a30f2619140298791218e43245ed90c511ba0a6438790b303d212a440987fb215d3d9e0b994768a5f4d849a6852e9eaf4acc3c54f4b866e0532799c057280d388e28392cb0cba43125f8c40f08712f9e32e92ca973342fc02990b3279a424a465c05327991fee46994628a67) (ReplayFast.packedGroup 6 0x1b1e35e86c70c21576e318862f0ac5576642a8866abaf1e8c34f85b2abab06ec0dc82a6aba702a405085b32ba30f140c555cf898e00ec93855cd8276050401055b78a721b2c2a7845f2b6e158c2f2931eab97097c15655c98892113427c47658b6a554235dc6c50d7618423b0c7610eca1842ae3c5c12a6a4c3c2ef55c5882a1754ae1c1430339570620a812f033156fe2ea8131033522a63f488a8ab7b1754098819cab771024379924aab73105409f8198ab6f19e423c84b6a9cf02f40c651b5832a465e40585de993f465c784849123690206395808084d7327c13594e6ab6b07bc155557f87ea1ed2348c3ed0d212336205957e84d72334572826b16ae069c5b5553987b20ad4a9c55b38c6e077a157c39703ea091a155c2af07920aaaab8c0af2a9d4c6e2da94e9263554e612a8278aa630b04a9c55238d9613e2a83c5c92a6109ae466826b16ad515e0f7835aa213548c3d64cdd86f60dbc66e4d0d820e159263ec41303de256ea2b82a891331ab4884426b91322b940bf88cd18fa0ff42e7950707ae0dec9318b13085e041c1df83c307ea05f40bb818716de00cc02e809304d6256c05b80a116ca34343599269056a524c593426b9626154c09581290aca2da43c28b4927fe4e943b890a92b1e09ac8fd551185861abc484c51f1211541e9318b3898fb498c63e52ab8ce20b049555391820a49c263ed21718f949c61fa8188a2130b0c4844cbd87ea131c27a8a8a98fb31f464fc8cd16ad32663ad83e10d5a1ea448a8917109a20d4ab84c7d993e0e5c1b08899193231f465e8b6e9a23487c3df4cbd91322c4c57283fd197a109c15f8afc997b2ce4432923910c648b457283fd0eb6497c3d7859716da2d9429d93b92a0e2da263ec89915ca0ff464f839706c22dbc65e8c99084e219491c8b130e0e326435687a9020e1d540c3856b272231f264fc8cd15ca22648848c9f07fa3264688926b16722c4c9388b6e98fb0b0c63e4d1191322b94466910916d9343e05780f3030d32f616182c51899327e8848c9f19c233cc16884031a22344c35683e106c205fc3ad9331121e245448b885b109a23e412982552aae0bdc9d48cbd01e614640c48721077e1b8c15680c32a22343cad8c5d10f9e17b2ad7d2a5255d44261b095af0a764ee42f585bb16ae0ff459c8b4922120b44a5a877326f956be1b08d0d82fe34341fe8c9916722c4c5a48b6f16ca0b44ad6c75b0d661ebc934890f122a216c42695569a1b327c6708d1319e634341f0875b0b9e52d495287aea4931bcc92487c2ab5716dc92f55a98aae03c2ad3c2cf07a55696207929eab4714945b355a187d22a2aacfc3e92b3b1f2421d55858b9e102c3bd9584919b565c466559b87ce0bfa0fec06503f956663ad8798a487102c921559787ce10ba3f6c7ed0f3949162039244ab270f740e0837f05f120fe14e883f0a2555f62079298919b2b9444c88cd159606945b5957d2b2556563e48a8aaafb0f9c58986ad2afa1f245b7559391322b944668acb034a2dac41d83e716265654acb8b6f07c2564c3d4875b0d222ce2acbc7c9151613d42f8559596261c1c5b2959516de1f24a76559587c216e43d69593921e48b49208b66ab2316e43d652c585824b12ac7c77305a2217c3df558d83e207dc1d3558b84d20bcaa77c2b729dd56263b895878f32531c3df5585824a560e3e1957fa462065a466cae52afe0f9c5b687cb297e2d9c59385cd019e101c37987c1124e48bc0cb94af119956063b99012aaff2dac0d28acaa5cb030c972483d907a0a72abec6a50d5a2a2c5b7557b8c66076241ed22f107955e6371956aaaef103495d55758f9652baab9c4e10b3e1772ab8c2c1038209dcab7c3bb05e955b60798184aad707bc15455698eb64cc2ab3c7c70131559631b86330f71558e1cd8098aac3095415b8278aabf02bc263555d8a3255323d7c6b30b721ebaaadc3f5151555662dc931aaaaf0eec13482f4aaab109caa9c3b505ed554626284e0aa9f041c0c3554d8ba217ba484c3ff0dd2172c7a847ed8fda2422aa5c1150af11afe36486bf0c2155261ff95478b8e541aaa2c7712a870ffc3df42ff881a0bfaaa0c40d087554563ad951491332264572553f915615e2a9ec393086954ee2ee8897120d54e63388724aa6f48b4a9ac5c1296954ce2e4922d2a63102ca8354eb87e653aaa97d22d248317342059240aa5b0ddc1628426aa57073418855298dd61f02a93c2d7062954962d484fcaa47217448c55218eee22c2a8fd2850f5554762e794b4a967109c431922d2965546e93387acaa3313143748512aa2f486c0c4803b016a03dc010551585a253faa89c1e1065953fe1ef94feaa23100c2e481250eee065c1978855101d543e31a846aaa1b1dcc3df94c70f2d226644c8b5725ae539aa85c20d21bd54264368908a9d71f14a7555078ee21efaa82c90f24bd540e2e680cf032d5406141863303b953fe17b884d122a1eaaa7ec3e5297d53ee2a7858ca9f3078c19654f785a21dcc0f1832d10aa248ca5a4cff8ee21dcc67f54f5898a144aa79d46b09f9226644c83e5085d53c60328020a9df1bac7a854ed8a8617c244cc899159553ae3668a8aa9d3246444b85dca5831dcca6494b49eaf01ac96d4f51a5821f0244cc1a516d6486c0a983f1015e48745b281a316ae3d4420585cf11322db45b28b670a86)))) (q (q (ReplayFast.packedGroup 6 0x1e0a9c6c05b27195c4633787229eab047c7aa570fa45e249cb2a570d8b92102ca5c81252d9d5c2e20495469a6b1bcc69a570983c60dc47605707a2fe40440af8f1cae0b01740a6570390aa0cc2b80c1d50d115bde12c82a72572030c37196f72c2d5bfe004814cadfb07e415456fb80be080ab7cd141227a1c2489f56f7a462490a936c41724d959be364966eadeb02ec14156f3823a0cbab78c11503395bbe3b5811506bd5bb62e79322add70fe41b68428add30f6c3d556e7818656d2b72c5a10f7d5b8e3b59654adc3038c81b56df8fa640f2b62d6c50f795b7632d878aac1b1dac37187c2aa735834a9c443fa4ee10fab1ac1ef2c695b6e3658a8aa9b3172ca6c56d98fa240f2afbc0572bed5b5e01f8564adab016c0318174ada75a1c49456d1acaa5b3e9188192a92b5954a4a8192ad9b16b427f56ad837a5ab2972d24325ca585ab27c7a304ba0f4a192c3250535514eb279686825b04b4a2956cb80b6024ab64c127285553460e686a50eaa5342b63c54f276d5b161dd829706595ace91c87aca9cf0364b59410d821a539ab61c45f28355b060cf80a12d3503f607e810d00415afe1fe83872c1e5902b45c6852d155af622f8500a71f0fb49c756bb80360372b5cd5cd03395ade266969aad6b0f341e180b2ad67035c01040f981f20082b58c19d24f60532403c80710d55abe1f58111031a09fc18b56ad85b20082b3bc45f2cee158a41ed321080e20f2b25c05f2c955aae0ed8318ad5351440028039259612fab52c2a92d4a0ab2132c4cb099a0992b53c18928b2062a059d29501660f4ab52c06504055a8e0c5818900764e22b50c2db07a55a7e427881ead1b0facb46569dac1e4c8ab4dc19d033e5a6603180dead2f005c0a65695a0ce13d40c5569389ea1512a28c4c128a212dab48c45f09f15a3e22f856aad1b0a1417dc2fb07a55a2e0f7808d049d5a262a88562ad0f21b421456858b920652b41c3f1017e0a22b40c3f1017e4a4ab3fc8352a7159f61c38428acf70494b3cc5c9032559de2d684f8aceb0fac0889673817e0632ac8c6ab2b21517620b945cace30e0c216566f87d60754b36c259050959ae37b86f90c2153be20494eeaa1b1014a865631892658c29a7c053269d584e3229612aaaf0f74aab4473892611ca7eec6431fb954a62049528ac3718acb0d42af81060abab34c54f1a191d9628e87648097009c0254c9986fe3262a70c5cf29c1431e11090c6a58f089c963445b8062116a7a5c0ed1e95521e02994868fbb111c3ee454d888e153212bc1b304ad132622284c8acab173cb2a54b9880a52e285ac0312169589e32d9626a8f30164a3c41d98c6e0762a44c05d29111ebe1f087aea8cb0854a32566788224e62934c3db24d14a1694293308e97142c3868649052a1a5437a43338c660cca181c3030e9521f6022887cab2b0fa4aca547f896a51fa243c06d090d4e9602293a4acc7102c91a922d2cc5599620895bcacc7173cb2a81930ed604542c756618b6a14ac2f0565faade09d2b2ec5d30bd9596e0c595cf018159660c4818b01424b4a0fac1f500b6092ab2bc10f0319595620587beaca707bc7d354b98b8e52e2688c5c707fe1dc46889646aca314ec2f4564f8b9e48d4916819306461efab26c5c10bbd545e1f89516ac97016c155564983e61be495c5647870e10b2b22cd690b650c9691687c10f7a1684192885aac870efc14256418b92047c0c9563f857a2442471c7c711c558f62ef963ba61e1efaa49c413292558e61ff86eb057a3d42b1bc5990b2e0ffc3b8953f0f7d58d6097841506a958ce0cf826aa9e30aa415680a129e153461f594d106253df636782889d1b1b545454333807a09fc0ef433186660ed4198474b81d21d2a349c04d0d25242e25a890a9d130174073816d02993a1e7438e89045a086c7bb4e899f0e084c7be4e879d0e3a2410a8e8cac630164239562f800a4ba2989d31303d158b627886d69813064460447ef8c4a1fba930d261164d4ca602c93288fdf00c43f7562b806218940e45363802a4d8ab14c1f1054d1fbe22c87ef03914ca63289328ac4f1a6439486fcac4b1294b1152c9a5921eb2b11c4f125e9076e01e81daac03189cb005621826e05dab0fc16d011d076e319827f03b54d2e14c850b26963092b0ecbb30391586e2538904a6a34d440e456198612159a9a7c2990c96141c9a756178b9e0652b0ac87508b1584e30a821b0ced5846990960fa46e10a2212c8650849583641a8868ac17173ca8e9231264558269aa95e1abc20b22b03c291188d21ee24a887aac0b0a4ca178592ac070d54108831f18b1579e31880390966579ab00c7330d114fbe34c93eeabff196434455fd85061b72afdd5fb2bfa2c4415b8b60abfb0ad415e8b1cabf72c2cafd8b30a5a34b4436c552fa43254bc45c55fb85862c92afccbb30b2557de5d981e8abe318c4af855f58c0e1b7a963c04f258d57ce02c88faa6ab08849aa55f189e20202af7c04f08e957b634c9358abd7112422584bcabd30d0c3c155e789e211aaaf2c5ff0dbd578e3f185f298cb0c84632481d903a01e2025c04b02ae01e246dc04f0e2e185411684970c86236a9e7c653279d57869798842a36b170c8da55df852a0b22412c2930c960134164882503d14bde14992f6abbb0ff42144e238442388c46048b787de22da0ecc30b03b1) (q (ReplayFast.packedGroup 6 0x6162bb3c05b2ece0372bb4c0072ed161960b8819cb0c7001c00280dcb0c3077400885f905c5617e01b808ea6c74d8c00d80dab0bb0704847585b8492091c0468686b0b303b4c2bc74f05c5615646f8274aebf49c407b975f2b81614e91688b4b06f030cae05505b06e5412298c531103561060819840afb704a4bed5851a4ba52e2c27d26712216136a63879aa9870954a61584b824a5f62b5cc5d52d7159ce1f89672acaf0fc405d96569e13083c78457c988265f22bd1d4992f453cae79593b1203160b6356982cb0930a64872584787ae0bdac22c6ad24d1610e0208282b08302f40c3575fab9e539aa18c1b12862079ab72d75f05ed5b1691696e52d8960fe1ed87acb07b0fd420b983b898e573cb2d93892b9560e601f9388b06f0f7cbffd22d2ffe1684a5a5835a8461d1cbe25833af525c523a6c6610e995ade2d496b6b06309541ee83bcb05f16e492f582d8eb61ea2c15c6cf2d055bce16883672de54f5630093d4afe303cc17b575988165d64aa356d181865fc2b29c41303de102c2e796532da20d5a174c8df077a0ba413b5829a5861a649bb549ba3ca526c8f55827a562512ac12c3e70a653a361f98e8cb04708cc14155d985a20fe4be395d906595e0e00c80132f0560861f983d2b03f0744143581d85061a64c0dc6330dad606600c801301b51b9e373866b0e45605e00b801101bd60561b3832eb02715949ce8566b02319a4038824a8ea31d442ab82e299f30fcc36a97bf2519337e67c8cdf19c533e61bd836919f15e6e205979ab01f07bc20996f6b01b07bcc05c41325714a461ff9290b01312b40485779880a5de43bd812126f90b863d082e107a54b9691a922d25c9601e3e694fcb00b0f5cbfd553d881a54f2bbcc5c72ef15ffe16897fe9a6b0f7cac84cd9836e06e41244cd19a6a33643748cd09a6b1bac69a529f88224a7ac01c1212fb160061f2843aafff1dccb6257fdaf9e218abfdc3ff2fb95fe61949654afef218cbfad22d2a8d544e3b99512afdf48d491696172486030cbf757f387865eaabf8c1150ed61b8c84f57ef8dc60ac2a89c40506d20b440bf85cf2caa5384ac789230186094c42a9513054d5fb6207953c886f10341c98436afd7195c3084d939b260ef266fc36f19bd5fa60619749882a5d22bf3c41111c55f960f7909eafc7104c0f783932fc648bc493965524861dac371895aafc70e4c20585cf2c2e064cbefc0c3022a5f7ca4957e190aa22c2befc3cd2ca55f761bd8428afb70b74b2954c388021bac2e394c2afb310143bd937d29714b4631792d0af9718ccbe557d7868e0a9abeac25925265f4e142803d2fa318b40ee57cfa46a585abe6c22722395f2e01b81dcaf9348d49169495079a4b92b5ec5392d795f1e1fc8428a5cb102c972567b880659eabe2c5f50ed1237602288dcaf8718a43b457c18012004404757bf85120a14bdec03d1ee15eee256858caf735d6c3e957b7889e11242b1443987de5d0421c57b5881e238abd9c3ff255d5ec61ec8276adff5ea4b7f80c0af5f1dcca6457ad87b209e2381c3f90ee6172c3815635873a58d2bd5c2ad055201949b657a9801e001406057a78b9e102c0c957a587de1d9c3dc56178816585a089c46902261592bd1c4ff0b5a15a2bd0c48b2169529e26f94a72ab15e7e3008688af3b4b6c0c4579b885248dcb76579987c64d92bcbc5990af15e5612f80b725395e4e060818caadb02bcab657918dc65e3e06182aaaf1b117c2b2578b8c5e1b623c3c6630f0d5e2603482aaaf0f07bc1245785837606e4154471f91f21c7a9d5d3ab0f513ce688f908f04e63ce2a6fd2430816173ca6f578381ba5752bc0c05b26d95dfe36c84feaefb18cc36c577b83e60aaabbcc77b0f854fa63d193e8aeef0a847d357758a9e117c2b157738c4e1a24bb7c5ff0db10c9e91683270dc6490a193c40302fe48d49169617064e030cbb7885aaee348b4921576f84a60ab2ba3d74705555db609f8139004158d616b9634864f10142e79655064e064ab50c7a12d415dae15682a70cbe080abb4c00501bd5d9e003808eae835d04abf5539aa725d8a086c3ed02195d964558574aec70f64215538f8ece4e3abb0c80f100a05a2a4ac5cf081648d49169494aebf03cc93852498b964922baec9270f85099613283d2aeb71b2c3dc5759924e48bcb20574bae961eb2192c40910720c92babc3ff08555d560318146ad8b100491688512d8a216aba9c05b011d5d46933842aae9f135485a574d88120a76375829cae97165c3e057498baa050c0d057478cc61e0aba2c22521bd3abe7608eaf044a3b1aba1c5af0ac95d061869270aa171f4c45b5095a4e20c343dc4eb19d624254a858ed49d633ac410d822721055cfe33c873ca9a7172ca69573d80b6017c153573b84fe06329ecd03b27b240da92dc40124b55ce676c90e5041a4272758ceb1041e3afa0e9c3eb03a65bd2b9bc6030c121beab9ac41108715b463b581152da15cce3e386cd2ab55cc62d480b501595cbe114822d042643a2b96c77129c15cae124873301315b3e20585cf2d9e490ab94c48f1df55bde20596f6ae4f0b5c1aa5725833a018c0cf5723811e5c7c01a8184ae43243c91694b8a04f409c7ad8299206d5c7e019808eae3b5c6c6a0822b1a955c6e69f8dfd045e381ab8cc05d028d5c5e3e89072ae2b00cc04857138caa) (ReplayFast.packedGroup 6 0x190c388943d0cee1854718995f9bde1934caece5d2bce393a994c293265150a699d881328ca37d4a148deab2b737bc70294651b0d656630c86171c71585626a861f2c2a14d2cabc6510412521ccaacbb32c5564861f49920b2a7017c11c8092b2a3085402c9312b29f09bc0e4594d80a6085414893129e6b09bc79a594b80be00dc11a8092b29318d491d5947b28e2e343598b76b28f1abc3568b78b28b194c32f824aa6271914989575d8b9e102499086f3245e5d72bebc3cd2fad646e1ff85b73235650e37592de8fb70ff42e187daa5930f8435692c8b283067413557c786de5f1ac9fc5d308220672bb0c11d26460d9cbb05893b1262c12bdec30b2f79507602e8035283964e6c9c91c8b27b1c4cb0245858b0a5372c9dc31d27c5649ec9391c8b2733c7424891aab24f46ac24691da91cb649c4725937863a204c9f1593580b60242c98c025326164ce0269931842601ea9aec65126b964be1479478b0ff61fcaa1592d8b5a158ac95c5d129f564a61148223212d649e43b845cac771704b1d5175a17e47ac176917498af1abc62b59258ac6169c2f656b988225ae2942c3d705861ab49425923823a100c8cb59218f921ed2a1bd5db0dae1e8ca1b591f85a2600abfed7fd085964761619762b2370f6cb26963d1176231491c886d2dd21e3c214591992065ba217fc3e505fd48661ed82c30d5a546cbb147218a4a1ba490c872111f222fac8bc2c3084d645621484e50bc5644e1f487c72db564461b18426b21f195c240590d8bc61394bfd590ba61e178ac84c37b24b9428636090a08da31b443b187b8afbb0f5cbee5907819e3d4a746c7d31d19641612a885f2a51640e2de85de832f102c0cb457b8ee215eac80c4092c7963fe436842cad170e5cb4558f9834663e2c3ec40330f95f6e1cb97daae6b0f9cb9a56c981f65b22a6cc40929b156b61f095aca92f173ca4b54f1af0a53c2b2fc3dd2cbd44261ed9108ab1f1014ac747fd822a1ff248fc059123d4b262db92c8b1970c243ba56ad87da03f4b568318a1f7088410490faa1134224c5953118b824c442ef589d889606e4c6551079dde12647894f7ba20e3dec7d282931f09441e883989d21b963f61f087aab1f708ac114821d1d710d661df8358ad670f6cb5958f987fa5902c7bd559162163d620c83d2b1e7199430846a3af52062a113c227041a43ea131c2630d455cee1f583092e7563c6c6698cf9dde633c78958c1b1823c4c10a8ec4b1df0fbc3dc587fb0fe249ab1dd63b0bc163b62e09542b1d70f1c1df8312b1d3178c272842cb1cf005c00480c0b1a706dcc6958e5925e638e0d48958b1c30ae492e42fb9d620bec7038d3f04363792b8ec3ff25bd5c6eb8e971ab1bf571c57058dd893e431a080c5530201149e29395c71691636e24e9194b1b31b34bd2571dae3a08a41168e1cb1af113c30686030f06162ab97c0fd03113afeb978ebe85970a4c16558d5889e183430187830b296336c6691a1092246fac69c1bb05096346c668eef319f123c77e58cd892e12748c458abb1562b62babc3db2ead632e33286c6b11f623c56d49e59c8235a46a48e5d13ca396ac64c4c70142596a293c527318f571c5a558c58c5218b418958c38b824c6ac60c213045a440ac5fc1150b190b2e32582cab17b1ddc80758bb8fce1e6ac5cc5b52b8d62de1f787610f7158f62e0963cb16b2afc0d28ad8b167424c86e820d1da55cbeb9798b3042a08ac76058b3ae5e3b1c1088ee0abeb17e4afa5089a1123b141048eb6a113087c1099088b1633a948309055258e42fac57c943056a24ea080c2d9020162b62fe860b0dbd57962fa95e4b1572b6c15f8ae2b15316dc2da8b7881f300ec07c58a7a366474c24b8f06b14b0d8421453a382e605c49d158a380c200dc04951978b86465c0c94305806e5b2a17dc30505f562865d2836f174d3abec5098a53146083c1138eaeb14b628411782191d5d628e759821b21096286c5098a30416088c75758a3a1d2083477058a1a14a422c10b8eb8b13f627cc50820f044e3b12c50ceb704364222c4fd0c11e26083488150dfb12e2b8a75fd89f21aa437c1178ebeb13f627c76a82191d99627e10d82172239622659482b5162930fe2db85b5187d59eeb3d8b4698976224625588db0721592815c295052240aac3fc8970bc1312e592987f311a312a883c2950522441ac4ec29922815d461ed97512dd1626e56e8ae305722b62c4cd2392ab1625e56d82b515b93cee79d8273212562562e183fd101717844058194b1272bec0d38ad8b1230854a3c49e5804a236a4ead60f032926e64ea89b92ab22792c47d55915e1439e88d90e7052645eac46c2b315f5622ec4581a503522b8ac45cabd034e2b221c1c38306da2be2c44d88116160afc57a588786de2b1ac42c3d907b62c7ac41c375168d5a5e0079696b1030ad415c8af2b0ff0acc588587d8b9204940cb525d87fe4974aa34833aac220cca94579b83465e6aa7bd79724bd1c7e38f892486cb0d94a7b587ba63e1ed2c3cc11f2ec25902c3bd529254a5642c3ac54f2cc561ce95287acafe31d54bf85871826607dc1ad5499a76252640c2586f87a60cd4153586d8cde09aac35c6370ed161a61c9839905c54d8ec0c93630c21619e0318148adeb4e940ef863309f1073e0e796f4820702ec0818184b0b30d141d2434b8696))) (q (ReplayFast.packedGroup 6 0xc7450b447588ea0794127447588ea19ec23b467d99ba33cc1b48ce088ef501c7334475836e18b4bf584770cfa07943d187a132d6184423a8e408ca3173c466447587960f3c23a802b092231e41ab8651079e0f2c1ab8207145632ec342877314a132eea038dfa94570c8447ec771142d194610383d1079638446fc865111fa1a14b9b82a91cf20a4c99486e9145523f63438a5106ea23f473f82930e5a39e263cc4750922081c3d087810f0615b418e8def142f517c9ae4475840e1e846f4865108ea38ec3c087830ada0c746b493e327ba57ba23acde90ca2081c9fb882b10fe013c3b88e3d08ea501c24a87391c5911decb9867d03ca06dc6a5862d2fd6351423b996b142e350a23bcd3d0ca2016469f820707a20f2c1e7867b0caa194c1ab8d530552353c9b38321052620ac65d943110fe15b43748476942f1144bf58d451a7a1e8c3d08611142e354c6b4865100b2081c3d0878118f21e0a50bcd3f1a7a1e8c1e583cf0ed60c841ab8d5514a2285c34299689aab3514245848d1a8e1a1c39c8d54afd71e8c3d0844b2fd566263c98e60b30f05946cd4d57804a009c6ab59858f263542cbac65b1a9d38a6cb5863908921e8c2d885ab036e1d3432e87911cf21c248fd467d8cfa3854cb599731c3a19ec50fd4071c5119f60f2824f03ca3504cba8e170922379c10383d1079606dc3168dfd143e19ec33e865305523884149932932f71ba46644a1f9bfa379c10387a307a21e841e5861132f60aa471082932652287c3748685145565eeb9b872d1c51285e1e883cb0dc60a4c1548773142d65d63d187a1036e112ccb98e1d0c5a5faacb9c1e50cd2093acb6ce411c62397c32e996ab2d31bec6a75287893a4a1acb0c497093a38aab89ce5b092e3522a18c7711971295e3b88a56a80f0f141e5879f1eeb10d43e74d699a9239042488e3089131e84b8941e5846a08fc0f2848b091235a4a548f74a7af38c424c8e4e9eeb0f3c1e583550b5616bc2c68784996b32d470b4d69a86208fccb24cb58f26392248ec58f2811122611f81e50916122448699652861122611a823f03ca50c4244996491a3234424984991c55234671f848f1c5912263a0996b091238123a0ce41091e38c2244c5f50cb639041e883cb0552122c1e2848f092637bc70d8e4f1cbe38c414995e7119e657421a8dc3051235a421182711911115e467828883cf1cc42f541e58486115c0f381e51c85079e22b8243040e65d4409823f1c3a08d46f88e07091236cc99d80590ca251e49f1935d0b26521c147831d123a15b49eb8e6a83cb115c121820732ea204c11f8e1d046a37c470384891b661e840f38d890522014ca4381e526ce18f418e99731cd9079e1218235047e115c7038cb50896081ccba88131c3a37c43d185b10b5606dc3a08e6b0c960a4c0f388d106421d3473648d18b5e6582244c7a300ae3dd418f85930c7a0794a038e6a88af65d4409823f040e1e8c702845732f619146d880571eea4eec0f485931c42389c147996e88af08d422b863d11a265b222bc20732ea381440987a10912115ca3281eb063a2474cb4866132e716243c55969a676081c409859303d60c740f4828f0f0a1e8c2b68475330d247618e820732ea204c2c9933b047e24747138d7f1c421d0470b94298ef64d7248ec20732ea204c2c9933b078a4d9c6c78e790e82392c9ae856d1d12062222bc489046a65d4702933b08ae37ac23a856d285265cc48e542987a20f142d583cb055250a46bd80e12d82062a48ec235047e65a222bc235047e379c1038e05123a2354439845732cd234622587a30f4216bc0db996b32c2184222bc44b0f4616c42d581b70cc224343a6996b095a18cc31b8de91bda37cc22b8df689132344244998532f5661ecb78e46b30b0164720597b846a37ba468c235047e2344cbd996700b265fe3c88e4ab2f7385c02c8de691a308d411f997b32fe23423a0c3cb047e112c12187a30f420f142d581b70cba508437d8611095a18cc3a08435330717ac3c4597fb2fe6606cbc8e26b2ff0c84731597b846a081ccba881332f6079c6f7597b846a38143d1828f32f637e41498e7932fb1974382597b847e65e63c88e1ab2eb65d470259778e1e380432e8e0ab2eb08d4103823f11a62474a1859738cb61e843c059718bea1e02cb7c65b0e0965ae3d187a1036e112431c861088af187426a8456b2c318dc2b154318486396aa03c28f0e094d7e1498695286132d62258df11c3a1e8c1e885b10f4216ac1e583cf036e18e4254874d0c2239b41ab865d06420aa47358293196924763d185b10b5606dc48e844b26be18e43a69964a6bf1e8ca038de71c2a1914a1e94631c421c1c9af540788961e8c2d887a10b5606dca03874d0c221974cb087911c756586a1e87911cf1589e737943d1c69501e31986371c3219143c98df69c3323b43c98e70923b1e8ccb0996b32da501c1478e192c4e37a4cb394630cb62472b13ce410f426244415887f26ba15b4b138791288e38eab13d4630f221c1c9e38e629c3365b43d1879f1c2e385430c94631fba1c1c38b92b11c3238a470f87cd053e1b5aa03d96d2c4e3854a039462b2db190c3228deaac4f1e8c47699630cb61bf438394631c6a589c71e596b8f461e840db84490c72184432d9964b2d3379ccb3c7911bf1659670d99638f22398acb0ce411cbe) (q (ReplayFast.packedGroup 6 0x6dc31697ea84670a4c62c41e58666079424592e1061e39020f2c793066608dc18784d71c86079471f8e010466385c4f2820710f2391c71c943c90f31e8c32f86fb0e62393226bc333036e35c431b84d7143d1fe6cc48e1a8f27135c1878333046608dc0db8e2b1c2a38cc6b886370f25135e1878333046608dc0db863932d635c422cc6631c2e65fc72141e5861e0ccc1198237036e32d431b8d711c2e390c0f28e2b32d6198ccbf41e5836e0ccc65a86371ae20c3c0f28e45046e390c4f282331c2e081c3d1879f08b2134c26b86df04fe359222cc6190056116443c87f91b3d07961998237061e06dc65a86371ae2390c700871b0a3207943d185b10f421a9447684f9097638ac26a8a7d1a424d6439e48ed93ca0ccc18781b7196a18dc6b88e01046e390c1198e17040e65ac31e8e3911d932d6199823703ca32d4332996b0a32199403684c125d132d665a86a5197627941878333046608dc1038e171c86380471c8e18996b0c3c1998233036e35546708639196938e646c835d1b3f01fc0b38dbe99c3355465d89e5066608cc6cf86331c3e38d47048e1919c223526cfcd55061e0ccc11981b7196b32d46b8c7a30f42112cc794d55861e0ccc11b87a30f4206dc7218e69089619943198610997718f4cb58a1e8f271e4c71c4a1f8b5e158a4f2c30f066608cc11b81e50f461e840db8d4b1a82351422586650c2218dccc247f38cbe1e8c2828705054a34e2187c1e51a920c3c19982371cb50c3e199830f32d6198ccb187f28fef1c6c3878e0a8fe70ccc187996b0cc608cccc0430f892e190c02783330466081c1878e150fe62794a3147f380561fda187ca1f1c623984027820719760c3ccc392870fe633864398e7499771e843cf986a943f0ccc1198a1f0f26385250fc207066608cc24b804f00561fdc50f4a2b8f4250e250fc64328c61e4c4f2c707143d21fe2d58449036e18e43d185b10e9a37e46c3878d1bed0cce1998dee88eb1e8c3cf87070e361c5c6a3962d1a990cce0f28d4908ea361c51589e51026234c65d8497040e33847028d5510560d7402699310c8a1e8c3cf99590cee1c1c199878d1ae239cc73843339456279440988d3040e32ec24b86450cee1c1c026847519c2381447d8d5510560d74c98887f26ba15b46cf8e7f0f0a196c1c79627066635ba73fc7a30f3e47ec6b98e7384fe5df26cfc7a30df611dc73c4ce19c0a28ac4f2882b06ba204c4698cbb092e21fc9ae856d009a64c46aa85b10b5616bc6708e5d06665912670d96b08da28ac23a8241040e0e3c0e68e730f0a185c3c686671fba47ecaf88e589977279440988d3104e21cc515864508ea081c3d0879f1976367c6708e7bb2d618e422481b719ba185c7304cbb9976367e6c399591b3e38c273ac6191b3f12749f54cbb8f421e7c6708e751976367c2528e009ceb58947204d9f9976122c2528d551c8932ee31c83d1078a16bc4678567051232ea66eccdd093e19dc38d997699bb1e8c2d885ab1c7e395c3a6934693cb0134515820713ca127424b8cdc9b2f380ca3285931caa38fca108d8499bb38142c9996c93cb11d43d0879f19c228ac4f28e051b3e23641ae8cdd009a081c23a8a2b13ca381446c835d11a64cec2c994650c8a07ac18e8693051e38dc6c08e75277636b40318e7b1c564d742b693f100f6009c6cb4e7b8f4665f273ace370f4665bc71d4d9fb2b2081c02685930c8a07ac18e8693051e19dc3838e750f1a39ec01599331b3e1fca73dc7a11c764ab471b4e7581c639d26d1c8d51b3f21cc9f54d878f421e7c67049e59c0a0134515864508ea081c2c989e51b0e395438d8da306160c2473a8d9f0c2e009c6dbc677286a64ca6d1c04d0b2651946c68639089219140f5831d0f4616c42d581b71b6e39e43a68e471bf664c403f8d6f066639bcb0988d326764d740908db500c6368a6fdc7f126764f7c9ae4db7809a164c3d0879f0f1a37ea6d1c04d0666028473792fd2c26039c46c8d9f06ba50ea6c3c9e514565194cb58693051e081c322804d03d611d43d0879f0cb6361c71e99311b4636dc6aa878d1ce639ec199986b1ae139ee3d0879f30d639c2739c6390f461e7c18581cd1ce235c427b86de9b6f28ac10384750c8a01340f5946513ca65ac32d8d870d260a3c71e8da311a64ceca144da3809a64c418e8d8f1cb235cc38d807b00fe009c0a98da306120ccc8fd961311a64cec9ae856d024236dc03193009c7b19143d0879f0fe20d7499d88d926ba038c38386770eee185c6708e7a9b0f65ac32d865d0f421e7c725878d1c923386185986a93cb081c026859314565194cb58693051e338446c835d3262397c32e865b13ca360c7258d6527760284b4c8dae93cb65ac1038a2b009a164c67088d31cbe196c32e8693051e11d412081e501c61caca328e6313ca361c9dd80a1203636c2670c207009a164ccb58a2b08ea0904670865b1cbd37eec358e7499c33554026859332d637ec32e8ce09bf765ac33396251cdd355638b961299c365ac349828f0cce038c38387310e56584c7394cdd805664ca65dc309274931e632e8e4294a31e8c1e883cb0cba50841538704945711d41208e5a919b099ccb5804d1c0e197473588cd1ad609fc734870d2c092336cb5865d1cd6099c0268e0707a20f1405782892c0a58943898e5088ef1e843c087830ada) (ReplayFast.packedGroup 6 0x1fc4c9b8dfa8f27357c3268d6e81f300dc0f28df31bea076c43d8d5c808b01146f781e5061e237433482fb32d6196c01b830511da075407c9932860b19a4187863903ca009c05c81db23f636743c88cb91c3d03e6187996b0cb6079443e826703aa1fc43fa8813267621149f1947926ba0b34147836f0eee38f471340b9861e18e40f280251aae32e46b04045861e65ac32d81e511ba354c3c88d4106161e4a01bc519061e65ac31c81e5036e1a946b980b9006e352c38a80f9008a351207ccd3f1a960f441e58d710cba34f439e8d4f0552085443c4045861e0754cb58d73017200dc6a587150c2a34fc31e846d008a34f447782150cb619dc6a98d5111a5011605c8d73006e352c38a81e5061e21f435283d1078a0a2428c996b0c7211243d187a126b2198c39e8d4f1aa6140c641971b2f7a1e4a01bc0b903ca0c3c43e86a507a20f14144996b03aa0c1401b865f008a35f438380f91b06390c7008deb0c2a653207cc03703ca0c3c43e86a507a20f1414480451afa1c1ccb5865f017218f40ea80f90a0a36246ba86150cee234c409995a81f30c3ccb580370cb6197c0f2887d0d4a0f441e28289060a01141e583d1054e0f142d583cf0b5e5b042c580f906be2d345958b0116f6078c3bd8df881f352240c4403783ca0c3c43e86a507a20f1414480b90a3236dc39e8037008a36345bf404583ca0c3c46e804508920f3c2d781b701f100de18280371c8d0c160f2830f0952628a01bc0b90a321a9439e8db703ca0c3c43e83d1078a0a2431c85af006e12a47218e01060a320c1158e1719fb10f46ff4305861e00dc25481e511ba011422483cf0b5e06dc2838d8301f3016c050936d011e4bf409680f901e100de0f298a3006d02e60f2830f10fa1a941e883c5051235cccb5863d008a07542d583cb079e19a411b86530caa196470e82a911de12d4a3f80b901260c146da805d27a206841af8cfd1b3e363628285031b1933f66918cfd2e1a30e2477cd451a7e353c69e86950a060a4c47793609ae71a9470c8e149ac335ac6b987911ac1386628c830f32d6386411b865d0e7938660f2830f32d6075470c86530cb219e45b38afd1c72140c70082131bd538e670582131be938660f2830f10fa0f440388519097e5a0c97a4e1580e21a9428c81e5061e21f4133996b1c2a233470e8e39097e386271cc6530cb2397c6f78c591c09387638c870b1c0e194c7054e1580e21a9428c86690e2a385470cc30f0c7207540f285b10b5e4bd463d84fd2e365ef46ff4e158e2a19a40388519061e079446e8639036e12fc6b882fb160d37fe65c856685f701c41e883cb2e3608b417d4db78e2a1c2c7354db5ad3609aa6d9c06326d936b610d86450e3636da6d5c2931b0d36a69708df29b4f03dc0c44d9f806e391a6c7c05d2c3d00de01b86e303aa07941e883cb32965b2c6f58d8305620a645934c7798ee1b8c37992e1055231726c3c213009a3f9cc994a51a5c22942476c8ed1c2135fe931808e9afb1e8c1e883cb0df6038c32f82a69aeb36246be82151af535a63d1879f3035355602a850528cd354699d881328524f8a670c64d1cdd32ee3d086632bd132e602090b6861f16bc18785629813261c35589648ffb1bcc3758d26861f07949e6974283ab122c18781d50ffa4bd46b449e58f461e7c39a86d68ffb1ff40ea830f0916079465c868f13ca42ec6044cb983aa0c3c6b44cb58e721f3a62cc04d0e1a084cb024c099c8229f66a484951c9d27960f285b113ca21f427d873509fd27961e883c51ef91ff63fe81d5061e5c4c72147fd861e07544f2848b0ffa4bd24f2d9611a8a123c6a147fda43a07941e28189022252623bad88b15a62d7c0d18aec86474d146a384971c7d075618781e5006e0754be888dd06461d04721432383ca075446e80372fa20f2c4f2805b0b5601740d0805f0eea38cc1918dac8eeb123c72d43298a0a2caa191c3cb07a20a9c6f48d811bfe36f41488215181107560ea81e50916025a0eac3cb13ca016c02e805f002a0c3c3d183d10f420f3c0db81d51b0637ac6d783231c8618b430882a71c021954148835f1c960ca4591432393ca01741878daf00be37ac0f283cb079e0c8c1b08219063e0d5457c41d593ca0f2c02e805f03ca0f3c0ea832306c20d546f78db1063e086457c43238b5e386c21e961883ab27941e5805b0b5601740d0805f061e07941e883cf0b5e0a9c0ea8a7d0caa194c1af85950eea0c8c7058d7d1bca4d2c6d4432387960f3c1af85ab03420c8c6d38db51b5635d4148850b0422317a191c3231af635fc3fe8d8e864731646f38df91bea15cc1918295197131669a58e211cf21ff610885730ff91dd685c877494fb0f2c1e882a70b5606846c48e071be236cc1488a7d073637140c8989a94fb36cc6f883cb079e580c70e41d587960f444f2805b00be0a9c00a81e50f461e840db86110c5a075470392991895279601b848b03ca024a345c7350d15135e1e28188861f122c18784d690f30a4c631430f861e08dc43c8e33119b08dc0db86391ae237c40f2887d1c0e084c4664879861e38c443c88ed8f1a65e46c38e6090f316ac22581b70f4616c431c874d1cc51ade34a87090d6d1e4e3c68d50861f0c3c24e848b09af135c6a442339a9e34f41e883cb055234fc10a823289af0794c514333852a3232187ce5b046f))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc46b85b291df174c4774471861e11c42f848ef9502273c282850329bd11c64778a85061e23bc23885fb0896003422484b9096e1a140ee8015001a35fa238c707045e1764225844908e22a1425b87330e5a41948279077204200c4b0a4a85845e113422785b30ba22a1429f891f8ee241c2238c44b20ae1134224844f123e11c428185b30ba214fc551877120a1247e117905f089a11242818a81123e1a9426a84f91521247e225844d0892113c2d985d1096e14fc55187330ee247ea477c30f0b5617aa187c22f061e257a46bca810c12180c46b430f8c12180c29b853d061e2a6454888ef11af1bec3748dc8861f1e9429b86090bf614f436b88d708921acc3558a0f15520fc447783d1061e0a12477c53d0c12180c37d844b002a1134227801b176616cc82e907f0ba6142c06e8f6491af41ec6e38bb2845f247c117844b1b7e123c24688ef1b8908be839891f1766112c46b88ef045d2ece226844f0bce16ca48fc449209523be24586030bf6112c477905511da4172477c8ef20e523c65d9862291df23bc248848b0c0617ec3468687120a081c39c873320ca3a948189063048a090c11e861f207e42fc814803100b257e402248ef8916180c2fd844920a64124476c7390d0d235e2469056919b016414988f10b2521fe225844910fe411c249904c90ff123424c905890f3122c3fac6030bf61a1a3f8d69f28091e4e24e97288e9b0b5c1f5952a836706cc0da83bc8d3348b4a6c467791f21c72333c44b002a0034224853d097212dc342808e8c9b105c0ce461785764a2a238c61708e211242f38dbd24ed185e22490488a7f180c30687808a5f0ffc21444758b7e16f455144718892414a22cc7112c09115e8a185731fe10cee19d94488643204c99d8c6d03d50c2e027802926a10c1630d867685f705c4b8242c987ce52fa11bc3e10d5a16dc3d6423387ce5962117d06920be124c82b422ba8d2159210cc099086a0fa43e641e58d224e920eac61b04423f7203ec4f10ab61cdc3d894370bce14fa03dc69926ee1b5a022c26f043a072201bc037008a393a025c29f0bd901160ea804b008a0a7c73340458096079402293cd1b360c3c46e830b1c3665ac31e81d525ea12cc25884a50a7a352472d8e411ad2661c013822f009e397403e861506ba2364cb286770cb61c2472f404b83ca0c3c43e804b03ca01149e68d9b061e23741858e1b32d618f40ea92f5096612c42528d491cb63904cc38027045e013c03e835d11b2151438386770c2a397439b8e6680970f441e284f309e20a22022c1e5061e18e42d78dff1c360c3c02284b13312396a022c1e5061e0f1431c887d07a2588c22b403780f60c3ccb5804b0456198c05c830f32d608ac331865b0cc2011401b81d51c823814caf8e5e817302e46f282191bf908ae03d804b32c903e62549408817308541158de680f70114187807b096a396a03dc037061e079443e92f51cb61a3c3678e5c80970c3c02281e50c7216bc67e4045861e18e40f28045017232e46a4804b119a0c3ccb5863d03aa390c6cc86530cb2009c7008e471b5637aa025cd4903ca0c3c31c80b91972237418580450a3265ac31e887d04ce11240ea87a30f4206dc03d8e491b32185c0138e01045a1c6c6d68cdd1bd6235c46c9359108a0d7472382c92bbe012c1478d831b5e0d040fe407b836e0c3c31c8d71017221fc187996b03ca23746a481b70c7235c433482fb0b5611243d185b10e9a02e41858045006e146431e81d5009a0c1403d835d11b239ea05cc045061e65ac31c844903ca1e8c2d885ab07960f3c0db80b91a8a350411b8d710e9a19746a58d3d06ae354c190823281730114187996b017219643328458817301140f2830f10fa099ccb580b9119a390c7008e171bd6194c114804d327a391a05cc045006e0c3ccb5863d03aa0794334971b01f2076c05c8d651c02385c6f580251b0e1e441498e4b0cb6391a05cc669061e65ac31e81e510fa099c31c844903aa1e8c2d885ab036e1d3432e87f7017211c46fe8e211b56379a238d967009a1e4470896051cf103e60f2830f10fa099ccb58e451c12387c6f9865d1c520134b028e6e808b11b428c830f32d6079446e863908921e8c3d085af008a19649ac80f9097e11c4b8d830b1bfd11c60f2830f10fa146497a847103aa11d43fb8c7a88eb00dc0f28e691cd6076c43d8d6a81f311b428c87a3061e11243d08639008a4d64cb58659006e079443e8d4d1a96353c3fb850316fe1b3c25f92f4808b0c3ccb58639008a03e469f84750e26352c3298d4e81f301143838037061e65ac0ea81e501f21c6c389852f1cd639bc6fa8e390ccd14be187996b0c7a07540f286531cd237c40ed8d6b004a4d4c6c340f9809e01143838037061e65ac0f288dd03aa38246f281db1ad2357c269802501f2381c3fb82fb00f61fc4409992f01c503e66f287070f3e194c70585031c2614bc2ec87cc808b38140ea830f32d6011407c803703ca1934329865b1cd237c473681db042602e448f464d9bde00dc187996b03ca0754109864d1cde39ac333c1db0caa1e4c73c8025123d03e61e883cb1a7e34f46a586530552353c2818293198e19e4669404583aa011407c8d3f1a7a353c10a864c81f319a4236830f32d6199c01b81e511ba075402782fb01f21fd403d80250f26076c6708e088feb) (q (ReplayFast.packedGroup 6 0x14f425b422f859a08bc04c46f58dea2a643598a0e8deb1aac3568a06845f1f24166822f0c9210d41e58bb28c930f145d9422f808a112c22484b7151a08bc9b7826a88e314dc4af42cd86c2112c00f8015001a112422984bd059a023c1cc839308e20bec2e898d688e364fc2388973126e254c4a6854985a2612a22bc457226111c6225844f0ba21632229c04512bd0c3e1f2938085ff103c9a1420585fe0812166c1730892113c2b242c78c42653a022c30f08961124548820710860114540823d15520b1c87782cd324e1c1c8ca8a810e5a1ccc4e791a30a061a542a442cd90861124022887915010b1e2248843008a2a0424586030bf61a1c421848d008a0b1c8ea84491502112c3999926858f210c022830f15221124540848d048a0b1c1218aa31552081c245826f038e207c422905f08461fd438382cc858f457c246916c808b0b1c548830f008a090c86588430c92016422982c7152201142388207089246ac8fe81c71036204c2c992010e5e5cda324c2c7061e2a44022823d2215114e8a282c7808a122c30185fb11d9071e137962a808b11c44218a91040e0c3c22481c7058e1c1c37a91a11f4247bc30f873b0e6247c489e86490d2a142c14a874b0a92213c474910308a64bcc11c823522ee0114860473ba3ea1bd616381c708e2210c224848f1f2a468c89586f50892210c2478a91061e0b1c32181c71f2a11c48d1873b215e1f8c3f890ef0472457c2458015001a207c9958fc5020e02423f8c7071522081c224912b052250bca4347e39086123c224830f15220b1c0e38f9508e2468c39d90af04de44aa39dc643040e08d489590ef290e20a437ac8eb0e9623348d242c791de210c24586f5091e31b20e3c2c7038e1bd6477848b19ba47d235bc5d30b650b1e00a801b01be210c24781c708920b1cb9b91a4858f0a3c23884491086123c8d18643038e00342458015061e0244548820700361c2434a82c721de01640f4882911d61bd423780dd1562150620b95bc858f11248d18239046a07bc8af912b215e29741378a0f2cda0f941f58a7106c629220e3c00d09160054187809108e2210c54882070892006c383854109a614ec06e80df051e1fc4247912b23461854466873b234a209c11c823522be42bc13786b711ce1f8c42381c706f60b1a413d1a50d2a1854321828f082e081c87782a900b207a41e18827253e238435a87a50fa1233639891aa8fe311c400d80150a82037c06e87070fe21cc48fa47f18892468489e841709a600342458015061e024454882070bf647c43f8994b2572320a3f8d1ef0c3e430454487f12c55213e8f78695040e152437a910311d208d44708a892809150624588ef13ca2ecc2a045498c922332238c48b08e213d42a44471909e11c439a873723e911c6226844f19fa16cc24584710a8d33f630485fb0f3e0f141e8803705061b62238c5ab08e13386285896c88e311c4421484f90861124247884f225531b62248547176646aa427c843091e18243018449109e31b437d91a498db1c444c0484f9086123c22487372355152642785490e6e27968fa8843091e11248d548ef889611243a08e5a8a9318242fd86d70f3e1522427c5fb0e6a27942a448438916112c1878a91108643e411e91bf0892462424c91b3109e33822a4c549176653b2427c44b089246241878a91108643e411e91bf093246cc11a90b30c4a00c4898823922ce081c006801b109e4d5446080451e7e099c6a0484f88964724225830f08924624548884321f244c411a90b3047a46fc24584992366207c42786251c821cc439b8bb3238647041378c6c9087112c224918915220c3c2458015001a210c8598cfd1aa2459c12291bf093246cc048844b226211248c4820702e23ffc02b91c90e621cdc8e188ef2381354667e844b10862a448988361089642cc0f082070492112c22491890c4a00c48e487070e5a1ccc8e191c1052609bcaf080449a83030427a91c099fb2604225866f10f246fa421c843089611248c48a91061e090c8df84992366122c670c44b1c82472466ecbb30a8d210e225844923122a441878243237e12648d9823f040e122c00a800d012217ec00688431907498c0ef484388961c1c8b39131237e415c211844923121864720826723921cc439b8bb32386470414982c710862384636c6b709a61502554d135091a44aa551c44b08924c7485f4a91801a0054187848b01252a26860826f23dd2a161368f4695032a048ca848f23a52a06249848d2341273e8eb848d234923be13799550b250c3e224844b11de633424586030bf61a1c224844b11de0c3cc668739327123be18789cf11de1ce42258449319d273e224844b0916180c2fd98d10d0e3c4a477c44b089264e2238cbb3295e25cc237896c861f112c224830f1dde3bf42468f06861f112c224830f092a126c8c4430f889611248ca849123650a063d287cc845f0c3c23887a5045e417c30486030bd64dbc37d85d10a7e23bc140907d0a062aa4389903a91df182430186fb0896416c477850711ae3d72477c44b15521c4c81742818896112425c86090bf623bc5548aa30ae641b47ed870b291241ac0c38281031123be28285031ec6235e00a96ba845f08bc3048603151223bc46b86fb15021ba483248ef95121824301844b0df62a04374905a91af08bc544844d089e) (ReplayFast.packedGroup 6 0xac4c08973137a112e3b891fe8433113439c801fab2e08bc00f840d0726086200fc6030c1a1e0c00f85d514ae41c200fc44b003e00540a385910bad08d69938235043a088410490e8846b08d4105974495330e54097835a927f180c304860d0bf64d8c015844b20fe41746708f64925f1024c82484382e21642226c843127e298c4d88c83089a49dc29fc22f12f22a8c2ea8aa9005626044b689730dd214fc54c444d925e08bc4bc9913154617042268449130e0f9c27c9277031216dc1f086a50baa03cc3d68973121e24543488771245a21344a687bf07021d6caa94c8394c6113422484fb08a6320c4c0844b002a112425b84b90d0a5c7a285c50b1ebd271601589c50a0614147b14c838e0e08bc4bc8aa920bd2a663b891e68fcb1f943d64a77872655da507c26f0e2e283a535c6af29dd26c63cf89b094c720ec006801b018128d601b90bf04de380a511c3d119b92796249849f1dd5272e206959e938b00ac22590551eba141c82d4937928e033c49b49bd8dd61ba451149b9a54a55624d8c9e52f6d268e20a819c805700ac4cec22f12f11f5e10f820904423b1a227d085211e084c7594235a1aa083c88e402b80561b8c3eb82350892113c4b289590b6a5c740d48d0d125d08d6acb86090c061c14b9b8235082200ac00d83e7304a4aec39496a710ff10442fd801f001a18346368259050a0f4cb46986903b908d63eb85c1046a00acb9b87070dc6112c2248aa320ce412482a8dc111d60f9c3968a49133a21fc830903125be18641fb840b0812101421a89bd32a2271412c833b20512676524844b089226e425b85e1008a09aa477c39525411f5e015847192ca14744b642358d221b8c0158519046a5cdc39887d70e56267496f83f724c908d63eb802b2e6e1cc4395899d0a321b8c23882351346170496f85e1081622e44e5922d116a23bc53549a38dc65cdc01585190e621cac3eb971d133b556c52444718fae5cdc39587310a3200ac2f188bb24722674aad8470933b298c51a85b524be556c53b47d7ae6e1cac398802b0dc61f5c4d198e3046b08d44ce49a387ce5cdc39886090c0652fc3824995a13a433c10a908c8faf5cdc39587312ab617ec30687690ad3112422781070ad111c60d4851900561b8c524971c846b268c2da85c107fe1f0411a955b136108d64ca83df124248e43d587552f6d00ae23884d32e6e1c1c3048603089611342248a991ae613e427d8729233e46f489d91df1906190c30c8d61217e076c10387d700563c4411a870522020a3cca84d73ae6e11c437186090c061cc439587052ab60b244c3896d12b216dc2df83ff1ad319243e04d419df235047824d618c3200c411087d688e31134224851908e213e24ffc0c329bd11c64ff97370d9e1a9428c8471130e358449092390b6e1eb41f0893e9ac31b8c92189369aaf61cc92149ff8a325cdc23886a50d9e1ca4c128d57130e16dc4ff87ac9aaf5cdc3949825121e48b437185c10f820ffc4ac49ff87b60f844ff4d5187fa64726a0c48f1e4533f60ef824a94af1dcc52b4cdd806e0a12641c44b0892467c8de848f23bd238691388e0937322e445d922d2472490c4dc4c6d806e0f441e2828482cb05947da4bb387b65642558d8f9246e577243fc87f089611248249055091e4182554c9810a4a25b23edc5b707b61f6a551c937034a24ba54fc4971dd92a6622684490e5e1c9c27c4a9188de1432546c4e508512a2628e85e09503535445d4a719172178a52ec6cb2ab529262db85b5153d281ea74925e91d71f1caad86cd322623aa4f2c5fb0c1a1a443b449cf8ee647ea100c037040123be22585d502625714c6a48ed87ea556cb6d86cd2cb523ae1fa801b2cb51ade22684490d9e1ada41ec255019e20f2474c51f2aa1239e366966c91c3103c2fd800d072607bc21a92a10786077c15482490e5a086246bc2b722a5233693395dc90f30fd43b4484587fe2112427c3f503190c561f18314908f112422787670ad121161eb97f72ff5210e22784491a1920a61ed951e904f1e7c93b431585ae0e3418a481f87b65baa3fac2d7071a10341aa47f18a3a4c6a3a5c1150ed6164235bc0bf09fd199e91692a28c934c3c2ee4471889a1124a9142cd870a6382117c22f08a611242278d0d0ccd08be166879f0c922ecc4b680450c9211c44c0801b002a0b3435b80dd0a3208bc33486090c061bec374874b12b25eccaad89250d4a19da3a5c9810dd21adc49b86090bf6565436d9383128e033c7d246b78f3e113422786b68c93011422584490c9212e44af4649808a257c3048603059a1bec32495c9089a006c36a874b045e08f400a936f01ba0aac227879f0b66174404685f10f9225644978973126e57ec3f1c1a31a211d2e117873b8c0617ec34446f58ee23ea2324c6090c061bec4c0896d0c921ba48eb46498a3e2592166c981130e25b430486030df60b3439d85fb0dae1ba43a585e70c921bd493b474b9812482237ac03707a21ba473782850de91cee1668603045e17ec29b8686859b182430186fb0bf64dbc46b82cd0dae25b422586e9181247848e785051f5d0b3630485fb2b92487436c422f88a60b34117844b089212dc39d89810a6e25644b2898712da0f6cac8890f245a5eca39dc2cd130225b437482cd0c12112422584b70c061bec3cf8bb324010b36229844b0892))) (q (ReplayFast.packedGroup 6 0x1aa66f480371baa186c1e883cb051e0a9ca108e2b11a26542320c0371baa088438d87a307a20f2c3208d430d5223444ac865d0e52508462a86fd04720a9a4acd2e11c6e0f441e58de905520a4c58546a987a20f2c6538c4d0e5208e471b8de905520a4c6454641806e375424f8029194e230439492f31c6e235431f83048c77072401b83d10b620f143cf828509f218ec7168dd51c6638d438d81af0c4209bc11089731952328c5018c4d0d5213646b189590496350c65d80291c762304320876d2bc5256611c895892e725cc2fa8e331c5a127c46884851a8525ce71993d7001a38cc01b8dd5044238d413786211c5a1c6c2d884f907a20f1414287a30f42328c6538a01189a136439e8611328a358c9ac8959a79637a4ca68d808c7716c427c81c9006e25644b9863b12f2393c00689870e2e00dc3d187a109aa1264690896d14f21cf46f086110cb61e346f14987801a00dc1e883c5050a1e8c3d08ddb1ca209bc26a8719194632b4502848d0e7a31e43084979801a16c427c803707a20f1414287a30f4218f430889791bb6394413784d5140925e60dc864527ae37b426a8a7892e707244ac85b109f200dc1e883c5050a25e44b986410c8a4f5c4c084d5194609bc6f18cbb1b9d260672c8cbb1bd925e63aa803707a20f1414281c906c216ac1e58ddb1ca209bc26a8719194632b4246873d0f3a390c371942111fe067c9169243183525ce2d884f927ae00dc4b690bf09aa2d924b6c7170c3e00c41378e2292b300dc7298ddd1cd21c6c312822109322564320864523f632ec6f949658c4a2566a31869d8d3a23524a9d2e11c55193e1388d5a839300340e4865904761e843d181b90c2218ac9e48a1e8393399c3d183d107960724327865728421cb499a464f8cae16bc32793fb2792158a327c0370f460f441e285ab0f3e09144ac8e051cbe00dc6ec8def1a9239741378c588913082410f8d3c83d300dc6f28dd1041a34fa0e4ce670f46254c7338489039207a4122879f0b560f4472f83cb055216bc2c583610c9e1f3c3fe896d29220e641cf896492db25b437986e919ad25b666786eb1a612596702846f12ca0a4c6f74965978a32dcc8f8cb28ffb1ff4cbd8cc68c9f00343d187a10e7219ec3408a7d0c2229fc50e86f31cbd07a62d785ab0b1600dc1e883c507961a3c396873305520a147028def03d2193c4a6829318ba317c2378c60929b00dc6ef826f1cdd193e01b864e83d300dc0f4864f841237620f4cc51189a11bc62941c9891200dc1e883c50796375c6f58e4b0c9e253401b8dd70f460f441e285ab0f3e081c1228d451c0200a402689591c8a188413781c91036204c0f48593051e391c39693ec92b3189c39987cd0db21b5c14184f50bd5254e3969368929b1a3c700872d0e6608241548e47050a3914149826f188d12262d585af09124dcc3d088738caa1e0234ec8730d39211e1498846928f00d402e816d012103ae075947524f524fe1bc8ab0926f153c2b1487f831a15942b3803f0c6a13b42354879801a0a2414280a125a9211e110826d2c11209e4138fd91d3e055c7db48279f663a4c0aa8e968e971d2c5d3837b17451d2e1c0838718cd183600686332bd9182600493be8bf70414a954569a9b248c4990450b87ae643223ac57320ad00561eb952c801b1a4400685fb0c1a10bc43c8568801b2674006801512b1006e832850b20a9005630480150036646c4c388270e9625cc2ea896d01ba11d44a683d7321a14644e2474bb236261c42284751299182600698e48a7f22dcc6c87d288eb0444423444d87ae1132238d235245a48543a59542889b0de4214422f8d220eaa102c5d30bdd00ae0618474801b08141178979141e25942da844d08e22604006802b0b82178445c922d112654a44a39383018654644b642058c12209c0158937141e11342388981045e25b42a286e90a7e08144a9893f23cd182649b8a0f08e218242fd86d710fe251c4c08c09089a08bc01586eb0a8a478243fc00d07ca21fa507d21d001924de2388981001a08bc4bc802b002a006c554896d01ba4e0c4a389370dda3e742a289bd817e20ea43fc87f2541199e33388b88433103410c49b1871a4c0a4afc5c12a51254e3b596651532295a301c4093285081600683e50056180c102840f04b2569447796a4840b00343018015040924fe301860d2cca1e02475cf8d30924552470c40f25711cee2eb8f8a8d6f482c889829322ad175e871829922a511d6815902688e3565c475822f12f211342e0847508e2003491386b71492175c2f0447588e20034913822f12f223ac55195c50d6e11d4524844d0bba175e45d9239130e497c4a6447191d608bc4bc844d0b82003435b8a4912a6114e3249534889b00341178979243a11c2224c6e9116908661c69086808b011484b90a704523aea022c0451dc6087c88f4045b252087476b401f88165902006ca630bf61834348800d11d61da4bdb400d802a565c006801f011e1cec02295eb12bd007e1f39597045e25e400f9825154652fc49f401f801a17ec34881df089a20ec27a89b124ee086422985392b2e08bc4bc86030c1a007c55185d50f02175c4708a5723e6450c8fd8a0f219108662268739040e00342fd81df2b2e08bc4bc86030c1a11240228219154617543c085d711c2295c8a191fb219246a4137845a8baf) (q (ReplayFast.packedGroup 6 0x186cca088fb00ba05c473c971501221cc4958828300725dfc2a1430b806e088410a8dce860b00041828d4925c20c2c0068dc3079616acca080692c6606e41e296588617125c72043058b560f2c182832306161d04ca08dc2864708e40b88096860b08e402f888083ab5c540c5407f806e374202acd49093e393a000c0011c09009ec4c88648003189400093ff2ba100063128001007211cc02a9953004d015601c85ab0796619404840278646072431289650c820f441e5826b004e0a3c15482a70dc6030ca1080550d5209bc7348e451be6186c38d995080ab537c60c4027839218940008965066611cc19180390c82009c0ea832900fe015414888cb191609bc72240559be237ac38d80550a0a0d4a03fd2e9060a197439e807f0ffa37d20eacd891af60754321402784d616c401384fd0c9e328c6e38dc109b23562321c26b066636246bd8d851b16360c30d871b04de01649898c190ad23292239c32300020f442d583cb00be017402d994103420a9c9308d76866708841048df0865339447298ded0c361c5cca643238392189400089650c820f441e5832300be018402d8333054e11cc1488b0b0d5209bc1948e4488e711cc6c443239cce1894191800088e736142498d82866737c46f584931bd90c8e01c8323012216ac1cf9982864700e40494321936626ec15989b4861716ac2d793f30b1e121a182ce511cd21c641378df107a20f2c6c482a705223234a26873c83ab513403fc73d00fe07541828c8d19a6253413785071b150c162d885ab0b5e0a4497b41d58d5239541998d8480ff1fdc38b8e52804f16ac1e589588003189432081c91cce00dc349802700fe000485f90cd1bb6377469d8dd7093e329c30a822d1fba313439e88d304964cec6aa865f1af1000601b830b0646088430d8c4d0496075446a88d325e64cec46080010052351c6a2847328ce1fcc6a741d5844207547298e3f0e2e190c18241d584421c6c0ea83050ede32ec725430b9ca239a46a58e430c42087c24a830a80ff009c32087a30f3e18c49ff86d90dbe1ca403f83211ca2352c6b58e431cd6087c43d4321801a01fc38380370f420c8c1108a01189a3294363824b0c7a07cc1828c8b11aa1bcc97993551add01fe01b8320804f190401b87a30f3e009c31893ff0db21c1c394807f064342fc6ed8d3b1bae356c6ef822d10f501fe1368d6b1a6e4b1c6b24027806e1aa441280271bba39a4722871b258d009e00688250c9e00fc01b826f0e32376c6eb849f045a18547ee8643009e236c46988d908e60d4c013835d129a14146c8807f1af2028432f824b1b9e27bc190923d1b49197e3d1865f054a1c12349c6250392399c01b86930d3a20943f78ddb04de39a2412c0371a7609bc6a647ef9cce072431286930d3a1aa401b849f0fde377430d80291b5a36a23f7c6a9093e08b438d80370c2a09bc970824b1b9e31ecca6873d284235e2354ca351ca51a7623680371cb61aa485f8d47044200a434e88c08d53396c01b86410d261aa469d82210e361fbca10873d18aa4b8412547ef9cb600dc32086a91a7608849708d39006e0f441e5824b054e581c69e46a9893e2c4a327c0370d52193c6ee46a984de09b46b6469d9036204c34e8ded037235c431a89528d3b01346cb46938c8200dc3d187a10f3e18c49ff86d90dbe1c1c394989d04961a4c34e90bf1ace39544238dec8d3b0f441e582a90d52085434e46a9806e34f46e78df531ba357234ec0370c8a1a743548d3b1bbe356c24f8293004a361a354c61b04da25cc69b469d989a311c24f82931a9d1a4e01b8ddb1a9635ac7358df10fae09b44124641806e0f441e2828327fe288a31dc061012118960e48e5b0c76399c01b8641217e38b431282210d2639549eb869c8d2738b401b90bf0f461e7c39486a91a8e12743f782670dba60a4bc584d3051e395c85a887110261a4c46847ef893a1ca401b90bf00621e8c3cf87ef1182134c40d807b0dae204c147862f0d26254e72b88d18f1a2602354c6a90f460f2c3cf80e312f217f4aea92c30dae508413384d311a21fba354c03707a216c41e2879f1339190631d8e67006e0f442d883c50f3e1c6c32084990d52254c3948a8712f2267627d95fc92f325e46be8987801a00cc1e785af01424e8c048497980b635f24a9ce5f12a6259601b8dd892a718fc24c871b04422592354ce67039218ec32084990f461aa44a989792682353a4bcc0371a76088430c869c92a7399c31d86410932186438d8037045a254c91f87291bbe368ca1e49539cce072435484990e362db438d92c7045a126430c872912a61a7634e943c92a74b8472346a989321c6c01b83d10796092c3548dcf1a7a088463d92c70e5237ac63b8df48d53126430c871b006e0f441e5821518f61ca41548c5d0526377c6a780311b59190638d80371baa186c320826d1ac61aa46f489531a8625ce24f80291b59254e6f480371baa186c1e2803327ae65346c0805b012205cc0c446a9806e3754320826d1ac61aa44b98d428d5300dc6ea871b258e254a320c0371baa186c38d86411a86127c0148dad258e254c6f4464187a20f1401b86410506375430d82210e3616ac1e580330d5238dc4b98de92c6238ac030809102e24f5cca08dbc92e700ccca946a987a20f1401b828300661ca407199530d51256604898652715) (ReplayFast.packedGroup 6 0x1d6c4a44c8d88220fa494a414f829e3b7c0b18e94829f053c0b08fc09917322c0ad81611f69322e74a81551d31320e0b3815b1fe931e648b891b106a21b4bd683b7084d31dea6c921f122131962e980130032504c0ce841701bd318e1f880c098c3182c2fe921d07e21b5cc694c5f837206f49f04c5d8ef62a6217bc75505ed10961de842498ab278420b8a2c98a7314c1b383631331314e4c9836d1461314614987c2989b14dc2f84c4984de3ca25d1c79f1745311e29b936e983727e43ad8a10983306e40dd8cd90e4e0aa2604cbf9203e09b481a4bf984e609c480b4ba387ea4a52558c3bf06a92aa62068aa387ce4a5254cc2d1302918362098259055a0fc41e982dd05be183405a80bb00412a1e28f94f494ff195ca1f4a7d94fa568c5b64a7d8a5a14845bf4a7983de4c0a531c77316a1295eca38b15163a1aac58f4a5195aa14945674a498bb229249e18bf8949314942958bf2946b2ba428e8ae694472e2428e8b7e943f0ab4bc2864e943b00dc1e88a2305061ca43124a178822567a507c12506d21ddc20192509403583c0c949ef821648ea4e2d2d9053e120c23791c68dab1b54b41499d882e4e624c3c261214126063b396af2f4925e608f919692e7039c0c4496d8d6623ea4b2c41711a52566b31886292a70f5cc84494d856a244249fc3e10d66015247ec3e7031623f40c4491d8176610c0c24913833e5c94320490d8382407247ed93f0fe6599a47dc3db2a3610aa46dc3f5252d236636a96808c1b096415392930c1a0a0a403c16b100e10a246ac5d310dd234e2e99399001a0672468c38707b6232e0d18ab090f7641c990484787fe58f2412c75b06f664620f5c029041a0134b0e81ea8117022c04280208ff3084c2c947f780ca51ca3f9c0a1007600323f7c19f077e062a3f2c5d307ea06240c595cf27320674050800c8f130964b2192b88ec3019c24140798092009403c4741834624fa36fc5d128a91a2e313868a801b003491e4233801a08ca363c00d2d711afe006972e8d770034b5646a9801a62da34ec00d30f503f600680fc8d270034bb6412d801a04b232fc00d2ebd193e00694e6816700340594643801a5ad2320c00d2cb1189600694f08c330034af64615801a545a308c00d0d7d14c6006966a89b30034ae64109801a042223bc00d0d75116600695b686a700343634329801a1d8218fc00d25a50c16006936a85df00349ac42eb801a4c7a05cc00d0c210086006802080fb4ba42ff84d080ab16dc2e087e480030154182800100fa1e842d585af1226659203ed2e100ab0c1433480011cce00dc05c82ef049a0c7c02a8def1c360ca46a4803707a216c41e285ab079e16bc24e8dd91cc238c431a856100fa233c1888d9b1cba0a2cb2282eb04e63122194c0370cd209346a48037079e0f143aa83130172125c6ec8e4100520d4c3118329103624344098f331b610c7e1828001006e0bbc3cf8e67078a0f2c1e799650ff2116418f8f7488b31584188939c863f00dc6a48e051bb237bc718861b005219144b68dad1cba1cdc72742ef9b86000401b83050cd2092418f941d07960f1421a80b908ee0bbc70d84231c090bbe01b83cf078a0c441e5879f0b5e31ac633835708b20bba23bc3c5006e0f3c0008311079610d426c847718cd13661b78e1a863f0f2c01b8669049202e41e7835515f2386c6f7831f1b6111de17784738f421e7c2d787690c6a159222cd39d0ac90d4e70d82ed1cc10ca61e783cb06ae386c6f78e6304163192182ce5b1cce0004182432386da5e6a182c3cb078a10d42d5879f0f9e1e2439c85ea85df00dc1828dd31bc20bbc6c843059b420bb41788d94805b189c01641d5806e193c6e88d5f04e638220e4c659047a5bea016c7330db1000600081c91cb5000600081c91cce00dc7028305005a01c412581d506162bf20eac497061600dc1e883cb1bb237bc720804d14a20aa472f871105261164631826f0e6e3972016c02d1cce07240008e05060a29440ea83d107960aa41858037078a34f41258d4f0e220a4c6318737050a209462341d58b5616bca5481d502e224720eac061078a0752016c3231cc600b472081c906521e141a997130e8201740b8942c86a716ac2d7858c86530004191802d1c0a0c141a98e4108ee14640e483d107960aa41858dc32e2637bc1948e5f052611cc62344778f4216ac2d78e63255a4dcca2344738b560f2c1a28393072e06746448baf0346304a191c32300590ca601b8dd904de0ca21a9c6410e810ca6cae874086471e341e2874126f23982016ce05060a0c2c0008e67006e0f441e285ab079600b419184730652373c6dc994100ba05c4b8a828306a63572239c03707a20f142d583cb1bae36fcca0805d02e25c541418d6506a709b458943298ee63814182830b11f90c8e69e8d450ee21dcc50b402d861600dc0168d3d1a76354c6a2861b08ee57cccba402d861600dc1918329005a186c30c86151baa579c6ee4329806e1e842d583cb1b9e36e4ca0805d02e20d14b8a92ad1aba431c6fa402d806e16c42d585af005a49f423b95f30cb6377a016c7a10b560f2c0168dbf328201740b883452e2a4ab46b290c71c8d00b62d583cb08ee57cc302865b1b926504b19805d02e2261c0488d6f000e14c40164323806e1e8c1e885b1078a16ac1e5879f1bf2378c7258dcb00b2)))) (q (q (ReplayFast.packedGroup 6 0x26d40dc81bb131e068c4cb841313ff0aa415386e313fd333eb0b8295248532ee3b996c499673d8c1498f58932b06e44ca8cb321ca083c8a64cb3841208848864a59843a084480a46fd837206dc2278209043e3b022ebc97d0f3e182c302860f174632cc554840f129e250c37e86eb0bae25d43e487832999175e52c89331746173c20789430f3e2aa44a7895f124e48bc90b85d7125532ce4aa897d196624cc5d183f5197610bc4954cbb83460e1cb05894f0826250c65bc2bd0e024912659c955174625f430586050c1e105c20a8943129e1bf415e86eb0f061dcc8a94ca5a12a10bc1d24c8d8fa6556a629c36305a2611a628c6cd31a531261f988e69837103c6524c0982de31925fcc30d074929e6209835e94cb1cac1554a598f3e3232529c93312ea069c4aa4a4d8dd2147c7a8471f8e3e490a199d8d32c020cca522d53710c529060dc800b002606dc29e80910e5e092a517c37b06de28ba51cc1bb037a37241e94a29871e29e2506c1bd036e042a398c5d3001606ec00e80192cba4dbc3e787311417287cb4d4a0583465afa4fdc863246a48b44d9410b82160c424fcc5b7034e23361ed837b119a497a4f6c8c7320527ae1df878106ad27a6a5885ea93cf30247968bf918923c9a4eec92b035225d2403c42910ce1f9c0dc81b7100e60443ce49c7938e286c2b48a64939f170c99149bfb0ea218a4d9d6172f22490a4cbc98f13f6582c4da498d9e3a40440ab8fd0925f48e4ad548538b8616dc2ef473b85320a5486d46b78b821f022d0c7992a1210b21cfc6050bfa06e40058013036e0244196c68704950c862db975084d3255449d82c312f907566298a2f149a0de44cb40db8c1e075420686050f0609a406d840f08220fdc0dc8013003a0cb41cc839b028e0e7c19085cf0b4227a44c68773023a3fb414882932b0516860dc81b70ee616844c8811d1fd208247f645a183720acc0f1898f023a3fb21cfc39f0ee606e48718ff303c626ec08e8990873f26cc4c68773023a3fca196c1b703aa0efc06d81bd065909a606d81d5081a0efc0de81b713f609a44f68399065b04441884269881a103c50a82b3077e06f40db832d04d20c4c2189144865b06dc8494269881a183c3028783081e28541598207082206e4009801d036e09a4107820b065a5ce4893915b229a0e6c3b893c9028e294c2578590865b081c206840f142a06e40db8431046a506487342698372437206dc1d5081e10342fe860f036e09a406d87a5065a1da41cf89fb145e28544f682b30382426a1cfc5fd0c1e036c3d2876903aa10343028783065a09a42078411036e0e7c4fb8a1313d207043b990d2873f17f430787a50ed20e7c4d989e713d605fc2e783e114090e7e0dc81e30ee6444a196c1d5081a253c06d87a504d20754207840d0c0a17f430787830ed20cb450983690ee6460c218920e865b17f430780db0f4a0cb43b4826903aa183c20686050f0606e43b9920f0d6e10c43968cd8865b036c3d2826903aa103c206860b0c0a17f430786fd0f061da430585fd0f4a1b6419689f714521ab44e7432d83721dcc35b42cb8b6e63f206dc26903aa103c206841107ee004c00e80db136a27844df89c31376095416883dd059626cc1cf814713120d9c39d8773065a2124b72432da45a214442d832d0b42314239dc411081a270c1b382d107ee181430787830ee6383c81d8ff310b60554a00439f873e18142fe81b9036e24ba165c1b9036e0acc0f181c12105036e0ea840d129e183c0ea840d0c0a1e0c0bf85cf13ba103c00980190822036c1fb841b0372252449d877306d20b44c18892110a6496c3e1832f29f20cb4371812305961cea4eec1d5081e250a497d56730b523ae37980cf2b09175e0d2932286cb1b8c475829505263dfa14ec2d1125d09a63aa81d5081e103420883f7077e18142fe81b9036e328cc90826913f226d44fd89f7141617043b9953506ca248c4f388550f6a5bcc3e3843130b6263a134c755194607541df87b91946183c0ea840d0c0a1e0c35287552afe1044206840f0eaa64844ee83f70c1618143e3843126e217041348a5b145e270c50a82b72a520f740bf825505d22482134c5c1036e1dcca9a8925248e0a741b48e2504d10a760dc8a13148a095415b85d7053909a63b983dd06d2563c8928269215127764ee8a59144a28345204a118eb628e2506c3dd02fe173c502c2552b1d0756005801915461e7c1e285b1140a283421d87cd000228440ea8a95018128463488aa30f3e17f43078769078a10ec50687cd000216c42d798ad0e6e28449924a958a725a42508d8ad09ee158a506caa3078a10ec50286910bfa2a8c3cf85b10c161f2c00086d90916283454a829f2d2128362fe860f0f3e1da46518e70940b1a442fe860f15461e7c3b4860b1422306c70680011cfa122c65987cb0db2283473886ab0e32281414f8e56996706dc34885fd0c1e2a8c3cf87691836378470681b91bee08244f38a111cfa00044fc8a0b0f9a16dc2e0868524be33644878393245a52d44fd4cad87323362199c1b9036e0c2c7038dd1041e3792185c1b9036e0c2c1998dda95732a545088a0d0d56281254dc7c10e16178254aca9515721abc54d4a958d661ab454a4995837206dc4ca4ca9a14e447c1368f3c994f113c106cecd041a4352652c1bb037a0f941e94ca39306) (q (ReplayFast.packedGroup 6 0x24e490b800b0026263e342809081cb1a4490b927101e6338469d83f517460c2c0dc8013036e0064123824b074a104c4038a5f15161d5439689c701ca00b2403c3f50616006436596a6805b00b44c789f707b20e1c403498f837234f4813402d837226444c782b5204d00ae348893919c200b40dc8a7313c2292c1eb837b300a173c4fd8863252228b491a86e30056585a016c9390bfa183c3b48ca30059350e3ad8a30805b338430581b72072420481180b304de099c1f090790f5200b448d8d3b19b221b4c52895499c317f406d830b0c1e0c4c6a183990ed2099c0598ce119464562670c5fd0c1e1da406d843119c2328c7064d4381b60f94c6981b9036e5caa69fc77720e134f615a80b29a770ffc4aa4d3983820be234cc69910c534de9919237242134c612a974c9a430f84aac86b329c933861f8929499bb02bc0c34cd7a996541a669c00b0032318e0c48c63030d32ce48a891b109a21b4aaa49f187da27c2656c37b105128362db88fa8dfb105c4d6444f87da2832106c1b9036e113c37e820c83a30744b364c6182be3a9a62ac87d008215aa628c771309a551a1a6c34d068e0f4a60dc2dd2b51135626a974f0e163daa31cc63919713066163826f2bc12aae35994a6955302942759318951b16dc3ad890324bd13e629b84f894bf0fd43dc4a5b86f60d9236bc6d70b6a2bfa4bec5250bc51b5e90e86d708360ff40d385c312fa1d9c5798af707b20decaee886310d648d49168897032a490c2f18507160115ee2e3857a93bb0f5c4ee49c3856a270a3a0c3d70e8129662e095448f2712643c94a39878e5f5a3fcc367323d013602687f8945f00d46c747e597461f924d8c40d13612896314939e832f173c0cb46438792190a510c4ad289d285601b8dce942700dc69d42e987ba0ba2508c369299127feb9296b0887f1e7c21f49f5882661ba4eec3632bb1275e1ee94c293a35a5cb7f49c387f654e235fc3ed0d7d26ee0d39894936b0f74c16499585866112381c36f0e05262620492488807100cb79464387a2190a4bec6d707ea55fc2ec97b892c31034471475385be1d4a4a7d7c910c5250e1fa96952ab5239e2f187a7aa6622e2393c1072ce51b5e2db8b0888430964c154365951a177a059c93b01660c2e1b285d681670c2c059893b0dae0fc4005801d08421c9c4a1442192864b5c0c480f311ce25542fe860f0ed2634c35289831292328c21087a70826253a473c81f31a606e400581bb003a06f44aa892b034624cc20b85d324da0aa450e872b0bdd207e4ee8954884310843d48915109a314a3d3c00b003a4a5450e8e7c8e4f52fc2078a1d18351b5e630893a861702cc185893a86cb0fcc628430b86160a3c30586050372004c00c80df0e0a207a185c30b06ca1b5c1f898d318a21cdc9b787d08daf25f44aa436586260c2c0dc81b707e2634c0c4873312aa0ae4499893903463364125817312550c2e1f298d306261b3436786a5051e06e4185898312c2253c2dc86d7304a6064499881f06ca1c9c9218995124224e491c8cad19461e9a36bc7cb12ea54d449092390d22497c4a4430b9552103421d84350e660e4c18589388627175c63040b3927602cc18983e531a61b5c36685d6903f0d947d8829122211b5e1f298d3037606dc14180bf0d22250c473840d0c1617f440f86d691cf182c2fe86d70d4a06e44738a2d1426288450a83df0b721eb44879235245a2624816982513765fe4bd349898f9654d451248e78372207c208981911ce1ca40158cb291cf40b41488f64862724ec18980b3127625544c483bf07ee26d435286cd0d9e250c0dc800b002606dc15c898312c224e41ed85b90f5a239c48d886d08520d84123809106f628344a449898d4a26d4367898907e2207a4c4c1bd037626b4510898907e20f4a4dac94312fb0af44be49ad8f3e60824c4c00107fe250c473c2b9130624e41ed85b90d0a1eb466c891b06c25a1a40fd295037236e46e682930e5228e2189c3f131a502ce49d860b0c0a06e40dd8013036e02cc4708c1b07ca0bfc63682830df64db439498248167255449d831301660e1c49540b38c1618142fe81b90376183c0de81b711ce0fc4c698283017e1b5c40f82a901661ca46e6481f91ce0fc4c6981bb036e0a0c05f86a50826105c40f89b507b626b4b058a5e903f26244f089d11386207c2dc96b310c9239e0db83f311ce175a189c313127525a649c8397129d0c4e4b481bb036e0fc4c698283017e0c4c1ed83d713ae31244fa8a4b13e30e7450649d78c1617f44eb4313837606dc1f88283017e634c30585fd0626275e2eb86d6862706ec0db83f1050602fcc69896918920c4c0c79783082626d41b08a0d145d26d60dc89fa86271a9418983ff136a10a42cb85cb10ca48e4c1f8aaa936b0a3c0dc81bb07fe10a44318865245a48e43e086e30552105c62a89d1083b16e4c1f43138d4a0a3c1b0841d13ae26d44909239062627d462a8c1893af172c4eb8417183227c24dac361037206ec3e095430dc61dac1548c5f082e0dbc4e14313837a06dc3d4983f0eaa16e41898a1092d306e40dd81b7058a25f4624898307b60ffc4da8933082e0aa44b486e30b961f04494886d14b210a24dac2c5037206dc4da89fb077e104c1b0836b04220874c69823514b61ccc84649fb93f657724dac1b9037627fa4cbc0db13fa) (ReplayFast.packedGroup 6 0x265451e4879908221e446188cf0b72022c9dc8a92919f21e40bf8447088a217448c925f2772498c51f48c3908221e420d93a890f305fc29b853d10f216e44b1487987b6111c222885d12325ba492f875510f2564454989ef147521e655789ef148d2106acb89568f1f0f6cb74878f2bb9207e40f85d68fe720c43f9483d8b92111c22187710aea207e45389232a0d201e2238443023e15da3f9c8a501c91e262ea94fa8e630f8c9ad47238eaa1e7236cd7a50ece5aaa363c2d72a4e0c641c793d28d7f0b14216442587fe09541ec84248d7709641e082dd050a4a4c01e80208d531aa48d7849123991aa624e849723251a76461874a8d2748d49168cce8cbf111422388308baf16642cb80e58ee215d2045c45f020e34342eb946d0aa6154407280b7011619e4260464f87ea60ea320c723254e490a30ac36f06ea0da45e846118ba608d40ce460f87b2645a306c5b729ae54d2075c0eb0b65182e37992de8c0b0fd4c6442179db2085c87245fd804202d40c54531878e4a6a26cc86b112e218c91683ff0b8216dc54d8a0c89ab23cc47a922d24725d2a257c62f0d3600b2005c00b0fe5022e005808a88ef002c4b244598016234a21fc00b0c1910c6005891286a7002c47e4333801621e2006c00b001908ce0058232865b002c363432980165faa18fc00b0d7d0c4e00586ba85d7002c354426980161a7207ec00b01f908d60058692825b002c096420d8016197a105c00b0c9d06f6005843e8377002c32041b9801618420dbc00b0a6105be00584d88213002c0844147801611da085c00b08b10396005835281b7002c19440b980160c7a059c00b0c29015e00582ea805b002c05c402180160082015c1a53245007602b93e680274ff43da400b8026002c103810b066608ba009c0db0372002c0db82350cd2042c01682070c0a17f4009801d0d121a3405987330e5a317cbc2878907ee103c20b80e5028e265c106802b057e12bc2c8816e81b706e400581b7046a00b410386050bfa183c344872d01665e142098782816706e400581b7046a00b430282070bfa1a24399810b037602cc015838506fe0e244c981bd133102ce059826904ce036a015c00b040e08340dc81b7046a18142fe868d095e12d4245802d0d121cb439c8733211e447c88c9121222a00ac28184d4837b489406d410ba4c6042c189832d0372002c0db820b046a183c4a497c306ee328c891410b87ea06dc0dd81b90016082c11a802d0c0a081c2fe86890e660a140858313065a252449d838530b9042e0db820b037a042a189c9550372002c0db820b046a00b406d83e506261cccc694269865a09a450d420ba4c6082a134c00b056602ca105c33304d202cc133820a866700b400582070c0a036c1f28333086109a601685fd0c1e485c3b482690016081c30281bb036e29cc518860b2c02350c84d81c126fe27f2305c269242e29cc2fe860f0ed2350c00581b9036e426c870820f229510c601684311545175e54a85ad2f19113e0e0965e84d309a4227841b005a002c10383a30f9e05c40b9841b005a002c10386050372004c30781bd0fa2061c0c483bf06be1e049dc853d1081113e0b99270873f1bcc41e432d80160afc0594269801606e40db98b28417036c0058955057e24ea0eac191157900b601680db04ce02cc8a2402da28a002c05982bf12a900ae00581b9036e424486c820b222d00662db85bf0a42281a005c0190bb200b4015893919c2002c0ea881f2db107562fe802d0c1e24e44f8876903aa00ac00c800b1292260c651837b0b6e20a489183f912d1075649c8ce112a90546204924a801733844aa8ce10166099c00581bb003a62bc4c18d3b082e170450f86e30f82248491c82cb0d22328a00cc01902a225d20b7cc5114d10546015893919c20e7c0a8831304d1054629d8c6519a6597429e81b90016004c0db873903aa092c0b78090803300b4015893912ea0544196844f03164dbc0dc800b0376004c0db80190a7a14ec04880c104961cd4142444f927200ac0168151065a174c00581bb003a00641df839f1482282a1cfd36f00550cb6670946f0e6107560dc81b704921ce49b74151927200ac2e986050bfa06e40db815130b630240c48cd3077e6194623832c82a324e4015802d19c20c4c2e987cf0bfa182c36c85ef22a22ae429b839e805b00ac49c8ce10372002c00981b717460fd42eb8415242e00b46528249131e091a072c69103a900b640385d6805724e467085fd0c1e00ac016892b242e27c43b480e514a618140dc860f037a10bca5789eb02a1039649c802b19c2294c49c802b12560e5c2fe92170c1e27c4467402d805a00ac49c8ce1126603940dc81b704921ce41238ce10c0a183c0de9217089e1f449dc878113220d6c1ab948928e926462fe860f119d24ce49c8ce1005617f4307892b242e0e741cb87d1119f1da40a8c5fd00260074aa781072d8e159c2b581510b4e05d42f5808d119d24ae67080e486171a441d240e592aa24ac0d18932805b24e467085d70f9e24e41898ce104d24512015c93919c2182c2fe802b0626175c36c87cf036e41ec81e902504de02ca015c93919c2004c0158ba3098e485c34880e5132233641d28413271600ac18589390d22338469d921701ca264466c83a51746104c40389c724e2297c3aa80f30c161814382802c9323))) (q (ReplayFast.packedGroup 6 0x178c45188ff115a20244c58a610d2228cc4c78a6f2eb626de3aa89a78ee226da4c7c52514cd262e348927101e605a41b097350f8e262c292896a93170e0452348a981ca16f422184470aee229c45e96370bbd205622184470b7a15dc4568815034a5e9a41fc0b9030d039625185c7088e110c41f8ab7154a22a449188a701c922a62e3877109461efc1ff840914da289cbda92a3156921864f48a6c907f128c3488a43107e23fc3b889d8907f171c2238443107d21061f38411086120fe45180e4907b08d474447f384aa20fa26fc7f30772271a26ec447088611142e2850d115215d2251c4dd1082110426f898f107a2a0cacb8691134e28fc1c0898b15661d6c9608a55081a128c4f983932575128e220844300ee19d425188610f39262e4e6883a907b137c4df898f2b2e1a4441e844708861dc44e385750816228c4c589c111fe27661c09598907b20ec4208441107a27363e4959527fe46aa41ec83d13c526fe1a984de936f0e043cc499f924659524c7c4dd0b8e173c1a989da92d319bc3ca47f3888e110c22285c70fe525262e887cb2ca124ce92185072c2d137626e84de911b14ec2f544dd8ba217b42f587cb09ba134c420854289bb52bc3e584dd12fd22263b5846889bb17442f5883b09ba21044468a7b088219bc444488d8ba224cc2f54889a09642ec83444dd8ba221042208443129217b42f5851909be0d4c4a887cb04d6137454e8a970cde1a44acb8a3b13420e043ad879d09422186430890689bb20ec05787cb06a614642208447088a25a42dc84dd1112223451889de911b111422085b909ba2234441884104d6110c33784a092d30d4c55d89e3131e2ab226fc4df12ad25463e485ec929317442f584df12ae24ce42088958002174441d885d89d64bea32fc4470886197a26fc4df126622544b544df90ba1e944a484df12a24ee429d896292a327a44b8494988361f3c4f494af155d21764a4897f0a7625443e283ff10b9254629d85ef0ba229744f48ab29293137c54b8a9d07fe271c54985d1147924ce42084df14f624cc13585d3009524ce42084df14f6012c42085d30ba227345418933108a267a025c04b0bd511a62e893d08213042401084690ac925163b3928c912b148c44a48d3800216ca44ac5cb0886111444a48cf8902120c2fa800508d5201e23589368b4b01ac97444df94360ffc26f85a5138e4ee455745a589be233c2d244df8b4a137c2e98a3d11a5137e50d84df13be201c50d85a5116e291c90b94af13561d0455748078bce137c50d89df07fe169490b9271135625a40d1844d137e201a26fc5190b4a11043e2955b0d4a137c1ff8889245a551ca5789708b4b25442d28985128a16e449a8949125916964a8954f25ae02bc2d2898490bb4ee44e38ab28b4b210422085a5139a26dc555851b13b116962dc88410882111c222817f0b9e21742d28919111e556426e8a030a3628224a2c5cf12892906adf813127a2153c2c68661063525464c285b913d225c4ae289510ee62094348894a946f0fc490d80b5031202ec23b499f933e498c51b4a3d8f8a17b2518c17f0b9e221a4f0c31d13c128b64f489a6943f1a943aa8a5e89bf557c26f4a1b8e0e234e26988d29417147c28649fd90c66012198c32f06620ebc148842693ef26744cbc9ef03392106420853d0a6e265c469c41b12d6172c46949f187b2109a4f7c3f12436002c0c449eb88ca506a4f4c3ff138d27863c28d3e938f111c22187712a8e171cbb2484190824dbc49a49998a3e534a32fc65f114a15da4cbc841126a0d4c4ab49938eaa1eb43529676928b172c4ec493d8f966002495c6a514bd2106420892b0f92255c4b589930b9e110c22289970dd249044918925114e1fa428b893d03224ee4223844312e21dc42be493d888a265c37484430b9e490449287e90a2e033c494886d132621043cf8d512772251449e8971300a5c344a5926f12a1265e420892b0f8a25fa4c9c84112561f143e485cf0a6e234a495c92b0be214dc4b149918dd2534a495c92b0be214f44b5898f12fd24ae42087c50f92134c2e788d2900f1f14403892b155e263e2e78443088a263a403c8071541234e221844512d6255c4bf88d3112b2254bd9498f8a3e490444ac6e91129233e3e285f0900f173c20588072c81230e90b899a908305fc4c288410a3214dc29e85cf12c6230c46748418be221044c249838f9e25d629e93b892671724c7c8807901e229c40348418b9e2102479c1112475210642089330f96106c4ba892b02fe2a845579241124223cc32f85b9152525d62e893b925b2146446789629257110c40f892a926724cc4204949834605fc2238445110e218c4aa493392ae0f6c0bf89330cbe16e44a4811f12c625944b8494987fa068c4a449698222291a499c3fd0346203443281931272057c22084431265259629b93b892ab0e1c49c4949870e2802499d0571266412a49dc0b7017a0184010493987b65772499c4a91d4d24ae0bf8447088a172441888a5100d244e35296909187111c22288c291fb16e435588fa91e7487496c85a90a6e1a4422f969125a227a2469c96b12c6147c4bf48cf82fe110422384450b72221c44484db09ba1aac057883b14dd230e4bf89630b721aac8844879924e541a420c985107a24b442083fd10f216ec2e6926325ae17ac504853d154e) (q (ReplayFast.packedGroup 6 0x18660df8619170d187607f978c8c3316dc59f839b8c1a497c5a7923912b90c662db840f0b9e096421092e516e622e45448b7a8623544c5a741bf8b9e102c1f683111706498c568839b170e1e7cb058b4f08260b5c93793e907a62c64129825f08722d74b23838707b2218c43297fd2522280491688df01861b8c08a87bf0ed6427c0fc81f705d6036c07e86a5063206fcbd844398f9210e21cdd26315a2173c20581d316ba5d5c1ed832310c621945a79235245a48e420982d72f4e1efc3e081150ed61b8c1af81f72766040429c8b732ab22c6412c96570c490c461888b8703a60e6c2ec950a87370c445c3879f07da102c0918b5d073610b4bb1836f163249bc5a7439b87da173c2058863246a48b4b0b87c12a6a030c3718b4f2b6a0b5c9d981110db1048e3e3812286230c445c281d316ba0c5e26c9756862303942db828f0b9e102c4b7870704ae2d743ed88fb2ea25d5c30e8863246a48b4b0b87bf0f821d1432382db8a0e232216cc3e30f96048e0918bf084af102cae391972c7a255c5a741d3af32048e1cd838d04ae2b4204ec2c3163209641628b03051e603c5a7809d167e4a042e783f1020a02fc5688b7306464c8c1ed9235170e22e40699661170504161f881cd2cda09640e99281020a0e7418b8311078e0b6416d862f2dee1864312409d8b9e0ff40bf83d705a24a44aee8a010dca1ba44318123246a216c04e961681a753ac5c28cb7165a1e7c06982c51606603c12bd60b169d034e65b8b2d04b2173c1fe817f04ce5ff469b842d169e218c9378413246a48b459f83d32f4e1f04bd983d7059e046c372885b013b0274069880304ad24b6916923507e202fc5bd93212f662cb45c286cf25250a2e59f8b5d160624b42dc8b7305162e1464c8962925b0dec3ad925f121e246c916886d07fe20a415c82bf165a2c644b58aeb2caa24b43b58ad130e202ca4b5c4130ba627da145c53b167e0a2c9b78aea85170ffc1bd83df0516219421382bf12c7487458c428b86f61d6c1ef88df109648e499886a512c603cc083984705f2564c56882cf037e2c640d1892d017e0fc4431828b079252524b1d67316320afc0e08cdd2cbd113e90e8b1906f625ac0798187015e258c58182bf089d258e1bd85cf072e2b440d1892d2522218c3719235245a585c5bd80c312c525ae1bd840b05f2564c1378b03084e0e5c4318ad1246a48b40d196172486030c3718b7b12c756d4a6c8b2c92bb2cfc490880d10ca22ecb0b980510a6030c5ae8b8307ce103492186e3087610d43e58393170a2c0c9228c99165a4e0c58c49578ed6045410c44e589ca5f1a4a7c38d2f31252e34d8a8a926b015cbba492d83466012452c4110baa2294a0b45dbb08202dc29c812d0bb51e260c1810f0886002c0dd80670f1106862ea816f0341230e93c8c52910f253cc8e4809826a2022042c0851013131c29cc0b7017a008226ec6290c4e297a222c44524e1136e0a0816f017227aa045c5390115128e05081752daa00cc01044458baa153c07f810f0886574c0b7802108f61e22221c5d50a9e066c0cf87ef02de0f2ca2043b384aa0542072c0e509ba0ecc4b88445125a110c4c78934888b25c422285b71012137c49a44458b6e20244b8844503521a444e48a332b8a18345274445b236255a220ca810bbd0ece0728971094613741d98985115224d44548441088a644c4bf896b0a4a111ec859240888b22a422089630b6a230a220c935034a24b21d9c9850946137493889570766111c2208861088a218c916896b2f6614844bf810b12b9111e22088610bc623144369805129511161ff894b089a24b2220c1a912590ece1ff85c10882111c22283b3133616d42ee88b91176221c44584db0d4a297c2b08e2e933726840d485e3118a2184436844d14750ece1ff80f30b820ecc4d081a910c228ec1bc83d7089a4a444318867246a48b440298ed02d21dac08a8a8f0a0e585c44d89d2876716d428e89a50b8206a41c383b28947128c08392711fbe29d2251c41b1336041c93884a32e2d266e26e80e5034e266c90b8ab29337263c90b89e2931f51bcade498b815e20ea4bbc7730807100c42a899e9187111c222817f0b860352454c5d5282e10442639271114b002c0ce48618a9e1d9c08885668fe316fc3f84443888616dc4ab83e7101210bc4964815ad8220ea404c447088a05fc2e181a501a9197eaac82b5309d137e2ea88408887170c2db844289bb128c4bb40e581ca13744c2865f0b6e137a32fc4a32b2e21822edd6d50331138e20b820b03311376072959701ca054c4f488c281cb039425189a909be16d44d085b7135e15b4516899b322626ac4d28a510ee21ba426e4443888e11140bf81a701a90ece22384450bbe138c45c83b3110d0396072844313d2255a2bbc5b713da497a271c447088a0d941dc80d48887045408f8443284e24d2221c23300ce016c22184e302b6415a271c4431df911262b0904a81cb039422184470b7a15dc45388bd101206a42ed89570886111c2de8577114e248c271991312fe11244b544e392c6131c05783f50886111c2de8577114a222c22084450b6a138c35287b926f238bc32f45db8b7a20542ed85dc902b16dc4c245db8bb6137a404c0e5102a110c22385bd0aee229c45e85df0b6e22a44c2893507ea16f422184470aee229c45e85df0b6a) (ReplayFast.packedGroup 6 0x18dc5ae81a703522bac5688727170e16dc1ed87571632095415a9263167e200c5a782d106c62444414954f020e219405788df1b260bc413a4803ab82030cadd8b7a8eaf02740d487568fb71bcc28e94da8a5b244429688628e4f02740d4921715a118de5c185c10c6e2e144af8921124e48e444b8727170e16dc11b8b19243a1f6c5b94727970618dc5c2895f124e225c2e08727163248745b985b50fb714ac2ee47279706131c057927101e618dc5c2895f1242212c46f83e70b82095415b8691167e0f7441982750d4a07043dc8b030eaa29dc93a8b4e8c6f2e0c3938b19243a2dcc2da9733170e1a4431b8b3e8e4f170412a8691167e0f743938b8711c610442068aeb169e05fcac747278b6e18de31b925e8ddb5d0404c46d5a54a54d231bc90f0a5b48b4a6c8b7a868f173437680cf2642204454343118b8214740b4c4c52642033c3798f52820b14b4b88409d813a172c5bd409d813a2bac0828b8302d2285c5ae87e5082a105c5a78b2d06222e1418c82bd2a520f5c4948b3f10da4e449088ad0862302745758105170605a43f28417165a285c5ae94eb06222c6218cc3ff057a4884a94431189b22dea0b4cb87013a2bac0828b8306a62d741ed831115a205a458c83f12436062405d80b508ee11645968415169e0db494886f316f505a61888ad1013a2bac0828b8306a62d742e98b7b09b22cb420b899d10de035c0b44311813a2bac0828b8306a62d741888b8682d30274575810517060c7c59f835316ba0ffc5c3844d10ca48e441f955916e602f43088168862349340b4c321169d041618c810502d20c441a38b1887370e1cc74434796ba2e142ec8b7b03c216d47468b72829b0d1c076814c862305a45ae8105170a0c44435889712fa2dea188c3d92f8e0c445a74169820a2e1418c809d15d62dec2928fdf01e6573c1fa86912b2e4e1459f8ad10702178c45c88bd245a2014a6c8169165a0c0608a84e2820b0c641fa839b16ba18dc3668b7b020a16d45b987272cea02fc5688b3f25260e1c1eb8b2d037f1bcc948410596f60c6404e8aeb0c6e1b3452f839b16ba04145968417189209644d686d506022dcc59f81bf151118de18c839b16ba2c641ec83f516f6136459686370b6a2dcc36886cb2eb65e943af8b3f036e64344c385190a42015cb9f8b688ebb0eac1ad4637813a2bac18c839b16ba2c645bd84d9165a105c1ff83d90c6e2dcc28e971d0dc6193a31bc31907362d7404e8aeb0c6e49c407b84c72b9e138c05b812c8c6f2b441b2c38706c913661ff83d929b20ad4910439b813a5f9c575431986322e1a082c25702090c662db869108822cfa188c09d15d60b0cbb1842d07f60e141c3837b165a2c0c5689635167d0536034814c84af1474379971c83c31494374971c83a717840dfc8c510da6012091c5252591041690e8b72813b0274596856916f5034e45d94d5167d02ce1b094d0813b02cc12b809d167e041458c83dd01a6027459f810516320f74bda8b5d057e2c0c0918b4f06c627ec0f0877313b9048e0f7837b13f5041604e8b3f020a2e140df840f1006567c5c14105967e0fd4a7586cd18925ccc5c18a5f252600f431b81dd16ba6014c0788632a6e2d3a04ec09d1632136404e8b1907ea173c0918b5d057e0f6458182d906222d3a04ec79f24de074c5a78b5d31b22e1404e82c506da2c0c0828ad084af02cc5c3831916320f8412b8b3f0736034e5c282c305822d740698b0287372c6412b8b3f07c2173c1cd8b5d057e2c0c1bd832113f607bc5a7439b967e1b945c185b7073518660eb94a518a9095e12b84d9970a0b0c0e98b5c84af173c12b8b5d057e2c0c1908b4f05b30b5c1c7965284af0b645c185b704ad0c665c380b309b22cfc1ef8319170a1d745ae8619013a0d8c5a7475d84b2103c972890f2b2226f45b94319970e02cc26c8b3f07be0c645ae8619169e0c8c3abd2d715a1186612c840b0826603c9728b0310c60ddc214431986321b945c144d987e2173c0e98b5d06422d3cc0782db16060b145c2432187b60c46a5a921f2f8d0b6e12c841324de5bdcb50828b98da07e40dc41bf96ba027416283631606603c5a740d3881e5f8c18840b38b9e102c0df8b3f0c322d741eb842b10c621944349235245a237c425882f2f4e585c3df87c1022a030c3b586e305162e1c1fa82db17060dec3b98b4f2fca427c0fb8b0303c208c458c80d301662b4216dc1bf0c322d741458b870b9e102c59f83d70856218c91687c10dc648d4b0b80c32f4e04543df8869105e219442588df07ea1e7c3b5837b2a6a2d3cada909f160607840fb8231087e2c62118c1c104621e34ac9956d2cbd0a2e2058b3f16ba0f5c21588652472218c145832116310a2e4b7828f167e2d7416d8b830b9e102c1eb842b10c648b43e086e3246a585c06188652472212c46f955916e61d6c934951d169e56d4227828a864324b4c178b7285b703942e7840b07ae10ac431922d0f821efc32392352c2e0c8450684d90fb61d5c3ae82da8c3306fc30c82c90f8e2e1446487c910062e0a464cb3f16320f7420783e72a262d3cbf18b0310b70704a4c90169007103c2e782590daa4b945b988b92cc118661f381bf167e2e1c1ef861917061b945c28803163226d464c890f160648b4bf1951d169d200e20782592dee4a846dd951306762d3a372c7cb0591)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40e3e688ef2afa103c081825924e2131c4d680f713d929b6959862494cf2b7c52ac60d15c1291e095802094671a442008a4714ce48745298a3314aa14ac534caef034a2b5252ac401243a294c2da85c114aa2bbc324895e89c316d45788aef14c2497c355859f122e223c27080af2435299e56e81a5158528ce2008a47243a294c519851d14aa2ba2519c40114661704b998a47149e487452985b514aa29865038af094ab06945254a53959a06945734a4f958a069456f4a4b94862b3a523d5971465288e2ec852b14451e763ce95349487101c06787da947f04ac07b8176947753645bf4a3387e21004518c42f311528b623d858c94072c942038b5b019e280a48ec51d16b510062ea83f10802105c12c819f033a035c48e816e880310042ea8411033a04eca0b84112e4a0fc406f80070bf9289e2ea8411102910064c7840103522b0c50683fb243a2b3406187db159d286e3c48188880328340618b252b8a2d1c200921d14052836b2b844294132c8415c8af694072c945ac87db16b527f603380208bf70fc42fd49f78ee64df4a9a49f38a422d6a4f7d4a927a127b631289eba56651da4f4c33b12e206dc15449e384be02e24efc7c514b927760fc8a7893b714dc4ecc45f0971274e20a87e4939b07dc84f49c9882e1f920c0c18105a610924a1d32f20e122be16e835e838b02ec01041c383860714457461d8fa6250a2a9c5530c39271e2a289c18fa6419a4dfc6d30d8600b24dec4132ad526be3e692648f0f1dcc63744538b82114a1a4c3490e9e1e1a4d5c41704b20fc40818da709c6082c0969731033d26a691a89fc934b5c0c49149a18bce14dc469499fa54a49024cdc3bf2d81040e1f88102932714e441d48af8fbe22ba463c5b70bc2231caac49858ee650c24bfc53d0bd525f62e5929092e31e84982496f808207720e6c1cd24490396072935e8007039400147e181ca1f8244fc0e5113d22be07288ae8be703942f948a181ca22824b5c0e524ad1f7e07287de8fb303943ec49638ee634124aec0c3022a504a4abc3f10ead24f620783e504b2500c950492d87525c22488c7552b2523ee36780bf2a49232625b866128a123061f6875690d31b3c05f96bc863f09641f884172cde5a840db82ad01b2035c18f482984165e52412c0bd107d205e2df8bfa902303640dd480387ce4e14b2b85fd0416563417f47ed90764a5c9c280b7046a138a393c3811519113e91395c71a050bc61b6969c855f264c3d54249a45a59543b592352f4e04541ad81f7292a0b7429c40d38eb632b204ec6712b260dfc3f6402f805e485c1788b5d0d222cfc1eb802f01a6027456881a306f22bac3f283f7082a105c5a78b2d05a206ac5c282bd084e32ec43141ab8ba628f209cc5b9323100be5c3813901a6498c59f815305e22d741ed85d9013a0ffc1bd875b04922bac0d585d3249a205c5a792f305a21dcc1578b2d1976212443188ff18a60bd42138797005e0ad415c88c0855f1dcc20b8b7b033a52dc08a97e1124509265c3813924c62cfc3ad82f116ba0dec1ff82af1632092439342af970e4b5c09c42498b9e05fc5c3813924c62cfc3ad82f116ba0dec1ff83db163209245a7951d2b1e2484494884b10da555c213424996322e1c09c80d324c62cfc3ad82f116ba0dec1ff83db049249a421386b310c621942178b73246a48b446f884b07820efc227853b2486525c5bd85072231092658c817f05e22d745c3813901a6498c59f837b07fe0afc15a8b03165a0e5c20997db03de09245b995ad2ab20b3c4878357245a5b8a124c39724c6610429d888d0be216a4b7a8249055e1ccc29c94f282730bc45ae8691167e1d6c09c8b4f0ee614b650894b50b2e209209cc0d305e22d74568809d03462bac1c38691167e0ffc2e98415273206744f78b190eae0f0c2968b2d16f6172c09c8b730d665564934890f057e48b458195790f8104e604e82f116ba2b440d18aeb01a610549cc85d3033a04e41c3972513de2c642968b2d01ae14e441f452d85e22d741ed82b50a591d5e0c581890076184620a861101424e62178d59701a60bc45c387c92b3e10345a7835315d62b440a5811d0f0a5602178d59701a60d4c57585cf15a21a4459f82f116321d6c3ab8b4f296a1e763b98a108eaf0f9c069840d14ee10ec58187cb19322e12178c691167e0f7c0698fdf01e648745b985b907021d6c3d594ff122a0b443f38b4f081a29dc49e8b03170a19c43ce420da4e2002c26340d3970602741788b2d01a62d740d381a915d62b4420b8757170e1e7c93895cf07ea08349c880f70416138c096825f2b960f4c18194772afe297c39492b28eaf02740d48ad107fe17042db875716321a4459f837b24be18343ad890f169e20a491682bf2a861f04581876b0dc60e5c63e4727a50a2e1231bc1b90d75034e1788b2d17060f9c0698b190c6e2e1c2db8691167e497c306875b122a2d3c4268a7716065304ac9463797060bc459680d30d22565c59f840f013a5ed45c295cf07ce4aec1b08ad1034a2bac31b8a77169e101416895350ee6248c42a832f022a4e142714637967e2c64581949903820b0484940d38c6e2e1c90e8b730b6a17045bd851d0d22034c2ee463784b2103c95d879f24e2131cae789ad01d20bf405a80212b2e0274568958d034a0bfc06c8aea85e32e0c2e0809d0812) (ReplayFast.packedGroup 6 0x5994abe840f04b20f9410a934930c628741e982e30bf21804ad282591a765a9210ac1e1042e040c074957d081e09641f293830df21ca468287eb050a00f4ad2821481d3040c10b842103c2040c3e3821701d2176417082ff2b8a253c20785c130c60cecb7b97e303ee4db4637433bb1522b7c51a8a6085ff26b495042e183c2040c3e398a9042e1c1c207825907ca03a417082ff2f3259bc1cc96a1319606dc97c828511c21ccc39b8065283e5c7c25f852731610bfe07481e1042e040c17087c701860bfcc548d5314ce102c8da42ff87ca33640e7840085c3103c12c83e527060bfc37b86f90e5234143f5828505c2632cbcc42e184b20a1401e82e1042b6184bb5410383c2085c10a85d90205085634881e1042e09641f280e90bb22a9cae287cd0f3e4a841c98cf90a8a2cb481889f50676030cc319029042a2c1c56c923316012a9e55381e1042e103c12c83e50bb21f343cf92a107a64e1469b4aa79a1a085e0f09597042d180e59085691679085e0f08d452e6603a45538217244e180c6a985b73202637c3b9856916992a9e0f08d452e6603a46a785c1154e177c45d92391ab2356c2b48b812b562cf2553c5b7154d356e59995ab1641356656f8d55ab562bc26a9caf115ae582c5aa4d5195ea1bcc5804d4f89be0782513c6570b15085e51381e08423084489390ed04263ba2108c217045208426a5c6e91655352690e8bfa988f16d4623460395ba2c8cb058ac28623352c6a4860316fe0c445bb4d4b95de180c56e4d45a43a35126a4cb3115ba54bc5954d4789ba1a1a6a2c0e917f518fe9aa863f052657da6a1c5bf29e934f687d8d3c9a8354d45ef4d3f9ed23e1c1078f769a7b436c10791368c6f07dc31b83d29a7707743948284935b4e0c17f8335135910fe17f81f7087d34de207825907ca0e9c17192b311c25eacc114d0d88021764ae787cc85c309640f881d1038a0b8417749ad881e09644d68d050df21f32682c40f04b20f949f483d30df61ca4636463785be07e431b4ce18dd22f1210ac209042a42fc830862d19bb632c0ee4cd988225994ae283a70869334e2fc92b4999f5b342b14ccda70a071265dc54f194a306c0484cada86615843dc4ca5807200d42b24c1b80ba0184a7d47538aaa1d4a5b4d2e129520d6a3bec13d18351d4e3be8752848f093c5b482469947093c123862d1209327ec668e8a98fb005c004981703410a26be982888ea30f4c3a898570b1d31be12c83e52a021faa632d3b51d4d1fee2fa87fa98bf1c3438b91dc98ab52841434c539d060854740421184223b2a3a8c5af0ea20f4a056c021038a02b2624c5b70b6a33325bdcb7b20e9311e2958602981312dc01c84be97f717642a28b2d20bd2ea62a7858b00d64f425d1c6570b21271e2ec89c6929714945a141d38b82074a0dec94b03792e1e572852115d12e1659c852116792e0eae28ac696f7123c82e4b738b8261fa5b4c62d0d0d1bf612c86fc96bb104c5a7c3a50c2a411259fc03928652cb659685250a3a2dda596cb7f0a562dc258ccb2516074c845ad4aeb87fa5f72568c75b16792aee5c0851d16f12ae6c438ac8956f0e1cc414ab5874a18548204ab380c64b6a405c5c310152a6e30a83a5207d2a3e05484d08c2b2a6c30a8a8e9537185454d4aaf828a04f40104a9b870e0dec5e74a8f97b20e0466d4a0386ea31aa216c385057210b20f0ca9b10c2595c501921d01d2176427084310b8207842da8b3b16e22b9cc0283d70a160dec43192910a0e5f3a0f0c3ff2c9a4c4455988c50dc621b455a8aaf03c21bcc547980d1ee23124c028b42956b601459e4ab38ee6211a557d8051669280e074921d15362d642da85c10bbe22ec4458a032cd2041c228884f16b602bc4594a0381d20fc490e8a9b10c22cdc2ec84e10eaa2abc571840b16b216d498886e32b8e2d1c564838120820eacc068a02955f2d642da85c1085e2b241c085df2b8e22f45a387e702861e643b5889a955b0ffc45c945311892a9e5788aa5966615a45c04aa397522b32382c3f107a6593c12c87049543071490d4a9d953a59a254fd41b273a48ea54ed50f2d8d2a6e2ec87d101d241ca54bc40b108e2b8a549c2d706bd2a3ec028b2095070ffc2264a81993e1e4c54f918694eb02d453a4a7b91ba3dc42b14a7980fa16ca354c6a91a8129d605d816e839f09640e74a73806a213a0e7c3f1039d291e462886d2fb928ce09a8a46838b02d40e24a0d85ba26b24f6c06130111e0e3668a5e886357142ea921d07e2153c9c29657141a10c4ae981890bfa00341e580670b6616542ffc4d10c0e17fc3c144e1aafe297c36687d28803175420b819f033a04ec105428b8a4a2ba2074c40107e24874519825925ae622c20794fd2542294c27085c3034a0a2c534828115ae1e7c93884c72b9e26b407482fd0bfa1894ac686e305fe490c0618925159e1fa4543428b89c2069420092d7243a294c2da8a3331164a84207825907e25ccc3488ad7149e183492f8ac7121e25c491692430dc62384145833a89c3100496b921d14a616d4519988b2542103c12c83f113da29a429584e10f3e49c426395cf135a03a417e85fd0b821894ac685dd0dc60bfc45c80c311262a1c57444e189c229be3488ade93db100496b921d14a616d4c4597330d2217045278a610a3a2ba2477d22d255e2b3a140c5d90501)) (q (ReplayFast.packedGroup 6 0x16d40158bab14522f52530c02509be298400180e9034a16d45418c3108a614746214a83834a10242e08a832ab2243c91694d90f7e1dcc6174a838b6a307460b851d08a5298600181a501d2216c0124a358b822bc456d8a352635216eae28a6110b6310a530d22714ee571442d85b5005630446158a2984aa0acc0e08d2093172b1c12b8ac0927f2edc5ff89b91a81216e2da85bf105f147453947bb8b8219243dd43158a562cc217fc2b3274d000e0018b29004a000c17f98a9115220bc57342cb8b82177cc6388bb24720b2cad587551676044418a42ff90b6000c573840926221bccae282fe90b7000c417c56916e10bfeae38d00852b2e0417f83e100a9000e14a8a29105e1474001893f19a90a560128a29105e000c26f851d052a24fc62142958812099c28e85b513162ffc988960b07ce342491391b514ee33bc14a885b1909262e12a83e12ab21acc48789170d2620d44c58278945320bc31bc51d01d22c5a015cc1d176e201445d802b2472489c31b482f800603a441789af9a9e2cca4a0cb0f26362d52417c00301d2178c45c922d29b2170458b931b17011f762ec89ae805732740158bb68e7733845e54637ab56325a148c29106231cec7c182931ef108c651484d084332ee4aac8c06819b1f1c83940038006147401283e90b6a02c40748a35165a2cac56785c1162e101c8da91970c6e177c988963d0f8e0a6408a88bb117e0a543b5821911be212c4178b3d070208c421b8d50816314ac28e85b52fce5714ae38d06800700942b680e90622556c45486a5016216d42e085e1117248d456e8b0b02fe000cb0b40b18b6a17042f088b9245a536457486932289000e2da85c10bc222ec44588b9245a48d45958ac315ba250426287652f4e595406380cd0eda035405881170fba000a188c5b5004a1f1c18888a9004928a635083d293c316fc4f04a1d8dd23092148d13921fe0a447ce4a198a562b52500c043195902b618280ac93ef10144fb46d987de1b624f0c5b5151121fe2d6887e92f314746a1492b8e32317a459c14f18c917ee1f88ccc873b0e742fd4809856e34c2091c5bf024504ae09588088d3b106c34e4731881a1cc2450c3d924451afe1c286be90a715b44f044f988be13e2405c15d18c120160d288528663101419847e183522a0a3dbc0e9005d1b5602d971e8a9b0964a494527882628a2238c3cb143911561ec8c7887370ff450043478b8211c2072c64b01c90cc60908c5c85d306944bc42978eaa24ac174425d81d22c5208dc3d906c90096012811b04ba06a4566425d804a2dc4074811b1a1a2ca2012c0250a3a046c12e81a9159d09762da80250a3a046c0748b2b0a4e2c5c1fd83d90b821eda12bc6d52ab107865b1893f1621074e203817f2dda04741688367101a203cb6783bd10aa0a5a0b5c05714bd046e171802481eb0d1c5f540258662095c01280f514c2312408d816b07fa0784c8d8d45191d05ae6118c270b82231c0f08c1282372f345c885c116e6178445d88c5247221b43c740f5804a095c19880f50b6a21842858cb081eb046c01280f507fa170c12b83310bc22314436844d10c234dc1ec81e1190d046e012825706622f0c2da81d310c22eea07ac02504ae29841988c23172216d41ff85c10bc22314436844d10c2307a012c2570662170465f80251986231c0f08c88804b095c5df8a611842102c19885c1197e16d42f088b9246a064c08b811b117a201445d963b25be191c4058a190ada1db44308caf07023304445817f0b6a131406386ef106215343ee87e1114203d422a816b004a22ca12bc25714c20cc412e8b03186a0e6c61f4c35873616d4430850b18510e6e1cd869314e12c0e198825d04ae17042f088c510da22e45818a61066203a4c4b839a96071a4cb2349bb90da255212eca61066209742da8c330ad2345212ec33104ba17042f088b9246a2c0a305c26900ae1ca452f425d866229842e085e1117248b4a6c8c3484af182c530833104ae09742da856917e50976198860b14c2095c2e185e1118a21b468289bb019e07845db4257973616d412b8b9c816702cc214425b84b609742684c9b99f6556464d4d4f9616353c5944bef97d22fbc4638bb09a9f17044634d4587b234da69dd559162d34de1c3991499f30ae4b384a6194c2078467c8b2906622dc4686c4d9162933e667c8b2b0662298467c85b50b7e2a24462886d07fe2b0c68683d92cf934360f08b0a99f316d40f08a61066233e42e085e1118a21b458b8d0587f60ad4bb14cf98b6a095a66cc3d92f8d2986ae28a608c172fac5df8be9066216d4204860a98ef0dbca9a921f0fb5299e1ed8c768fb70f644a64331b116299c0d495c50baa2b0c5638acf06622b3232fc3db0cbd0cc61b783fb0ee61f6ca6c80c3124624a40cd885510da04541984aa790da58fa533ca612b8a299c0d28c35184230cc2df85b514e710243798d6894cf2fa45df8beb14862e5a14bc297065529865a38b59135b16d4229494f8ee62f6248ecb7f0dd62caa31dc6eb1a3518de5a698b916e1149e59582b5162d0cee19d81a916b22d8cc618b1086772b5c56098c315990bfe5b886b3162d0b8e48e8b5884c7133c13142e1842a18ea10bc0fd109d01060ef8041007a213a10ac03314e503a60f0821701d253f2081c2590c6d03a60f080e92b360784081821701d2) (q (ReplayFast.packedGroup 6 0x249c483883729722b843988279149d0d9626383e72d4e028cc7397a90c0a1e7c001802f0f8e0d9420894272e6a0f4c19b969686cb1f1c0a4896120220484570431f85e603345fd42fd8f3e000c017973324e20c7c2088b2d05d6096495082fd10050bae2e085b50bba22e4449922d11760d940b582eb16610c7e2e085b515de14ac2ee88b9117648b444982eb15d10bce18f869105e50d96b858b2a85e7000c01783e707720d949b2836105e6147455d864f16790bce2e085b50bba250453b856f168a2c7c584877107ba0704a5d82f28adf16d42ee88bb24724c6c92f8b0c877352e43fc8921161a62645a24365800600bc1b285c10b6a0ee42ee431f800600bc2b786f70b8216d42ec831f0c6e288c2ee98070e411e3e3bd953e8e4322e491694b9244e1c8231bc56f000600bc37b831f0b8216d42ec8a230bba601c45c922d0c6e2ccc4af8b8c8c6f22ec91c88b9245a18dc5988d3516411c865a9895f16450c7e34885c1000600bc2da831f0bba0d9628e8abb0ee21c9c59e431f917248b4a5c8365063e489cb858b2286cb104495d8803117648e445c922d06c91bde2da802515e21bdc3488a4e8def1fe4570840d25760d84327c771151915be00185b50b82177c45d92390c9e15bc28e8d3b15750ee645d9239117248b41dc95592e162c2a327c003005e193c2e085b50bbe22e491694b912820f9c37b93650ee222d483886e306865a8c15546f7ae1626ba327c0030add18de4af8a3a8adf00bc05885b50b82177c45d9239117248b420692bb244e1dc445a970b20e21b8c6ad834311c10ee6b858b3286cb5c2c6ad42f3917222ec916884b05e61efa13cc3dd0ee2551c45a83810f360edc388827885d7131437492a3255e14342b783b91061095e3b8872682d716d4417414785d60eaa058c785123d009620582e8800700945668147004a095c001838701d20d940d4852f10c648b4a9a8b4a8007176405882570352000c0a384c7191a5a4c59689c0828f095c01286368007000c209825701d2009431b83f52d4e097c4b8864f0df21bdc0a3816a8c6f06a4c8d8b7886cb0f641eb886119290cee52297c684bb06a469b4257816200945ac4217815e085a058c0b1004a216a058c0b1004a2b9c205802504ae2cb45bb85e3117248b49578b70816322a4012825d315202c2165c92f117509eeae38c2c84af095c164800284af137c01287c73152097452980b185962de2012c0250baa000cae280e90162105c0cf860504ad02c6058833b0c6e0f642da81a904f50cee05880e90b6a0d940d4872107b209ea14ac3d907ae2c32058c0250baa02c442082e28163009400180b10802175407495cf10820cea058c78f004a18dc28e80e905c602c414a478f8b6a0d94012878f1152114c5a3478f81d216d42e085e1117648e426f845319351c862298b0e86eb0e041ee8d3886cb5714012427b8b820ffc1b24025804a2af4390827b004a03a45608ad5098e1abc0578375159d1c86390988b0006103c3ee827b8e42009400180e91582622c20797b525762b5c1b0898b0d660f84aac922714ee245448b8a4f316a213441a827a8ecb2ee466c8b528e43009439087651432271a3b2c721004a286400180250e4203a42da85c30bc222e445f88f9245a2b549208d41176e5f8c357953117551c8601287210eca03a40018aa30816170c2da85e125be58ec371864f1582253c1ec8aad158d193e209864e8ecb03a42da8aa30816170c2f0963b17de22ec462923910da1e3c56b4721804a000cbda80e90b862b0455188c715ad149e37c977a823702e442740258236009453481a501d22b6c357852b0b8216d498d85dd15e222ec263888b015e1d9457441e187fe6472012c1e100490eb60f7824c83c3078445f88f91176222c42588b9245a046c07485b500062bbc56d98df15d21abc295953115b216d495192af0e421ba43b2876b075a0ed438e826d0a4e1e443c682f515bd28d6c7b8b62823703a4001811b034a622cbda8a348237009407485b503c22a0c57185c115b60ffc08d4a838006078445d92392f6a03a4c4741e1918a21b445c922d246a03a42da80030b864c8c541840b2f4e585c92196551606045406186e30ed6104cbf2864f0bb21f440f08a43310a3dbc1b0852e96e7104c9ad4b03961e046c5a34a8984be5a9a541c3e70006103c45c92e504be03a4b534a6187b23052391c8230bf90bce1da82f28d8f1c8c52f46c5806e040a175c79f07ea104c16b83d304be4fa40fc81f705d6036c10b80fd0d8a1b1a525c1f7017100962e0802494870eac82289798e960df43704281881e0a04932402b818625e2012c5b50bbd000e0158003004a216e26f8a5285f30adc0a8402b80560be21bad241298a1d92015c02b004a216c1ba9417018603a456a895f124a491c514c80915810dd62e0885b0056000c0748ac106ea29a242dc02509be216a442c5b5112e2214ab9485b8b82000c0d2802b01d229a456d83758a5629aa015c02b05f3000c0128ac3034a137c56e427b83821d6c17a82f9077603cc13d80af281d00ae012802b2fce216c012802b0f8e000c0d2957f0eaa25845708375127f5ebca9a402b804a137c015425793162b5a015ca6101d200940158257127e2e8212bc93f171e095c5ca493f948624fa42dca4b157900ae42d8a4317fe216c521922714ee) (ReplayFast.packedGroup 6 0xddc5e742db8e961d942e7869d05b60c8456342db84b2104c972886305b624e234ec3db0db10b6e34e83eb05b51ed65648ad300261ed40a347dd90c648b4a6c8ace8f6b1d2c3b28ac30ad22b3a3b2cabd07e21d5c56383210b962b3a3a5d4eb15ad085e13f824a828f2b4c0098217028e2b32398c3c31511051e0a38ac88e4f618cc9a41479582051c1ff83d90e62551c0178727057e2b5c55f95590db2246c55e886d2f8e2e0a393c3ff2ec61c9c432473192421c9e91c955915ad051e56089c9157a1f141ec86d9157e0e1415f912713f6051c1d446d98db2218cc0297c7158a0b6456346d9a46a48b4b2a89b30ee607bc56346c7857e2afa06dc0db0901085e56980130d8e2b0c56486d9042e2b0236cc6d9035706ac56b46d995820ad455e839f159d1b1e5f48bb5178613645f946bbaffe218a192d3832f56618c63742178b721b6207ac69310c501eeb69954280272b4c03d801315aa03d43e4874a81eb1f24a71401380f6004c07a8bb9042e2f2c5f684d917f9085e07a8bed07fe27245cf8217246a48b4bd395470e61085e1ff8bb910c65d8c3b29805057e2f5c16c8bac81eb085c1928bb1177e1bac1fa82b701ea2e5c3ab894f27b103d607a8be8864b085c35d8bc3176a0b0c1ec83fb1a0a218c41c922d04aa1bac1929547248a20245ee8bf52fd22e6a35dc2170d762ebc37582bd2dc11aee10b82c30d5e131c05789c30e4d085e56486c70aaa272435d8ac107fe1abc450991d10c6219491a922d11be5e9cb0b92432caa045406186e30ed61dcc5ef8413213e5f940fb92e52f92572c12983ab042e5eb235dcb8f11422e722aac2c31581004e56a801300f62b241f982190d762b0c55e8757158e155492d46bb958632dc1b0837b13022b12009cad500262b241ff8abf0d7e23bc431401395aa004c566455592520dbcc7f401380261b0c51b86bb0aaa1a4454d4555946e179c2aa86bbb01e2af22aacabd0d86173c5678555098a1ba49209233005e5b3c49280c3022a1fa422d846d0a19155655e8853301e2b1a22dc58d0b221554956974683f70fcc36986290f71036e3b0865c802701ec35d83f315161ed490d903d00264de413f80db20a6409424582670bf6116c0fd820920591f3612c841314191d2e071878f20fd1b0e28f8ace81b740f406d907f0e2241d4347980d116e2d3a06dc6530a8641d438d9066802709641f98a8b0d861ed43cf89bf01b62d74009465d8cba4b841554727977e24245e247218982195c25c46e18e960dfc37046bba07a086656182bd159101ee03d82190f9901ee10c8bf7180a300c35586bb05922f24375807a84332b3435d87210e4e08644879235245a0d4c5cf97a72a0e1cc6b2a811511123002393cad70e421aac41d83e706a65a9c05780a30e4e2b041f09559122e20d4ab08ac28e4f2b0455e9559121e103c9724721959a1cc41a98b9f0e4e1c845e5472786a61c9c5cf47318e620d4c55e407ba0f601ec83f47318e622b5c2e78ac330ee0f7c3c8c69115891e3e3758ce08e631c9c51b8abc8e4f103cb7b883b1fbe02d420792bb0d22563405c47218ad22ff236cc2b507f625b235dcad715921aec56a46c7976a22845f946bb959a0f6cac8890f245a5ecc5674637933e34d2174c5b705d11476c7397a9029109ee2e084050ef60bcc2cc963c804b09e413d802503522d62012c27b004a144e2ec87d320e509ee13d84110b82009413c863716ee2cb45b887710dd24a8c3dd8923124a166c2cc88a70fd215e428981150186066213dc63704f2294c13c975915cd074e3488b3a804b09ec0e9827b004a09e4001802f0d221cc4066c8451675009613d8025000609e401780cd0d761b1c28e97592c6e048461646c7aeb2211461446bbaeb230ca227c6690e661b1a179d4b902421e3a13dc0250b6e09e40018d2f0d221aec67640258db200940e9c691000609e40d481a503a61c9c0d281a904f230cc61487f911c6103461641d38e4230f2012c6d905e60fd413c800303a6113cc8188b9245a52e401297e70a3a33d2012d903117248b40128c3304f61f1c1c6970b17e2308a0e9c2790006074c398c2790e4f5f9c5ac4721afce345a0e9c3f503a60094c818c33185222f43e387e7136e1ed20e9c3f51a2e33ac61e87c72e665ed421d8cab199610341ee81d31a051bde43687e08db31a4436c444f889e345a36cc2790c6e2cec13c86bb84ae2de231bc003005d0a6ea30829a81fb03f40c6460b99ee11bc679456f8de65de2081c41507e20964081452b871e5c9a28ec2d702224ecc9c7838f0db10ee6090811f15c10d961c08b36869b097c5b9431f83de0fd4a4982ab0a4e0984305427984f206a42da82f3800600bc171c771108d09e613c82fd04f2000c01785c105e616d40128ae30ff22d1c20a87710e4e2d8c3cf83f5098e1814b53819905c62d6c05187bb02d60d3437182b11649040e08189710d9206e40db96fc8207096420a83f1252631b405a810307a60a9c06c86ba85e716d40018279005e170417982fd8d222cda179c7710bb20e043938b6309c21d543cc82e32a750bae3aa84e084f30bcc3cf85b5000600bc01283e70b820bf418f84c70c0a5a9c051836504f21044a138b2d2d2e0d3417585dd056222e4371985284f316d4001802f004a0d9426383e72d4e028c057879f15de2b6c29586af110a)))) (q (q (ReplayFast.packedGroup 6 0x2d540d58b4a8c832b3c292809f8dd2190202ac0550d62027a041c84f025614e404181788e3314e40c643178e320c5a091cb6102462d6a2b8c03f2a1d1426031978889936314346424d83e209320d9c2c305822bea06ad3112c7a46d4b689196813f05fc2ef88b9246a22ec20593112c7a585cbd381b30d2a191c3bc8571113e0354284809f09912a3620981f715252a2e83893c720d91bee2f286fa95134d24c3340b1816200ba541c6ab11d129d61ff86b694e712548df4a53845208b48214a4f85560a9c3298642816315b40584a45a00215cc8d94a3badf2286650c870d0e2247ba50cd1f70e2e47c2472ca1917011ad69e281ec8c3f187c34a88e50d69044e2a7811294470494c5e416582ca3a6250cc52116dd283615b82550db22b3a2dfc5bf0a4229ca4fdc6f30dd631024e3c5c114e6149457749c3819e2e024e0c0a1004126e658b92191701244eafd85d92dbd0a2e1458aee862b0c5459447198e261c646ab48a5b2260092448c6492a0d20b62da89b68ecf1d9c59847ad8d222c821f7c69107de2c822dec6012f890be612a82f887df16f434883ef2b2e2cda2f9c82d0be516f634885bd158a487401245bd8b7a0fd43d6869107de2c3459b8b431122170412a82b7114a1bac491802f167a054445387710a4a29cc06185992a96509a3d6c69107de16f4bf38b368b7b1a441f78b3708220f9c452802f0b7a2b145868b4508120094aa383e10b6e20ec49096c1167a48e42d48a730f5a14644898b849123257c5a1483d907a4e34a13463b8de618ea2eec897112248ac2ee49af8de62472452cfdf114a062a132c5b104c926163c2898520e126260918bae927f0dbc49f48178b7a205a1f7c989164226241f789ae8ecf149459543efa7220fbc20d85d915861d9c01249af93122cccc8d81a924c62b0a4c4c9890d222cf490b8ac5070e00944d784d9161a1edc9468755108d262634888b7135e2cf44c7802f13124b5c58649898d22095415a8c770ee22cd4c1b8988916f1a44c8d8b448ecf1d9cbdc88b6936f640cbfa88b8936314945c047dd8fba1f6a4d7c1a9158926663ad879911fe2404451923929ed265e203950284ef0f74ab782769317314c109822d1e6d09de9d5827693030f04a4040f1878203c24b6d1071e0d25a6021846a92c33c548f7821b22092576035814884b7096c2d946d38da61d8c52f40f587fa068c07a844c8e97102c3a5494f8f8e558a1cfc2b503460e7a4a6c0572eb5250639682aa8cbb1974974493587822ac207dc2dd01f650aa35dc3dd0d761f6a484c3dd1096562c1de41698b9e05a2477c8ef02ce057474d48ef9dca056c7fc438d871a0b5cc6286892bfe19544d848e389ba4cf2463ca110f7d1f0616087c0917b0e243388c5091530adc81b42f187f2068c178426184c24af2442c987213e07e449a92e0802b0dec00a47258cde148c392485ba81a0d7a020c3f52aca0102423c77129925c2a3e0c1c1213118de1ff9850810321b41bd860e802b0e14634401380262b4c00a8353010255d45668081295e1a443e48ad5157a2b3c56b863715891aa61b4950481032b341a9802f0d2202042dc86a881030d4c04086e515ae520c3e586e506a603841f3883b29d65654c9097a926f217c429e87352e2a09ac2418c9e81032b340408ad70b721a441a9802f0d532af4562850f8eb60f7c66b40818f92285c01785f1010253f4acf80e3081a143a040c02f324256543178a170f920fa404094bf1396143e28786a886ef1bcc1bb47b58f9217ba354cb9f17fa2f2c4758be28a1f1e143c7920d08631dc43da4015802a2b220d5c9b92a8d005600a8ad300262b340d5850f0d220f6c1ff87c1121e246c916886d2a8e00bcae2884108621aa2420c54f0ba621bc4ce80d7080202e4b6b883e8f8316e492f8ac4835706ac28746a995822b1c561836f1299143e3488acf098a0ffc2e586a915ae16e4562925f121e48b4449954729b2550c3e0802f15861dac37193b90dbe146429e846d25c25e3c28746a98f8a53ac1fa84c72ab655fca5797a926f217c429e97150e6a09ac24186a887631acc1d895588fe71bcc06787f2906f0afc1c284268f6b1dcc5f0469d898a146c237869d0a1e1b8cb7346d98b9e1b621d8d67f122d034e1fd80d2802b2b34564801315a61ed456a8015108220e420b84150432038c5e28837177a486c37480c3282629d41d8802e9083005415e83fb065e20e420a8ac69073174c4cb9398876315b43bb878522a50cbe1b7925b125221b44929247124621543b9963f07620ebcba6895d065d20de5e2883587fe1b0e26286e9133100565648acd157a2b5456797b3125221b449188550d860ff437484c529a60644a4180c30b9e005401785d1159e1b0c26286e92f6624943f4850d08da248c42a921b0d2217ec36f94fb158a05143b588b1158d00563b88691158a22c400a8ac70a9a2afa418d5070ee2248c3f38968905f19bc38e48038eaa54323dacacd15aa2b242aa8ac10d5e24245674765828a0d7a3a5c6eb098a147c1bb46d98de6033c0a84333a48a0f5c1bd83328d3b1714262851b15210dde06794d286672a9c49440ed81da0cca0a3c5b92a29004e0a38ad300261b941a98abd05b62b0c5678ac70ee65d721b5c39327790b6e3e594a2828f2b4c00981470f6a0b6c564432186420dac9784321974a) (q (ReplayFast.packedGroup 6 0x5b3c08f8ace905b00944168acc819b006435895970f6e63644e285b5019a2d624e2c407003226dc3db429784aa1024b858381136e2484423859d052d0c5618a85c115de2b74a948927112e0a2c2f148a9a45e249caa343158d220c545988b2b0ece111a18ac3151151239e2db8b80915315a45bf87b70ad21bac07188a9162d0c5618a856916fe15a437596cf023e1ac45674315931200bc4e2831511cd27164e2802515aa311c56649c5ab2e2624017840b138a20b406649c596c22d646238b24938759ec57142e9958a0ba45a249bf96aa2ecc5a549b3937e59b24cfd2d70031046e1e1929c81b3036408d45558aaa2b52132c2cf04c9262600180e90031256e00c8ac0864b096419245778aee2d52402c7b700310b2e16588048a6314c4562493380322f2c5e68989178914c62bb8ad685eb0bd429849038cb20d6a461c1c1160122963798ae89133270c599489180ba0522442cadb03822b621acc3c106b121ee241948f00ce0662286c5a30a1921e61bf98ba909f0e044234831978e15dc5e647f1978e21145df47a78d220fbc5c946d78b860ff436b47878ee21e1a390c5671402158a36bc37b0d83069c4ea46bb8b6a0652359c46d317d1ac690e80188d271dec481467d99163ee232fc5c529790f8e209895a871b0f8c1c6462f86f61aea179c5c705e514be2e6887a837b16a40de42f594560bd2272c5d5148102161eb808488e3054c452442b9492004a212caa300250d260d289ce86770b943d6427989a609e2012c15300490cd62b689c4862f104c4f442f5879a0d220c0c2b503010b8e15a842484ef0f5c6594269878a11c2124d68f2f1a15443b442378aee00ba00cd597003107669d281d92af64ec4bd141958b8622420bcc9fb1439020e041812b9e7609c479a4083a1862a1489f40198106006458840d58c5e1da200cc083242e2d8c00c8b590fe22d6a041c12b01aa069c041819502f20ff40d38a46832b020c084417993c22c5a084c69116190356041812715b5020e041812b0b6a1a4408485b5034e0354435889713c22cf206ac3fd034e0f6468297c7106e1eb459a8af703de0352041c0830256049c3488adf300a21ac44b89e115d1020e0958083024e1a442ec8adf06f6485c578988f0d66197c3ad890f122a2b74916884d02f206543068ae115361dacc764195826e29520bcd8ab3126070413b412f85ea0ed441b412b8032049c348921715ce2de44fc8b3a8247230c042410987b20ff40d3812e810b0fe4c88408380321a440178083010a1e9c06680d38b6a640a042c0830032049c57385b505c5020e00c8127034e485c57383ff00ab06ac578401981062c44093808300321a4404285c115c62cdc0698b630b6e01544878919112e17843588b5a80ab2d8c2db8b3707ba134cc7e87552d8e015401740d381a6022c5ab89f30bc5034e1fa975b0eaa2b8c20588b9117648d4916884b2c2e5e9cb2a92432a8e54d406181150ed61b8c0178b471632427c54d841303ee2bec2639593049214e407983352b5102160938083003217645b08ae302461f4caad957f0eaa041c1348237109e00bc27a84f72e1a20c45a38b5701f6021439040838106049c56d85c30d222c3414a81070032034c58f879f07ea213c05b8845067660141bd802f161e218c94896c30a9e04ac1a380fb246a1b8c58b887f0212019c2bf888526422c2a069c0190106049c56d80d30b861a4414a85b70bc205e458e808b154d05e62db831681a70ff4348829511722314556886d161e14bc21583610d265f2458540838032646c06983fd07b200640938691020e0654b61817909ca218caee8d0508560afc1b081072d86170c2ef85e30cfa1b5c4729349010519f6a3885c30bbe178c36b852111ca29f4593831f0cf9139608396c302f2139490b8b8089cb1ac42f1417987b222e446284e5246a48b443692152bba341408a8361068e05e49708b6913662c8a0cac6910032034c0178195113109a61fa955b0d8209a20cac7a7032a48bc43c41958b860ff40ca85df0bc6141440f4899908a2cf2324c845005d034e0698019024e1a4456f808b1265034e00c812701a508de083966909ee213a069c3d915de488c5744019824e006458881a715b50066069921716c61a4459b8b5b024e08dc045801904d5034e0938691034e2b7c11b921715e216dc324989701a62b72324c5b70b82069caa7842f0116267c5c386491131267e1df97f291331b8c53a4237913228d45b08b5b242e2d8c4cf8236946b22640938ae29133049c0d38aef242e2bc4145889915d104a601080fb825203ea499cb870a151ac691a922d1265176e290850a81030ffc95780811251128e48786e32ee104be2e18a5a82472c440918b62824f049c4c7802e824f176c21783c12d920efc083954f2b2e485c09384a3022a04bc51a83ff0d620b441b197d88947128c0cc4a3596b228d4b908b469563193c58f4aa79626148458b49f7969a14845a445db885e553c08383c1077e5b242ed492f8cc250fa48ec11510530da416889f6825b5c2c4978920824f1a445868b3d16761fc45a240f7923a1bcc3748b3081e361040788127105204b2078c41709c6067407b8da70b4e03c254dc39728ad2a4629286e90f75252e4a58b3c934b535ca6c483787b220da481c9a52971227e2928b168ef3240cc7e46b1961e) (ReplayFast.packedGroup 6 0x1443f08863245a0ffcbd981268343035cbca412781d2239c4dc40d981a6014420d8003004a03142ec879f11b603640288003004a031c20d85d90516187206cc4170baa4bec3e984cd2ab6068427780d881a7192402840c781a6031400180250b8601441eb837907fa1b0406197952bba218c916839b022a1d0420d802f2522550c371876b024e1a4406285d90fa2031a093d271130e02e4093847f068d049e1fa894c81a7000c028837907ae5774431922d0b86550c3b592910dc603141fe86c101860e6c08a841b0d2217643e9841b018f054c52190452fca0e92028c181088e0314028800308e200940638af109be00bc1328126818f111c001805108e203140128421163e0f74207817f0816031c5aa836705a20d2408e880d101e5b3c1de88550dc6094ca56832a818f000c22383e700a211c4062802508422c7cbac802f2fc602c458488491172178c47296c301a65dd2058d22d246a585cbd392432caa030c08a86e30ed65e544e680b90efa1c62028c181088e000c01280c500a2137c13280b080a30cec0018691004a17640288af115de2b6c1458ae900820f742f186e9070222e445d88bf245a212c47c86b7116a0ed401780c70a8e2b9485f866f020a09bc38e40c7ad865fc4bba40518676111c0018691018a1764224802f0a16151c53e85e3117248d491696172f4e0d24921965500a2045c323876d0a261ba406386ef12f62e3458e81c3008242fa289cb81162e2d3402097e3118642fa285c4470b82000c3488025018a5b0cbba80f3021e1d54ad997610a162c745a997e3121a2c1a285c40b018a142c292990b255d142e58b8b4d013a5f8c5804449aeb2000a19dc33b0005111e0c08b63018a000c012851308421c1c348815304f2032e1fa86cb2eb60104368875f036e49c4224901d20d6032c83644418ee21e6447f8907245a228c44b88b53206178c28185d685c75d6457142cb87265e1a132c3e70fd908de371823683731f343cf95cf127a138a069c0f31221033612c841312e206dc12c841312e24ae40fc86c503720a12001c003019a1a443c88ad70a621704ad585b7323600bc48789191592137c91a922d112e2af4b0b92430bc2141c56740cd8006565c40280c5003226ac35898a90ee22a5c4db400380061e44acb879f018a176400c88051356236406688b90a7e034c59d40cd818a48d491680cd24de541c56f40038596565c5678265005e000c26f9913157a29442238ad484cb565c17199132fce0992171c771159e294456a86670bc50b2e16588050f6e00bc5648acf1582000c4508ad50216176c56542cb933e0b2a132cabd081620b211bc6cd0f060964c0697be819b29644e140c585c608dc13280c509be00bc01283e7270a20ec29c8411102a16ec0668471130a56e4061827d8ece09f459583158bba249c45a426584ca0b8e06283ef019a06045994265862a099411b80cd018a0fbc01782e307ae0ffc0128b2b04ba042c2908b26862b03141f7884505c70334592426592260cec11bc2370ada099418a82e3019a03141f797e710610c56062826507ce15b406683ef05ca176407182e30e76294483285450a8e487441d92970916117c7ef9385175e24cc02080b7107a14e4b49904f20423ab402390770c42070498442e3819a566c4c2427d9a962cc2132c0c50ada03341f7899f0fe108de0668805158503d63be8538819b08dc07a80cd08e20314208802508120fbc26f921d07ce20ec01788152d6e16acb858921124e225cc8185e30b3a16dc28c88e5163e5a44c18827d2b4d033611b80f50b8203141f78265062a1edc06685df0b6e239c5b184d9163d033606283ef01ea08dc18a802f0baa1edc13280250f3e0fd4bad810b25f61d542f180cd29b2148449486f716ad033606283ef01ea09942e085df0b3a178c01282e516b651c458b893f05c603344fb431584ca0094c8185e30b6e0a5c5b188e517020de443484d915610a5e01283f52eb61d54427426591722314916886d29b21f845ad423781c626bc836412790a615da07ac0f504ca03141f784df046d03d6062826501ea137c01740f584ca03d43588ad7159e644ca6c8a51321503d6062826508120a5c07a8127105903d6b9980f4852f17640718545165a26bc8324265818a09943db829684cb03141f782650d620b2e4228ac8852f049c5608ac909b22b3a132c409133e20b2066c41504c9031606280cd15b906062db85c108810336062831503021a4455e8adf019a1edc56d8ae929b213644908ae3247211c46aa40cd818a10240668af10b6e229498840cd818a060455e869115be102418a80cd08e22b6c86f8296830303142048019019b1edc4db85b5243a2b9a062c0c5030203343d68b3305962b0a19dd21d0049060606281810d221edc00c856917022cf41658ace8303060400c8691018a5d642984181818a487420380f5b15226da062c315018a033419d87ad0b862b0cbac847107021edc592850b052a2cac36b8507252103363d680192b2e1edc4228b24819700c430f40c5880e0fd418a85c30ad2033434889c5005e1edc4c499132eb62b3c5ad8b3d12ce2c5ca3898050eaa0a5407a8255030216843608865098e4a443b7876d0196031446f80af0de2070c13a49c587ea1e94383882d09a61b2c46d975b0da248740ef9271089241ac80e80310c3e))) (q (ReplayFast.packedGroup 6 0x56ac3ad8ae1122a29dc4268375316902c63488ac501623f7c079921d07ce4d941b080c509be032e327802e818b256c001860d2b561d6c563891514ee2134ac998b481631e444c488170b6e10945034051813a014405880250342031401785d5080203264378824818b02c434880c5166d02764cf8019013a032406584df07de034e12b802e8197000c0648025034a1a442db8adf15ba0f7c065802f15d2536449092390f561d54bba85bf04d5032e00181a504ae2b7a064c5b70f222b0c4d28ace813b01441f7899f00322b2404e80c584ae006204ec02f2b8a18345a34051933e622c001402b8f06040c18186fc8033014400c802b013a137c01780c9018a2b5c0128691168a1fe41328b548193027426f802f07ce2ccc20483ef2b2e2b5c01287f9243a20ec05b8b552e162c7c7ef8b810172249437995b9248e030c9d382b32a7a2c2204ec00315e20694acb8ad680572d8c00cc02b2e66644cbda87c70d2200640208025131255fc5618ac5158200bc3aa840907ba095442390cb1cca5c2c173885e805749c407983f52b9e1704015809d080200bc0628ac9004a4874bad869116221d5459b877107020f74063c9a711fe2404916884b2aa61efa062c9ab003100ae1fa809d07de00ac01789892b8a5d6c5a387550f3900ae04e83ef00562d1c3fc80b1933e2b22015cb25013a0fbc5ad82970de6536456489250d6257043f4802b16b1027600183f5146101462e0800300a202741f38b8d2b2e2b5c01281a510764a5c05b8af10d220cb45a2802f13622e043fc86e916aa08d4a1380c3062902765b18051ab9e0fd4028809d09be00bc0588691018a031c0648b430ff22d4a064c0c90ef61fe41798b3d0b322a42064c5c1169a1dc429286e925461eec4918599270a229c1808578818f031434880b12b2e0fd4ae78ac7158a4e1448e84e2818b031405884df005e565c1f780e30f0a031c3fc8b53161e2c8c375877111ad031e0718ad515822b1c3b88ac30f1e39dc4eb40c58162565c90e802508562b344d68ac68163137c017959707ea02c406297ed018e099401240c795aa2b045288acf157e1dc495540c5ab2e02c426f8003005e0fd4ae79271098e17040719385018a02dc29c8235107a56e4061827d081226bcb858925124e491c06388ef0726032458382ff163903262e08809162e227c2ee40c794522b52062c5c1004a10ac5668ad5158229ac56140b18b8248740dc8025159a2b0c0b58ace813b565c0018a69016200bc348809d018a2b7c55e8ae106ce262400187732a6a1e7449187550fce1e6cbba986c818b565c0018a69016200bc074809d018a0fd4ae79271098e1e7c074869100060694562895b07ba2b1c0bf840f0b82031cac7825325760f4c4118a6d30d10316348927101e6131c05785c1018a2b7c56e8abd15c22b6c4af836705a20f7441989210d4a212c17b8a5e818b1a442e0800302fe06944ad8ac515862b1c1ee829c813b000c058802f01d21a4402089892b2e29a493880f307ea0314bf698b5018e2b7c56d92c5013a1a3c3aa9774818f000c53498b50ce203a40d2895b05821902062c0032b2e02c401780e90d22131c4c480b714d202bc93885c10172011c062893115be2b7456d8ae9051605e412a8409056e53bc4af83dd138e05443538921124a167406488df306223e413a82d505a61b9c0e140c5800606944ad8a0d158502c6acb80030ada1a4405880c5034a2b1456393331051031656f8abd0ff22b82058c0032b2e02c490e869114d2131c05783f50ee20314bf698b50ce2031c56f8abd15b60e04442879b07ba0b046288901076e6152063c77100060694a838ac510f2248a062d59700060c74058921d14d2031452881a50515031634885c1018a2b7c56e8abd15b6213c50f94ee818b170400181a50816065440f950712b62b0c2cd892504aa0adc37587f3248e23e40828617053502c6012842b159a1aec55e40518006573c26385c1133e622c5648025243a02dc5888051005e1754200816f03362c94afd80c30c760eca028c003133e2b240128691166e131c05b988b16c2573c2e087f9168e08d420a819901862d6c29286e90629000e00180b100a222da001c0c70006009405883ff018a10840288691052a032c017825d02162e12065c3f500060094063975b0eaa02c40288691167a0e1c22040c780a21a440638d491619031e02886911686034c058c0b100a2000c3488025018a2cdc26f8265005e09ec59a40b1818e014434885c115be02c459b991b018a000c01284210e0e0144348815304f2032c5a240b180061a44028840b018a00942108b0d02a6103c1f38471168a0ba42db83e1005e02c445c890f0bc214641578b84816302c41938b34818f000c01280c7243a01443488b43161a034e4508b3c818f01440018691004a031459b8adf07ce5d64b05802f166a02c44a58a7080a3000c01280c500a2031c0d085c10fc2218c432886b245a48e444b95430ed6034c2db96e932061d54017889b0a9e050405c856681a7014400187e110c648b40628025018e068406983d70b82550c3b583ff14b20974017833b11c9031e06980c703022bc2069c05100061f8443588970bc6146406980250b82219c3f3837907ae4a4437186cb14ba113c39e40d381a60364093832a8677175426d93d0865706045c641278006) (q (ReplayFast.packedGroup 6 0xdc45a3416b85760ae45b04151995209bc1388f30826f019c5f3413588ea41c207dc45f2d221ec42b140c5805600bcadf80fb2b79005600a802b005e174409b80c5026a22342a78ca5153904de015802f018a060209ac02b005e005490b95b0818b485c00a802b005e17440624133a55e24a4436860e802b00ac01780150266485cb639669144a12d44858843026904ce015802f0302485c00a92d7005600bc083898f02fa05d409981370d0a0e8a099c13302d50056015802f242e00540a8819502e205ccb63854f085e553cb348ca5078218d49ce846b2b5224ec2c8419582a200ac0178181820e5b1caa796690ae205dec208175030e02dc5194151802a485c96b802b005e041cb63954f2cd2118c54f824908ca11cc05784510182029498381510952210a0a8c1750b0e12fc28c800316362e2c5558b74823714e4010811b03150056015802f032a005409ac1070a9e553c6528a9d147e05dc09a8538802b000c015802f032a023400a8181242e041c54f962102a10656083817c8303485c3e8417992da05e48e9849b234105e624f98da82d7000c00c8b4116362bb45c48b8b07fa1d6c942415194c6461200ac003002a338c1bf8c74829b000c5af8b1b056a2cba0a0c00316d504ce0018b4106f62d7a096c3f1060a0714141412980062dd45978aed16fa1d2c5c441238e660a2206cc00316be2dd45be8835171103164c185ec8117172c0df405187ae048a015c6912b2e04b4094921702660144078802b018a2b7c3b895491246036404588a7166a2ce459e81250cbd04ce0968129242e00ac062921d19221f3c626802b168a2d0c5868b3d16720b0c356866f0a461c9423788f511ee48e444187a909421d5422881070ad504b601592d70252485c1ff8b45167606ac586412980562cda074c6e90f8100aeacb80e900560dec094812d0eb604be2e383ff2b1104b62e387712a86248c42a80c5242e10bc5aa8af1077e22c42e996f0825303a41bd802b0b920ff490b81330eb65622074c129005604b41ef875b025e01445a38ae301d203c42dc8b58825f541c28789230b7221545078cf50116182c40f412d818a04b4015c02b00a203140949217249a04bc96b842f2a9e0f0c06c97a926da05044a9949331550506bd4936d07fa541c28789290b72524c4368b15106e2bfa097c051018a485c92692d7085e553c1e18b1f12a60afc5848397249e4db4a49402b818a4934571802b0252485c062850f0b722d6406cc107111a03642d3981282531dc42b681290f0a04bc3d287cf240904be0978129018a485c3e781332cba2bc2099c37b0a922d52097c129018a04b60288b4716c60da44e4854915c504a606280510826493490b8107085e553c3e783c30bda169c2b293b70c6a1da495997aa818b000c5a095970189049e3b8840b2b0d031600180c5024e337c094800300a203c45a88aed0eee1724092899882530314093800307be2dd45a8875b0b7203a2093c0c50eb6049c00c800300a203c4576837b0b920ff4ac441278006049c00c80c507be01445ba875b0b721eac48789151236224c426886d16fa17140948b1b025a2c14b45869d16d504b61bd81c1025d04a600180511356335c576412780320314028875b024e000c5c480f115da0ff44ca921d1635049e00187a50faa2e245ba86ab16fa151428f949a81970ffc443405180a2498c59095970195042e15e832e8197032c093810b07b6498c0288b3525ae0dbc58682b50c6d042e9318051166d032e09387a524c6014459b810b07b62cec1668af70196553a093d26300a2485c5a2410ba4c601445a292d7161a55c41d840e9ae421eaa058c0031681014602880b1020e03a2082d413033a03ee1df96a281d3174c0c3899b031102c607480b081a715a45b3405180a2034c20d895325ae437a028c0d306f601441ff841b25ae553c07d8b0b0356254c2a48b291896032c59140fb80a2034caa792d706f61d6c1ef810531020ad466b8549161e16e407d8397162a493c29c410592a6034a074c003165e254c15a92d71635034eacb8ae300a24b5c06940d9aa9e10bc08380fb0a7204cc0ba805f1301034e5888b2504aa101caa78b5b03561b644758b5918962d1c065d841016e0e5c9278128819316e428740b1ab2e0062028c0b1242e01444a982b525ae2c7a062c003242e2e2a058d217166502760018b8a80a3565c015d21716c50096a3b98f480332d7c001c99f000600640d481a7157a009401789890baa00ac561840103420322015c003003206a44cf8025005e1a4456281a7157a5714563836301d21f745604025933e000c00c81a90d222b140128ad70ada0dec06540258032000c0d4899f00562b040d38abd004a105c1fa8811033204544a988290aaa0afc563831f157d00ae00180190352069c4cf8abd004a105c1fa881103320b94ae79271098e15b437e8259016a00ac0a6823513d60ac2012c0190006267c0d481a70f4e2b0c012812d15ad00964cf8003003206a456181a70f4e106c2ec895306f6227417588468033267c00c85b700060274147805107ce0a04383936506c202c401281a5243a20ec34880b71fbe031456f8b0d09be2cf401787710ef21d6413280b9166a0e9c02384050242114c1038c510d26148498940c58162031426f80d2818b000c0128fdf01e648740d28adb0c1a) (ReplayFast.packedGroup 6 0x134c383818f04d62dbc90b80132eb25bb45a48b5705ce00ba0c0c18f04d65e9c08a840b24825954aa3876b0302113e2348d2288932d24000926e888f22845b34443acf25f7cb42415782ae004a1b8c37119b50df61be8b36888316a42f6442f8b8e1dc41c3807a88570ffc0134425b29211aa204c78519fe41c21f2c08f012e018425b431587ca5f545cc862706290b2e13e86690ce20b2c1244407af660742197d4d903a108ce0c381892e2a016c9cd41c3813a05360a680cd038607144a7813e8387053419781c4829b033411981c3013a053412e43fd80320a0c132807a829b006414083f906da09940a682832b0e550c3aa89290f0621b44f88252829b00640a6875505020fe41b6828307df561c132c5cb03a105361fa957f14be1e0cbad8729307a0532055c0ab07a5095eae78442838708cc06682570f8e070a12bc23304ae070e00181c284af08cc1f4853304b908ce12b8233013a1bb409f425784ae08ce14081530466582a12bc0cd0f8e09943b984030d22095a1e0c1212a410ef61e69776862b57fc4704307b14e0c1c18a8efc876f4b9c97443b5823e048461743b38bf265c21d8c5bd27c909861538261055501fe50a807f0426284a1d3d1470e1645221cbc651248105460a88f3886ff03341bf8c5719010dfe35686ab189d0da6209885a86a70d1c403434b8c96510a1a4c1551f850d1e49b804324750cee7f290a302be3ada19ac6df069653ea013c3d9004e10a2197d39100290cae1c7874c864f349c66480cf18750c562498f12844f42fc1138f091d850c1e24f8a72860b331468f80cf186d0c0e8bd815d20190c061c38c0b18b615a463942ff870e280a17cca930eb90bde19093af17a10ba61748a810f2627920abcc8b0cfa3a9c0ab8fda85d718d43dc42e995020ba424d848d1dfd0ba6778849523150b8e20d81b884f722ac2bd40cd85c62e3417483f3019a2bbc13d92170d22131c938875715aa2d0c3c48b530ff200ba174c27b019a2bbc1718b8d13a60ba203dc3ff00f50ba658e827b019a2bbc1718b8d142e2d845a982eb15aa0db417b802f16fe172c3b99543125221b43ed82e916610bde5a9827b019a2bbc1718b8d142e2d841758ad506da2c741ec925d139257ea175c2eb16a62c7413d80cd15de0b8c5c68a1716c20f642e9965d26de4b642728b7f06de1dcc0178785066a497446a95fa85d709ec0668aef05c62e341fa92172b9e131cb51941308862742174c0cd15de210413d42e385c609ec066965d15dd0b8e17187a50f9d0b8e066800315dd03360668ad52b2e033456a82e305ca0052066c0cd005e047c17182e9171a0aee1c082ba819b0b8c066897716a5033613d80cd16c217441748fdf107600ec2a780ff05d61dac2348ba9155e17ec4c980a514ae1b7472e85b285d70b8c1748b8d0eb60e0420585cf2b0d033613d85d101990ba613d82eb005e17441748b61019b068c171854f01990bae1748b6103460b8c4d498f885d30ba40178153031e0bac5a987850296288a175c3e904f61f24aa042e984f617444a842e78f925534c90875f0a9e1744ad0879f0b6613a4257877f0dbe11e42a142e38d222d0a16fc03f267d0b561fd810a85a71dc44b142cd8b0617fc2d942bb8b8e1dc44cc42b7a3ae4f1c8ec42b58bea5dba0b2c1651fe90ac60b98306855f4b8c37d429d94ae565413c82530d5e09ea11ac7cb297d08ce00c81a3038904fe09f9597038904fe05882810006097414184028007137c3488003005e00ac1a980a3838a0a043fc80b080070f9c05194271022000c017802b2fce028ca13883b01420d4c06f80650fea0714058827d013a1d6c427400386a609ec20880a3033a0d4c1198003027e48742dd94270186094c17c827c8467028ca1383e7102104fe0519427107602847ef803b005e00ac1f380132d4629dcba9813f0416096414e413f86a61514071800304f609e40e8851f20ca3c340ad9004814700bc015841107ce04fc11994150b5620ec7ef803b046a028c1e98f4b086908ce09f8232853b104414e9415033a00347ef429d88220f9c2d588231fbd0a6e49593870e261c6c9034297a116084c75c428d84723f82145ca5f07ea0a342634289ab8a2ad2001c00319a1004e00180128507000c531428180062d4213ec003165d09ee0018b8884f3000c5ba4275800614d2132c0031a1509760018aec84af000c67841ad800606b2129c003163509260018b0483a3000c5be41c580062b4a0e1c003188906fe0018d2a8303000c69240d9805600ba066c95915d50326064980d019a0fc40df40cd819260342099649019a06dc0c082df0e090336364981e8193153405083f10192070c0e880cc8193073c2a680a1019208d46d940c994ee036401781cf25ae1534c0681ef082614ac0e280c904164f1c45740c98006004c0648b370273068c56f40c98192068c1bc8ae715e21d6c3b8813881932b8c5b180c916b107160018a7701b200bc96b8013038a28dc1718845301e2b7a0e2c003003221145a040d987e25fb43e783f12fda153406194af01b1070e36480cc837f0964c0e92928373498c00a41a988161ba43b881a78b8a1f0c4918925114e1fa42868574834b48049e392048343190c1564199924e48bc49287e90b9a033c37989970d66145a0cac5d32732574c22c41818f421e8c01641718706))))) (q (q (q (ReplayFast.packedGroup 6 0x5063ba95cf0801009e04e80fd00320ffc0588015038a0de41eb8027022a05042148863246a5e9c12e814307f9050607e8019002a02c43ba95c508920a02013c13f01fa0054013945d0ee9009e04e80fd00320ffc12980b1002a07141bc83d70852009c4318279245a07442e595430ed6226c07ac0fd003202c400a81c506f20f5c1ff842910c648b40e885cb2a861dac4be86e3246a04fc12e83232c2e0a0406189cd2f2a20fc05c80f4827f094c13e81d101fa00640588015038a0de434c87da825303f400c83fb016200540e2837907ae09743ba961081fb04fc0a0827d01fa094c0e882550006097436c82b3025103f607e80cd01625ccc04e81d924be07862dc921d04f107660a0827d121e48b4197414181fa033409f840d0006097405882c90f8e02741ef875b0282094c2108279019216e419284a30f55050607e80cd027e29dc124840d257602c416487c7013a1d6c1ef959b038a000c12e83e710763f7c01d80f300960dd40178849109a48b448a965524861ebc3b586e3270a09e43128993079a56343b241278b92049a094ca77049103f6383800304ba04fc05881d101fa09e428f812908161ba492086c3051e248449280c3247223e469a809d0f3e10fc12980410d5e0b2c38e40fd83a204fc90e95770dd2094c383813f01620e4c0ec8249258a1f0464c88e3013903c61f680fc818f1014463404b87021dc42e380c6803f007c07883e702820784025802b291a00bc14f93b880972b2c11a80f10282000c135801f009606f211ac0f100062b920f0c01f01e20504001826b0812012e2e8804a83031f2465e87b48117045415d401f803e022c135800316ad022e078800315ca06041f3814101161f2c21d840d169208d400180e10f9607841828f6483c31f2c5b384c511d61bcc297955d005d06060a0808b07ce08d4593408b96da05040c0808b0d220b5c0f08d3516710b5e48b888f121e022c078883b015e000c0c082d70b7223a461c922d246a03c4001826b2a0e5e9cb2a81150ed6113a16bd22d01e2000c61b92411a3d022e0458b6e83c31a44ab48ce6837f153ca1b408b803e022c3e48b568303022c0c087c901e106065b786ab16c903c600f8b5681171c1ca76401f8302007c045927f07fe10b40f08b1316ce172c26c87bf00f62c9c49092392ab22d940df8ae501e21a445e941e183c22b940dfc1bf0116007c93f842d0282106c172801501a62b2a0f0cb67085a022c58984d9164e105c0a085d3033a1dcc3b88b49028600ba0c0c01f16dd032e3ab83a11d3d022e00f83ff085a05045b783db01164b5c565844d10c648b40698ae5146e032a069c3ff089a218c91683790b9e1d04b2a81810735032e59394d916cd022e59c92631672007c5b783db04ce10b4565808b15ca173c1788b4903c2034c593408b87d6007c5b783db085a05043ab8a3716922c9c1b6808b16cd007e0658141003e0f6406694eb1625007e16c82d708362d9400f8ae485b305044ef80cb16d90b5e1ff842d0282272426395cf0c222d2420497c70ee6218c838922d0f7a0b5c4ef87fc85af272417395cf098e174c3cf86050182504c05293148197032c1ff842d08a61afa065c0cb15f9042e3b8802e8197032c90e8b13085a111a065c0cb0e0e0ffc2168b6f16ca0f6cac888fd12361ae4935886d25ae0324214801306da2d22065c2d702822d241ff842d0196272435c810b0e06331a065c0cb15c90b5e0a080cb05ae104c3f28ae485af0ffc21681410d72032c17180132c8e218c91692af07ea1d5c61c40cb885a173c16c8b4901962c9c65b831906662ce41c383d905ae004c1ce8b12819710b4c0780ca85b310b420d960b0372004a065c5cf07fe10b420982d903de032c1938863246a48b4bf781932caa0f34b7740cb885a0d841bd80cb1925114e431922d255e2d9a216c141085a09ac2e9936f009628f42a1442d84d610b45a484152b8a106c348802f002a05042e99941022a2dbc56582bb167110b6348842c88931dcc3ad852c885b2ce43b98b6f0eb62844a5b8b6686a7480c8fa832b8f1a4812193c18f04d65774c0283d919250b9ea7587fc837f1a4459c41bdaeb200ba00fc14109a6063c135801f16921dccb869655005e249c2e8854f245e5e9c08a84690b1a334c330942306a5007e0c7826b0282007c0d58863037e06f40c7826b0356218c5898b3916ae10b41738afc837f06fc59342e782220caa0dfc01f037e078618e8b1308922ce20dfc18f04d605040d58863037b60145ab41ab8b9e102c91a922d2f4e1efca838181822a0b9a00fc141031e09ac0f0880d2f4e0454432892109a6173c20581ab030206fc0de92171092004c00f802f0ba261d20dfc267037d06ae0d587bf05cf222401741e18282063c13592392ab22dbc0f087c9295e272c20441e183c248d443192392ab22dbc348921716ae063c13583d917a657720dfc1bf0816063c135869119d2601468983e710763f7cacb96a701e6004c052838130f234a42e8824d8a9e234a0f0c1e1247255645b741e183c2212c2698141037b0fd43cf818f04d65e9c08a96170186099c34892170082004c00f96ed005e2d242e8854f08d21dfc2d98721197653ec43f81bd0eaa1d8c02b80f30f8a2d0cac992b70d3e1a8419392e918f6522c12641e18282063c13592392ab20604494886d03c2) (q (ReplayFast.packedGroup 6 0x86406644539da6113e18f912a888f44f48958319226110fe1df940a887314f400c44378aaa2b22216c41304b25cf2045c08b033910a60e88efc881329148ec43719f523d342b98f9686cf0b9c1b88c6b06ce319a1b8d3af06e110067cc8f9706423e821f2cf95068e0c7c7d092ed1f2d029605283e487d70fac20044079e060c1c78744019d423aa418c8ea287fb1d3c3c043efa3e60c648d440a38a9e53ec05185b287d70fac826831f20b10fae1928347208d0f9627584d087c34c2c0ba43dd8ba24bea1d3c5f509090e2e1c595fe81bf038406f8063327d09de28f80cc81d303340748c9904ee31c44da890f245a000c607924118fd09de4da86ad0eb60dec16182771a1e1152074c0cd1902099c1728619258a2f040748d2c8747106c0dc801303462b9a1cec1ab10c50e6612a833524250e567fa91670ae645f21c8d00f02b63c6a1c5c239047602c2198c3e502f1076e0ed84fa856f00aca57802e834f14dc99241a5834e00640d2853b071506a60e883350351069600c8b5b019a1ba42e8802f0ee2069c2d485a7034a0adc2f387cf01f60cd20d3c0190ba200bc5ad8b590662069c06686e90a3e1dc415bc5d1034a179c15b43318032174c57185d1005e00ac564811f27662cdc15d84c716c5069e00c85d1005e1dc42e98ae308162d6c0158ac9023e0e4428c853d0d22074459b857b034e22b437186f310ae2c9419882f72f56104c5a3439180320e2e2e8802f0ba62b8c0158ac9023e0e143e2869116c60aec59b43858be200620f3c1e70bd90dd62f885ed096630321b9c4ad09523d9a1b2c255019905ce83490570632412a0b5cafb02d62c9200ac173072a0e4400a4275a1e244b410490b082e705cc93183a282e705cc7ef4075891609d200fc075003d0d2e339801e868f127400f43358a46007a199c51b003d0cbe24d801e864f126400f407380e6007a192c497003d0c8e24a801e8643124c00f431f8922007a18cc48f003d0c1e246801e860b127c00f42ff8cea007a14fc29f237d076697381d884b70f4412d429d8d4a0a7212ec25d20d90656087819482670ffc0994171840e05c217bc2590e610bc62e8833485d716e454142e982a625e2029c05306950b9e19082f7174d0b66a04990f02f10b5e3158968859714542cf85108593487400942b3b01a2b7214fd0090ae647ca09ac1351fb50a6e29b801885072c0457f8af32a222bea118c2310b650a062b084bc84fb1ba458041c182a600bc092811f0ef6000c2b6831d035b052c3c2900e824b070456786e91076004c09284f52b2a14dc00f8519035a101490e8ac115ae0f8435684d5105d04960d6831d0026487400181c10bd617c42dd85d10f9200bc0a594b90f0a1dec4918927157a229c917812530fa401c5608ad7159e0f8435686e90a0a355c2cc857c838306b40098003157a0334372894915862b3c475802e835b004c90e8ac104fa07040d682c10ce209f456786e900062af4563871f081a1ab421c8ad6835b0704172827d159e1ba4383800308362afc7b6839901c2520c0718f911ec60e2c42c881903590706562827d159e1ba4009921d00060f740e08abf05020a0c4da890f245a29dc9208b94850729dc5f24281959e172c13e883b015e0f9caca87c90d4a10dca5f88331779070638383e7040e0b040e09499258a2f0484c427d819a0b6c56342798e7a0994066426b803201b497084a50cca4ee4965426585364e1c13283a6846f08dc00c4265a70e1c3c38a914e846f199403685d1259505f61c3836482eb05f4459801282cb209c11b816482af05d40ab425da01a056c78b42558cde007a129c75f2d1105e60bc84c1003d0926294801e846f05640af8e94846b50cc175846a83c3007c5bd905283b35114a1f82a683a311bc00f41c38386120a0e2c5d30031002e0cf819d13fe002c26b41c397ce5cfc965414d80060ea20a0c019027e174c2f78707028204fc9b7414183861e9400187d0827f14ec00c4129882e4e6400c40fd81fa0e241c2837317b103f617f98a081eb2adc55c40c78dbe60d41a3407780ee007a058c4bf060e007a04ec4bb05d2007a013d8f1003d00663488027018e02740f08027018e027407a80b10eb6595c07e80192dd2243c916832f07fe551c13e8401005d03d607e8019002a02c412e8775243a23342dc8278818f03f400c80b1002a07141bc83d701ea0334063825d0eea5774431922d080d031e01380fd016204a414084e1050609943aa80c68253009c07e8019016200540e283792b8a00bc1ff84e102071d5402040f58f3e1e9401380fd003202c400a81c506f21c1c3c1814d0eaa0ffc020802f03a2040c1f7876b01e9040e01385cb0f4a1c1c0a683f101fa00640588015038a0de41eb877502524a4411b827c81eb153cb2b85d5020610540a197490b2a16cc63e80a3815227f2020c5c72b11009e07e8019016200540e2837907ae094c09f83ff004e00bc46585c7014609740e88133019a254c3b882bf2b0e09243ad809d07ea204418f402781fa00641ff813f04a602c400a81c506f20f5c01387a50282010413285d500f607443b58133029a050c9e8404181fa00640588015038a0de41eb83ff027e009c0a0842910c648b491a804107ea1e7c129825d2caa490c19196172f4e1dac371828101860454bf280f504921cc40e0948b2031) (ReplayFast.packedGroup 6 0x2be457f8afb15ea0af406694eb161216e43548058829b1fe402cc69115ed014e1f88757000628dc0298b4705722c8a029c3f10eae000c90e92d7002605c451b8053005e048434981e3038e2c92029c3f10eae000c90e92d7002605c490d85d30312014c05a80bb146e05bca0981fd02d60b1402c80cd029a0ea475f87730caa3b9a0b5c17102d62c940a6892c80b30fc43ab8003243a4b5c0098171146e01640ff921b016a02ec0c4845907920f1c2e9805305722c8c0a681af07523afc10884c90245071e3fc8691141106be001897507521e140858ee6829b056c03b821312ea1a4c017405987e21d5c0ff800325ae03f402c80df82d60b140664059a5ae486c2e983f10312014c05d8757029a3afc65397012fa1014e36a8a2f0335013e3978542809b1a3c0148686806315cc7f74029809a135c316862b0c4e18a43408683005242fc0278031047a4b840e3840709c6037c176932d00a61c345a198ef31d648a43e7405389463c32018c62d09ae00a485f804d0c56189c31486810d0617d410381cb22e246648f190fd0062188c40d881300b20c6c7cd92b100a5016602684d70052189c0e591710c52478c31690bf040e18ac8cc80310c46206c40990fd0d0246dc02c9479226a164c0d741cb839600a40f4405380a6475a0f4c4d72269072e26b80290d02033438692b123ad06be147939323c1013e26b80290c561a0c027823d25c206ba0e3c50b225106be0f4919e809f00a402684d70d021a0c103804e81bf45748b2831f1db9013e31690bf0c5618a4309919f220245d401881cb1036204c31491eb0c4e479431690bf035e17d4309932d23d2192c34a805312d63e7c3a2831b23da46f4c9d8cd2808f03dc8aa402980521a040668047228a1c34958920080531a0c3408543005208f4026862d0c56189c314829301be013c34186810c52189c315862d009a00a411e85430526071c06fc019019a037c21a830f162e2b6c0d482468527006434186810a8603340238029047a013431586270c521ab4149992103f6037c9968f7b16650a4e133823d009f4cb416380f7009d091e49b802e809f57ec8a040478c4e18a48fc86830d02189c0268029047a011c0fd932d009303dc8fb404789ba189c02691790d02189c014823d0f9e011c8879151051e0a4c9c99208808f1a0c313862b0c5a00a411e85f5090a081c88791b123a24344270947880531a0c12392e1009a18b431586270c521a041038513008e03342a184e50fee1174227848d00521c3402791c2808f1a0c12392e1009a1a0410386290c4e18ac289862d0a2e00a4023804907c9145e06692b108bb3b4c78a870d1e2d00a622e84db02ce00a4857831f216500a6014881d0c45037e0fd80de889f113c89845139d4e412c18f9056848f013434086830bea091a27fc78f0199037e06f84e58152028427f44e1806223c226dcedf22be0c7c8b3448b863e472222ed1a7238a0c7c78c4435acce4e6c3dc87ce858f4cb43e787b9077e4a3a0fdc40f086a4cb494741c783f61f3a026c4e1091618ac0e382451dd61a0c34086270c5a136c22e918d040e42b401482c71036204c026932d231d122e26d86270c5609140e3848b1de61a0c34080cd0e1a4cb477a448b838e18ac31391a30d061a04313862b0c5a136c0e3845d040e42bc014826f18b20b1c8d2881b1026144a22ec23b21e608ec066870d265a43d20e3c68308ba0c7c26d823b048a18b43138681040e122c87c90b3038e206c409804d265a470a22ec4db048a18b43138613040e117475a8f010062145a22ec23b048a117428d8ec488bb21c426d862d0c4e1a04341861309ca1484018845c8a43091475d8521265a3af2290c70d0199146e10386810c5a091426d8059102651e42c9828f27263af401884db048a189c3408613040e4e4c7928517858e208443b845d09cb139400c4515a32a3c1c18f91b289c7138c8cc44a38946466a289d479051e4e4a234c4690031136e341862b0c52091426d845388a644c2288c57f29b91396269823b048a135c31686810d06081c2a190bf09ca099cb15881b102644d4289932d0a21144e9dc990e8a23144477d8ec317b63c32288c31f0946013487b44e589a6150c31586270c52139426e84d314ad142e768831f225d139626d84e3a36e0c7c785448b89163c52270c62b0c521a0c2fa89370901135e34084d70199137e2058c5089af1a0c19a824916e2189c315851927b6135a26dc937321d135e00c85190bd5135626a830706463bca26ad18d065e3c02260c3ab1e5512ee28385031eb912be4b493a108e317d4238800f25d112b625784ad065e0c9c77044afa2ba3b741a3916e895b3b6c182916089470c7c19791b889433c5c8eb8305065e0c8c8f891a527ea470a24fc95314c2497224ecf1506464702203c40723763c3c18f919c89371dc4aa394c70f2912663d8949e892f4d5c03c4495a3de47041928f1489273c54248d1a3068e47ba055c0ab0b65123e78a848da346122e18f91c089130cbc8d14407880e46441918ef6880f0cbc203436f86de52ca23ad1731dce0c8c8b44473874a18548bd44718bee119c268446fa3ea0c148ed432d8576055402541e99e220c7c8de4113824a006203fc07f091207a2063c9652cce285c2e993b925f61334273832d325a044c2de831b018d115627393a08433))) (q (ReplayFast.packedGroup 6 0xc8c89841b3887e524c4f18188817b02f474c41afa78e0bd20ccc16d2f75032690e80c8831f019c975415f8ee2018a054cc832082057c7ed40a18152028492941718492033209dc04b03660332084c2b70031040e04589030d0d022e3478029256d013e0e9804f01162d641d1808b16b2013c57380e982120062045c04f15ce565c009808b12ee2d2a045c0191fbe0b9441d803b0116153c2e883e7081a567c21d953d0f962bfc0748b15016a17ec53d8aaf0b1a01b403090888117013c57380192b2e004c2058381005e047c15d8b7902066482027c04f00062d62027c0190ba61a4459d804f005e022c5bc8171002649345a5836305a2063cbec813b165105c63488b3b033210540b88b4a8333022c5bc81958fca0062045c04f005e1a4459d80190ba60654009817116961054045419581b2013e3488b3b2b8a2d2c1b1819502e2004c96b804e832b57145a58691167600640c789c91651013e2a09889009d063e00c82d50c5e0334a758b1482e300643fc802f0a9e05c41df8a1b031505c641c9399032a62340c3416f850e012a05dc3810eb606940938041057602ec571404b813e012c04f8b1102de00ac017817103462b6cae28b0f00321a444208b0d1616112416a8b1f0f8a03320b8c09f16220e1c00c817115b6063c58f839d1271063e0b88adb013e2c441c3802b005e00640d588632bba218414a4171813e054c015802f0d220a220b7c02b029b04bc0174109873a601204fc02b005e027c58f814d018f0fa4ace8018813f0064015802f0ba2027c56d95c5282e2c3ca5780c30f96101406680c725b22c543618b16818f52bc3e5936f2b8a00040638542813f0064a578019081617443e580cd02de2c3c04f92d9162a2c5cad78108813f033412a800100324ee428c840b0b9e153c2e888d3098605c40a2818f0ed61b7ca268b170a864bbc04f84e91431063e00c93b90ba21efc490892324721f9c0848795162a1d5442e84e909ce333a0b8c51900321744c9593d108da1dac58b86e9299d05be2e794b5124248e400c93b902122c544b28894821334d4084414d803217441e583f7081e10442068b0b15b62c3c2e787730f7e153c2d984c303322c5a097d4af003100ae0978b1100560422097c109025e0534560412f825e2c7c1eb801902de0f0458783f50eae281456d416f90aa248caa4414d805606e209dc1150c9904be3ad802b16220dec097404b83722b02015c04b00562b02025c381027600640258b1f142e049c56d404b82760f7ca5d804a827700643aa875b32422c7a082c0190a76041400987cb028204ec372814d295e07020a6cb4d019e2c8a0a0c2db003104ee00c853b020a1f2c37294af031e0384009802f02963d52082c0190f960ada06bc40b01ad032e97080ca81d746048b1831922d5035e262837681974bd401340c58f9206e205ec80b1dbd02ee1fb96f0816f46ac2458f1c81574dd4014890480e3172c5264063872241c202cc0ab0461014e44582ea80475ecc37492a88017006400181b900464874001800b03124a5c0c580b708ee312c02c814d0ba64dbc98b853709ea13cc07585b30a72157c3dc85ed00a6504c035845280a7019c65a80268017008c0a685d3077e0f0c1e2939b2e4a067402980bd0a72002c3089817027603ac27681d9013a05044ec868e80a7174c1df83f527360f14011921d0006061c0b8936f0a6e14ec02980d70152139462592fb056a1a2c0d740538ba60efcb92883e8047008c96b80c480471a44011404f96e22de45338b28804705bc03180530026000c0118019009e2bfc57d8af706f201c43088af901760fc451b818915ea03cc15e80cd29d6051c58440bb98964e244ce40718006014c03180230032174c03880bb2b9e078a027c0af0006087c114804f01761302027c229043e18441d08a532fa24062011c0530026000c00c814d00460fc44ab80cb008b0e0c1b34023803205342e9806300a6000c9d897a931ce312c0828e9d1392267420b82f7041660e401180451d420a3c1db83eb038e3a8c38383071d4a013c39a82a91d564c2c60c821d1d3d018e00180192436174c08287ef00c605bc62580d7107d078e009804500ee2bcc5848aff15f62bdc1bc842a82df014c819405987960f1422c818880a7014c00c814d0ba6004c0018059189627244ce88d5082e0bdc06b8045076e05bc41f98390756136a0e3c6dd14ae150c26a84e282df108c1be8afa808b18641d5897f0dba033452b8045050501660298019020a05bc03181c72d46060c0a6801300060eac02c416f80320534009800327361d5c1d0816e820b174c082400b8ba602f429c84eb0c22039c09d94750015071e0b581c70397597400c41c78032061c0c583bf02e2131c0298619000632d400c818b077e174c3f78187098e05340298195017216b42a780d7035e12f40d3897f026e511436e80f71d620dfc8a741af90f6111a0b8c55d032905be88d81671da505ae9b78018829b053402e8a2f2e3e061a0a6c5d32826067402d83bf2e45016602c816702c63a4202ccecd02c23ef2029c01907e21d5c02c8003243a4b5c009817100a60ea488d405980a6487400192d700260fc43ab8af915f60db490d80b50176062422c8a3715ea2bfc1fb814d005e05bca0980c316021b0c53380cd29d62c22029c3f1243a000c51b875700a6) (q (ReplayFast.packedGroup 6 0x575c131422b8456001c53c4335866a033219dc04f019a147c5ad41bf83fa06fa193c1fd009a022c513431f809a022c5d1430f83a20bfc8df42f5a3e2475c19091c285e30bc48ca918906424682178c2f123660c648e942f1860e0c9c8df40a182e2153c0b6822a8033028400c40c5818a00620f3c1e700310bbe1b9801885db0dd400c41a7834e0062173c3dd003106060c0801885cb259400c41ab83560062069c0d300310b86220801885bb0bc400c42338466006216dca1700310b564608018859b346400c42bba8d6006215cc9df00310ade1b58018855f25fc00c429392ea0062147c9a100310a264468018850b1d5c00c42838dca0062102c20500310a064a8801884ff4b6400c426989f20062133d54d0031094e36f80188493313400c4247b27e006211ed925003108d6b3380188463594400c4215a9d60062109d4ed003108469d48018841b504c00c420ba7720062101d3ad003107fe929801883fb174400c41f38f8a00620e7c7cb003106263e4801882c317b400c414f8bd60062092c5e90031048e2f3801881df44ac1a38ed2819350fca2282aa816b2edc5f58b9d17aa49cc5ff40ad8ca64fbc2f286fe80d3194c157405ba0d6058478a4053803216bc2d585b10bda2684469843900b65a8c03480e30f3e1b740294069879616c42d785ab11a610e43d183d10f420a9c15692b105dd016e00c85ab0b6216bc2f688d30872268401b83d10f3e50dc142405381ee295c737404595821b1c564400d87e2062405a80ef07e20964006841310462a82006c019015a4b5c02983ab146e01a40779395001a080c022866325ae487402d8012816b03bc1f883cf0796032405a80b881df006496b8053015a00340fb8045074201b40348a37028d01a61f8818900320034073806d00d264aa073c0ff1541032612c83d3006e4be2056c019001a07cc0f881ef039e014c96b83f104b228dc30a83a50192078c07385ad0b5e0f4c15180ad0aae03bc2ac878b00b5039e00c800d07e207bc51b805303e2078c07387850ba24b5c091979d0b19048e00c800d03de1e142e8805303c64b5c1d28615039e16242f592d713da0492073d2d7074a18541f8979d0032016c2e8858e819300340f881cf07e209641e383cf0e46431202dc0c9005d003696b82c900324b5c0068053074a028c51b805b2e0e52bc0a5405b803207fc96b800d00a60e9430a80a307e2096451b805b02463afc09293c103a6039c0a78ad92c162be2073c019146e003496b814b278210840518ab325b6039c7ab854f04d207f202dc05300b61f3a0ffc01903fe4b5c0068053074a028c12780290c2a016c51b820b09560494258814b0ba2153c2c5939f126d082e00c92d7001a014c1d280a3049e07fc342805b275107fe00c92d7001a014c1d280a30c2a28dc862917f19460aac559812483fb006496b8a3700de0aac0a5934d0ba216ca0fac0db004d078e96b82c8808b011417340a38032028c51b83f103165e0415581eb03ea487402d800d00a64b5c0fe966d047e078a0fec019304e299439485f083eb00641f880a3001a014c96b8a3707425c8c03081e283d701845f341e988121c6c06641e38c2a051a051c019001a028c96b85d1218a00d42a7858d13da4ee2051c01925ae0fc451b89732e31016e00c800d25ae28dc02d80a32e32039c93840a38032078c2e8821525ae028c170993508b5028e00c992b095211e405141e380324b5c02983a50c2a23640098a37005e02760a587850191016e00c805b25ae003402983a50c2a236451b809d028d05c6c958018828f00bc0a587850729027600c85d10f3e4b5c36f992b059a003c92a405b80324b5c0068053074a236400994eb146e099c02d809d27ea118c252824f11ba3abc9dc83a50c2a00bc0a587850f0e051c8bb864521d5027600c805b25ae003402983a50c2a23640098a3704ce027431e85f50cae198423c824f005e052c0a3c16512de45dc19d87710c363fec77390eb024207aa064c77107723fea04ec01900b64b5c0068053074a185446c8013146e0274051c47b003217443cf86d30a9e094ca0d85b3005a133c05c409da5ae052c092405b80324b5c0068053074a185446c94eb00b6028c6a3809c8147006402d92d7074a1854a758657013b150c256405b87e2595c11a400d819200342a6820d00321f340e7854d301a23641f894eb0f3e09642098971014607649e3835b028e06ec00c94eb07e2016c0fa809d031606242a1827f0502297a0a3c2410ca626ca04ec09d097e08d2006c0c92b9e4b5c006927101930fc40648188826f05c40274027897a009a05ec2a9026e0a9a054c0a9017903260649657028d074e12c95012525071e4ed8018814700642e880a2828f4b5c006c05307560032092c0a91dbd003600c83f1031602d412c841312e20aa4153800d06b60d5416e85fd00ce0bc4a23405380320fc412c8fdf081e1b94950921d2b3e014c53b812530164ac4a258cb905090496029883b016a292c7ef405380324a841b0840f2b3e3f7c079921d25ae049451b804f028e014c5aa89771689014e00c8a371fbe03cc207959f25420d8490e804f028e1b94066883b015e071c59a951d1242014c59e41c78032487402785b91fbe03cc95083610dca033441d80af1a6a245c44782eb2a2a2d320a3caf115c2051c56f41c19da6) (ReplayFast.packedGroup 6 0x4c467807b0d2200340828083267e0bdc9c481832f52014c9ca80a913ea0e82082c083084a061c28e8156819f041439583550872025c03d813f019e60cc17b81cd0019033e03d83550872025c39380cf03e210fc0c540cf86aa10e4067410580f60d5421c872701af0aac02f80cfa84a0cba059c771078101ee1aa813f00261464027807b016604140d18b2501ae2d6a059cadd027e013c5748355002602cc57194d9124224a491c886d070e1f6c56d821515e260bc53740b395d20d54067801280f704fc1aa801300f62b7457480b315c6033e0e792bf07ce026421d8adf06c2103457082d10ade0532059c07b15d22b7409f804f06aa004c1fd94d909b224844948adb247221b410a8cf9089a2bc456c8adf0b720f6c20e80b32dd101ee09f804f020a05a406785cf06aa004c02583872eb20f6403d839b005e1dac08a8468819f033c10a9617246a218c09f83550026255455240cf842a041409f804f06aa004c44c81690b7222640d588cd019e1eb20b4c519164a05a45ad42af8a9e0c9c0b740bb88720d5405d801305764c9205dc17d055e131c90d8293005e10e40a782bb264a015605d804b0796013c0d1841f00a90abe0e282ae879706940d1849e87935794afa8780878f08dc965806b06bd0ede39c80b687431e143b883a0873b073c39f4369a7b6053a14cc29910e50b7e0b682df01610d5608481cf03710cee3c2865b0f021d3c1aa41ab96b62e040d183db070e57740d588628653073c13342d58d222cf213bcc43108a214c67782d51a1106f613b839d15d20ca40098519037a09dc1ce8ae90652004c1b4851903460cec0c48384873b14640b5427784ee013a1b4c519073a013c13b8369076e310428c83c7037b082c0de43b786d20f1c02782770a322e0457485b907920cec1db820b005d0f265d989bb12350da628c800306d10f1e1e380030a320da41e3c04f04ee1464194801317022ba42dc820b005e0edc0d18b5a876f4afc2878b3c873b0c8c00943698f9e0812194c5190647082c06c42c7866a2b3a14cc5510e8e159a023c13f243a57ec023422b838a268a0fdcd1b1a3a1ab4650419b8336067420b976882df05e414d8027126e153c0fe88d309961334275816f08fe015c41d8179027e1f3c097416f8172506a010c4cb099a00b423f80208127153c0fe8ca51836024a0a8c1510095034626f8ad88137038c9e38368810700fc1ce4007800e020c04d832323a9001e0038083093a46da04dc007010612747854083800e1254003848f010604fc04d4083a79e47dc85d854301ee139c8fe812311a6020c02686590ab60b1a041c04d0cb21a3c3f581fb00960904041409ba1764bd4041816e800f001c2288493000e026c06891d48137026c32b87390099034622884891e29026e097990e80fb099cc874007800e47bc03e80d1000e026cc8782e709ce082a03ec007235a195c06883b7053201f2068c007013601f406891ad04560a6624491988457150c39c91b081a308ac467409b9cd238d4315832880fb001c7798f1f0c56195c03e962f08d501f632b8d4d321e4b8418d81fd1d923a3c17384e709da3c2c0928e852c364fec04d8f25040e4d3a003c0071e2901ce2c2801f0cc2537425792e9000a109200fc4e70a21001e1e3800700e6007c18291d501a207f472e8299095e01f214cc30523aa04fc1b240d1890e4414322948f119e1d84a2d900b09e63e8c8fb8f470532026c068407d80b63f3a003c3050cd24754003848712c2121c882948f29ba233c3b0900b23f613cc7d1801d092e3d1a003c30523aa39740fe854f0b66139c238846b000e001403e43c78cd212421e0c3ef238d0ede09f804c86ef3b3c780826f1d690c861908f428203052c08083a484c3104c13041ed8f9e5e941d541c186ee4cfc05841b1838244d208ed1db1e3a0c8c8e441198ea600b208bceb7064642ca068c0d1022e046435a40d183621f7c3ec882b0ffe07b408e80d0874f017ca42439d8086061a1cac65700990d1e78e91f5068e46aa126c1fd04990e461ff8c50865f5c540c340e781ce431205dcb6301762cda166d0c524e21b7209bc391072a04dc1978627256e01342a186570ff60b340b6832702d600bc204948924e10cbe1ce83950a860cba1cec3950722150c178439587221cdc399832f05e10e4697a863127fe2cfc1c88395073a06242198c550db90e7659f83950a860e721d1d13d1da60c9489843a19e3647cc19291c6873b2cfc1ca8211059a12621cac7370e660df21c8d49d167e05d21c1c60926710236046916681df03bc89e437f9ffe3ff418c900886fb0cbc05843219e7e0c847a2437586660db41ba802e86ef233c000822b8a9e07f42d9847108d625a4002822a86eb0dcc0b643338666013a1b9c1fd19750db60e891b2860f140427d87330b5204920b6c51502da3bbc1838efc865f082c46782d8832b072c20a81950f9d05b628a8323065e4622050c2bd15b902368bb831922bd02260fe8199011a05b40448289051d02260b68199011a022423583a701410a3e105812f0a9e150c273828e82db06641b6808d03fa153c2b2816d13dd0db62a7856502da05c20ccc36d03fa082c2a78c1b194a15940cc809286db07f41058c1b11010dae01c80610952024a1b3d3870e1e1c2c8f743639f923f1418c8fcc80eb01d443a97a084c7)))) (q (q (ReplayFast.packedGroup 6 0xc647e9407582260b2421b403d81960744017403783a2032a016c75b24be52ac4d34015821a0fb43d08a8d069a03c418984ef0e91004601e8037040e1a3c0088015005a02c401384e7000201d456782e7061e00ba03ac037019a0d2c01680771e2500de01e8011005a01ec0588207002a00dc07781b1027e1ccc329816d019648740f2807481df01ec05893f902d900de01e8037040e03bc0fe868f039e08c2077c02d002a0044089807701de032c214802e81df3f8c01bc02d0022009c05884f109e60a6c03d80ef0fd6033401b83a281df00b400880b1053601ec00a80ef019a13fc1a580e323e103be016801101620a6c03b82ff1e2501d60038207008a01dc025826f06ee42fc2818ebc807b00b400881c68063445c0189124805b081c00a809708be00f4103801500ea025c0168011096d037690e8c4a815b10241b885050ee2471a016c07500d200b2049c4f704c900f61038015012e004403a803d08be12da01ec0dd007a081c00a806900ea02b4049941101bf00bc07b844a81bb081c00a806900ea189c1b4402d8cf219fc016409383fa081c00a8075029d01fe1ad8fa7126a06ba01ec07f0072081c0088015007a01d404b8fe1011e5d4c23082ab00ba06dc105802f0126037422b4093855600bc04980dd84c25b72049c1e9053d01fe03f8011040e005403a803d096d01fe1038015012d00f603a8069007901d614d809680d312d404b403d80d200f403a82ab0392196420981a080eb1b5428084fb0b5209fc09287330d1d01a631393db0a021b54b8f805f055601a49ba812480d319fc034403d836e01a200ac01505360c8a010c1a5029d005600a82070042498c46e402180220d54103868f02ae009a00ac01506450066155841305520f3412f928913b9005600a8355040e0a6c3474015802200540ab80b109e6009a00ac01102ae009c05884f10536565c1aa820707460a1c09d40118022117c008801503fe0a6c15d4015802a004414d84d3040e0064010870706aa00f425486d504fe0b9404a82371a7a01d413a820f0442435a01ec01900220a6c019c45f02f10086008829b003200540198021031d00ce103829b095200cc0ab8330806f0b0402540198022129c32b829b040e0064016c02d0bca1af43444021846e09fa00cc4a70536189c9ed827e802b081c00c801100420054103887d0c7259ca00cc2070022008400a829b003217d401b817928f65cecbe54037840600f466e4019840e004414d8019005a18cc1b440218536195c253862d005a006626581db0bc9005601080110536081c01b80610952617c1aa819902d651140f5801501be0aac00c80dc806f004414d817904d63afa010c0112b2e081c13f82371d7e0184c2f4011840e4b84010807f31463afc049820700fe628c01b8021002205bc002944d033a03bc0c1419d80f60e72077c005289a120c97098632ed223840ce80ee83075134acb92e1046a19747439483019a01dc1a580f71e4105be90e820700fe024c0eb83091fbd024e103807f31460084008809301b6060a049c07f0042004410398a302dd01fe010807f25c2081c049989e833b081c049817900f607f49708247046a0b6c2c0831b056a16cc00384eb131609c404f418382f201ec06f80ee80ff4b84a04989e8043081c32b868d0c5a200497090888023081c9fd801109e24b84103836b03050046008827900f628ec066401188ce5134002801128b607f4970820706d601fc01092fa831f063c06640df840e037a0c1d8c1030644f20c7c2271d621f5c38d8296830b0614c7d90930446089476a4185830a3acc849822d214906160c28ee104423b320c2c21f2f9905b625c816c83073b4c1829134802b081c0bc8015011223249864175ab2e06e20abc08901b105362fc979e819f1f3c0b040cb86aa2b3c067807b040a0d54065832907ce10ec206814b0f0a0b4c01783b52025032e5ad83ff070e033c03d820506aa099c01780410eaa55fc065413f80f60e12067c0cf029a04fc0ab82d502d31d6c1ef832c82af0d54567414d83e62e02067c1f306aa033c095814d17fe34ccbac8276829b033c1ed8355027e10bc422869117a904fe017812b80f6082a067c1cf16b5032e56781ab15d102de16b8184814f150c03dc07b027e10e41aa800b0006020c0e58739014e0c2c05381c5082a57140ce948f0682009c97a824a814f0944065824e810708cc01a8947326a0832029c3c500a501ee03d8439014e020c97080b7031e0aaa05bc13f0872513400793188107029c04180cf004e1ce417040a7814e020c067807b087202dc2a7855f047a1ce40fa40b78256053400780a70106033c21c85a703fa048c2b18157321e02da0abc0270902044447685bc8257020c0678439025605340fe8123090602da0a6c43911a504ae21c854f09060edc01340a780f6033c041812b029a0d5409f850902ae03749a49755014e104c154834102e9055e095807b019e020c0a68509027e10e4155865d07c2009a0a6c4390e5e1be42d280268257033c09f8156820b4b3c15695cb07865e4a054d23b273a094a041c0cf00f604fc21c835501061a44235800d0bee04142ae80a903fa09340959317031504ae1e283bf027e0bdc0f385b3151e0ab2054c0cf005e02a421c813f010650cc003807b0d22003497a812b009502a621c8355027e) (q (ReplayFast.packedGroup 6 0x5c6314045a2da06f490e803f834a07140d18ae902662b6a01ac0cd038a0384071878f290608647c440218ee2006e00d808d0219006eacb81ac8017006c141800a802b5f04448400b8036002c03e80208017032c00a800b06660d5404b807b07ea0fb401a837d25da0dd41b682d7015200ba01ac01500160d5404b80350035008600a86a3004100d6002807b06fa07040b682d925c2019c0fe8941024900861aa800b012e0054065807b06fa4bb41ba82df016d002e0058293011d002e00d8021006a002c1499445259a2f9c1f140358016008400d835500d611f4036847b0192023c209833b05f1002e010801500360d541d48413001601b423d82f70179002e1aa83a907560fb400d8021002a002c1498413006a2a243048149272a0d041538017031a09640604021827e0a4c1aa80150026002c00d807b00d200840b680b108261ccc396809d08ca00fc0fb806f301660e4045403f8036002c00a82930042104c03d806901621cb404e873302da0d5400980a7020a05949a4803f0089029e1aa80150026006c05c811101fe097c0068625011502761aa8a890c1214249ca8104811f00bc1aa80150026002c1d480fd013901a600583552ece0a4c00d8021082601a439682ad2c960f0cb91406980160a4c01083552ece005400d807b18123f84047800f087e10b4b53402186aa0082022d3b3075500ce55f8ad903462bea00ac12b0029007e03d814e802b006c21082b9001601ec1aa802f027e01140088601002a007c39680c9038e5f04034964b0a720c1a00ac07b0036005401980db016101161aa8044802b00bc00d84210572002c1aa8015008b011455f8ad90fc62bea022d8ab008a2bec4688b08802b002c1aa97c111225d9c017801b0842032c03d80110bf21804a3d8095014e62ac022821d0442082408f804b1fee3fac8018f4f057e09bc1d483ab0686511428281a5002a472a053c00b06aa5d9c04b80cb00f65144b5484a91fc2424c69e8d3f0a0a4364107913281333dcc85f4021875203f40a3401b801601ec0a7801b00f60e140e780cb01c20264396802101e2626c20581f306aa07f401780a70026590491a8863154a24e40d240a780f60e140e780cb01c20264396802101ba03c200dc07b070a073c06580e101321cb401080f10e660d54053828927b601a49fd801b09764cdc1148eac804301ec1c280990e5a073c1aa802101d61a44370402180f60e140e783553136312c01082c881d703841aa8103045e3e0204cc0990211029e1aa8013039e0e241804099814e03ac1aa801300f60e140e7989b0042626c20590c5029e03cc0fe802f01320e24c3c402180f60e140e781a3004104261aa80a7002601ec1c281cf0d220eac174911a81d701ec0a7807b070a073c6258355002607f401780eb27aa511c48f869105d20f2a075c07b070a073c625835500260384081869107560ba47c040a780f60e140e780e10512029c07586cf18963e14081c0cb00f644d4283914081e340c47ad8507206d03ae03d838505121cf4053c1cf019601ec1aa93d5002223ec55f804b15b22bec1cf8af481335d64c4d8d111815022e1aa93b307561864174815080fb1a4400640778246017a03ac1c500e901ce06682c7270d00fe01f89c080c3150c1be405d898a282a01ac41325964b340ec83cd13b900a607192b30826293a00ec01d02ae00741c28029006a0174808907500c20834c9a81c503350186393807280bb01ec1b2403580520e1401c801d2022054c04b807d00f208e401a8153012e081c03d805d14420184b8a807720ea40b481e902520fe18fc797407782aa3f4c7df8fd70e22033202ec1e102aa01dc7e54035806a27b41b9805c80fb054c014838500720074808807d006a27b4075815d03c101f6045901080530074808802900fa054c04b82450117022c0ac815d1f75022e1a4904480fb0e1403d801d02ae025c122807c805300740ab8029012e09141c2807b00fb02641648437228900a600e8157012e09140148243006a0e144f69935074e01ec01c9011041a026403e8103156d01f604c904522d643b48b1912721563e4c066995703220b0c571403980720e1203cc157047e025a01cc109003a00e4c9a8091012e01ec10984f31076062c1df83c32c52038c023407383aa3eb200fc207002217e4346401d803a047403e846f1e390076000901101160d1c00f8f1d23ea0c948e48073240a029c27384f325c23d24885821b003a20ac1ae80791f560b9c3b040739e3a0c948e4800100e5007e0458347131a15841a3807b00023c7490191f5064a47242a1801f0655022e078807b022600bc05a808b2409044e03d831e821b565c08940f180f60e548e440ef8afe4b3205ac573202102ce4a19068814701ac9ca408d877200ba03ac4f308aa061a02fc02f00ba084c27884f300be0334164802f00ba1a44aad93a5016a07448e881d1217a3d041398ac080bf41ccaad921d239247f40e881fb03462ba202ec02f001305cc004844705e201ec06c80748013017c013815301de025c046836302aa0dfc02e809100120bec1b1815302aa0dfc077808d071e0e4cc2c80b280bf009c22382f100f6055ca128947012e017c051802f01060dfc08f80cd077229dc57180a1058610b456d40a382ae01ec08984370432004c94180a281df058c1b140779f8e) (ReplayFast.packedGroup 6 0xd4838401d801207f401780352eb2009c01a80330052001c004840b000a16ec06696551592249c494922f10da064c35f8115003a07bc55f4035801207f40178019059210dc0d289530f2100ce004803183fa00bc0e2948300325d62013c00900525c3c0038009081600140fe802f2d0a065c00c8115006a0b2421b801d03de1a443708f80803b07f403f4007800a07f401781c501c24d24c318a89003a00cc1519445054a0a843128007004e0d647b7945703a61b8409d8030800f07f40618009005e5cb400281c501c200cc152800700f6618c9a482a10546189403281fd288a007400485a90032004c21893b3264a18540488474806700740fe81c51512030c0048005005e0d6c019801908625954493922f30fa2b1a019c1fd018600ae004840b005e22a4b0b402783fa030c004802f2e5a00240fe81c5019a00645679333072d00760fe81c51512618c07080050f0a0ecc209801d00563e9c49a972707fa1954013980d03be0eb4bc0818a804f07f40028785038a2a24070802b1f4e0ff432a84132e4e0ecc3b5986301860024ba981dd1d5e009a015c00503fa1e140e280e11512007400383b30ed6618c061800903f207bc0fb8fe12bfe08040c280278066538200ec1c501c207f43c28413054a0cea00cc1a30349005e00581ef082607f40e2945706ae2a2451c4009800a07f401781c5034a2af41ff838700821d5400b957f0012033482081230089005e1ff838700822bc43ad8a6e801307ccabf4007801607f40e295b5137a2a241de400583fa00bc2d485a7000a329414680070012005c00580cb0d0a021c11f8019152a070c39e806701ce1a441d2801d279602ec4f3802a803b07f40d993d5288e02b200cc007000a07f40e285a700325224bc680668033001c00280170016021c2d480190aa614e40d34019800a005c003800900260e14005808706c207f401781c503e6039c34880190792015409a401983fa169c07c82ef2596158c300830d01a9005e0048007000a169c652828d0b520e1410880fb002e07b4bd28087048a0e94033821103fa03341fa81bb0136099200bc5a70b5200241c28007042203ec0de800503fa00bc0e285ab069e1ecc2b18567095252242048785067e0ce49cb82f70515002600380050b4e32941b0807b02460a6c25982ed0026158c21e82b1010e41cc06680ff025a00fa003c00503fa0714a3e940900b600140fe9409005e51f400481c50e4e0e0c03c85a7194a0a3404a8401070a1a441d280070422032c01e8019243a005c39493ff05ea035c190850706222c2c136810280330ccc1b64017a43a012c8e0826f2261001e0fe81f324e20fd426380cd0136024c5004005802e0014091801d000a048c00b8018800b0014003801702f2009c22f801300c600a60fe810a804f07f4017815f016207f42408761005e0714013800b0a4e520c37a4027816207f4a2d8179042201cc9ff84c6800b001c00b81fd0b5616a42d3878507660d0c19f8339004e02c40bc80ef29ba1984497800f000a117c9f280130ace00a4005838f001616ac01b870519f900de065800b04ba00dc05d9459042e1cf201bd05f0a0e3d82014c1fd016219849f293c7016207f42d5821101920a2a013c1fd0b4e009ca6e8661094a4f942b1402783fa01ec0918007002e071402f8019853601a40094007802e07f42d3800700f6009c00c932f0caa33942b1402780f612ac1ca4019824607f4036802e800f0c2c0fe802714fe00bc00b8007081205b431581c501c200a41c581bd038e013499680188053104c2d5800b047626041af83cd062d001e0fe802714fe05b40e280e1002e00bc3c282990caa0c741a190b90f021d0c014800b0d0a00dc10381b105ae108401c87330e5a001c021804b04de045a021d0bf237243dc31080e4805307f432a87810c0e1e141a1932f0c564f1c95b980b08be1b6c0de8a5f0f9e476a013c66906c207f401785a7004e1e141d9932f0686158c01493c7256e0aac22f81bd05220e44592402983fa009c14c85a7265e158c02187850686005c005868529ba0b5c03780ff0235009e00b81fd005e0714014810107520e9411d806b004e4fd4023406b8b4e158c5fc8564808f07f4017840900de06f429c93b2805307f401780170052169c023839527ea158c03585a904d20d3c1244047881205b40de862b08be0e2c99684a1213e03da014c1fd0016009e065867b0d0a1204056401783fa0714304814b067a0cdc1a28017008e009c014812302da4cfc03b807d8d0a002a03bc1fd005e01ae0de877123b100a60fe81c51512005c0a58345004e0d042d3838500f6150c25885630c5200a415581fd01bd009e0e281fd02960cf419b8345002e009c023c1fd0cae0f1a013c017038a07f40a583411512071c0fe802f0b52009c09180ab008e002c06587330482026427e8007036202fc137802a808f02ac09182ab01ee1282013c38500f64cb41558046802f07f40e28017004e117ca4780b100b701ec03b4017838a07f4304805b024602c4035895d272a005a02dc027038a07f40a5834500b60d4a013c1fd038a169c2b280a3004d016e009856100fa02c403d927100b501f60fe81c50c1218d423584a5070901a6034907280db472405a920480b743141668a5700b63f52034d01102b63c72033c1fd038a1824a448891002f))) (q (ReplayFast.packedGroup 6 0x153c008801f0b161dfc32a8017001e2b84222801a802f0014008854f00020b8c00f858b0efe005a00fc00b08f2195c00dc37300c1005e0058009019a00044df890f245a5ecc5a64011825e002c20d87cf0016153c00082e300220dcc19380608023001420d812f00221e7c2a7800107ea16cc00b87b900ae098cae793852d4e2a845578a2c802f002c2a7869b2bb60d3c08c401180121114570800f80020b8c00981a3001203a44308b34801300440178017001e00242a784450016033412a8327004247d2007c41b002200bc00b801b063a0b8c430800d08320fcc2a7879f0002007c303875f26f600142d9825b09a201643a8800f25b900860058001019a095409b832723dd007e2a78861003b001400683f30f3e000412d802524e1006e002800b00020b8c009838708360044017854f002e1e7c004831d10c216cc1d291790d36576c36d40098d4a0024bd280178016001420d80ce8013002c00082e30026002402780cd0d56106c00b87cf03962bc200bc00b0002006c02780cd0d5e012c35283f30f721d54006800b019a106c008802f063a0b8c1d2800100260e1c2a78027088a002c3b9800105c6004c00483f9070e033456f801701422a640aa805080371dcc00580cd10aa219c49183f9003e006c00e8084803f002c00082e30026033442a885111fe248c1fc83870eaa1e5c38487bc8037002c00082e30026033442a88671246013c35586a5002200bc1fc83870036109c00ec70d0f79006e1ea87b911e62d12008c00b00020b8c0098011019900662cb9796802304841fc838705e6600c62885c72a8e004434985a30a960eec1d781b50cd619b400c8925057a1c4438b98910d2e17ca00bc00b019a2b74050870124b5001e00580f701c647fa000c0050016000420d80cf00160014066801b0dd21e7c00b8001083609fc90b801f000e030c094819f01c6105455b81330096251400e400780160cd41ff8007004200bc26182e6803f002c0028335019a5ecc49288f90dd2106c12a839900461c7456182c5086e1a9437e82590c9a04a44378abf07e603b200dc00b000a1e7c0668001002e09fc0b0825500360314567401b800a002c0a7827f07fe054c1c38c51010601d4157802e802f002c00080cd002e1a4400f801b07b2228457480d31679007e000921d003d006e0058029001a03dc00d83790c062b7a014c29515b6034c58640178d22005c0f18028802f036408380168053002c00080cd159e2b040408ac4803f002c06681a315d204e456d83790265006e00580cd0036173c65b929107ae2c8200dcae915be0f5c4be400783a25ecc37489250fd20b2a000c00504fe002c003801b000200bc3b885c7019a2d6c37492a30352248c4928ae3114e1fa41158115003d000617280050016001c00d80cf000a082c00083f50a9e16cc275818a8037001400580cd003600bc086827f05020954913802b000600a2015c00b019a095420581a909362b445c04029805e1dc45788adf02d21d6c059906e8037006c08640278016095419391768037002c20680cd05ca095495d800b05ca565c1c99491012e41a4789815b201204f40a28992800f006c00180068043002c19a8990800f0014005801b019a2d1c013802903962d6c92c85cb1246249445392470fd20084326820d000e2c94061836110121f3c588825510064a32010c00b019a1ba42e5811502620084017402980162d1c5648029005e009c1478373055d00a63fc82fc804f001413f401ba43a006a010c77b003f002c19a81d10a1a15f200dc005001605d4066804b003e2b8c5748ae10302006c92c86e915e20b9449286ad066a095433b401f800a007c0c08ac9168e1dcc20182fc803f0014005801f0536082c092801b0f9d007e000801f1076006c002885d0415007e0058005019d006e085801a803b054c2394019880a0dba00bc08902ed005620583ff15c5004613d95488017001400f40098346582a002c0050016033400495971fbe20ec01d8027002a03dc13e867100320624091801123a60cc41b384f70379004600e8017001600140a6838d062a0044bb981bd053a475200cc01d000a528c00b4015803a00141f38017081a10ec013800b019a002400e8005038a048c8eb81bd243a027c00a836122820b0438d80d0802b002c004801903fa00140869597038a0c0c8bd80150041009e00283e71fbe007400b800b001200640fe810d038a0e4cbf680f7060645eca44802182ce3c5a005c01d000a002c15b8016801300141f380e3081e4acc00e80172fda0024006809f003a0064002810d018e10ec0918021161205a457b4021819a004416081bd226900760fe802e803307f401781fd000a071401080190282001200cc005021a5d6406681fd038a2ba437487711515005e00281fd038a0082004d227000b07f406c8004800f055c0bd400583fa00bc2dd8005001200740058027034a00a400380130ee25524493922f002e064415c8ad70d222b141bd8998802f102cb868443158d001e0148009003a001c205800503fa00bc0e2811f003259049178927002e052c3c280f50ee23fea014c0090062009a00bc00b0b7656d4b068016804f00740038009000a07f401780270032004c15c80cb03fa00a403e81d1321e3e5a014c1fd25fe3e3c34883b0804f07f4015401d83fa00743c2802f0ee2) (q (ReplayFast.packedGroup 4 0x2484599840f05ee00341e9809f14ae0b3c4848070801f002c00080072b2e004c02780cd0d5616e4001883b257e02bc007802f005a2b7c59e9507298a0baa007c0050016001c7ef810f00024afc41d814f00a600240c481bf0a9e16cc98b8aa9001a0122004c00502c1001e0058005001200bc0008007009e03345ad86e90b961a440078b630f3e004449287e900ba2a1c23680c3098e573c1fa82570a9e0b74105825302e216cc02c80a5262e0d44303801c8023002c0028009005e001c06692af24b20fdc00a95c3168d003e0058005000e1a4459b8b5b0b9603343748009005e000402786ab0b7234d41ef890f30ee355c9168b2515c649643268143168d0026005800700122d8c000817500261dc402780cd098e0fd40578691166e05f43fc8b47050a2b8c08f9507024e248449187551116229c3dc86a516b600644744009800e00040ba8013009e16e401682fc800f002c002841b019e002c00081bd05c6004c004802f070e033420d800f000e4f1c1ff88bd0082171caa38755124e24a4917886d31f2183c02583f30f721a94b1c819505662b62003c00f001200bc005879f00020b8c0098387019a0ffc3b89547000e24a4436860f009649bc006400f80020b8c0098009005e0e1c20d87710f0a0c2c8be4009800a002c00482e30002) (ReplayFast.packedGroup 1 0x50016001c0048189001e2e040a780530002565c009804f019a000c7ef83e7257e2d1457880f3070205fc20592410e96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39648 : (runProg 6 (evenMask 217) (s39648,get4 s39648 0) p39648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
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
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h63 h64 h72 h78 h80 h88 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,(R (R Z7370 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z985,Z4330,(R (R (R Z7829 u44 44) u64 64) u108 108),Z985⟩,⟨(R u29 Z1564 29),Z5043,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z6460 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3651,(R (R Z7487 u64 64) u80 80),(R Z167 u8 8)⟩,⟨Z1141,(R Z4560 u103 103),Z1141,Z1141⟩,⟨(R Z1812 u103 103),Z5388,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2667,Z6718,Z2667,Z2667⟩⟩,⟨⟨(R u106 Z495 106),Z3859,(R Z7611 u64 64),(R u106 Z495 106)⟩,⟨Z1342,(R (R (R Z4791 u8 8) u72 72) u103 103),Z1342,Z1342⟩,⟨(R Z1976 u110 110),(R Z5672 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6851,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4036 u8 8) u72 72),(R Z7722 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1429 60),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2230,Z6132,Z2230,Z2230⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7107 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R Z7407 u80 80),(R u65 Z34 65)⟩,⟨Z1002,Z4386,Z1002,Z1002⟩,⟨Z1620,Z5224,Z1620,Z1620⟩,⟨(R u49 Z2529 49),Z6520,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3706,Z7513,(R u65 Z221 65)⟩,⟨Z1186,(R Z4627 u103 103),Z1186,Z1186⟩,⟨(R Z1839 u44 44),(R Z5456 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2726 113),(R Z6783 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z522,Z3882,(R Z7639 u88 88),Z522⟩,⟨Z1369,(R (R Z4813 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2035,Z5757,Z2035,Z2035⟩,⟨(R Z2864 u64 64),Z6870,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z776 u77 77),Z4087,(R (R Z7748 u44 44) u108 108),(R Z776 u77 77)⟩,⟨Z1460,Z4935,Z1460,Z1460⟩,⟨(R u45 Z2305 45),Z6224,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7152 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R (R (R Z7437 u44 44) u80 80) u108 108),(R u65 Z69 65)⟩,⟨Z1030,Z4450,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5288 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3762,(R (R Z7546 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1214,(R (R Z4736 u8 8) u72 72),Z1214,Z1214⟩,⟨(R Z1870 u108 108),(R Z5534 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2768,Z6807,Z2768,Z2768⟩⟩,⟨⟨Z556,(R (R Z3993 u8 8) u72 72),(R (R (R Z7669 u44 44) u88 88) u108 108),Z556⟩,⟨Z1394,(R (R Z4833 u8 8) u72 72),Z1394,Z1394⟩,⟨(R (R Z2078 u72 72) u103 103),Z5988,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2892 u88 88),(R Z7008 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z894,Z4203,(R (R Z7777 u44 44) u108 108),Z894⟩,⟨(R u93 Z1485 93),Z4969,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6320 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7241 u44 44) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R Z7462 u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z4519,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,Z5334,Z1750,Z1750⟩,⟨(R u113 Z2615 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3811,(R Z7575 u88 88),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z4772 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1948,Z5598,Z1948,Z1948⟩,⟨Z2786,Z6833,Z2786,Z2786⟩⟩,⟨⟨Z576,(R (R Z4014 u8 8) u72 72),Z7691,Z576⟩,⟨Z1413,(R (R Z4855 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u106 Z2182 106),Z6060,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2979,(R (R (R Z7075 u44 44) u80 80) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z936,Z4246,Z7808,Z936⟩,⟨(R u29 Z1509 29),Z4996,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2459 u64 64),Z6392,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3327,Z7309,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R (R Z7377 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z990,(R Z4339 u103 103),(R Z7845 u64 64),Z990⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5194,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),(R Z6476 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z3671,(R (R Z7494 u44 44) u108 108),Z181⟩,⟨(R Z1145 u88 88),Z4576,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1817 u103 103),Z5420,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2676 u124 124),(R Z6736 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u106 Z500 106),Z3864,(R (R Z7616 u44 44) u108 108),(R u106 Z500 106)⟩,⟨Z1347,(R (R Z4797 u8 8) u72 72),Z1347,Z1347⟩,⟨Z1993,(R Z5685 u103 103),Z1993,Z1993⟩,⟨Z2841,Z6857,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4054,(R (R Z7734 u44 44) u108 108),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u60 Z1433 60),(R (R Z4894 u8 8) u72 72),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2235,Z6148,Z2235,Z2235⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7114 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R Z7415 u80 80),(R u1 Z38 1)⟩,⟨Z1006,Z4406,Z1006,Z1006⟩,⟨(R Z1629 u64 64),Z5238,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2550 113),(R Z6532 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3721,Z7520,(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R Z4636 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1848,Z5471,Z1848,Z1848⟩,⟨Z2742,(R Z6787 u80 80),Z2742,Z2742⟩⟩,⟨⟨Z541,Z3886,(R Z7644 u88 88),Z541⟩,⟨Z1380,(R (R Z4817 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2042,Z5777,Z2042,Z2042⟩,⟨Z2868,(R (R Z6934 u80 80) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z796,Z4103,(R (R Z7752 u44 44) u108 108),Z796⟩,⟨(R Z1464 u124 124),Z4942,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2319 109),(R Z6248 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7156 u44 44) u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R Z7445 u80 80),(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),Z4456,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5314,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6592,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z316,Z3767,(R (R Z7550 u44 44) u108 108),Z316⟩,⟨(R Z1224 u8 8),(R (R Z4740 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1894,Z5547,Z1894,Z1894⟩,⟨Z2773,Z6813,Z2773,Z2773⟩⟩,⟨⟨Z560,(R (R Z3998 u8 8) u72 72),(R Z7674 u88 88),Z560⟩,⟨Z1401,(R (R Z4839 u8 8) u72 72),Z1401,Z1401⟩,⟨(R Z2082 u72 72),(R (R Z6004 u44 44) u108 108),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2927 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z906,Z4211,(R (R (R Z7781 u44 44) u64 64) u108 108),Z906⟩,⟨(R u93 Z1490 93),Z4974,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R Z6336 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3306,(R (R Z7258 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R (R (R Z7468 u44 44) u80 80) u108 108),(R u65 Z128 65)⟩,⟨Z1096,Z4530,Z1096,Z1096⟩,⟨(R u106 Z1756 106),Z5347,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2628,Z6656,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z3820,Z7582,(R u65 Z440 65)⟩,⟨Z1316,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1316,Z1316⟩,⟨Z1953,Z5615,Z1953,Z1953⟩,⟨(R u63 Z2795 63),(R Z6838 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4018 u8 8) u72 72) u103 103),Z7703,(R Z588 u44 44)⟩,⟨(R u60 Z1417 60),(R (R Z4862 u8 8) u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6076 u44 44) u108 108),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z2994 u124 124),(R Z7083 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z959,Z4258,(R Z7814 u64 64),Z959⟩,⟨(R u93 Z1530 93),Z5003,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6412,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3335,Z7318,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R (R (R Z7382 u44 44) u64 64) u108 108),(R u65 Z25 65)⟩,⟨Z994,Z4362,Z994,Z994⟩,⟨(R u93 Z1582 93),(R Z5200 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R Z6488 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3677,(R Z7503 u88 88),(R Z189 u72 72)⟩,⟨Z1154,(R Z4592 u103 103),Z1154,Z1154⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨(R Z2680 u124 124),(R Z6752 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z3874,(R Z7629 u64 64),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1354,(R (R Z4802 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2000,Z5713,Z2000,Z2000⟩,⟨Z2847,(R Z6862 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z729,Z4066,Z7738,Z729⟩,⟨Z1442,Z4923,Z1442,Z1442⟩,⟨(R Z2239 u108 108),Z6180,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3061 60),Z7124,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R (R Z7426 u80 80) u88 88),(R u1 Z45 1)⟩,⟨Z1011,Z4426,Z1011,Z1011⟩,⟨Z1639,Z5256,Z1639,Z1639⟩,⟨(R u113 Z2554 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z266,Z3735,Z7525,Z266⟩,⟨Z1200,Z4680,Z1200,Z1200⟩,⟨Z1856,Z5512,Z1856,Z1856⟩,⟨Z2752,(R Z6794 u88 88),Z2752,Z2752⟩⟩,⟨⟨Z545,(R (R Z3981 u8 8) u72 72),(R (R (R Z7653 u44 44) u88 88) u108 108),Z545⟩,⟨Z1384,(R (R Z4822 u8 8) u72 72),Z1384,Z1384⟩,⟨(R Z2053 u8 8),(R Z5824 u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2874,Z6948,Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4116,(R Z7762 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1470 29),Z4955,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R Z7169 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R Z7451 u80 80),(R u1 Z99 1)⟩,⟨(R Z1041 u88 88),Z4476,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1712,(R Z5319 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z6608,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3774,(R Z7560 u64 64),(R Z321 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z4745 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1920 u103 103),(R Z5561 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,(R Z6821 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z564,(R (R Z4003 u8 8) u72 72),(R (R Z7681 u64 64) u88 88),Z564⟩,⟨Z1405,(R (R Z4844 u8 8) u72 72),Z1405,Z1405⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6020,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2939 113),Z7064,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z922,Z4218,(R Z7790 u64 64),Z922⟩,⟨(R u93 Z1497 93),Z4980,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),(R Z6356 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R (R (R Z7472 u44 44) u80 80) u108 108),Z141⟩,⟨Z1111,Z4540,Z1111,Z1111⟩,⟨Z1787,Z5364,Z1787,Z1787⟩,⟨(R u60 Z2646 60),Z6680,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z455 u77 77),Z3825,Z7591,(R Z455 u77 77)⟩,⟨Z1327,(R (R Z4782 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1962,Z5645,Z1962,Z1962⟩,⟨(R u63 Z2802 63),Z6842,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z599,(R (R Z4027 u8 8) u72 72),Z7707,Z599⟩,⟨Z1421,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1421,Z1421⟩,⟨Z2205,Z6092,Z2205,Z2205⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7089,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z968,(R Z4282 u103 103),(R (R Z7819 u44 44) u108 108),Z968⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5013 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u110 110),Z6428,(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩,⟨Z3351,(R (R (R Z7336 u44 44) u88 88) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3471,(R Z7400 u80 80),(R u65 Z29 65)⟩,⟨Z998,Z4377,Z998,Z998⟩,⟨(R Z1604 u127 127),Z5212,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2525 49),Z6504,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3688,(R Z7508 u88 88),(R Z193 u72 72)⟩,⟨Z1167,Z4608,Z1167,Z1167⟩,⟨Z1830,Z5441,Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z515,Z3878,(R Z7635 u88 88),Z515⟩,⟨Z1358,(R (R Z4807 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2030,(R Z5726 u103 103),Z2030,Z2030⟩,⟨Z2856,(R (R Z6866 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4078,Z7743,(R (R Z771 u77 77) u80 80)⟩,⟨Z1450,Z4927,Z1450,Z1450⟩,⟨(R u45 Z2298 45),Z6200,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7145 u44 44) u108 108),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R (R Z7431 u80 80) u88 88),(R u65 Z65 65)⟩,⟨Z1023,Z4434,Z1023,Z1023⟩,⟨(R Z1655 u80 80),(R Z5269 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),Z6560,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,Z3758,Z7535,Z283⟩,⟨Z1206,Z4714,Z1206,Z1206⟩,⟨(R Z1866 u108 108),Z5526,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2759,Z6800,Z2759,Z2759⟩⟩,⟨⟨Z550,(R (R Z3986 u8 8) u72 72),(R Z7663 u88 88),Z550⟩,⟨Z1390,(R (R Z4828 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2068,Z5960,Z2068,Z2068⟩,⟨Z2883,(R Z6971 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4196,Z7772,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1475 29),Z4962,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),(R Z6300 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3209 u110 110),(R (R (R Z7195 u44 44) u80 80) u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3583,(R Z7455 u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z4494,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,Z5328,Z1735,Z1735⟩,⟨(R u113 Z2605 113),Z6624,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3799,(R Z7569 u88 88),Z343⟩,⟨(R u93 Z1286 93),(R (R Z4768 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1940,Z5577,Z1940,Z1940⟩,⟨Z2782,(R (R Z6828 u64 64) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z568,(R (R Z4008 u8 8) u72 72),(R (R Z7686 u64 64) u88 88),Z568⟩,⟨Z1409,(R (R Z4850 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u109 Z2128 109),(R Z6044 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2957 60),(R Z7069 u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z931,(R Z4223 u103 103),(R (R Z7801 u44 44) u108 108),Z931⟩,⟨(R u29 Z1502 29),Z4991,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z6376 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3319,(R Z7296 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3641,(R Z7480 u80 80),(R Z162 u8 8)⟩,⟨Z1119,Z4554,Z1119,Z1119⟩,⟨Z1799,Z5376,Z1799,Z1799⟩,⟨Z2660,Z6696,Z2660,Z2660⟩⟩,⟨⟨Z488,Z3829,(R (R Z7598 u44 44) u108 108),Z488⟩,⟨Z1333,(R (R Z4787 u8 8) u72 72),Z1333,Z1333⟩,⟨(R Z1971 u110 110),Z5658,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2820,(R Z6847 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4032 u8 8) u72 72),(R (R Z7713 u44 44) u108 108),(R Z615 u108 108)⟩,⟨Z1425,(R (R Z4874 u8 8) u72 72),Z1425,Z1425⟩,⟨(R Z2212 u44 44),Z6116,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3011 63),Z7099,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z980,Z4318,(R (R Z7824 u44 44) u108 108),Z980⟩,⟨(R u29 Z1554 29),Z5025,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6444,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,Z7349,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3388,Z7371,(R u1 Z18 1)⟩,⟨Z986,Z4331,(R (R (R Z7831 u44 44) u64 64) u108 108),Z986⟩,⟨(R u29 Z1565 29),Z5047,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R Z6464 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3654,(R Z7489 u88 88),Z175⟩,⟨(R Z1142 u88 88),Z4567,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1813 u103 103),(R Z5393 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2670,Z6725,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z496 78),Z3860,(R (R Z7612 u44 44) u108 108),(R u78 Z496 78)⟩,⟨Z1343,(R (R Z4793 u8 8) u72 72),Z1343,Z1343⟩,⟨Z1983,Z5674,Z1983,Z1983⟩,⟨(R (R Z2838 u103 103) u127 127),Z6853,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4042 u8 8) u72 72),Z7730,(R u78 Z714 78)⟩,⟨Z1430,(R (R Z4889 u8 8) u72 72),Z1430,Z1430⟩,⟨Z2231,Z6136,Z2231,Z2231⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7110 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3496,(R Z7408 u80 80),Z35⟩,⟨Z1003,(R Z4392 u103 103),Z1003,Z1003⟩,⟨Z1623,Z5226,Z1623,Z1623⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R (R Z7515 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1191,(R Z4628 u103 103),Z1191,Z1191⟩,⟨(R Z1842 u44 44),Z5464,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2731,(R Z6784 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z529,Z3883,(R Z7640 u88 88),Z529⟩,⟨Z1370,(R (R Z4814 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2036,(R Z5762 u103 103),Z2036,Z2036⟩,⟨(R Z2865 u64 64),(R Z6873 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z783,Z4088,(R (R Z7749 u44 44) u108 108),Z783⟩,⟨(R Z1461 u124 124),Z4939,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2306 45),Z6228,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7153 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R Z7438 u80 80),(R u65 Z70 65)⟩,⟨Z1031,Z4451,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5290 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6580,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3763,(R (R Z7547 u44 44) u108 108),Z300⟩,⟨Z1216,(R (R Z4737 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1871,Z5540,Z1871,Z1871⟩,⟨Z2769,Z6810,Z2769,Z2769⟩⟩,⟨⟨Z557,(R (R Z3994 u8 8) u72 72),(R (R (R Z7671 u44 44) u88 88) u108 108),Z557⟩,⟨Z1395,(R (R Z4834 u8 8) u72 72),Z1395,Z1395⟩,⟨(R (R Z2079 u72 72) u103 103),Z5992,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2893,(R (R Z7009 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z900,Z4206,(R (R Z7778 u44 44) u108 108),Z900⟩,⟨(R u93 Z1486 93),Z4970,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7247 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R Z7463 u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),Z4520,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u106 Z1752 106),Z5336,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2616 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3813,(R Z7576 u88 88),(R (R Z351 u72 72) u103 103)⟩,⟨Z1304,(R (R Z4773 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1949,Z5603,Z1949,Z1949⟩,⟨Z2787,Z6834,Z2787,Z2787⟩⟩,⟨⟨Z577,(R (R Z4015 u8 8) u72 72),(R Z7696 u64 64),Z577⟩,⟨Z1414,(R (R Z4857 u8 8) u72 72),Z1414,Z1414⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6064,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u106 Z2989 106),(R Z7078 u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z941,Z4247,Z7809,Z941⟩,⟨(R u93 Z1527 93),Z4998,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6396,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3328,Z7311,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R (R Z7378 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z991,Z4350,Z7849,Z991⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5197,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),(R Z6480 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3672,Z7495,Z182⟩,⟨Z1146,Z4582,Z1146,Z1146⟩,⟨Z1818,Z5421,Z1818,Z1818⟩,⟨Z2677,(R (R Z6741 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u106 Z501 106),Z3866,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u106 Z501 106)⟩,⟨Z1348,(R (R Z4799 u8 8) u72 72),Z1348,Z1348⟩,⟨Z1996,Z5700,Z1996,Z1996⟩,⟨Z2843,Z6858,Z2843,Z2843⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4055,Z7735,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨Z1434,(R (R Z4896 u8 8) u72 72),Z1434,Z1434⟩,⟨(R Z2236 u108 108),Z6152,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3051 u127 127),(R Z7116 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z7419 u80 80),(R u1 Z39 1)⟩,⟨Z1007,Z4408,Z1007,Z1007⟩,⟨(R Z1630 u64 64),(R Z5239 u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2551 113),Z6536,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R Z7521 u64 64),(R u65 Z239 65)⟩,⟨(R Z1197 u88 88),(R Z4642 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1850,Z5475,Z1850,Z1850⟩,⟨Z2748,(R Z6788 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z542,(R (R Z3974 u8 8) u72 72),(R (R (R Z7645 u44 44) u88 88) u108 108),Z542⟩,⟨Z1381,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1381,Z1381⟩,⟨Z2044,Z5781,Z2044,Z2044⟩,⟨Z2869,(R Z6935 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4107,(R (R (R Z7753 u44 44) u64 64) u108 108),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1465 u124 124),(R Z4944 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2320 109),Z6252,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7157 u44 44) u64 64) u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R (R (R Z7446 u44 44) u80 80) u108 108),(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),Z4462,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5316,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z6596,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,Z3769,(R (R (R Z7551 u44 44) u64 64) u108 108),Z317⟩,⟨(R Z1226 u8 8),(R (R Z4741 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u109 Z1905 109),Z5553,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,(R Z6817 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z561,(R (R Z3999 u8 8) u72 72),(R Z7675 u88 88),Z561⟩,⟨Z1402,(R (R Z4840 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u45 Z2095 45),Z6008,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2928 113),Z7054,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z907,Z4212,Z7782,Z907⟩,⟨(R u93 Z1492 93),Z4975,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6344 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3310,(R Z7264 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R (R (R Z7469 u44 44) u80 80) u108 108),(R u65 Z129 65)⟩,⟨Z1102,Z4532,Z1102,Z1102⟩,⟨Z1761,Z5352,Z1761,Z1761⟩,⟨(R u60 Z2633 60),Z6660,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3821,Z7586,(R u65 Z441 65)⟩,⟨Z1321,(R (R Z4778 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1954,Z5619,Z1954,Z1954⟩,⟨(R u63 Z2796 63),Z6839,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z7704 u64 64),(R Z591 u44 44)⟩,⟨Z1418,(R (R Z4863 u8 8) u72 72),Z1418,Z1418⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6080,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z2999,Z7084,Z2999,Z2999⟩⟩,⟨⟨Z960,Z4262,(R Z7816 u64 64),Z960⟩,⟨(R u93 Z1531 93),(R Z5004 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),Z6416,(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,⟨Z3337,Z7326,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R Z7397 u64 64),(R u65 Z26 65)⟩,⟨Z995,Z4370,Z995,Z995⟩,⟨(R u93 Z1590 93),Z5208,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,(R (R Z6492 u64 64) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R Z190 u72 72),Z3680,(R (R (R Z7505 u44 44) u88 88) u108 108),(R Z190 u72 72)⟩,⟨Z1155,Z4599,Z1155,Z1155⟩,⟨Z1824,Z5433,Z1824,Z1824⟩,⟨Z2681,Z6753,Z2681,Z2681⟩⟩,⟨⟨(R u106 Z505 106),Z3875,Z7630,(R u106 Z505 106)⟩,⟨Z1355,(R (R Z4803 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2001,Z5715,Z2001,Z2001⟩,⟨Z2850,(R (R Z6863 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z747,Z4070,(R Z7740 u64 64),Z747⟩,⟨Z1444,Z4924,Z1444,Z1444⟩,⟨(R Z2240 u108 108),(R Z6185 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3067 60),(R Z7127 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R (R (R (R Z7427 u44 44) u80 80) u88 88) u108 108),(R u65 Z62 65)⟩,⟨Z1017,Z4427,Z1017,Z1017⟩,⟨Z1645,Z5259,Z1645,Z1645⟩,⟨(R u113 Z2555 113),Z6548,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3738,(R (R Z7532 u44 44) u108 108),(R (R Z269 u8 8) u14 14)⟩,⟨Z1202,Z4687,Z1202,Z1202⟩,⟨Z1857,(R Z5513 u103 103),Z1857,Z1857⟩,⟨Z2754,Z6795,Z2754,Z2754⟩⟩,⟨⟨Z546,(R (R Z3982 u8 8) u72 72),(R Z7654 u88 88),Z546⟩,⟨Z1385,(R (R Z4824 u8 8) u72 72),Z1385,Z1385⟩,⟨(R Z2054 u8 8),(R Z5826 u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2877,Z6950,Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4190,(R (R Z7769 u44 44) u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1471 29),Z4956,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6272,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3199,Z7177,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R (R Z7452 u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z1042,Z4490,Z1042,Z1042⟩,⟨Z1725,Z5321,Z1725,Z1725⟩,⟨(R u113 Z2602 113),Z6612,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3793,Z7564,(R Z323 u8 8)⟩,⟨(R u29 Z1260 29),(R (R Z4746 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1924,(R Z5562 u103 103),Z1924,Z1924⟩,⟨Z2778,(R (R (R Z6822 u44 44) u88 88) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z565,(R (R Z4004 u8 8) u72 72),(R Z7683 u88 88),Z565⟩,⟨Z1406,(R (R Z4845 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6024,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2942,Z7066,Z2942,Z2942⟩⟩,⟨⟨Z926,Z4219,(R (R Z7797 u44 44) u108 108),Z926⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4981,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2412 109),Z6360,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7282 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z150,Z3633,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z150⟩,⟨Z1114,Z4546,Z1114,Z1114⟩,⟨Z1788,(R Z5365 u103 103),Z1788,Z1788⟩,⟨Z2647,(R Z6688 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z459,Z3826,Z7592,Z459⟩,⟨Z1328,(R (R Z4784 u8 8) u72 72),Z1328,Z1328⟩,⟨Z1963,Z5653,Z1963,Z1963⟩,⟨(R u63 Z2807 63),Z6843,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z605,(R (R Z4028 u8 8) u72 72),Z7710,Z605⟩,⟨(R u60 Z1422 60),(R (R Z4870 u8 8) u72 72),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2209,Z6096,Z2209,Z2209⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7091,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z969,Z4291,(R (R Z7821 u44 44) u108 108),Z969⟩,⟨(R u93 Z1535 93),(R Z5021 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6432,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,(R Z7341 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R Z7402 u80 80),(R u65 Z30 65)⟩,⟨Z999,Z4378,Z999,Z999⟩,⟨Z1606,Z5213,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R Z6508 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3689,(R Z7509 u88 88),(R u1 Z195 1)⟩,⟨Z1170,Z4614,Z1170,Z1170⟩,⟨Z1831,Z5443,Z1831,Z1831⟩,⟨(R u113 Z2713 113),Z6775,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z517,Z3879,(R (R (R Z7636 u44 44) u88 88) u108 108),Z517⟩,⟨Z1359,(R (R Z4808 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2031,(R Z5728 u103 103),Z2031,Z2031⟩,⟨Z2859,(R (R Z6867 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4079,Z7744,(R (R Z772 u77 77) u80 80)⟩,⟨Z1451,Z4928,Z1451,Z1451⟩,⟨(R u45 Z2299 45),(R (R Z6208 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7147,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R (R Z7432 u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z1024,Z4435,Z1024,Z1024⟩,⟨(R (R Z1656 u80 80) u88 88),Z5273,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2574,Z6564,Z2574,Z2574⟩⟩,⟨⟨(R u78 Z290 78),Z3759,Z7537,(R u78 Z290 78)⟩,⟨Z1208,Z4715,Z1208,Z1208⟩,⟨Z1867,Z5528,Z1867,Z1867⟩,⟨Z2762,Z6801,Z2762,Z2762⟩⟩,⟨⟨Z551,(R (R Z3990 u8 8) u72 72),(R (R Z7666 u64 64) u88 88),Z551⟩,⟨Z1391,(R (R Z4829 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2070,Z5976,Z2070,Z2070⟩,⟨(R Z2888 u88 88),(R (R (R Z6975 u44 44) u88 88) u108 108),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4198,Z7773,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1477 29),Z4966,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,(R (R Z6304 u80 80) u88 88),Z2382,Z2382⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7201 u64 64) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R Z7457 u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z4498,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1736 u42 42),Z5329,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2612 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3800,(R Z7570 u88 88),(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z4769 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1945,Z5587,Z1945,Z1945⟩,⟨Z2783,Z6829,Z2783,Z2783⟩⟩,⟨⟨Z570,(R (R Z4010 u8 8) u72 72),(R (R Z7687 u64 64) u88 88),Z570⟩,⟨Z1410,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1410,Z1410⟩,⟨(R u106 Z2170 106),Z6048,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z2959 60),(R (R Z7070 u80 80) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z932,Z4231,(R (R (R Z7802 u44 44) u64 64) u108 108),Z932⟩,⟨(R u29 Z1504 29),Z4992,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2450,Z6380,Z2450,Z2450⟩,⟨Z3320,(R (R (R Z7300 u44 44) u80 80) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3642,(R (R Z7482 u64 64) u80 80),(R Z164 u8 8)⟩,⟨Z1120,Z4555,Z1120,Z1120⟩,⟨Z1800,Z5378,Z1800,Z1800⟩,⟨Z2661,Z6704,Z2661,Z2661⟩⟩,⟨⟨(R u106 Z489 106),Z3830,Z7606,(R u106 Z489 106)⟩,⟨Z1335,(R (R Z4788 u8 8) u72 72),Z1335,Z1335⟩,⟨(R Z1972 u110 110),Z5661,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6848,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4033 u8 8) u72 72),(R (R Z7714 u44 44) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u60 Z1426 60),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2214 u44 44),Z6120,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3018 63),(R (R Z7100 u44 44) u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z981,Z4322,(R (R Z7825 u44 44) u108 108),Z981⟩,⟨(R u29 Z1555 29),(R Z5030 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z6448 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,Z7351,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7373,(R u65 Z19 65)⟩,⟨Z988,Z4334,(R (R (R Z7832 u44 44) u64 64) u108 108),Z988⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5049,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),(R (R (R Z6468 u44 44) u88 88) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3658,Z7490,Z176⟩,⟨(R Z1143 u88 88),Z4568,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1814 u103 103),(R Z5395 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2673,Z6726,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z497 78),Z3861,(R (R Z7613 u44 44) u108 108),(R u78 Z497 78)⟩,⟨Z1344,(R (R Z4794 u8 8) u72 72),Z1344,Z1344⟩,⟨Z1984,(R Z5681 u103 103),Z1984,Z1984⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6855 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4043 u8 8) u72 72),(R Z7732 u64 64),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u60 Z1431 60),(R (R Z4890 u8 8) u72 72),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2232,Z6140,Z2232,Z2232⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7111 u44 44) u88 88) u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R (R Z7410 u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z1004,Z4402,Z1004,Z1004⟩,⟨Z1627,(R Z5227 u103 103),Z1627,Z1627⟩,⟨(R u49 Z2532 49),Z6525,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,Z7516,(R u65 Z227 65)⟩,⟨Z1193,(R Z4631 u103 103),Z1193,Z1193⟩,⟨Z1845,(R Z5465 u103 103),Z1845,Z1845⟩,⟨Z2734,(R Z6785 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z531,Z3884,(R Z7641 u88 88),Z531⟩,⟨Z1375,(R (R Z4815 u8 8) u72 72),Z1375,Z1375⟩,⟨Z2038,(R Z5763 u103 103),Z2038,Z2038⟩,⟨(R Z2866 u64 64),Z6874,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z784,(R Z4091 u103 103),(R (R Z7750 u44 44) u108 108),Z784⟩,⟨(R Z1462 u124 124),Z4940,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6240,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3158,(R (R Z7154 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,(R (R Z7443 u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z1035,Z4454,Z1035,Z1035⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5305,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z314,Z3764,(R (R Z7548 u44 44) u108 108),Z314⟩,⟨Z1219,(R (R Z4738 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u45 Z1873 45),Z5542,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2771,(R (R Z6811 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z558,(R (R Z3995 u8 8) u72 72),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u108 108),Z558⟩,⟨Z1396,(R (R Z4836 u8 8) u72 72),Z1396,Z1396⟩,⟨(R (R Z2080 u72 72) u103 103),Z5996,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u49 Z2895 49),(R (R Z7016 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z901,Z4208,(R (R Z7779 u44 44) u108 108),Z901⟩,⟨(R u93 Z1488 93),(R Z4971 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2393 45),(R Z6328 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3304,(R (R Z7250 u44 44) u108 108),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R Z7464 u80 80),(R u65 Z126 65)⟩,⟨Z1091,(R Z4522 u103 103),Z1091,Z1091⟩,⟨(R u106 Z1753 106),Z5340,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2617 113),(R (R (R Z6649 u44 44) u64 64) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3816,(R (R Z7577 u64 64) u88 88),(R Z352 u103 103)⟩,⟨Z1307,(R (R Z4774 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1950,Z5606,Z1950,Z1950⟩,⟨(R u63 Z2789 63),Z6835,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z579,(R (R Z4016 u8 8) u72 72),Z7697,Z579⟩,⟨Z1415,(R (R Z4859 u8 8) u72 72),Z1415,Z1415⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6068,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z2990,(R (R Z7081 u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z957,Z4248,(R Z7811 u64 64),Z957⟩,⟨(R u93 Z1528 93),Z5000,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6404 u88 88),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3331,(R (R Z7313 u44 44) u108 108),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R (R Z7379 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z992,Z4354,(R Z7851 u64 64),Z992⟩,⟨(R u93 Z1580 93),Z5198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R Z6484 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z3674,(R Z7500 u64 64),Z187⟩,⟨(R Z1147 u88 88),Z4584,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1819,Z5427,Z1819,Z1819⟩,⟨(R Z2678 u124 124),Z6742,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z502 78),Z3868,(R Z7622 u64 64),(R u78 Z502 78)⟩,⟨Z1349,(R (R Z4800 u8 8) u72 72),Z1349,Z1349⟩,⟨Z1998,Z5708,Z1998,Z1998⟩,⟨Z2844,Z6859,Z2844,Z2844⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4058,Z7736,(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1440,(R (R Z4899 u8 8) u72 72),Z1440,Z1440⟩,⟨(R Z2237 u108 108),Z6156,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3054 60),(R (R Z7117 u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R (R Z7422 u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z1008,Z4414,Z1008,Z1008⟩,⟨(R Z1631 u64 64),Z5249,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2552 113),Z6540,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3724,Z7522,(R Z244 u77 77)⟩,⟨(R Z1198 u88 88),(R Z4643 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1851,Z5477,Z1851,Z1851⟩,⟨Z2749,(R Z6789 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z543,(R (R Z3975 u8 8) u72 72),(R Z7646 u88 88),Z543⟩,⟨Z1382,(R (R Z4820 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2047,(R Z5794 u103 103),Z2047,Z2047⟩,⟨Z2871,(R Z6941 u80 80),Z2871,Z2871⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4114,Z7754,(R (R Z803 u8 8) u14 14)⟩,⟨(R u29 Z1468 29),Z4948,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6256,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7162 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R Z7447 u80 80),(R u1 Z91 1)⟩,⟨Z1039,Z4470,Z1039,Z1039⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5317,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6600 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z318,Z3771,Z7552,Z318⟩,⟨(R Z1227 u8 8),(R (R Z4742 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z1906 109),Z5557,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,(R Z6818 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z562,(R (R Z4000 u8 8) u72 72),(R (R Z7677 u64 64) u88 88),Z562⟩,⟨Z1403,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1403,Z1403⟩,⟨(R Z2107 u42 42),Z6012,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2933 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z920,Z4215,(R Z7786 u64 64),Z920⟩,⟨(R u93 Z1493 93),Z4977,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),(R (R Z6348 u64 64) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7272 u44 44) u108 108),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R (R (R Z7470 u44 44) u80 80) u108 108),(R u65 Z130 65)⟩,⟨Z1107,Z4535,Z1107,Z1107⟩,⟨Z1765,Z5353,Z1765,Z1765⟩,⟨(R u60 Z2639 60),Z6668,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R Z7587 u64 64),(R u65 Z446 65)⟩,⟨Z1322,(R (R Z4779 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1957,Z5623,Z1957,Z1957⟩,⟨Z2797,Z6840,Z2797,Z2797⟩⟩,⟨⟨Z593,(R (R (R Z4020 u8 8) u72 72) u103 103),(R (R Z7705 u44 44) u108 108),Z593⟩,⟨Z1419,(R (R Z4864 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2189,Z6084,Z2189,Z2189⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7086,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z962,Z4266,(R Z7817 u64 64),Z962⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5008,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),Z6420,(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨Z3339,Z7330,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R Z7398 u80 80),(R u65 Z27 65)⟩,⟨Z996,Z4374,Z996,Z996⟩,⟨(R u93 Z1591 93),Z5209,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),Z6496,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z191,Z3684,(R Z7506 u88 88),Z191⟩,⟨Z1158,Z4606,Z1158,Z1158⟩,⟨Z1825,Z5434,Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R (R Z6757 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3876,(R Z7633 u88 88),Z512⟩,⟨Z1356,(R (R Z4804 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2002,(R Z5717 u103 103),Z2002,Z2002⟩,⟨Z2852,(R (R Z6864 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z748,Z4072,(R (R Z7741 u44 44) u108 108),Z748⟩,⟨Z1445,Z4925,Z1445,Z1445⟩,⟨Z2241,Z6192,Z2241,Z2241⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7130 u44 44) u108 108),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R (R Z7429 u80 80) u88 88),(R u65 Z63 65)⟩,⟨Z1018,Z4428,Z1018,Z1018⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5260 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6552,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3739,Z7533,(R u78 Z281 78)⟩,⟨Z1203,Z4695,Z1203,Z1203⟩,⟨Z1860,Z5522,Z1860,Z1860⟩,⟨Z2755,Z6797,Z2755,Z2755⟩⟩,⟨⟨Z547,(R (R Z3983 u8 8) u72 72),(R (R (R Z7660 u44 44) u88 88) u108 108),Z547⟩,⟨Z1388,(R (R Z4826 u8 8) u72 72),Z1388,Z1388⟩,⟨(R Z2056 u8 8),(R Z5828 u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2878,(R (R Z6952 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4194,Z7770,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1473 29),Z4957,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6280,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3207 u110 110),(R (R Z7181 u44 44) u108 108),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R Z7453 u80 80),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4491,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1731,Z5323,Z1731,Z1731⟩,⟨(R u113 Z2603 113),Z6616,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3794,(R Z7567 u88 88),(R Z325 u8 8)⟩,⟨(R u29 Z1261 29),(R (R Z4747 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1936,(R Z5564 u103 103),Z1936,Z1936⟩,⟨Z2780,(R Z6823 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z566,(R (R Z4006 u8 8) u72 72),(R (R Z7684 u64 64) u88 88),Z566⟩,⟨Z1407,(R (R Z4847 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u109 Z2121 109),(R Z6028 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R Z7067 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z927,Z4220,(R (R Z7798 u44 44) u108 108),Z927⟩,⟨Z1500,(R Z4983 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6364,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3316 u124 124),(R Z7286 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z156,Z3635,(R (R Z7478 u64 64) u80 80),Z156⟩,⟨Z1116,Z4547,Z1116,Z1116⟩,⟨Z1789,Z5368,Z1789,Z1789⟩,⟨(R u60 Z2648 60),Z6692,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z473,Z3827,Z7593,Z473⟩,⟨Z1329,(R (R Z4785 u8 8) u72 72),Z1329,Z1329⟩,⟨Z1966,Z5654,Z1966,Z1966⟩,⟨Z2810,Z6844,Z2810,Z2810⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4030 u8 8) u72 72),(R Z7711 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨(R u60 Z1423 60),(R (R Z4871 u8 8) u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2210 u44 44),Z6108,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3007 60),Z7093,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z970,Z4306,(R (R (R Z7822 u44 44) u64 64) u108 108),Z970⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5023,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3353,(R (R Z7346 u44 44) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3489,(R (R (R Z7404 u44 44) u80 80) u108 108),(R u65 Z31 65)⟩,⟨Z1000,Z4382,Z1000,Z1000⟩,⟨Z1611,(R Z5214 u103 103),Z1611,Z1611⟩,⟨(R u49 Z2527 49),Z6512,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3691,(R (R Z7511 u64 64) u88 88),(R u1 Z206 1)⟩,⟨Z1172,Z4615,Z1172,Z1172⟩,⟨Z1834,(R Z5446 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R Z6779 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z518,Z3880,(R Z7637 u88 88),Z518⟩,⟨Z1360,(R (R Z4809 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2032,(R Z5730 u103 103),Z2032,Z2032⟩,⟨(R Z2861 u64 64),(R (R (R Z6868 u44 44) u64 64) u108 108),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4080,Z7745,(R (R Z773 u77 77) u80 80)⟩,⟨Z1453,(R Z4929 u103 103),Z1453,Z1453⟩,⟨(R u45 Z2301 45),Z6216,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7148,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,(R (R (R Z7433 u64 64) u80 80) u88 88),(R u65 Z67 65)⟩,⟨Z1025,(R Z4439 u103 103),Z1025,Z1025⟩,⟨(R (R Z1657 u80 80) u88 88),Z5279,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R Z6568 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z291 78),Z3760,(R Z7538 u64 64),(R u78 Z291 78)⟩,⟨Z1210,(R (R Z4734 u8 8) u72 72),Z1210,Z1210⟩,⟨(R Z1868 u108 108),Z5532,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2763,Z6802,Z2763,Z2763⟩⟩,⟨⟨Z554,(R (R Z3991 u8 8) u72 72),(R (R (R Z7667 u44 44) u88 88) u108 108),Z554⟩,⟨Z1392,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1392,Z1392⟩,⟨Z2073,Z5980,Z2073,Z2073⟩,⟨(R Z2889 u88 88),Z6987,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4200,(R Z7775 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4967,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2383 45),(R Z6312 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7227 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R (R Z7460 u64 64) u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4500,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1737 u42 42),Z5330,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2613 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3806,(R (R (R Z7571 u44 44) u88 88) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z4770 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1946,Z5588,Z1946,Z1946⟩,⟨Z2784,Z6831,Z2784,Z2784⟩⟩,⟨⟨Z571,(R (R Z4011 u8 8) u72 72),Z7689,Z571⟩,⟨Z1411,(R (R Z4853 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u106 Z2171 106),Z6052,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2964,(R Z7073 u80 80),Z2964,Z2964⟩⟩,⟨⟨Z933,Z4234,Z7804,Z933⟩,⟨(R u29 Z1505 29),Z4993,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6384,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3323,Z7307,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z165,Z3645,(R Z7484 u80 80),Z165⟩,⟨Z1131,Z4556,Z1131,Z1131⟩,⟨Z1801,Z5380,Z1801,Z1801⟩,⟨Z2664,(R Z6708 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z491 78),Z3854,Z7607,(R u78 Z491 78)⟩,⟨Z1336,(R (R Z4789 u8 8) u72 72),Z1336,Z1336⟩,⟨(R Z1974 u110 110),(R Z5664 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2835 u127 127),(R (R Z6849 u44 44) u108 108),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4034 u8 8) u72 72),(R (R Z7716 u44 44) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1427,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1427,Z1427⟩,⟨Z2215,(R Z6124 u88 88),Z2215,Z2215⟩,⟨Z3041,Z7101,Z3041,Z3041⟩⟩,⟨⟨Z983,Z4326,(R (R (R Z7826 u44 44) u64 64) u108 108),Z983⟩,⟨(R u29 Z1556 29),(R Z5032 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z6452 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,(R (R Z7355 u44 44) u108 108),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z7375,(R u65 Z20 65)⟩,⟨Z989,Z4336,Z7833,Z989⟩,⟨(R u29 Z1567 29),Z5052,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z6472 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z177,Z3665,Z7492,Z177⟩,⟨(R Z1144 u88 88),Z4574,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1815,Z5418,Z1815,Z1815⟩,⟨(R Z2675 u124 124),Z6735,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z3863,(R (R Z7614 u44 44) u108 108),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1345,(R (R Z4795 u8 8) u72 72),Z1345,Z1345⟩,⟨Z1987,(R Z5683 u103 103),Z1987,Z1987⟩,⟨Z2840,(R (R Z6856 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R Z4044 u8 8) u72 72),Z7733,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u60 Z1432 60),(R (R Z4892 u8 8) u72 72),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2233,(R (R Z6144 u44 44) u108 108),Z2233,Z2233⟩,⟨(R Z3049 u124 124),(R Z7112 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R (R Z7411 u80 80) u88 88),(R u1 Z37 1)⟩,⟨Z1005,Z4403,Z1005,Z1005⟩,⟨(R Z1628 u64 64),Z5233,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7517,(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R Z4635 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1847,Z5469,Z1847,Z1847⟩,⟨Z2738,(R (R (R Z6786 u44 44) u80 80) u108 108),Z2738,Z2738⟩⟩,⟨⟨Z539,Z3885,(R (R Z7642 u64 64) u88 88),Z539⟩,⟨Z1376,(R (R Z4816 u8 8) u72 72),Z1376,Z1376⟩,⟨Z2041,(R Z5764 u103 103),Z2041,Z2041⟩,⟨Z2867,(R Z6932 u80 80),Z2867,Z2867⟩⟩,⟨⟨Z787,Z4099,(R (R Z7751 u44 44) u108 108),Z787⟩,⟨(R Z1463 u124 124),Z4941,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7155 u44 44) u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3551,(R Z7444 u80 80),Z88⟩,⟨(R Z1036 u88 88),Z4455,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5313,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z6588,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z315,Z3765,(R (R Z7549 u44 44) u108 108),Z315⟩,⟨Z1223,(R (R Z4739 u8 8) u72 72),Z1223,Z1223⟩,⟨(R u45 Z1885 45),(R Z5543 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2772,Z6812,Z2772,Z2772⟩⟩,⟨⟨Z559,(R (R Z3996 u8 8) u72 72),(R Z7673 u88 88),Z559⟩,⟨Z1400,(R (R Z4838 u8 8) u72 72),Z1400,Z1400⟩,⟨(R (R Z2081 u72 72) u103 103),Z6000,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z905,Z4210,(R (R Z7780 u44 44) u108 108),Z905⟩,⟨(R u93 Z1489 93),Z4973,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6332 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3305,(R Z7256 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R (R Z7467 u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z1095,(R Z4523 u103 103),Z1095,Z1095⟩,⟨(R u106 Z1755 106),Z5341,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2626,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R (R Z7581 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1309,(R (R Z4775 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1951,Z5608,Z1951,Z1951⟩,⟨Z2794,Z6837,Z2794,Z2794⟩⟩,⟨⟨Z582,(R (R (R Z4017 u8 8) u72 72) u103 103),(R (R Z7698 u44 44) u108 108),Z582⟩,⟨Z1416,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1416,Z1416⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6072,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u106 Z2991 106),Z7082,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z958,Z4254,Z7813,Z958⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5002,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2469,Z6408,Z2469,Z2469⟩,⟨Z3333,Z7314,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R (R Z7381 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z993,Z4356,(R Z7852 u64 64),Z993⟩,⟨(R u93 Z1581 93),Z5199,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R Z6485 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3675,(R Z7501 u88 88),(R Z188 u72 72)⟩,⟨Z1148,(R Z4591 u103 103),Z1148,Z1148⟩,⟨Z1821,Z5429,Z1821,Z1821⟩,⟨(R Z2679 u124 124),Z6743,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z3873,(R Z7626 u64 64),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1353,(R (R Z4801 u8 8) u72 72),Z1353,Z1353⟩,⟨Z1999,Z5711,Z1999,Z1999⟩,⟨Z2846,Z6860,Z2846,Z2846⟩⟩,⟨⟨Z724,Z4062,Z7737,Z724⟩,⟨Z1441,Z4922,Z1441,Z1441⟩,⟨(R Z2238 u108 108),Z6164,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3056 60),(R (R Z7121 u44 44) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R (R Z7425 u80 80) u88 88),(R u1 Z43 1)⟩,⟨Z1009,Z4422,Z1009,Z1009⟩,⟨(R Z1632 u64 64),(R Z5250 u103 103),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z6541 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3733,(R (R Z7524 u44 44) u108 108),Z247⟩,⟨(R Z1199 u88 88),Z4679,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1854,Z5510,Z1854,Z1854⟩,⟨Z2750,Z6793,Z2750,Z2750⟩⟩,⟨⟨Z544,(R (R Z3976 u8 8) u72 72),(R Z7652 u88 88),Z544⟩,⟨Z1383,(R (R Z4821 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2052 u8 8),Z5805,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2872,(R (R Z6945 u64 64) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4115,(R Z7758 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1469 29),Z4952,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6260,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3183 u61 61),Z7163,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,(R Z7449 u80 80),(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),Z4471,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5318,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z320,Z3773,(R Z7556 u64 64),Z320⟩,⟨Z1254,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1254,Z1254⟩,⟨(R u109 Z1917 109),(R Z5560 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2776,(R Z6820 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z563,(R (R Z4002 u8 8) u72 72),(R Z7678 u88 88),Z563⟩,⟨Z1404,(R (R Z4843 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6016,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2934 113),Z7062,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z921,Z4216,Z7787,Z921⟩,⟨(R u93 Z1495 93),Z4979,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6352,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7273 u44 44) u108 108),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R (R (R Z7471 u44 44) u80 80) u108 108),Z139⟩,⟨Z1108,Z4539,Z1108,Z1108⟩,⟨Z1770,Z5357,Z1770,Z1770⟩,⟨(R u60 Z2645 60),Z6676,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3824,(R (R Z7590 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1323,(R (R Z4780 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1960,(R Z5630 u103 103),Z1960,Z1960⟩,⟨(R u63 Z2801 63),(R (R Z6841 u44 44) u108 108),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z594,(R (R Z4025 u8 8) u72 72),Z7706,Z594⟩,⟨(R u60 Z1420 60),(R (R Z4866 u8 8) u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2203,Z6088,Z2203,Z2203⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7088 u44 44) u108 108),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z967,Z4274,(R (R Z7818 u44 44) u108 108),Z967⟩,⟨(R u93 Z1533 93),Z5010,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z6424 u44 44) u108 108),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3341,(R Z7332 u88 88),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3470,(R (R Z7399 u80 80) u88 88),(R u65 Z28 65)⟩,⟨Z997,Z4376,Z997,Z997⟩,⟨(R u93 Z1593 93),Z5210,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6500,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3686,(R Z7507 u88 88),(R Z192 u72 72)⟩,⟨Z1161,Z4607,Z1161,Z1161⟩,⟨Z1828,(R Z5435 u103 103),Z1828,Z1828⟩,⟨(R Z2705 u61 61),Z6768,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z513,Z3877,(R Z7634 u88 88),Z513⟩,⟨Z1357,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1357,Z1357⟩,⟨Z2003,Z5719,Z2003,Z2003⟩,⟨Z2853,(R (R Z6865 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z750,Z4074,Z7742,Z750⟩,⟨Z1447,Z4926,Z1447,Z1447⟩,⟨(R u45 Z2297 45),Z6196,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7138 u44 44) u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3533,(R (R Z7430 u80 80) u88 88),(R u65 Z64 65)⟩,⟨Z1019,Z4431,Z1019,Z1019⟩,⟨(R Z1654 u88 88),Z5268,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2557 113),Z6556,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3756,Z7534,(R u78 Z282 78)⟩,⟨Z1205,Z4703,Z1205,Z1205⟩,⟨(R Z1865 u108 108),(R Z5524 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2757,(R (R Z6799 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z548,(R (R Z3984 u8 8) u72 72),(R Z7661 u88 88),Z548⟩,⟨Z1389,(R (R Z4827 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2067,Z5956,Z2067,Z2067⟩,⟨Z2880,Z6965,Z2880,Z2880⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4195,Z7771,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1474 29),(R Z4958 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z6288,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3208 u110 110),(R Z7191 u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3579,(R (R (R Z7454 u44 44) u80 80) u108 108),(R u1 Z102 1)⟩,⟨Z1065,Z4492,Z1065,Z1065⟩,⟨(R Z1733 u42 42),Z5325,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2604 113),Z6620,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3795,(R Z7568 u88 88),Z340⟩,⟨(R u93 Z1281 93),(R (R Z4749 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1937,Z5573,Z1937,Z1937⟩,⟨Z2781,(R Z6824 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z567,(R (R Z4007 u8 8) u72 72),(R Z7685 u88 88),Z567⟩,⟨Z1408,(R (R Z4849 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z6036,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2953,(R Z7068 u80 80),Z2953,Z2953⟩⟩,⟨⟨Z930,(R Z4222 u103 103),(R (R Z7799 u44 44) u108 108),Z930⟩,⟨(R u29 Z1501 29),Z4987,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6368,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3318,(R Z7289 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3639,(R Z7479 u80 80),Z161⟩,⟨Z1117,Z4548,Z1117,Z1117⟩,⟨Z1791,(R Z5374 u103 103),Z1791,Z1791⟩,⟨Z2651,Z6693,Z2651,Z2651⟩⟩,⟨⟨(R u78 Z486 78),Z3828,Z7597,(R u78 Z486 78)⟩,⟨Z1330,(R (R Z4786 u8 8) u72 72),Z1330,Z1330⟩,⟨Z1969,(R Z5655 u103 103),Z1969,Z1969⟩,⟨Z2817,Z6845,Z2817,Z2817⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4031 u8 8) u72 72),(R (R Z7712 u44 44) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1424,(R (R Z4872 u8 8) u72 72),Z1424,Z1424⟩,⟨(R Z2211 u44 44),(R Z6112 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3009 60),(R Z7095 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z979,Z4314,(R (R Z7823 u44 44) u108 108),Z979⟩,⟨Z1553,Z5024,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6440,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,Z7347,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7406 u80 80),(R u65 Z32 65)⟩,⟨Z1001,Z4384,Z1001,Z1001⟩,⟨Z1614,Z5222,Z1614,Z1614⟩,⟨(R u49 Z2528 49),Z6516,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3703,Z7512,(R u1 Z207 1)⟩,⟨Z1173,Z4616,Z1173,Z1173⟩,⟨Z1837,Z5454,Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R Z6782 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z519,Z3881,(R Z7638 u88 88),Z519⟩,⟨Z1368,(R (R Z4811 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2033,(R Z5753 u103 103),Z2033,Z2033⟩,⟨(R Z2862 u64 64),Z6869,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4083,(R Z7747 u64 64),(R (R Z774 u77 77) u80 80)⟩,⟨Z1456,Z4933,Z1456,Z1456⟩,⟨(R u45 Z2303 45),Z6220,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7151 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R Z7436 u80 80),(R u65 Z68 65)⟩,⟨Z1029,Z4447,Z1029,Z1029⟩,⟨(R (R Z1658 u80 80) u88 88),Z5283,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6572,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3761,(R (R Z7539 u44 44) u108 108),(R u78 Z293 78)⟩,⟨Z1212,(R (R Z4735 u8 8) u72 72),Z1212,Z1212⟩,⟨(R Z1869 u108 108),Z5533,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2764,(R Z6806 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z555,(R (R Z3992 u8 8) u72 72),(R (R (R Z7668 u44 44) u88 88) u108 108),Z555⟩,⟨Z1393,(R (R Z4832 u8 8) u72 72),Z1393,Z1393⟩,⟨(R Z2077 u103 103),(R Z5984 u88 88),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2891 u88 88),(R (R Z7002 u44 44) u108 108),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z883,Z4202,(R (R Z7776 u44 44) u108 108),Z883⟩,⟨(R u93 Z1484 93),Z4968,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),(R Z6316 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7237 u64 64) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R (R (R Z7461 u44 44) u80 80) u108 108),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4506,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z1749 106),(R Z5332 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2614 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3810,(R Z7572 u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z4771 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1947,Z5593,Z1947,Z1947⟩,⟨Z2785,(R (R Z6832 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨Z573,(R (R Z4012 u8 8) u72 72),(R (R Z7690 u44 44) u108 108),Z573⟩,⟨Z1412,(R (R Z4854 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u106 Z2172 106),(R Z6056 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2978 106),(R Z7074 u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z934,Z4239,(R Z7807 u64 64),Z934⟩,⟨(R u29 Z1507 29),(R Z4994 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6388,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3325,(R Z7308 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3649,(R (R Z7485 u64 64) u80 80),(R Z166 u8 8)⟩,⟨Z1140,(R Z4558 u103 103),Z1140,Z1140⟩,⟨Z1811,(R Z5382 u103 103),Z1811,Z1811⟩,⟨Z2666,(R Z6712 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z3858,Z7608,(R u106 (R u78 Z492 78) 106)⟩,⟨Z1337,(R (R Z4790 u8 8) u72 72),Z1337,Z1337⟩,⟨(R Z1975 u110 110),Z5666,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2836 u103 103),Z6850,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4035 u8 8) u72 72),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1428 60),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2229,Z6128,Z2229,Z2229⟩,⟨Z3045,(R Z7106 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z984,Z4328,(R (R Z7828 u44 44) u108 108),Z984⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5034 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),(R Z6456 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3384,(R (R Z7363 u44 44) u108 108),Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39648 ok39648)
